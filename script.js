/**
 * Daydream Dash — hackathon single-page game
 * Head tilt (ml5 FaceMesh) + keyboard fallback.
 * State: title → loading → calibrating → tutorial → playing → ended
 */

// --- State machine ----------------------------------------------------------
let gameState = "title";

// --- Layout (windshield inner = game world) --------------------------------
const CANVAS_W = 900;
const CANVAS_H = 500;
const WIN_X = 56;
const WIN_Y = 44;
const WIN_W = CANVAS_W - 112;
const WIN_H = CANVAS_H - 88;

// Runner sits left-of-center in the lane so more windshield shows incoming hazards (faces left).
const RUNNER_BASE_X = WIN_X + WIN_W - 310;
const GROUND_Y = 350;
const JUMP_V = -14.25;
const GRAVITY = 0.58;
/** Must hold input at least this long before jump / slide / grind register (reduces mis-inputs) */
const JUMP_COMMIT_MIN = 0.088;
const SLIDE_COMMIT_MIN = 0.072;
const GRIND_COMMIT_MIN = 0.09;
const RUNNER_H_NORMAL = 60;
const RUNNER_H_SLIDE = 32;
const RUNNER_W_VIS = 34;
/** Set true if grind (lean left) feels backwards after FaceMesh flipHorizontal */
const INVERT_ROLL = false;

/** Nod up → negative pitchDelta is jump; set -1 if jump/slide feel swapped */
const PITCH_SIGN = 1;

/** Pitch uses normalized nose Y delta (see gotFaces); nod up → negative */
const PITCH_JUMP_THRESH = -0.018;
const PITCH_SLIDE_THRESH = 0.022;
/** Face yaw (nose X vs calibrated neutral) — head turn left = grind intent (stricter than roll) */
const YAW_GRIND_THRESH = 0.032;

/** Gap bands for jump/slide hang assist only */
const ASSIST_GAP_MIN = 44;
const ASSIST_GAP_MAX = 162;
const ASSIST_LATE_GAP_MIN = -32;
const ASSIST_LATE_GAP_MAX = 108;
/** Air hang over fences: stronger = floatier arc, less “dropped on the fence” */
const ASSIST_AIR_FALL_MUL = 0.81;
const ASSIST_AIR_FALL_LIFT = 0.48;
const ASSIST_AIR_APEX_LIFT = 0.24;
/** Keep sliding while head could still clip the low bar */
const ASSIST_SLIDE_TIMER_FLOOR = 0.38;

// MediaPipe FaceMesh landmark indices (same in TF.js face-landmarks-detection)
const LM = {
  NOSE: 1,
  LEFT_EYE: 33,
  RIGHT_EYE: 263,
  MOUTH: 13,
  CHIN: 152,
};

// --- Webcam + FaceMesh ------------------------------------------------------
let video;
let faceMesh;
let faceMeshReady = false;
let faceMeshLoadError = false;
let neutralRoll = 0;
/** Neutral nose vertical position (0–1); nodding moves this — robust vs ratio method */
let neutralNoseFrac = 0.42;
/** Horizontal nose position 0–1 for yaw / “look left” grind detection */
let neutralNoseXFrac = 0.5;
let rawRoll = 0;
let rawPitchRatio = 0;
let lastRollDelta = 0;
let lastPitchDelta = 0;
let smoothRoll = 0;
let smoothPitch = 0;
let smoothYaw = 0;
let lastYawDelta = 0;
let faceDetectedThisFrame = false;

// --- Calibration ------------------------------------------------------------
let calibCountdown = 3;
let calibSecondTimer = 0;
let calibSamplesThisSecond = 0;
let calibRollSamples = [];
let calibNoseFracSamples = [];
let calibNoseXSamples = [];
let calibLastMsg = "";

// --- Interactive tutorial (after calibration) -------------------------------
let tutorialStep = 0;
let tutorialElapsed = 0;
let tutorialCooldown = 0;
let tutorialKeyPrev = { 32: false, down: false, grind: false };
/** Step defs: detect gesture or keyboard */
const TUTORIAL_FLOW = [
  { hint: "Look up to jump", detail: "Nod upward — chin away from chest", keys: "Space" },
  { hint: "Look down to slide", detail: "Tilt chin down toward your chest", keys: "↓" },
  {
    hint: "Guardrail grind",
    detail:
      "Turn your head left like checking the mirror — only works on a grind rail (hold G)",
    keys: "G",
  },
];

// --- Input ------------------------------------------------------------------
const keys = {};

// --- Runner -----------------------------------------------------------------
let runnerX = RUNNER_BASE_X;
let runnerY = GROUND_Y;
let runnerVy = 0;
let isGrounded = true;
let isSliding = false;
let isGrinding = false;
let grindSparkPhase = 0;
let slideTimer = 0;
let runCycle = 0;
let scarfPhase = 0;
let jumpCooldown = 0;
/** Move commitment (playing only): require brief hold + release-to-rearm jump */
let jumpHoldAccum = 0;
let jumpArmReady = true;
let slideHoldAccum = 0;
let grindHoldAccum = 0;
let prevWantSlide = false;
/** Previous smoothed head signals — edge-trigger avoids neutral→bounce fake jumps */
let prevSmoothPitch = 0;
let prevSmoothRoll = 0;

// --- Run --------------------------------------------------------------------
let gameTime = 0;
const GAME_DURATION = 45;
let worldOffset = 0;
let scrollSpeed = 3.2;
let nextSpawnIn = 1.4;
let obstacles = [];
let obstacleSerial = 0;
/** Low chrome grind rails along the sill — grind only works while overlapping one */
let guardrails = [];
let nextGuardrailIn = 2.2;
let tutorialLabelsLeft = 3;

// --- Score / focus ----------------------------------------------------------
let score = 0;
let distanceUnits = 0;
let obstaclesCleared = 0;
let bestCombo = 0;
let combo = 0;
let focus = 100;
const FOCUS_MAX = 100;
const FOCUS_HIT = 20;
let invulnTimer = 0;
let glitchTimer = 0;
let floatTexts = [];

let nostalgiaLine = "";

// --- Audio ------------------------------------------------------------------
let audioCtx;
let masterGain;
let loadingStartMs = 0;

// --- UI hitboxes (canvas coords) -------------------------------------------
let uiButtons = [];

// --- Obstacle art (images/) -----------------------------------------------
let imgObsHydrant;
let imgObsTrash;
let imgObsSign;

function preload() {
  imgObsHydrant = loadImage("images/hydrant.png");
  imgObsTrash = loadImage("images/trashbin.png");
  imgObsSign = loadImage("images/sign.png");
}

/** @returns {p5.Image | null} */
function obstacleSpriteImage(sprite) {
  if (sprite === "hydrant") return imgObsHydrant;
  if (sprite === "trash") return imgObsTrash;
  if (sprite === "sign") return imgObsSign;
  return null;
}

/** Draw image scaled to fit inside w×h without distortion; returns false if missing */
function drawImageContain(img, x, y, w, h) {
  if (!img || img.width <= 0) return false;
  const s = min(w / img.width, h / img.height);
  const dw = img.width * s;
  const dh = img.height * s;
  const ox = x + (w - dw) / 2;
  const oy = y + (h - dh) / 2;
  image(img, ox, oy, dw, dh);
  return true;
}

// --- FaceMesh: continuous loop (detect per draw() is async + easy to drop frames) ---
let faceMeshLoopActive = false;
/** Last p5 frame where gotFaces produced a good parse */
let faceLastSeenFrame = -99999;
let faceTrackDebug = "";

// =============================================================================
function setup() {
  const c = createCanvas(CANVAS_W, CANVAS_H);
  c.parent("app");
  angleMode(RADIANS);
  textAlign(CENTER, CENTER);
  initAudio();
}

function draw() {
  const dt = min(deltaTime / 1000, 0.05);

  syncFaceMeshLoopWithGameState();

  if (gameState === "title") {
    drawTitleScreen();
    return;
  }
  if (gameState === "loading") {
    drawLoadingScreen();
    return;
  }
  if (gameState === "calibrating") {
    updateCalibration(dt);
    drawCalibrationScreen();
    return;
  }
  if (gameState === "tutorial") {
    updateTutorial(dt);
    drawTutorialScreen();
    return;
  }
  if (gameState === "playing") {
    updatePlaying(dt);
    drawPlaying();
    return;
  }
  if (gameState === "ended") {
    drawEndScreen();
  }
}

function keyPressed() {
  keys[keyCode] = true;
  if (key === "g" || key === "G") keys.grind = true;
  if (key === " ") return false;
}

function keyReleased() {
  keys[keyCode] = false;
  if (key === "g" || key === "G") keys.grind = false;
}

function mousePressed() {
  resumeAudio();
  for (const b of uiButtons) {
    if (
      mouseX >= b.x &&
      mouseX <= b.x + b.w &&
      mouseY >= b.y &&
      mouseY <= b.y + b.h
    ) {
      b.action();
      return false;
    }
  }
}

// =============================================================================
// Audio
// =============================================================================
function initAudio() {
  try {
    audioCtx = new (window.AudioContext || window.webkitAudioContext)();
    masterGain = audioCtx.createGain();
    masterGain.gain.value = 0.1;
    masterGain.connect(audioCtx.destination);
  } catch (e) {
    audioCtx = null;
  }
}

function resumeAudio() {
  if (audioCtx && audioCtx.state === "suspended") audioCtx.resume();
}

function playTone(freq, dur, type = "sine", vol = 0.4) {
  if (!audioCtx || !masterGain) return;
  const osc = audioCtx.createOscillator();
  const g = audioCtx.createGain();
  osc.type = type;
  osc.frequency.value = freq;
  g.gain.value = vol;
  g.gain.exponentialRampToValueAtTime(0.001, audioCtx.currentTime + dur);
  osc.connect(g);
  g.connect(masterGain);
  osc.start();
  osc.stop(audioCtx.currentTime + dur + 0.06);
}

function playJumpSound() {
  playTone(520, 0.08, "triangle", 0.35);
  playTone(780, 0.05, "sine", 0.18);
}

function playSlideSound() {
  playTone(200, 0.1, "sawtooth", 0.14);
}

function playHitSound() {
  playTone(110, 0.14, "square", 0.22);
}

function humAmbience() {
  if (!audioCtx || gameState !== "playing") return;
  if (frameCount % 150 !== 0) return;
  playTone(200 + random(-8, 8), 0.35, "sine", 0.025);
}

// =============================================================================
// Flow
// =============================================================================
function startDaydream() {
  resumeAudio();
  if (!video) {
    video = createCapture(VIDEO);
    video.size(320, 240);
    video.hide();
  }
  gameState = "loading";
  loadingStartMs = millis();
  faceMeshReady = false;
  faceMeshLoadError = false;

  if (typeof ml5 === "undefined") {
    faceMeshLoadError = true;
    gameState = "calibrating";
    resetCalibrationSession();
    return;
  }

  try {
    if (!faceMesh) {
      // Mirrored webcam + refined landmarks improves tilt tracking
      // flipHorizontal true matches typical mirrored webcam preview
      faceMesh = ml5.faceMesh(
        { maxFaces: 1, refineLandmarks: true, flipHorizontal: true },
        modelReady
      );
      hookFaceMeshReadyPromise();
    } else {
      faceMeshReady = true;
      gameState = "calibrating";
      resetCalibrationSession();
    }
  } catch (err) {
    console.warn("FaceMesh init:", err);
    faceMeshLoadError = true;
    faceMeshReady = false;
    gameState = "calibrating";
    resetCalibrationSession();
  }
}

/** ml5 1.x exposes a Promise so we still advance if the callback never runs */
function hookFaceMeshReadyPromise() {
  if (!faceMesh || typeof faceMesh.ready?.then !== "function") return;
  faceMesh.ready
    .then(() => {
      if (!faceMeshReady) {
        faceMeshReady = true;
        tryEnterCalibrationFromLoading();
      }
    })
    .catch((e) => {
      console.warn("FaceMesh.ready failed:", e);
      faceMeshLoadError = true;
      faceMeshReady = false;
      tryEnterCalibrationFromLoading();
    });
}

function tryEnterCalibrationFromLoading() {
  if (gameState !== "loading") return;
  gameState = "calibrating";
  resetCalibrationSession();
}

/** Some ml5 builds resolve immediately if already cached */
function pollFaceMeshReady() {
  if (faceMeshReady && gameState === "loading") {
    gameState = "calibrating";
    resetCalibrationSession();
  }
}

function modelReady(result, err) {
  if (err) {
    console.warn("FaceMesh modelReady error:", err);
    faceMeshLoadError = true;
    faceMeshReady = false;
    tryEnterCalibrationFromLoading();
    return;
  }
  faceMeshReady = true;
  tryEnterCalibrationFromLoading();
}

function resetCalibrationSession() {
  calibCountdown = 3;
  calibSecondTimer = 0;
  calibSamplesThisSecond = 0;
  calibRollSamples.length = 0;
  calibNoseFracSamples.length = 0;
  calibNoseXSamples.length = 0;
  calibLastMsg = "";
}

function finishCalibrationAndPlay() {
  const n = calibRollSamples.length;
  const nf = calibNoseFracSamples.length;
  const nx = calibNoseXSamples.length;
  if (n >= 10) {
    neutralRoll = calibRollSamples.reduce((a, b) => a + b, 0) / n;
  } else {
    neutralRoll = 0;
  }
  if (nf >= 10) {
    neutralNoseFrac =
      calibNoseFracSamples.reduce((a, b) => a + b, 0) / nf;
  } else {
    neutralNoseFrac = 0.42;
  }
  if (nx >= 10) {
    neutralNoseXFrac =
      calibNoseXSamples.reduce((a, b) => a + b, 0) / nx;
  } else {
    neutralNoseXFrac = 0.5;
  }
  smoothRoll = 0;
  smoothPitch = 0;
  smoothYaw = 0;
  startTutorial();
}

/** Gesture tutorial before the 45s run */
function startTutorial() {
  tutorialStep = 0;
  tutorialElapsed = 0;
  tutorialCooldown = 0.5;
  tutorialKeyPrev = { 32: false, down: false, grind: false };
  gameState = "tutorial";
  restartFaceMeshTracking();
}

function startGame() {
  gameState = "playing";
  resetGame();
  restartFaceMeshTracking();
}

function resetGame() {
  gameTime = 0;
  worldOffset = 0;
  scrollSpeed = 3.2;
  nextSpawnIn = 2.35;
  obstacles = [];
  obstacleSerial = 0;
  guardrails.length = 0;
  nextGuardrailIn = 2.2;
  tutorialLabelsLeft = 3;
  isGrinding = false;
  grindSparkPhase = 0;

  runnerX = RUNNER_BASE_X;
  runnerY = GROUND_Y;
  runnerVy = 0;
  isGrounded = true;
  isSliding = false;
  slideTimer = 0;
  runCycle = 0;
  scarfPhase = 0;
  jumpCooldown = 0;
  prevWantSlide = false;
  jumpHoldAccum = 0;
  jumpArmReady = true;
  slideHoldAccum = 0;
  grindHoldAccum = 0;
  prevSmoothPitch = 0;
  prevSmoothRoll = 0;

  score = 0;
  distanceUnits = 0;
  obstaclesCleared = 0;
  bestCombo = 0;
  combo = 0;
  focus = FOCUS_MAX;
  invulnTimer = 0;
  glitchTimer = 0;
  floatTexts = [];
  nostalgiaLine = "";
}

function endRun(victory) {
  gameState = "ended";
  nostalgiaLine = generateNostalgiaLine(victory, score, bestCombo);
}

function generateNostalgiaLine(victory, sc, comboMax) {
  const nouns = [
    "Backseat Legend",
    "Highway Dreamer",
    "Passenger Poet",
    "Rest Stop Philosopher",
    "Sunglass Astronaut",
    "Sticker Album Hero",
  ];
  const pick = nouns[floor(random(nouns.length))];
  const base = victory ? 9.2 : 6 + random(1.2);
  const jitter = random(-0.4, 0.4);
  const rating = constrain(base + jitter + comboMax * 0.02, 4, 10);
  return `${rating.toFixed(1)}/10 ${pick}`;
}

// =============================================================================
// Face tracking — ml5 1.x uses detect(); older builds used predict()
// =============================================================================
function videoReady() {
  if (!video) return false;
  const el = getVideoElement();
  if (el && typeof el.readyState === "number") {
    return el.readyState >= 2;
  }
  return !!video.loadedmetadata;
}

/** ml5 / TF.js expect the real HTMLVideoElement, not always the p5 wrapper */
function getVideoElement() {
  if (!video) return null;
  return video.elt != null ? video.elt : video;
}

/** Start/stop ml5 continuous detection — avoids stacking async detect() calls every draw frame */
function syncFaceMeshLoopWithGameState() {
  const trackStates =
    gameState === "calibrating" ||
    gameState === "tutorial" ||
    gameState === "playing";
  if (!trackStates || !faceMeshReady || !videoReady()) {
    stopFaceMeshLoop();
    return;
  }
  if (!faceMeshLoopActive) {
    startFaceMeshLoop();
  }
}

function stopFaceMeshLoop() {
  if (!faceMesh) return;
  try {
    if (typeof faceMesh.detectStop === "function") {
      faceMesh.detectStop();
    }
  } catch (e) {
    /* ignore */
  }
  faceMeshLoopActive = false;
}

/** Call after each round / tutorial entry so TF loop always restarts (fixes “works once” bug) */
function restartFaceMeshTracking() {
  stopFaceMeshLoop();
  faceLastSeenFrame = -99999;
  try {
    const el = getVideoElement();
    if (el && typeof el.play === "function") el.play().catch(() => {});
  } catch (e) {
    /* ignore */
  }
  if (faceMeshReady && videoReady()) {
    startFaceMeshLoop();
  }
}

function startFaceMeshLoop() {
  if (!faceMesh || !faceMeshReady || !video || !videoReady()) return;
  if (typeof faceMesh.detectStart !== "function") {
    faceTrackDebug = "FaceMesh has no detectStart — try reload";
    fallbackDetectOnce();
    return;
  }
  stopFaceMeshLoop();
  faceTrackDebug = "";
  try {
    // Prefer p5 capture (what ml5 examples use); fall back to raw <video>
    faceMesh.detectStart(video, gotFaces);
    faceMeshLoopActive = true;
  } catch (e1) {
    try {
      const el = getVideoElement();
      if (el) {
        faceMesh.detectStart(el, gotFaces);
        faceMeshLoopActive = true;
      } else {
        faceTrackDebug = "No video element";
      }
    } catch (e2) {
      faceTrackDebug =
        (e2 && e2.message) || String(e2 || e1 || "detectStart failed");
    }
  }
}

/** Last resort if detectStart missing (old build): one shot detect */
function fallbackDetectOnce() {
  if (!faceMesh || !faceMeshReady || !videoReady()) return;
  const run =
    typeof faceMesh.detect === "function"
      ? faceMesh.detect.bind(faceMesh)
      : null;
  if (!run) return;
  try {
    run(getVideoElement() || video, gotFaces);
  } catch (e) {
    faceTrackDebug = (e && e.message) || String(e);
  }
}

function updateFaceTracking() {
  if (!faceMesh || !faceMeshReady || !videoReady()) {
    faceDetectedThisFrame = false;
    return;
  }
  // Callback-driven: accept detections from the last few frames (loop runs async to draw)
  faceDetectedThisFrame = frameCount - faceLastSeenFrame <= 4;
  if (!faceMeshLoopActive) {
    fallbackDetectOnce();
    faceDetectedThisFrame = frameCount - faceLastSeenFrame <= 4;
  }
}

/** FaceMesh points can be {x,y} or [x,y,z] */
function meshPt(mesh, index) {
  const p = mesh[index];
  if (p == null) return null;
  const x = typeof p.x === "number" ? p.x : p[0];
  const y = typeof p.y === "number" ? p.y : p[1];
  return { x, y };
}

function gotFaces(results, error) {
  if (error) {
    faceTrackDebug = String(error && error.message ? error.message : error);
    return;
  }
  if (!results || !results.length) {
    return;
  }

  const face = results[0];
  const mesh = face.keypoints || face.scaledMesh;
  if (!mesh || mesh.length < 264) {
    faceTrackDebug = "mesh len " + (mesh ? mesh.length : 0);
    return;
  }

  const leftEye = meshPt(mesh, LM.LEFT_EYE);
  const rightEye = meshPt(mesh, LM.RIGHT_EYE);
  const nose = meshPt(mesh, LM.NOSE);
  if (!leftEye || !rightEye || !nose) {
    faceTrackDebug = "missing landmark idx";
    return;
  }

  const roll = Math.atan2(rightEye.y - leftEye.y, rightEye.x - leftEye.x);

  const vEl = getVideoElement();
  const vw =
    vEl && vEl.videoWidth > 0
      ? vEl.videoWidth
      : max(1, video?.width || video?.videoWidth || 320);
  const vh =
    vEl && vEl.videoHeight > 0
      ? vEl.videoHeight
      : max(1, video?.height || video?.videoHeight || 240);
  // TF.js often returns normalized coords when input is HTMLVideoElement
  const looksNorm =
    nose.x >= 0 &&
    nose.x <= 1.001 &&
    nose.y >= 0 &&
    nose.y <= 1.001 &&
    vw > 2 &&
    vh > 2;
  const ny = looksNorm ? nose.y * vh : nose.y;
  const noseFrac = constrain(ny / max(1, vh), 0, 1);
  const nx = looksNorm ? nose.x * vw : nose.x;
  const noseFracX = constrain(nx / max(1, vw), 0, 1);

  rawRoll = roll;
  rawPitchRatio = noseFrac;
  faceLastSeenFrame = frameCount;
  faceTrackDebug = "";

  if (gameState === "calibrating") {
    calibRollSamples.push(roll);
    calibNoseFracSamples.push(noseFrac);
    calibNoseXSamples.push(noseFracX);
    calibSamplesThisSecond++;
  } else if (gameState === "playing" || gameState === "tutorial") {
    lastRollDelta = INVERT_ROLL ? neutralRoll - roll : roll - neutralRoll;
    lastPitchDelta = PITCH_SIGN * (noseFrac - neutralNoseFrac);
    // Positive when nose shifts left in frame = head turning left (mirror-aware grind cue)
    lastYawDelta = neutralNoseXFrac - noseFracX;
  } else {
    lastYawDelta = 0;
  }
}

function smoothInputs() {
  const kPitch = 0.32;
  const kRoll = 0.17;
  const kYaw = 0.11;
  smoothRoll = lerp(smoothRoll, lastRollDelta, kRoll);
  smoothPitch = lerp(smoothPitch, lastPitchDelta, kPitch);
  smoothYaw = lerp(smoothYaw, lastYawDelta, kYaw);
}

// =============================================================================
// Tutorial — teach each head gesture (keyboard confirms if tracking weak)
// =============================================================================
function updateTutorial(dt) {
  tutorialElapsed += dt;
  updateFaceTracking();
  smoothInputs();

  if (tutorialCooldown > 0) {
    tutorialCooldown -= dt;
    tutorialKeyPrev = {
      32: !!keys[32],
      down: !!keys[DOWN_ARROW],
      grind: !!keys.grind,
    };
    return;
  }

  const kb = keys;
  const faceOk = faceMeshReady && faceDetectedThisFrame;
  const spaceEdge = kb[32] && !tutorialKeyPrev[32];
  const downEdge = kb[DOWN_ARROW] && !tutorialKeyPrev.down;
  const grindEdge = kb.grind && !tutorialKeyPrev.grind;

  let ok = false;

  switch (tutorialStep) {
    case 0:
      ok =
        (faceOk && smoothPitch <= PITCH_JUMP_THRESH) || spaceEdge;
      break;
    case 1:
      ok =
        (faceOk && smoothPitch >= PITCH_SLIDE_THRESH) || downEdge;
      break;
    case 2:
      ok =
        (faceOk && smoothYaw >= YAW_GRIND_THRESH) || grindEdge;
      break;
    default:
      ok = true;
  }

  tutorialKeyPrev = {
    32: !!kb[32],
    down: !!kb[DOWN_ARROW],
    grind: !!kb.grind,
  };

  if (ok) {
    tutorialStep += 1;
    tutorialCooldown = 0.45;
    playTone(660, 0.06, "sine", 0.25);
    if (tutorialStep >= TUTORIAL_FLOW.length) {
      startGame();
    }
  }
}

function drawTutorialScreen() {
  uiButtons = [];
  background(20, 22, 28);

  if (videoReady()) {
    push();
    image(video, CANVAS_W - 150, CANVAS_H - 118, 136, 102);
    noFill();
    stroke(100, 200, 255);
    strokeWeight(2);
    rect(CANVAS_W - 150, CANVAS_H - 118, 136, 102, 8);
    pop();
  }

  const step = TUTORIAL_FLOW[tutorialStep] || TUTORIAL_FLOW[0];
  fill(245);
  textAlign(CENTER, CENTER);
  textSize(28);
  text(step.hint, CANVAS_W / 2, 130);

  textSize(16);
  fill(170, 180, 195);
  text(step.detail, CANVAS_W / 2, 185);

  textSize(14);
  fill(130, 140, 155);
  text("Keyboard: " + step.keys + "  ·  Or use your head", CANVAS_W / 2, 228);

  // Live feedback so players see tracking working
  textSize(13);
  fill(90, 200, 160);
  text(
    faceDetectedThisFrame
      ? "Face OK · pitch " +
          nf(smoothPitch, 1, 3) +
          " · yaw " +
          nf(smoothYaw, 1, 3)
      : faceMeshReady
        ? "Show your face in the preview…"
        : "Head tracking off — use keys to continue",
    CANVAS_W / 2,
    275
  );

  if (faceTrackDebug) {
    textSize(12);
    fill(255, 170, 90);
    text(faceTrackDebug, CANVAS_W / 2, 302);
  }

  textSize(11);
  fill(80, 90, 105);
  text(
    "loop " + (faceMeshLoopActive ? "on" : "off") + " · last frame Δ " + (frameCount - faceLastSeenFrame),
    CANVAS_W / 2,
    322
  );

  textSize(12);
  fill(100);
  text("Step " + (tutorialStep + 1) + " / " + TUTORIAL_FLOW.length, CANVAS_W / 2, 350);

  const sx = CANVAS_W / 2 - 100;
  const sy = 400;
  fill(55, 58, 68);
  rect(sx, sy, 200, 44, 10);
  fill(220);
  textSize(15);
  text("Skip tutorial", CANVAS_W / 2, sy + 22);

  uiButtons.push({
    x: sx,
    y: sy,
    w: 200,
    h: 44,
    action: () => startGame(),
  });
}

// =============================================================================
// Calibration
// =============================================================================
function updateCalibration(dt) {
  updateFaceTracking();

  calibSecondTimer += dt * 1000;
  // Wall-clock 3–2–1 so we never deadlock if tracking drops frames
  if (calibSecondTimer >= 1000) {
    calibSecondTimer = 0;
    calibCountdown -= 1;
    if (faceMeshReady && calibSamplesThisSecond < 5) {
      calibLastMsg = "Tip: face the preview — or use keyboard in-game";
    } else {
      calibLastMsg = "";
    }
    calibSamplesThisSecond = 0;
  }

  if (calibCountdown <= 0) {
    finishCalibrationAndPlay();
  }
}

// =============================================================================
// Playing
// =============================================================================
/** Horizontal overlap between runner AABB and obstacle block (not shrunk hitbox). */
function runnerObstacleOverlapX(rh, o) {
  const rx2 = rh.x + rh.w;
  const ox2 = o.x + o.w;
  return rx2 > o.x && rh.x < ox2;
}

/**
 * Extends *your* jump only: extra hang while you’re still clearing a fence (no auto-jump).
 */
function applyJumpObstacleAirAssist(rh) {
  if (invulnTimer > 0 || isGrounded) return;

  for (const o of obstacles) {
    if (o.passed || o.type !== "jump") continue;

    const gap = rh.x - (o.x + o.w);
    if (gap < -75 || gap > ASSIST_GAP_MAX + 78) continue;
    if (!runnerObstacleOverlapX(rh, o)) continue;

    // Stop hang only when feet are clearly over the lip (wider margin = longer assist)
    const clearedFeet = runnerY < o.y - 12;
    if (clearedFeet) continue;

    // Falling: soften descent; near apex / slow: slight linger
    if (runnerVy > 0.25) {
      runnerVy *= ASSIST_AIR_FALL_MUL;
      runnerVy -= ASSIST_AIR_FALL_LIFT;
    } else if (runnerVy > -4.5 && runnerVy <= 0.7) {
      runnerVy -= ASSIST_AIR_APEX_LIFT;
    }
    break;
  }
}

/** Extends *your* slide only — keeps duck longer under a bar (does not press duck for you). */
function applySlideObstacleAssist(rh) {
  if (!isSliding || invulnTimer > 0) return;

  const hh = RUNNER_H_SLIDE;
  const runnerTop = runnerY - hh;

  for (const o of obstacles) {
    if (o.passed || o.type !== "slide") continue;

    const gap = rh.x - (o.x + o.w);
    if (gap < -40 || gap > ASSIST_GAP_MAX + 65) continue;
    if (!runnerObstacleOverlapX(rh, o)) continue;

    const barBottom = o.y + o.h;
    // Same vertical band as collision “could still clip”
    if (runnerTop <= barBottom + 26) {
      slideTimer = max(slideTimer, ASSIST_SLIDE_TIMER_FLOOR);
      return;
    }
  }
}

function updatePlaying(dt) {
  humAmbience();
  updateFaceTracking();
  smoothInputs();

  // Hidden capture can be throttled unless something draws the frame each tick (tutorial did this).
  if (faceMeshReady && videoReady() && frameCount % 45 === 0) {
    try {
      const el = getVideoElement();
      if (el && typeof el.play === "function") el.play().catch(() => {});
    } catch (e) {
      /* ignore */
    }
  }

  const kbJump = keys[32] === true; // SPACE
  const kbSlide = keys[DOWN_ARROW] === true;

  runnerX = RUNNER_BASE_X;

  const rh = runnerHitbox();

  const faceOkPlay = faceMeshReady && faceDetectedThisFrame;
  const nodJumpIntent =
    faceOkPlay && isGrounded && !isSliding && smoothPitch <= PITCH_JUMP_THRESH;
  const duckSlideIntent =
    faceOkPlay && isGrounded && smoothPitch >= PITCH_SLIDE_THRESH;

  const jumpInputHeld = kbJump || nodJumpIntent;
  const slideInputHeld = kbSlide || duckSlideIntent;

  if (!jumpInputHeld) jumpArmReady = true;

  let wantJump = false;
  if (
    isGrounded &&
    !isSliding &&
    jumpCooldown <= 0 &&
    jumpArmReady &&
    jumpInputHeld
  ) {
    jumpHoldAccum += dt;
    if (jumpHoldAccum >= JUMP_COMMIT_MIN) {
      wantJump = true;
      jumpHoldAccum = 0;
      jumpArmReady = false;
    }
  } else {
    if (!isGrounded || (isGrounded && !jumpInputHeld)) jumpHoldAccum = 0;
  }

  let wantSlide = false;
  if (isGrounded && slideInputHeld) {
    slideHoldAccum += dt;
    if (slideHoldAccum >= SLIDE_COMMIT_MIN) wantSlide = true;
  } else if (!isSliding) {
    slideHoldAccum = 0;
  }

  if (wantSlide) {
    isSliding = true;
    slideTimer = 0.35;
    isGrinding = false;
  } else if (slideTimer <= 0) {
    isSliding = false;
  }

  const onGrindRail = runnerOverlapsGuardrail(rh);
  const grindFaceIntent =
    faceOkPlay && smoothYaw >= YAW_GRIND_THRESH;
  const grindInputHeld =
    onGrindRail && (keys.grind === true || grindFaceIntent);

  if (isGrounded && !isSliding && grindInputHeld) {
    grindHoldAccum += dt;
  } else if (!isGrinding) {
    grindHoldAccum = 0;
  }
  isGrinding =
    isGrounded &&
    !isSliding &&
    grindInputHeld &&
    grindHoldAccum >= GRIND_COMMIT_MIN;

  if (wantJump && isGrounded && !isSliding && jumpCooldown <= 0) {
    runnerVy = JUMP_V;
    isGrounded = false;
    jumpCooldown = 12;
    playJumpSound();
    spawnFloatText(runnerX, runnerY - 90, "whoosh!", color(120, 220, 255));
  }

  if (isSliding && slideTimer > 0) {
    slideTimer -= dt;
    applySlideObstacleAssist(runnerHitbox());
    if (slideTimer <= 0) isSliding = false;
  }

  // Physics — air assist tweaks vy before integrating so it feels like float, not a mid-air jump
  runnerVy += GRAVITY;
  applyJumpObstacleAirAssist(runnerHitbox());
  runnerY += runnerVy;

  if (runnerY >= GROUND_Y) {
    runnerY = GROUND_Y;
    runnerVy = 0;
    isGrounded = true;
  }
  if (jumpCooldown > 0) jumpCooldown--;

  if (wantSlide && !prevWantSlide) playSlideSound();
  prevWantSlide = wantSlide;

  runCycle += dt * (isGrinding ? 18 : 14);
  scarfPhase += dt * 8;
  grindSparkPhase += dt * 26;

  invulnTimer = max(0, invulnTimer - dt);
  glitchTimer = max(0, glitchTimer - dt);

  gameTime += dt;
  distanceUnits += scrollSpeed * dt * 4;
  score += 12 * dt * (1 + combo * 0.02);

  worldOffset += scrollSpeed;

  if (gameTime >= GAME_DURATION) {
    prevSmoothPitch = smoothPitch;
    prevSmoothRoll = smoothRoll;
    endRun(true);
    return;
  }

  scrollSpeed = min(9.5, 3.2 + gameTime * 0.085);

  nextSpawnIn -= dt;
  if (nextSpawnIn <= 0) {
    spawnObstacle();
    nextSpawnIn = random(2.05, 3.75) - min(0.45, gameTime * 0.007);
  }

  nextGuardrailIn -= dt;
  if (nextGuardrailIn <= 0) {
    spawnGuardrail();
    nextGuardrailIn = random(3.1, 6.2);
  }

  updateObstacles(dt);
  updateGuardrails(dt);
  checkCollisions();

  if (focus <= 0) {
    focus = 0;
    prevSmoothPitch = smoothPitch;
    prevSmoothRoll = smoothRoll;
    endRun(false);
    return;
  }

  // Floating texts
  for (let i = floatTexts.length - 1; i >= 0; i--) {
    floatTexts[i].y -= 40 * dt;
    floatTexts[i].life -= dt;
    if (floatTexts[i].life <= 0) floatTexts.splice(i, 1);
  }

  prevSmoothPitch = smoothPitch;
  prevSmoothRoll = smoothRoll;
}

function getDreamPhase() {
  if (gameTime < 15) return 0;
  if (gameTime < 30) return 1;
  return 2;
}

function spawnObstacle() {
  const phase = getDreamPhase();
  obstacleSerial++;
  const id = obstacleSerial;
  let type = random() < 0.52 ? "jump" : "slide";
  let label = "";

  // First spawns: JUMP, SLIDE, JUMP for onboarding
  if (tutorialLabelsLeft > 0) {
    const idx = 3 - tutorialLabelsLeft;
    type = idx % 2 === 0 ? "jump" : "slide";
    label = type === "jump" ? "JUMP" : "SLIDE";
    tutorialLabelsLeft--;
  }

  let w = random(46, 95);
  // Spawn ahead on the left; obstacles scroll right (near-side window, forward motion)
  const fromLeft = WIN_X - w - random(60, 180);
  let h;
  let yTop;

  if (type === "jump") {
    h = random(38, 72);
    yTop = GROUND_Y - h;
    if (!label) {
      if (phase === 1) label = random(["FENCE", "GUARDRAIL", "BIKE RACK"]);
      else if (phase === 2) label = random(["FLOAT STEP", "STAR GATE", "MOON RAIL"]);
      else label = random(["FENCE", "CRATE", ""]);
    }
  } else {
    // Limbo bar: bottom edge must cross standing head height or standing runners never interact.
    // Old math placed bars entirely above the head (no slide needed). Here barBottom sits between
    // forehead-level and just above where a duck still clears (see collision barBottom check).
    h = random(26, 46);
    const standHeadY = GROUND_Y - RUNNER_H_NORMAL;
    const slideClearY = GROUND_Y - RUNNER_H_SLIDE;
    const barBottom = random(standHeadY + 8, slideClearY - 5);
    yTop = barBottom - h;
    yTop = max(WIN_Y + 38, yTop);
    if (!label) {
      if (phase === 1) label = random(["LOW SIGN", "BRANCH", "BILLBOARD"]);
      else if (phase === 2) label = random(["NEBULA SIGN", "CLOUD LINTEL", ""]);
      else label = random(["SIGN", "BRANCH", ""]);
    }
  }

  const sprite =
    type === "jump"
      ? random() < 0.5
        ? "hydrant"
        : "trash"
      : "sign";

  obstacles.push({
    id,
    x: fromLeft,
    y: yTop,
    w,
    h,
    type,
    sprite,
    passed: false,
    label,
    phase,
  });
}

function updateObstacles(dt) {
  const spd = scrollSpeed * 52 * dt;
  for (const o of obstacles) {
    o.x += spd;
  }
  obstacles = obstacles.filter((o) => o.x < WIN_X + WIN_W + 100);
}

function spawnGuardrail() {
  const w = random(110, 260);
  const x = WIN_X - w - random(35, 160);
  guardrails.push({
    x,
    w,
    y: GROUND_Y + 1,
    h: 14,
    phase: getDreamPhase(),
  });
}

function updateGuardrails(dt) {
  const spd = scrollSpeed * 52 * dt;
  for (const g of guardrails) {
    g.x += spd;
  }
  guardrails = guardrails.filter((g) => g.x < WIN_X + WIN_W + 120);
}

/** Runner feet band overlaps a spawned grind rail */
function runnerOverlapsGuardrail(rh) {
  const fy = rh.y + rh.h - 4;
  for (const g of guardrails) {
    if (fy < g.y - 10 || fy > g.y + g.h + 22) continue;
    if (rh.x + rh.w > g.x + 2 && rh.x < g.x + g.w - 2) return true;
  }
  return false;
}

function runnerHitbox() {
  const hh = isSliding ? RUNNER_H_SLIDE : RUNNER_H_NORMAL;
  const shrink = 0.72;
  const rw = RUNNER_W_VIS * shrink;
  const rh = hh * shrink;
  const cx = runnerX;
  const feet = runnerY;
  return {
    x: cx - rw / 2,
    y: feet - rh,
    w: rw,
    h: rh,
  };
}

function obstacleHitbox(o) {
  const shrink = 0.82;
  return {
    x: o.x + o.w * (1 - shrink) * 0.5,
    y: o.y + o.h * (1 - shrink) * 0.25,
    w: o.w * shrink,
    h: o.h * shrink,
  };
}

function aabbOverlap(a, b) {
  return (
    a.x < b.x + b.w &&
    a.x + a.w > b.x &&
    a.y < b.y + b.h &&
    a.y + a.h > b.y
  );
}

function checkCollisions() {
  const rh = runnerHitbox();
  const hh = isSliding ? RUNNER_H_SLIDE : RUNNER_H_NORMAL;
  const runnerTop = runnerY - hh;

  for (const o of obstacles) {
    const oh = obstacleHitbox(o);
    const passedGate = o.x > rh.x + rh.w + 4;

    if (!o.passed && passedGate) {
      o.passed = true;
      obstaclesCleared++;
      combo += 1;
      bestCombo = max(bestCombo, combo);
      score += 100;
      const msg =
        o.type === "jump"
          ? random(["clean jump!", "nice!", "smooth!"])
          : random(["tidy duck!", "clean slide!", "slick!"]);
      spawnFloatText(runnerX, runnerY - 70, msg, color(180, 255, 200));
    }

    if (o.passed || invulnTimer > 0) continue;
    if (!aabbOverlap(rh, oh)) continue;

    let damage = true;
    if (o.type === "jump") {
      // Fence: safe if feet are clearly above the fence top
      if (runnerY < o.y - 3) damage = false;
    } else {
      const barBottom = o.y + o.h;
      // Overhead bar: safe if head clears under the bottom of the bar
      if (runnerTop > barBottom - 6) damage = false;
    }

    if (damage) {
      focus -= FOCUS_HIT;
      combo = 0;
      invulnTimer = 1.0;
      glitchTimer = 0.35;
      playHitSound();
      spawnFloatText(
        runnerX,
        runnerY - 80,
        "focus slip!",
        color(255, 120, 120)
      );
    }
  }
}

function spawnFloatText(x, y, txt, col) {
  floatTexts.push({ x, y, txt, col, life: 0.85 });
}

// =============================================================================
// Drawing
// =============================================================================
function drawPlaying() {
  // Car interior (area outside windshield stays this color)
  background(14, 14, 18);

  push();
  if (glitchTimer > 0) {
    translate(random(-4, 4), random(-2, 2));
  }

  drawBackground();
  drawRoadAndDecor();
  drawGuardrails();
  drawObstacles();
  drawRunner();
  pop();

  drawCarWindow();
  drawHUD();

  // Keep the webcam texture updating — otherwise some browsers slow/stop frames and FaceMesh stops moving head deltas during gameplay (tutorial always drew the preview).
  if (videoReady()) {
    push();
    image(video, WIN_X + WIN_W - 5, WIN_Y + WIN_H - 5, 3, 3);
    pop();
  }

  if (glitchTimer > 0) {
    noStroke();
    fill(255, 0, 60, 40 + 40 * sin(frameCount * 0.8));
    rect(0, 0, CANVAS_W, CANVAS_H);
  }
}

function dreamPalette(phase) {
  if (phase === 0)
    return {
      skyTop: color(130, 175, 230),
      skyBot: color(255, 230, 200),
      hill: color(90, 140, 100),
      mid: color(120, 110, 95),
      near: color(75, 72, 68),
    };
  if (phase === 1)
    return {
      skyTop: color(80, 110, 200),
      skyBot: color(255, 160, 120),
      hill: color(60, 90, 130),
      mid: color(140, 90, 120),
      near: color(55, 50, 70),
    };
  return {
    skyTop: color(40, 20, 90),
    skyBot: color(255, 120, 180),
    hill: color(120, 60, 160),
    mid: color(90, 40, 120),
    near: color(30, 22, 55),
  };
}

function drawBackground() {
  const phase = getDreamPhase();
  const pal = dreamPalette(phase);

  push();
  pushWindshieldClip(WIN_X, WIN_Y, WIN_W, WIN_H, 36);

  // Sky gradient (faster than per-scanline)
  const ctx = drawingContext;
  const g = ctx.createLinearGradient(0, WIN_Y, 0, WIN_Y + WIN_H);
  g.addColorStop(
    0,
    `rgb(${red(pal.skyTop)},${green(pal.skyTop)},${blue(pal.skyTop)})`
  );
  g.addColorStop(
    1,
    `rgb(${red(pal.skyBot)},${green(pal.skyBot)},${blue(pal.skyBot)})`
  );
  ctx.fillStyle = g;
  ctx.fillRect(WIN_X, WIN_Y, WIN_W, WIN_H);

  const t = gameTime;
  const scroll = worldOffset;

  drawParallaxLayer(pal.hill, 0.12, 40, t, scroll, 0.35);
  drawParallaxLayer(pal.mid, 0.28, 28, t + 100, scroll, 0.55);
  drawParallaxLayer(pal.near, 0.55, 22, t + 40, scroll, 0.85);

  if (phase >= 2) {
    drawStars(scroll);
  }

  popWindshieldClip();
  pop();
}

/** Clip to rounded windshield; pair with popClip() */
function pushWindshieldClip(x, y, w, h, r) {
  const ctx = drawingContext;
  ctx.save();
  ctx.beginPath();
  if (ctx.roundRect) {
    ctx.roundRect(x, y, w, h, r);
  } else {
    ctx.moveTo(x + r, y);
    ctx.arcTo(x + w, y, x + w, y + h, r);
    ctx.arcTo(x + w, y + h, x, y + h, r);
    ctx.arcTo(x, y + h, x, y, r);
    ctx.arcTo(x, y, x + w, y, r);
    ctx.closePath();
  }
  ctx.clip();
}

function popWindshieldClip() {
  drawingContext.restore();
}

function drawParallaxLayer(baseCol, spacing, hgt, seed, scroll, speedMul) {
  const phase = getDreamPhase();
  fill(red(baseCol), green(baseCol), blue(baseCol), 220);
  noStroke();
  const start =
    ((scroll * speedMul * 0.15) % spacing) + WIN_X - spacing * 2;
  for (let x = start; x < WIN_X + WIN_W + spacing * 3; x += spacing) {
    const nx = x + sin(seed * 0.01 + x * 0.002) * 6;
    const bh =
      hgt + noise(x * 0.01, seed) * (phase === 2 ? 55 : 28) + sin(x * 0.08) * 4;
    rect(nx, WIN_Y + WIN_H * 0.55 - bh, spacing * 0.92, bh);
  }
}

function drawStars(scroll) {
  push();
  noStroke();
  for (let i = 0; i < 48; i++) {
    const sx =
      WIN_X +
      ((((i * 97 - scroll * 0.08) % WIN_W) + WIN_W) % WIN_W);
    const sy = WIN_Y + 40 + (i * 37) % (WIN_H * 0.35);
    fill(255, 255, 255, 180 + 70 * sin(frameCount * 0.05 + i));
    circle(sx, sy, 2 + (i % 3));
  }
  pop();
}

function drawRoadAndDecor() {
  push();
  pushWindshieldClip(WIN_X, WIN_Y, WIN_W, WIN_H, 36);

  const phase = getDreamPhase();
  noStroke();
  // Light shoulder / sill band above the lane (not where the runner stands)
  fill(phase === 2 ? 62 : 72, phase === 2 ? 58 : 76, phase === 2 ? 82 : 88);
  rect(WIN_X, GROUND_Y - 28, WIN_W, 26);

  // Darker pavement — feet at GROUND_Y read as on asphalt under the hatch marks
  fill(phase === 2 ? 32 : 38, phase === 2 ? 34 : 40, phase === 2 ? 42 : 48);
  rect(WIN_X, GROUND_Y - 2, WIN_W, WIN_Y + WIN_H - GROUND_Y + 22);

  stroke(210, 215, 225, 100);
  strokeWeight(3);
  let gx = ((worldOffset * 1.4) % 40) + WIN_X;
  while (gx < WIN_X + WIN_W + 50) {
    line(gx, GROUND_Y + 8, gx + 18, GROUND_Y + 28);
    gx += 40;
  }

  popWindshieldClip();
  pop();
}

function drawObstacles() {
  push();
  pushWindshieldClip(WIN_X, WIN_Y, WIN_W, WIN_H, 36);

  for (const o of obstacles) {
    const phase = o.phase;
    const spr = obstacleSpriteImage(o.sprite);
    const drew = spr && drawImageContain(spr, o.x, o.y, o.w, o.h);

    if (!drew) {
      if (o.type === "jump") {
        fill(25, 25, 30);
        stroke(phase === 2 ? 180 : 80, phase === 2 ? 200 : 80, 255, 120);
        strokeWeight(2);
        rect(o.x, o.y, o.w, o.h, 4);
      } else {
        fill(35, 35, 42);
        stroke(255, 200, 120, 90);
        strokeWeight(2);
        rect(o.x, o.y, o.w, o.h, 6);
      }
    }

    if (o.type === "jump") {
      noStroke();
      fill(0, 0, 0, 40);
      rect(o.x, GROUND_Y - 3, o.w, 8, 2);
    }

    if (o.label) {
      noStroke();
      fill(255, 250, 230, 200);
      textSize(11);
      text(o.label, o.x + o.w / 2, o.y - 12);
    }
  }

  popWindshieldClip();
  pop();
}

/** Chrome sill rails you can grind — drawn from world positions */
function drawGuardrails() {
  push();
  pushWindshieldClip(WIN_X, WIN_Y, WIN_W, WIN_H, 36);
  for (const g of guardrails) {
    const gy = g.y + 5;
    stroke(95, 98, 108);
    strokeWeight(10);
    line(g.x, gy, g.x + g.w, gy);
    stroke(170, 178, 192);
    strokeWeight(3);
    line(g.x, gy - 3, g.x + g.w, gy - 3);
    stroke(40, 42, 52);
    strokeWeight(1);
    line(g.x, gy + 4, g.x + g.w, gy + 4);
  }
  popWindshieldClip();
  pop();
}

/** Two-segment limb through hip/elbow and knee (clean strokes — no joint dots) */
function strokeLimbPts(x0, y0, x1, y1, x2, y2, sw) {
  stroke(12);
  strokeWeight(sw);
  line(x0, y0, x1, y1);
  line(x1, y1, x2, y2);
}

function drawRunner() {
  push();
  pushWindshieldClip(WIN_X, WIN_Y, WIN_W, WIN_H, 36);

  const hh = isSliding ? RUNNER_H_SLIDE : RUNNER_H_NORMAL;
  const cx = runnerX;
  const feet = runnerY;
  const stridePose = floor(runCycle / PI) % 2;
  const bob =
    isGrounded && !isSliding && !isGrinding
      ? stridePose === 0
        ? 2.5
        : -1.5
      : isGrinding
        ? sin(grindSparkPhase * 0.75) * 2.5
        : 0;
  const headY = feet - hh + 6 + bob;
  const shoulderY = headY + 14;
  /** Pelvis baseline — slide/grind/jump use this; run uses a slightly higher hip */
  const hipY = feet - 20;

  // Runner faces screen-LEFT (toward obstacles). No scale(-1,1): forward = smaller x, back = larger x.

  const railY = feet + 6;

  noStroke();
  if (!isGrinding && !isSliding) {
    for (let i = 0; i < 7; i++) {
      const px = cx + 28 + i * 11 + sin(scarfPhase + i * 0.7) * 3;
      const py =
        feet - hh * 0.55 + cos(scarfPhase * 1.1 + i) * 3 + bob;
      fill(120 + i * 10, 220, 255, 140 - i * 15);
      circle(px, py, 10 - i * 0.6);
    }
  }

  if (isGrinding) {
    stroke(110, 118, 132);
    strokeWeight(6);
    line(cx - 46, railY, cx + 52, railY);
    stroke(190, 198, 212);
    strokeWeight(2);
    line(cx - 46, railY - 2, cx + 52, railY - 2);
    noStroke();
    for (let i = 0; i < 9; i++) {
      const t = grindSparkPhase + i * 0.65;
      const sx = cx + 22 + i * 7 + sin(t * 2.8) * 6;
      const sy = railY - 3 - abs(sin(t * 2.1)) * (5 + (i % 4));
      fill(255, 210 - i * 6, 90, 215 - i * 18);
      circle(sx, sy, 2.8 + (i % 3) * 0.5);
    }
  }

  stroke(10);
  strokeWeight(4);

  if (isSliding) {
    const bx = cx + 5;
    const by = hipY + 16;
    line(bx + 10, headY + 6, bx - 10, by);
    const s = shoulderY - 2;
    strokeLimbPts(bx + 6, s, bx + 18, s + 10, bx + 22, feet + 4, 3.2);
    strokeLimbPts(bx - 12, s, bx - 10, s + 8, bx - 6, s + 14, 3.2);
    strokeLimbPts(bx - 4, by - 2, bx - 34, by - 2, bx - 44, by - 2, 3.7);
    strokeLimbPts(bx + 4, by, bx + 10, by - 10, bx + 4, by - 22, 3.7);
    stroke(120, 130, 150, 90);
    strokeWeight(2);
    for (let t = 0; t < 5; t++) {
      line(bx - 26 - t * 8, feet - 2, bx - 18 - t * 8, feet + 10);
    }
    stroke(10);
    strokeWeight(4);
  } else if (isGrinding) {
    line(cx, headY + 8, cx, hipY);
    strokeLimbPts(cx - 8, shoulderY, cx - 20, shoulderY, cx - 34, shoulderY, 3.2);
    strokeLimbPts(cx + 8, shoulderY, cx + 20, shoulderY, cx + 34, shoulderY, 3.2);
    const gy = feet + 5;
    strokeLimbPts(cx - 5, hipY, cx - 7, gy - 10, cx - 4, gy, 3.7);
    strokeLimbPts(cx + 5, hipY, cx + 7, gy - 10, cx + 4, gy, 3.7);
  } else if (!isGrounded) {
    line(cx, headY + 8, cx, hipY);
    const s = shoulderY;
    const h = hipY;
    strokeLimbPts(cx - 8, s, cx - 18, s, cx - 32, s, 3.2);
    strokeLimbPts(cx + 8, s, cx + 18, s, cx + 32, s, 3.2);
    const jy = feet - 10;
    strokeLimbPts(cx - 7, h, cx - 15, h + 12, cx - 24, jy, 3.7);
    strokeLimbPts(cx + 7, h, cx + 15, h + 12, cx + 24, jy, 3.7);
  } else {
    const h = feet - 25;
    const s = shoulderY;
    line(cx, headY + 8, cx, h);
    if (stridePose === 0) {
      strokeLimbPts(cx - 7, h, cx - 17, h, cx - 17, feet - 5, 3.7);
      strokeLimbPts(cx + 7, h, cx + 4, feet - 12, cx + 5, feet, 3.7);
      strokeLimbPts(cx + 8, s, cx - 4, s + 4, cx - 14, s - 5, 3.2);
      strokeLimbPts(cx - 8, s, cx + 4, s + 6, cx + 12, s + 14, 3.2);
    } else {
      strokeLimbPts(cx + 7, h, cx - 2, h, cx - 2, feet - 5, 3.7);
      strokeLimbPts(cx - 7, h, cx + 2, feet - 12, cx + 4, feet, 3.7);
      strokeLimbPts(cx - 8, s, cx - 14, s + 4, cx - 22, s - 5, 3.2);
      strokeLimbPts(cx + 8, s, cx + 14, s + 6, cx + 22, s + 14, 3.2);
    }
  }

  fill(20);
  stroke(10);
  strokeWeight(2);
  circle(cx, headY, 16);

  popWindshieldClip();
  pop();
}

function drawCarWindow() {
  const r = 38;
  const x = WIN_X;
  const y = WIN_Y;
  const w = WIN_W;
  const h = WIN_H;

  push();
  pushWindshieldClip(x, y, w, h, r);
  // Glass tint + smudges only inside the glass (already clipped)
  noStroke();
  fill(80, 130, 210, 22);
  rect(x, y, w, h);
  for (let i = 0; i < 18; i++) {
    fill(255, 255, 255, 7 + (i % 3));
    ellipse(
      x + (i * 97) % w,
      y + (i * 53) % h,
      10 + (i % 4),
      18 + (i % 5)
    );
  }
  popWindshieldClip();

  // Rubber / metal frame on top of everything
  noFill();
  stroke(32, 34, 44);
  strokeWeight(22);
  rect(x, y, w, h, r);
  stroke(55, 58, 72);
  strokeWeight(5);
  rect(x + 9, y + 9, w - 18, h - 18, r - 9);

  stroke(255, 255, 255, 26);
  strokeWeight(9);
  line(x + w * 0.14, y + h * 0.18, x + w * 0.52, y + h * 0.82);
  stroke(255, 255, 255, 12);
  strokeWeight(16);
  line(x + w * 0.54, y + h * 0.12, x + w * 0.84, y + h * 0.52);

  pop();

  push();
  textSize(15);
  textAlign(CENTER, CENTER);
  for (const ft of floatTexts) {
    fill(ft.col);
    noStroke();
    text(ft.txt, ft.x, ft.y);
  }
  pop();
}

function drawHUD() {
  push();
  noStroke();

  fill(0, 0, 0, 120);
  rect(24, 20, 240, 96, 10);

  fill(235);
  textAlign(LEFT, TOP);
  textSize(15);
  text("Score  " + floor(score), 38, 28);
  text("Time  " + nf(max(0, GAME_DURATION - gameTime), 1, 1) + "s", 38, 50);
  text("Combo  x" + combo, 38, 72);

  // Focus bar
  const bw = 240;
  const bh = 12;
  const bx = CANVAS_W - bw - 28;
  const by = 28;
  fill(30);
  rect(bx, by, bw, bh, 6);
  const fp = focus / FOCUS_MAX;
  fill(lerpColor(color(255, 80, 80), color(80, 220, 160), fp));
  rect(bx, by, bw * fp, bh, 6);
  fill(240);
  textAlign(RIGHT, TOP);
  textSize(13);
  text("Focus", bx + bw, by - 18);

  if (invulnTimer > 0) {
    textAlign(CENTER, TOP);
    fill(255, 255, 255, 160);
    textSize(13);
    text("daydream shield", CANVAS_W / 2, WIN_Y + 12);
  }

  pop();
}

function drawTitleScreen() {
  uiButtons = [];
  background(14, 14, 18);

  fill(230);
  textAlign(CENTER, CENTER);
  textSize(46);
  text("Daydream Dash", CANVAS_W / 2, 120);

  textSize(17);
  fill(180, 185, 195);
  text(
    "Remember imagining a tiny parkour guy outside the car window?",
    CANVAS_W / 2,
    185
  );

  textSize(15);
  fill(150, 160, 175);
  text("Nod up → Jump  ·  Nod down → Slide", CANVAS_W / 2, 246);
  text("Turn head left on a grind rail (or G) — only on the chrome sill", CANVAS_W / 2, 280);
  text("Keys: Space · ↓ · G", CANVAS_W / 2, 314);

  textSize(13);
  fill(110, 118, 132);
  text("Includes camera setup, calibration, and a quick tilt tutorial.", CANVAS_W / 2, 366);

  const bx = CANVAS_W / 2 - 120;
  const by = 396;
  const bw = 240;
  const bh = 48;
  fill(70, 130, 255);
  rect(bx, by, bw, bh, 10);
  fill(255);
  textSize(18);
  text("Start Daydream", CANVAS_W / 2, by + bh / 2);

  uiButtons.push({
    x: bx,
    y: by,
    w: bw,
    h: bh,
    action: startDaydream,
  });

  textSize(12);
  fill(100);
  text("Control a tiny parkour runner outside a car window using head tilt.", CANVAS_W / 2, 470);
}

function drawLoadingScreen() {
  background(16, 16, 20);
  fill(220);
  textSize(22);
  text("Loading face tracking…", CANVAS_W / 2, CANVAS_H / 2 - 20);
  textSize(14);
  fill(150);
  text("Allow the camera when prompted", CANVAS_W / 2, CANVAS_H / 2 + 16);

  if (faceMeshLoadError) {
    textSize(13);
    fill(255, 200, 120);
    text(
      "FaceMesh unavailable — keyboard controls only",
      CANVAS_W / 2,
      CANVAS_H / 2 + 48
    );
  }

  pollFaceMeshReady();
  // Model stuck (offline CDN, WebGL, etc.) — still reach calibration with defaults
  if (gameState === "loading" && millis() - loadingStartMs > 7000 && !faceMeshReady) {
    faceMeshLoadError = true;
    faceMeshReady = false;
    tryEnterCalibrationFromLoading();
  }

  if (gameState === "loading" && millis() - loadingStartMs > 3500) {
    textSize(13);
    fill(140);
    text("Still loading models… you can wait or use Skip after calibration", CANVAS_W / 2, CANVAS_H / 2 + 52);
  }
}

function drawCalibrationScreen() {
  background(18, 18, 22);
  if (videoReady()) {
    push();
    image(video, CANVAS_W - 140, CANVAS_H - 110, 120, 90);
    noFill();
    stroke(80, 180, 255);
    strokeWeight(2);
    rect(CANVAS_W - 140, CANVAS_H - 110, 120, 90, 6);
    pop();
  }

  fill(240);
  textSize(26);
  text("Look straight ahead", CANVAS_W / 2, 130);

  textSize(72);
  fill(255, 230, 140);
  text(calibCountdown > 0 ? str(calibCountdown) : "…", CANVAS_W / 2, 240);

  textSize(15);
  fill(160);
  text("Calibrating neutral head pose…", CANVAS_W / 2, 330);

  if (calibLastMsg) {
    fill(255, 140, 140);
    text(calibLastMsg, CANVAS_W / 2, 370);
  }

  textSize(13);
  fill(120);
  text("Keyboard still works in-game if the camera misbehaves.", CANVAS_W / 2, 430);

  // Skip to keyboard-only if user really stuck (hackathon escape hatch)
  uiButtons = [
    {
      x: 40,
      y: CANVAS_H - 56,
      w: 200,
      h: 40,
      action: () => {
        neutralRoll = 0;
        neutralNoseFrac = 0.42;
        neutralNoseXFrac = 0.5;
        startTutorial();
      },
    },
  ];
  push();
  fill(45, 45, 55);
  rect(40, CANVAS_H - 56, 200, 40, 8);
  fill(200);
  textSize(14);
  textAlign(CENTER, CENTER);
  text("Skip · keyboard only", 140, CANVAS_H - 36);
  pop();
}

function drawEndScreen() {
  uiButtons = [];
  background(12, 12, 16);

  fill(240);
  textSize(36);
  text(
    gameTime >= GAME_DURATION ? "Daydream Complete!" : "Wake up…",
    CANVAS_W / 2,
    90
  );

  textSize(17);
  fill(180);
  text("Distance imagined: " + floor(distanceUnits) + " mind-meters", CANVAS_W / 2, 150);
  text("Obstacles cleared: " + obstaclesCleared, CANVAS_W / 2, 184);
  text("Best combo: " + bestCombo, CANVAS_W / 2, 218);
  textSize(20);
  fill(255, 220, 140);
  text("Nostalgia rating: " + nostalgiaLine, CANVAS_W / 2, 270);

  const bw = 200;
  const bh = 44;
  const y1 = 330;
  const y2 = 390;

  fill(70, 130, 255);
  rect(CANVAS_W / 2 - bw / 2, y1, bw, bh, 10);
  fill(255);
  textSize(17);
  text("Play Again", CANVAS_W / 2, y1 + bh / 2);

  fill(60, 60, 70);
  rect(CANVAS_W / 2 - bw / 2, y2, bw, bh, 10);
  fill(230);
  text("Recalibrate", CANVAS_W / 2, y2 + bh / 2);

  uiButtons.push({
    x: CANVAS_W / 2 - bw / 2,
    y: y1,
    w: bw,
    h: bh,
    action: () => {
      resetGame();
      startTutorial();
    },
  });
  uiButtons.push({
    x: CANVAS_W / 2 - bw / 2,
    y: y2,
    w: bw,
    h: bh,
    action: () => {
      gameState = "calibrating";
      resetCalibrationSession();
      restartFaceMeshTracking();
    },
  });
}
