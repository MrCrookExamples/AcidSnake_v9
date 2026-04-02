/* =========================================================
   ACID SNAKE + ACID SEQUENCER
   Updated:
   - Sequencer BPM capped at 220
   - Game BPM kept separate and can reach 896
   - Sequencer opens with drum pattern only, synth blank
   - Clear empties everything
   - Synth notes reordered low to high
   - Row-to-note trigger mapping fixed
   - No HTML/CSS changes included here
========================================================= */

/* =========================
   DOM REFERENCES
========================= */

const bootScreenEl = document.getElementById("bootScreen");
const menuScreenEl = document.getElementById("menuScreen");
const gameScreenEl = document.getElementById("gameScreen");
const sequencerScreenEl = document.getElementById("sequencerScreen");

const playGameBtn = document.getElementById("playGameBtn");
const openSequencerBtn = document.getElementById("openSequencerBtn");
const gameBackBtn = document.getElementById("gameBackBtn");
const seqBackBtn = document.getElementById("seqBackBtn");
const gameOverMenuBtn = document.getElementById("gameOverMenuBtn");

const canvas = document.getElementById("game");
const ctx = canvas.getContext("2d");

const bgCanvas = document.getElementById("bgCanvas");
const bgCtx = bgCanvas.getContext("2d");

const scoreEl = document.getElementById("score");
const highscoreEl = document.getElementById("highscore");
const bpmEl = document.getElementById("bpm");

const overlay = document.getElementById("gameOver");
const gameOverSequenceEl = document.getElementById("gameOverSequence");
const playfieldEl = document.getElementById("playfield");
const pauseBtn = document.getElementById("pause");
const pauseOverlayEl = document.getElementById("pauseOverlay");
const roundFlashEl = document.getElementById("roundFlash");
const deathFadeEl = document.getElementById("deathFade");
const sequencerPreviewEl = document.getElementById("sequencerPreview");

const noteGridEl = document.getElementById("noteGrid");
const drumGridEl = document.getElementById("drumGrid");
const stepNumbersEl = document.getElementById("stepNumbers");
const seqCurrentStepEl = document.getElementById("seqCurrentStep");

const seqPlayBtn = document.getElementById("seqPlayBtn");
const seqStopBtn = document.getElementById("seqStopBtn");
const seqClearBtn = document.getElementById("seqClearBtn");
const bpmSlider = document.getElementById("bpmSlider");
const bpmDownBtn = document.getElementById("bpmDownBtn");
const bpmUpBtn = document.getElementById("bpmUpBtn");
const seqBpmReadout = document.getElementById("seqBpmReadout");
const filterSlider = document.getElementById("filterSlider");
const filterReadout = document.getElementById("filterReadout");

const confirmOverlayEl = document.getElementById("confirmOverlay");
const confirmTitleEl = document.getElementById("confirmTitle");
const confirmMessageEl = document.getElementById("confirmMessage");
const confirmCancelBtn = document.getElementById("confirmCancelBtn");
const confirmAcceptBtn = document.getElementById("confirmAcceptBtn");

/* =========================
   GAME CONSTANTS
========================= */

const gridSize = 20;
const tileSize = canvas.width / gridSize;

const ACID_BASE_SEQUENCE_BLOCK = 4;
const ACID_MAX_SEQUENCE_STEPS = 32;
const DRUM_SEQUENCE_STEPS = 16;

const NOTES_PER_ROUND = 40;
const BASE_BPM = 120;
const BPM_INCREMENT_PER_ROUND = 8;
const GAME_MAX_BPM = 896;
const SEQUENCER_MIN_BPM = 70;
const SEQUENCER_MAX_BPM = 220;

const STEPS_PER_BEAT = 4;
const SWEEP_STEPS = 64 * STEPS_PER_BEAT;

const BASE_MOVE_SPEED = 150;
const MIN_MOVE_SPEED = 92;

/* =========================
   SEQUENCER CONSTANTS
========================= */

const SEQ_STEPS = 16;
const ACID_GATE_RATIO = 0.74;

const AUDIO_LOOKAHEAD_SECONDS = 0.07;
const AUDIO_SCHEDULER_TICK_MS = 20;
const TRANSPORT_START_OFFSET_SECONDS = 0.015;
const UI_EVENT_EARLY_TOLERANCE_SECONDS = 0.008;

/* lowest -> highest */
const sequencerNoteNames = [
  "A3", "Bb3", "B3", "C4", "D4", "E4", "F4",
  "G4", "A4", "Bb4", "B4", "C5", "D5", "E5"
];

const sequencerDrumNames = [
  "oh",
  "ch",
  "snare707",
  "snare505",
  "clap",
  "kick"
];

const noteRowColours = [
  "#ff5d7a",
  "#ff7b56",
  "#ff9e3d",
  "#ffc23f",
  "#f4ea4b",
  "#89ef63",
  "#3de6a3",
  "#39d9ff",
  "#47a0ff",
  "#6b79ff",
  "#b06cff",
  "#e05bff",
  "#ff67c6",
  "#ff6b9c"
];

const drumRowColours = [
  "#67f1d2",
  "#7fe88f",
  "#9ddf54",
  "#f2d75b",
  "#ff9a56",
  "#ff5b5b"
];

/* =========================
   GAME STATE
========================= */

let appMode = "boot";

let snake = [{ x: 10, y: 10 }];
let food = { x: 6, y: 6 };

let dx = 0;
let dy = 0;
let speed = BASE_MOVE_SPEED;

let score = 0;
let highScore = Number(localStorage.getItem("snakeHigh") || 0);
highscoreEl.innerText = highScore;

let round = 1;
let gameBpm = BASE_BPM;
let sequencerBpm = BASE_BPM;

let gameInterval = null;

let paused = false;
let gameIsOver = false;
let gameStarted = false;
let roundFlashActive = false;
let deathSequenceActive = false;
let roundTransitionVisualActive = false;

let sequence = new Array(ACID_MAX_SEQUENCE_STEPS).fill(null);
let notesCollected = 0;
let roundNotesCollected = 0;
let activeSequenceLength = ACID_BASE_SEQUENCE_BLOCK;
let currentStep = 0;
let globalStepClock = 0;
let drumStep = 0;
let replacementWriteIndex = 0;

let visualPulse = 0;
let framePulse = 0;
let crashPulse = 0;

let kickAlwaysOnFromRoundTwo = false;

let eatParticles = [];
let borderParticles = [];
let trailGhosts = [];
let crashParticles = [];

let psychBlobs = [];
let psychWavePhase = 0;
let psychReveal = 0;

let sequencerStepIndex = 0;
let sequencerIsPlaying = false;
let seqNoteGrid = [];
let seqDrumGrid = [];

let displayedGameStep = 0;
let displayedSequencerStep = 0;

let touchStartX = 0;
let touchStartY = 0;
const swipeThreshold = 24;

let isSeqPointerDrawing = false;
let seqPointerMode = "draw";
let seqPointerType = null;
let activePointerId = null;
const draggedCells = new Set();

/* =========================
   AUDIO / TRANSPORT STATE
========================= */

let audioCtx = null;
let masterGain = null;
let acidBus = null;
let drumBus = null;
let masterFilter = null;

let masterLevel = 0.72;
let audioStarted = false;
let drumBuffersLoaded = false;
let isUnlockingAudio = false;
let hasCompletedInitialAudioUnlock = false;

let currentFilterCutoff = 2800;

let transportSchedulerInterval = null;
let transportUiRaf = 0;
let transportRunning = false;
let nextTransportStepTime = 0;
let scheduledUiEvents = [];
let transportWasRunningBeforeHide = false;
let pendingAudioSuspendTimeout = null;

/* =========================
   CONFIRM STATE
========================= */

let confirmAction = null;
let confirmCancelAction = null;

/* =========================
   NOTE / SAMPLE DATA
========================= */

const acidNotePool = [
  "A3", "A3", "A3",
  "C4", "C4",
  "E4", "E4",
  "G4",
  "A4", "A4",
  "C5",
  "Bb4"
];

const noteToFreqMap = {
  "D3": 146.83,
  "E3": 164.81,
  "F3": 174.61,
  "G3": 196.00,
  "A3": 220.00,
  "Bb3": 233.08,
  "B3": 246.94,
  "C4": 261.63,
  "D4": 293.66,
  "E4": 329.63,
  "F4": 349.23,
  "G4": 392.00,
  "A4": 440.00,
  "Bb4": 466.16,
  "B4": 493.88,
  "C5": 523.25,
  "D5": 587.33,
  "E5": 659.25
};

const drumFiles = {
  kick: "sounds/bd-808-sat-lo-decay-b-02.wav",
  clap: "sounds/clap-505-14.wav",
  ch: "sounds/ch-505-13.wav",
  oh: "sounds/oh-505-16.wav",
  snare707: "sounds/sd-a-707.wav",
  snare505: "sounds/sd-505-20.wav"
};

const drumBuffers = {
  kick: null,
  clap: null,
  ch: null,
  oh: null,
  snare707: null,
  snare505: null
};

const drumPatterns = {
  kick:     [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  clap:     [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ch:       [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
  oh:       [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  snare707: [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  snare505: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
};

/* =========================
   GENERAL HELPERS
========================= */

function getActiveBpm() {
  return appMode === "sequencer" ? sequencerBpm : gameBpm;
}

function getStepMs() {
  return (60000 / getActiveBpm()) / STEPS_PER_BEAT;
}

function getStepSeconds() {
  return getStepMs() / 1000;
}

function getMoveSpeedMs() {
  const scaled = BASE_MOVE_SPEED * (BASE_BPM / gameBpm);
  return Math.max(MIN_MOVE_SPEED, Math.round(scaled));
}

function showScreen(screenName) {
  menuScreenEl.classList.add("hidden");
  gameScreenEl.classList.add("hidden");
  sequencerScreenEl.classList.add("hidden");

  if (screenName === "menu") menuScreenEl.classList.remove("hidden");
  if (screenName === "game") gameScreenEl.classList.remove("hidden");
  if (screenName === "sequencer") sequencerScreenEl.classList.remove("hidden");
}

function updateHud() {
  scoreEl.innerText = score;
  bpmEl.innerText = gameBpm;
}

function updateFilterReadout() {
  filterReadout.textContent = `${Math.round(currentFilterCutoff)} Hz`;
}

function updateSequencerBpmReadout() {
  seqBpmReadout.textContent = String(sequencerBpm);
}

function wait(ms) {
  return new Promise(resolve => setTimeout(resolve, ms));
}

function isSequencerGridEmpty() {
  const noNotes = seqNoteGrid.every(row => row.every(value => value === false));
  const noDrums = seqDrumGrid.every(row => row.every(value => value === false));
  return noNotes && noDrums;
}

function getSequenceLoopIndex(currentScore) {
  return Math.floor(currentScore / NOTES_PER_ROUND);
}

function getSequenceVariantForScore(currentScore) {
  return getSequenceLoopIndex(currentScore) % 2 === 0 ? "base" : "alt";
}

function getLoopProgressForScore(currentScore) {
  if (currentScore < NOTES_PER_ROUND) return currentScore;
  return ((currentScore - NOTES_PER_ROUND) % NOTES_PER_ROUND) + 1;
}

function isReplacementPhaseActive(currentScore) {
  return currentScore >= NOTES_PER_ROUND;
}

function getPreviewStepClass(note) {
  if (!note) return "";
  return note.variant === "alt" ? "variant-alt" : "variant-base";
}

/* =========================
   CONFIRM DIALOG
========================= */

function openConfirmDialog({
  title = "Leave?",
  message = "You will lose your current progress.",
  confirmText = "Confirm",
  cancelText = "Cancel",
  onConfirm = null,
  onCancel = null
}) {
  confirmTitleEl.textContent = title;
  confirmMessageEl.textContent = message;
  confirmAcceptBtn.textContent = confirmText;
  confirmCancelBtn.textContent = cancelText;
  confirmAction = onConfirm;
  confirmCancelAction = onCancel;

  confirmOverlayEl.classList.remove("hidden");
  confirmOverlayEl.setAttribute("aria-hidden", "false");
}

function closeConfirmDialog({ invokeCancelAction = true } = {}) {
  confirmOverlayEl.classList.add("hidden");
  confirmOverlayEl.setAttribute("aria-hidden", "true");

  const cancelHandler = confirmCancelAction;
  confirmAction = null;
  confirmCancelAction = null;

  if (invokeCancelAction && typeof cancelHandler === "function") {
    cancelHandler();
  }
}

/* =========================
   AUDIO SETUP
========================= */

async function initAudio() {
  if (audioStarted) return;

  const AudioContextClass = window.AudioContext || window.webkitAudioContext;
  if (!AudioContextClass) return;

  audioCtx = new AudioContextClass({ latencyHint: "interactive" });

  masterGain = audioCtx.createGain();
  acidBus = audioCtx.createGain();
  drumBus = audioCtx.createGain();
  masterFilter = audioCtx.createBiquadFilter();

  masterFilter.type = "lowpass";
  masterFilter.frequency.value = currentFilterCutoff;
  masterFilter.Q.value = 1.4;

  masterGain.gain.value = masterLevel;
  acidBus.gain.value = 1.28;
  drumBus.gain.value = 1.30;

  acidBus.connect(masterFilter);
  masterFilter.connect(masterGain);

  drumBus.connect(masterGain);
  masterGain.connect(audioCtx.destination);

  await loadDrumBuffers();
  audioStarted = true;
}

async function loadDrumBuffers() {
  if (!audioCtx || drumBuffersLoaded) return;

  const entries = Object.entries(drumFiles);

  for (const [name, path] of entries) {
    try {
      const response = await fetch(path, { cache: "force-cache" });
      const arrayBuffer = await response.arrayBuffer();
      const audioBuffer = await audioCtx.decodeAudioData(arrayBuffer.slice(0));
      drumBuffers[name] = audioBuffer;
    } catch (error) {
      console.error(`Failed to load drum sample: ${name}`, error);
    }
  }

  drumBuffersLoaded = true;
}

async function unlockAudioAndResume() {
  if (isUnlockingAudio) return;
  isUnlockingAudio = true;

  try {
    if (pendingAudioSuspendTimeout) {
      clearTimeout(pendingAudioSuspendTimeout);
      pendingAudioSuspendTimeout = null;
    }

    if (!audioStarted) {
      await initAudio();
    }

    if (!audioCtx) return;

    if (audioCtx.state !== "running") {
      await audioCtx.resume();
    }

    if (!hasCompletedInitialAudioUnlock) {
      const silentBuffer = audioCtx.createBuffer(1, 1, audioCtx.sampleRate);
      const silentSource = audioCtx.createBufferSource();
      const silentGain = audioCtx.createGain();

      silentGain.gain.value = 0.0001;
      silentSource.buffer = silentBuffer;
      silentSource.connect(silentGain);
      silentGain.connect(masterGain);

      silentSource.start(audioCtx.currentTime);
      silentSource.stop(audioCtx.currentTime + 0.001);

      hasCompletedInitialAudioUnlock = true;
    }
  } catch (err) {
    console.error("Audio unlock failed", err);
  } finally {
    isUnlockingAudio = false;
  }
}

async function unlockAudioOnce() {
  await unlockAudioAndResume();

  document.removeEventListener("touchend", unlockAudioOnce);
  document.removeEventListener("pointerup", unlockAudioOnce);
  document.removeEventListener("click", unlockAudioOnce);
}

function updateMasterLevel() {
  if (!audioCtx || !masterGain) return;

  const now = audioCtx.currentTime;
  let target = 0.72;

  if (appMode === "sequencer" && sequencerIsPlaying) target = 0.78;
  if (paused && !gameIsOver) target = 0.30;
  if (gameIsOver) target = 0.18;
  if (appMode === "menu") target = 0.0001;

  masterLevel = target;
  masterGain.gain.cancelScheduledValues(now);
  masterGain.gain.setValueAtTime(Math.max(0.0001, masterGain.gain.value), now);
  masterGain.gain.linearRampToValueAtTime(target, now + 0.10);
}

function updateMasterFilter() {
  if (!audioCtx || !masterFilter) return;

  const now = audioCtx.currentTime;
  masterFilter.frequency.cancelScheduledValues(now);
  masterFilter.frequency.linearRampToValueAtTime(currentFilterCutoff, now + 0.06);
  updateFilterReadout();
}

async function stopAllAudioAndSuspend() {
  if (!audioCtx) return;

  try {
    if (pendingAudioSuspendTimeout) {
      clearTimeout(pendingAudioSuspendTimeout);
      pendingAudioSuspendTimeout = null;
    }

    if (masterGain) {
      masterGain.gain.cancelScheduledValues(audioCtx.currentTime);
      masterGain.gain.linearRampToValueAtTime(0.0001, audioCtx.currentTime + 0.04);
    }

    stopTransport();

    pendingAudioSuspendTimeout = setTimeout(async () => {
      pendingAudioSuspendTimeout = null;

      if (audioCtx && audioCtx.state === "running" && appMode === "menu") {
        await audioCtx.suspend();
      }
    }, 60);
  } catch (err) {
    console.warn("Audio suspend failed", err);
  }
}

function fadeOutRoundSequenceAudio() {
  if (!audioCtx || !acidBus || !masterFilter) return;

  const now = audioCtx.currentTime;
  const dipCutoff = Math.max(260, currentFilterCutoff * 0.26);

  roundTransitionVisualActive = true;
  playfieldEl.classList.add("round-transition");

  acidBus.gain.cancelScheduledValues(now);
  acidBus.gain.setValueAtTime(Math.max(0.0001, acidBus.gain.value), now);
  acidBus.gain.linearRampToValueAtTime(0.22, now + 0.05);
  acidBus.gain.exponentialRampToValueAtTime(0.0001, now + 0.22);

  masterFilter.frequency.cancelScheduledValues(now);
  masterFilter.frequency.setValueAtTime(Math.max(260, masterFilter.frequency.value), now);
  masterFilter.frequency.exponentialRampToValueAtTime(dipCutoff, now + 0.20);

  const restoreTime = now + 0.26;

  acidBus.gain.setValueAtTime(0.0001, restoreTime);
  acidBus.gain.linearRampToValueAtTime(1.28, restoreTime + 0.18);

  masterFilter.frequency.setValueAtTime(dipCutoff, restoreTime);
  masterFilter.frequency.exponentialRampToValueAtTime(currentFilterCutoff, restoreTime + 0.24);

  setTimeout(() => {
    roundTransitionVisualActive = false;
    playfieldEl.classList.remove("round-transition");
  }, 460);
}

/* =========================
   SYNTH / SAMPLE PLAYBACK
========================= */

function getSweepState(stepClock) {
  const phase = (stepClock % SWEEP_STEPS) / SWEEP_STEPS;
  const sweep = 0.5 + 0.5 * Math.sin((phase * Math.PI * 2) - Math.PI / 2);
  return { phase, sweep };
}

function playAcidNoteAt(freq, accent = false, stepClock = 0, startTime = null, gateRatio = ACID_GATE_RATIO) {
  if (!audioCtx || !acidBus || !freq) return;

  const now = startTime ?? audioCtx.currentTime;
  const { sweep } = getSweepState(stepClock);

  const osc = audioCtx.createOscillator();
  const filter = audioCtx.createBiquadFilter();
  const amp = audioCtx.createGain();

  const baseCutoff = accent ? 900 : 620;
  const sweepRange = accent ? 2800 : 2200;
  const cutoff = baseCutoff + (sweep * sweepRange);

  const stepDuration = getStepSeconds();
  const decayTime = Math.max(0.05, stepDuration * gateRatio * (accent ? 1.06 : 0.92));
  const peakGain = accent ? 0.40 : 0.28;

  osc.type = "sawtooth";
  osc.frequency.setValueAtTime(freq, now);

  filter.type = "lowpass";
  filter.Q.setValueAtTime(accent ? 18 : 12, now);
  filter.frequency.setValueAtTime(Math.max(180, cutoff * 0.72), now);
  filter.frequency.exponentialRampToValueAtTime(cutoff, now + Math.min(0.03, decayTime * 0.25));
  filter.frequency.exponentialRampToValueAtTime(Math.max(200, cutoff * 0.42), now + decayTime);

  amp.gain.setValueAtTime(0.0001, now);
  amp.gain.exponentialRampToValueAtTime(peakGain, now + 0.008);
  amp.gain.exponentialRampToValueAtTime(0.0001, now + decayTime);

  osc.connect(filter);
  filter.connect(amp);
  amp.connect(acidBus);

  osc.start(now);
  osc.stop(now + decayTime + 0.03);
}

function playSampleAt(buffer, when, volume = 1, playbackRate = 1) {
  if (!audioCtx || !buffer || !drumBus) return;

  const source = audioCtx.createBufferSource();
  const gainNode = audioCtx.createGain();

  source.buffer = buffer;
  source.playbackRate.setValueAtTime(playbackRate, when);
  gainNode.gain.setValueAtTime(volume, when);

  source.connect(gainNode);
  gainNode.connect(drumBus);
  source.start(when);
}

function playSample(buffer, volume = 1, playbackRate = 1) {
  if (!audioCtx) return;
  playSampleAt(buffer, audioCtx.currentTime + 0.001, volume, playbackRate);
}

function playDeathTone(isSelfHit) {
  if (!audioCtx || !acidBus) return;

  const now = audioCtx.currentTime;
  const osc = audioCtx.createOscillator();
  const filter = audioCtx.createBiquadFilter();
  const gain = audioCtx.createGain();

  osc.type = "sawtooth";
  osc.frequency.setValueAtTime(isSelfHit ? 118 : 96, now);
  osc.frequency.exponentialRampToValueAtTime(42, now + 0.48);

  filter.type = "lowpass";
  filter.Q.setValueAtTime(8, now);
  filter.frequency.setValueAtTime(isSelfHit ? 900 : 650, now);
  filter.frequency.exponentialRampToValueAtTime(140, now + 0.52);

  gain.gain.setValueAtTime(0.0001, now);
  gain.gain.exponentialRampToValueAtTime(isSelfHit ? 0.28 : 0.22, now + 0.01);
  gain.gain.exponentialRampToValueAtTime(0.0001, now + 0.55);

  osc.connect(filter);
  filter.connect(gain);
  gain.connect(acidBus);

  osc.start(now);
  osc.stop(now + 0.6);
}

/* =========================
   TRANSPORT
========================= */

function clearScheduledUiEvents() {
  scheduledUiEvents = [];
}

function startTransport(resetTime = false) {
  if (!audioCtx || audioCtx.state !== "running") return;

  if (transportSchedulerInterval) {
    clearInterval(transportSchedulerInterval);
    transportSchedulerInterval = null;
  }

  if (resetTime || !transportRunning || nextTransportStepTime <= audioCtx.currentTime) {
    nextTransportStepTime = audioCtx.currentTime + TRANSPORT_START_OFFSET_SECONDS;
  }

  transportRunning = true;
  updateMasterLevel();

  transportSchedulerInterval = setInterval(() => {
    runTransportScheduler();
  }, AUDIO_SCHEDULER_TICK_MS);

  if (!transportUiRaf) {
    const uiLoop = () => {
      transportUiRaf = 0;
      flushScheduledUiEvents();

      if (transportRunning) {
        transportUiRaf = requestAnimationFrame(uiLoop);
      }
    };

    transportUiRaf = requestAnimationFrame(uiLoop);
  }
}

function stopTransport() {
  if (transportSchedulerInterval) {
    clearInterval(transportSchedulerInterval);
    transportSchedulerInterval = null;
  }

  if (transportUiRaf) {
    cancelAnimationFrame(transportUiRaf);
    transportUiRaf = 0;
  }

  transportRunning = false;
  scheduledUiEvents = [];
}

function ensureTransportForCurrentMode({ reset = false } = {}) {
  if (!audioCtx || audioCtx.state !== "running") return;

  if (appMode === "game" && gameStarted && !gameIsOver && !paused) {
    if (!transportRunning) startTransport(reset);
    return;
  }

  if (appMode === "sequencer" && sequencerIsPlaying) {
    if (!transportRunning) startTransport(reset);
    return;
  }

  if (transportRunning) {
    stopTransport();
  }
}

function runTransportScheduler() {
  if (!audioCtx || !transportRunning || audioCtx.state !== "running") return;

  updateMasterLevel();

  while (nextTransportStepTime < audioCtx.currentTime + AUDIO_LOOKAHEAD_SECONDS) {
    if (appMode === "game" && gameStarted && !gameIsOver && !paused) {
      scheduleGameTransportStep(nextTransportStepTime);
    } else if (appMode === "sequencer" && sequencerIsPlaying) {
      scheduleSequencerTransportStep(nextTransportStepTime);
    }

    nextTransportStepTime += getStepSeconds();
  }
}

function scheduleGameTransportStep(stepTime) {
  const scheduledStepIndex = currentStep;
  const scheduledDrumIndex = drumStep;
  const scheduledStepClock = globalStepClock;

  let notePlayed = false;
  let triggerKick = false;
  let hadOtherDrums = false;

  const stepData = sequence[scheduledStepIndex];
  if (stepData && stepData.type === "acid") {
    playAcidNoteAt(stepData.freq, stepData.accent, scheduledStepClock, stepTime, ACID_GATE_RATIO);
    notePlayed = true;
  }

  const drums = getDrumUnlockState();

  if (drumBuffersLoaded) {
    if (drums.kick && drumPatterns.kick[scheduledDrumIndex]) {
      playSampleAt(drumBuffers.kick, stepTime, 1.24);
      triggerKick = true;
    }

    if (drums.ch && drumPatterns.ch[scheduledDrumIndex]) {
      playSampleAt(drumBuffers.ch, stepTime, 0.56);
      hadOtherDrums = true;
    }

    if (drums.clap && drumPatterns.clap[scheduledDrumIndex]) {
      playSampleAt(drumBuffers.clap, stepTime, 0.82);
      hadOtherDrums = true;
    }

    if (drums.oh && drumPatterns.oh[scheduledDrumIndex]) {
      playSampleAt(drumBuffers.oh, stepTime, 0.58);
      hadOtherDrums = true;
    }

    if (drums.snare707 && drumPatterns.snare707[scheduledDrumIndex]) {
      playSampleAt(drumBuffers.snare707, stepTime, 0.64);
      hadOtherDrums = true;
    }

    if (drums.snare505 && drumPatterns.snare505[scheduledDrumIndex]) {
      playSampleAt(drumBuffers.snare505, stepTime, 0.56);
      hadOtherDrums = true;
    }
  }

  scheduledUiEvents.push({
    time: stepTime,
    mode: "game",
    stepIndex: scheduledStepIndex,
    notePlayed,
    triggerKick,
    hadOtherDrums
  });

  currentStep++;
  if (currentStep >= activeSequenceLength) currentStep = 0;

  drumStep++;
  if (drumStep >= DRUM_SEQUENCE_STEPS) drumStep = 0;

  globalStepClock++;
}

function scheduleSequencerTransportStep(stepTime) {
  const scheduledStepIndex = sequencerStepIndex;
  let notePlayed = false;
  let triggerKick = false;
  let hadOtherDrums = false;

  for (let rowIndex = 0; rowIndex < sequencerNoteNames.length; rowIndex++) {
    if (seqNoteGrid[rowIndex][scheduledStepIndex]) {
      const noteName = sequencerNoteNames[rowIndex];
      const freq = noteToFreqMap[noteName];
      playAcidNoteAt(freq, true, globalStepClock + rowIndex, stepTime, ACID_GATE_RATIO * 1.02);
      notePlayed = true;
      break;
    }
  }

  sequencerDrumNames.forEach((drumName, rowIndex) => {
    if (seqDrumGrid[rowIndex][scheduledStepIndex] && drumBuffers[drumName]) {
      let volume = 0.68;
      if (drumName === "kick") volume = 1.24;
      if (drumName === "clap") volume = 0.82;
      if (drumName === "ch" || drumName === "oh") volume = 0.58;

      playSampleAt(drumBuffers[drumName], stepTime, volume);

      if (drumName === "kick") {
        triggerKick = true;
      } else {
        hadOtherDrums = true;
      }
    }
  });

  scheduledUiEvents.push({
    time: stepTime,
    mode: "sequencer",
    stepIndex: scheduledStepIndex,
    notePlayed,
    triggerKick,
    hadOtherDrums
  });

  sequencerStepIndex++;
  if (sequencerStepIndex >= SEQ_STEPS) sequencerStepIndex = 0;

  globalStepClock++;
}

function flushScheduledUiEvents() {
  if (!audioCtx || !scheduledUiEvents.length) return;

  const now = audioCtx.currentTime;

  while (scheduledUiEvents.length && scheduledUiEvents[0].time <= now + UI_EVENT_EARLY_TOLERANCE_SECONDS) {
    const event = scheduledUiEvents.shift();
    applyTransportUiEvent(event);
  }
}

function decayStepPulses() {
  visualPulse *= 0.74;
  if (visualPulse < 0.01) visualPulse = 0;

  framePulse *= 0.76;
  if (framePulse < 0.01) framePulse = 0;

  crashPulse *= 0.90;
  if (crashPulse < 0.01) crashPulse = 0;
}

function applyTransportUiEvent(event) {
  decayStepPulses();

  if (event.mode === "game" && appMode === "game" && !gameIsOver) {
    displayedGameStep = event.stepIndex;

    if (event.notePlayed) {
      visualPulse = Math.max(visualPulse, 0.20);
    }

    if (event.triggerKick) {
      triggerKickPulse();
    } else if (event.hadOtherDrums) {
      visualPulse = Math.max(visualPulse, 0.18);
      framePulse = Math.max(framePulse, 0.10);
    }

    renderPreviewSequencer();
    updatePlayfieldFrame();
    updatePauseVisuals();
    draw();
  }

  if (event.mode === "sequencer" && appMode === "sequencer" && sequencerIsPlaying) {
    displayedSequencerStep = event.stepIndex;

    if (event.notePlayed) {
      visualPulse = Math.max(visualPulse, 0.55);
      framePulse = Math.max(framePulse, 0.28);
    }

    if (event.triggerKick) {
      triggerKickPulse();
    } else if (event.hadOtherDrums) {
      visualPulse = Math.max(visualPulse, 0.22);
    }

    updatePlayfieldFrame();
    renderSequencerCurrentStepOnly();
  }
}

/* =========================
   GAME MODE SEQUENCE HELPERS
========================= */

function randomAcidNote() {
  const noteName = acidNotePool[Math.floor(Math.random() * acidNotePool.length)];
  const freq = noteToFreqMap[noteName];

  return {
    type: "acid",
    name: noteName,
    freq,
    accent: Math.random() < 0.3
  };
}

function recalculateActiveSequenceLength() {
  const requiredBlocks = Math.max(1, Math.ceil(notesCollected / ACID_BASE_SEQUENCE_BLOCK));
  activeSequenceLength = Math.min(requiredBlocks * ACID_BASE_SEQUENCE_BLOCK, ACID_MAX_SEQUENCE_STEPS);

  if (currentStep >= activeSequenceLength) currentStep = 0;
  if (displayedGameStep >= activeSequenceLength) displayedGameStep = 0;
}

function addAcidNoteToSequence() {
  const sequenceVariant = getSequenceVariantForScore(score);
  roundNotesCollected = getLoopProgressForScore(score);

  const newNote = {
    ...randomAcidNote(),
    variant: sequenceVariant
  };

  if (!isReplacementPhaseActive(score)) {
    if (notesCollected >= ACID_MAX_SEQUENCE_STEPS) return;

    sequence[notesCollected] = newNote;
    notesCollected++;
    recalculateActiveSequenceLength();
    return;
  }

  if (roundNotesCollected === 1) {
    replacementWriteIndex = 0;
  }

  sequence[replacementWriteIndex] = newNote;
  replacementWriteIndex = (replacementWriteIndex + 1) % ACID_MAX_SEQUENCE_STEPS;

  notesCollected = ACID_MAX_SEQUENCE_STEPS;
  activeSequenceLength = ACID_MAX_SEQUENCE_STEPS;

  if (currentStep >= activeSequenceLength) currentStep = 0;
  if (displayedGameStep >= activeSequenceLength) displayedGameStep = 0;
}

function prepareNextRoundSequenceState() {
  currentStep = 0;
  displayedGameStep = 0;
  drumStep = 0;
  visualPulse = Math.max(visualPulse, 0.55);
  framePulse = Math.max(framePulse, 0.4);
  renderPreviewSequencer();
  updatePlayfieldFrame();
}

/* =========================
   GAME MODE DRUM UNLOCK LOGIC
========================= */

function getDrumUnlockState() {
  return {
    kick: kickAlwaysOnFromRoundTwo || roundNotesCollected >= 16,
    ch: roundNotesCollected >= 20,
    clap: roundNotesCollected >= 24,
    oh: roundNotesCollected >= 28,
    snare707: roundNotesCollected >= 32,
    snare505: roundNotesCollected >= 36
  };
}

function isDrumEraActive() {
  const drums = getDrumUnlockState();
  return Object.values(drums).some(Boolean);
}

function isBorderParticleEraActive() {
  return roundNotesCollected >= 32 || score >= 40;
}

function isFoodBeaconEraActive() {
  return roundNotesCollected >= 32 || score >= 40;
}

/* =========================
   PSYCHEDELIC BACKGROUND
========================= */

function getPsychedelicProgress() {
  if (score < 40) return 0;
  return Math.min(1, (score - 40) / 32);
}

const psychPalette = [
  "rgba(255, 78, 134, 0.34)",
  "rgba(255, 156, 56, 0.30)",
  "rgba(206, 76, 255, 0.31)",
  "rgba(52, 228, 196, 0.30)",
  "rgba(255, 232, 84, 0.27)",
  "rgba(106, 92, 255, 0.29)"
];

function spawnPsychBlob(forceStrength = 0) {
  const progress = getPsychedelicProgress();
  const strength = Math.max(progress, forceStrength);

  if (strength <= 0) return;

  const centreBiasX = 0.10 + Math.random() * 0.80;
  const centreBiasY = 0.10 + Math.random() * 0.80;
  const size = 28 + Math.random() * (70 + strength * 110);

  psychBlobs.push({
    x: bgCanvas.width * centreBiasX,
    y: bgCanvas.height * centreBiasY,
    radius: size,
    growth: 0.7 + Math.random() * (1.2 + strength * 1.5),
    life: 1,
    age: 0,
    appearSpeed: 0.06 + strength * 0.05,
    fade: 0.003 + Math.random() * 0.0045,
    rotation: Math.random() * Math.PI * 2,
    rotationSpeed: (Math.random() - 0.5) * 0.03,
    wobble: 0.65 + Math.random() * 1.2,
    colour: psychPalette[Math.floor(Math.random() * psychPalette.length)],
    lobes: 6 + Math.floor(Math.random() * 6)
  });

  if (psychBlobs.length > 42) {
    psychBlobs.shift();
  }
}

function updatePsychBlobs() {
  const progress = getPsychedelicProgress();
  const pulseStrength = Math.max(visualPulse, framePulse * 0.8);

  psychReveal += (progress - psychReveal) * 0.12;
  psychReveal = Math.max(0, Math.min(1, psychReveal));

  bgCanvas.style.opacity = String(Math.min(1, 0.10 + psychReveal * 1.35));

  if (Math.random() < (0.006 + psychReveal * 0.030 + pulseStrength * 0.018)) {
    spawnPsychBlob();
  }

  for (const blob of psychBlobs) {
    blob.radius += blob.growth;
    blob.life -= blob.fade;
    blob.age += blob.appearSpeed;
    blob.rotation += blob.rotationSpeed;
  }

  psychBlobs = psychBlobs.filter(blob => blob.life > 0);
}

function drawOrganicBlob(blob, alphaBoost = 1) {
  const alphaMatch = blob.colour.match(/rgba\(([^)]+),\s*([0-9.]+)\)$/);
  let fill = blob.colour;

  if (alphaMatch) {
    const rgbaParts = alphaMatch[1];
    const baseAlpha = Number(alphaMatch[2]);
    const fadeIn = Math.min(1, blob.age);
    fill = `rgba(${rgbaParts}, ${Math.max(0, Math.min(1, baseAlpha * blob.life * fadeIn * alphaBoost))})`;
  }

  bgCtx.save();
  bgCtx.translate(blob.x, blob.y);
  bgCtx.rotate(blob.rotation);

  bgCtx.beginPath();

  for (let i = 0; i <= blob.lobes; i++) {
    const t = (i / blob.lobes) * Math.PI * 2;
    const wave = 1 + Math.sin((t * 3) + psychWavePhase) * 0.16 * blob.wobble;
    const r = blob.radius * wave;
    const px = Math.cos(t) * r;
    const py = Math.sin(t) * r * (0.78 + Math.sin((t * 2) + blob.rotation) * 0.14);

    if (i === 0) bgCtx.moveTo(px, py);
    else bgCtx.lineTo(px, py);
  }

  bgCtx.closePath();
  bgCtx.fillStyle = fill;
  bgCtx.fill();

  bgCtx.restore();
}

function drawPsychedelicBackground() {
  bgCtx.clearRect(0, 0, bgCanvas.width, bgCanvas.height);

  const pulse = Math.max(visualPulse, framePulse * 0.85);
  const safeIntensity = Math.min(0.92, psychReveal * 0.90 + pulse * 0.18);

  bgCtx.fillStyle = `rgba(135, 168, 15, ${0.10 + safeIntensity * 0.18})`;
  bgCtx.fillRect(0, 0, bgCanvas.width, bgCanvas.height);

  if (psychReveal <= 0.01) return;

  psychWavePhase += 0.03 + pulse * 0.03 + psychReveal * 0.018;

  const gradient = bgCtx.createRadialGradient(
    bgCanvas.width * 0.5,
    bgCanvas.height * 0.5,
    20,
    bgCanvas.width * 0.5,
    bgCanvas.height * 0.5,
    280
  );

  gradient.addColorStop(0, `rgba(255, 236, 114, ${0.05 + psychReveal * 0.08})`);
  gradient.addColorStop(0.35, `rgba(255, 112, 156, ${0.04 + psychReveal * 0.07})`);
  gradient.addColorStop(0.7, `rgba(166, 92, 255, ${0.03 + psychReveal * 0.06})`);
  gradient.addColorStop(1, "rgba(15,56,15,0)");

  bgCtx.fillStyle = gradient;
  bgCtx.fillRect(0, 0, bgCanvas.width, bgCanvas.height);

  for (const blob of psychBlobs) {
    drawOrganicBlob(blob, 0.92 + psychReveal * 0.38);
  }

  if (psychReveal > 0.16) {
    bgCtx.save();
    bgCtx.translate(bgCanvas.width / 2, bgCanvas.height / 2);
    bgCtx.rotate(psychWavePhase * 0.18);

    const ringCount = 10 + Math.round(psychReveal * 6);

    for (let i = 0; i < ringCount; i++) {
      const angle = (Math.PI * 2 * i) / ringCount;
      const len = 84 + Math.sin(psychWavePhase + i) * 18 + psychReveal * 52;

      bgCtx.beginPath();
      bgCtx.moveTo(Math.cos(angle) * 36, Math.sin(angle) * 36);
      bgCtx.lineTo(Math.cos(angle) * len, Math.sin(angle) * len);
      bgCtx.strokeStyle = `rgba(255, 236, 114, ${0.018 + psychReveal * 0.05})`;
      bgCtx.lineWidth = 8;
      bgCtx.stroke();
    }

    bgCtx.restore();
  }

  if (pulse > 0.04) {
    bgCtx.fillStyle = `rgba(255,255,255,${pulse * 0.032})`;
    bgCtx.fillRect(0, 0, bgCanvas.width, bgCanvas.height);
  }
}

/* =========================
   GAME VISUAL FX
========================= */

function triggerKickPulse() {
  visualPulse = 1;

  if (isDrumEraActive() || score >= 40) {
    framePulse = 1;
  }

  if (isBorderParticleEraActive()) {
    spawnBorderParticles();
  }

  if (getPsychedelicProgress() > 0) {
    spawnPsychBlob(getPsychedelicProgress());
  }
}

function updatePlayfieldFrame() {
  const drumsOn = isDrumEraActive() || score >= 40;
  const pulse = drumsOn ? framePulse : 0;
  const crashBoost = crashPulse * 0.42;
  const psychBoost = getPsychedelicProgress();

  const baseRail = drumsOn ? 0.05 : 0;
  const railStrength = baseRail + pulse * 0.20 + crashBoost * 0.12 + psychBoost * 0.18;
  const glowStrength = drumsOn ? (0.05 + pulse * 0.22 + psychBoost * 0.14) : (crashBoost * 0.16);
  const borderMix = drumsOn ? (0.14 + pulse * 0.32 + psychBoost * 0.10) : (0.08 + crashBoost * 0.20);

  playfieldEl.style.setProperty("--frame-base", crashPulse > 0.12 ? "#391319" : (pulse > 0.24 ? "#143d14" : "#0f380f"));
  playfieldEl.style.setProperty("--frame-accent", crashPulse > 0.12
    ? `rgba(145,44,52,${0.30 + crashBoost * 0.28})`
    : `rgba(72,127,30,${0.22 + borderMix * 0.30})`
  );
  playfieldEl.style.setProperty("--frame-glow", crashPulse > 0.12
    ? `rgba(170,56,70,${glowStrength * 0.30 + crashBoost * 0.12})`
    : `rgba(184,210,40,${glowStrength * 0.34})`
  );
  playfieldEl.style.setProperty("--frame-rail", crashPulse > 0.12
    ? `rgba(168,58,68,${railStrength * 0.72})`
    : `rgba(184,210,40,${railStrength})`
  );
  playfieldEl.style.setProperty("--frame-inner-shadow", crashPulse > 0.12
    ? `rgba(28,8,10,${0.10 + crashBoost * 0.12})`
    : `rgba(15,56,15,${0.08 + pulse * 0.12 + psychBoost * 0.08})`
  );
}

function updatePauseVisuals() {
  if (paused && !gameIsOver) {
    playfieldEl.classList.add("paused");
    pauseOverlayEl.classList.remove("hidden");
    pauseOverlayEl.classList.add("visible");
  } else {
    playfieldEl.classList.remove("paused");
    pauseOverlayEl.classList.remove("visible");
    pauseOverlayEl.classList.add("hidden");
  }
}

function getFoodRippleStrengthAt(x, y) {
  if (!food) return null;

  const dxDiff = x - food.x;
  const dyDiff = y - food.y;
  const ax = Math.abs(dxDiff);
  const ay = Math.abs(dyDiff);

  if (ax === 0 && ay === 0) return null;
  if (ax > 2 || ay > 2) return null;
  if (visualPulse <= 0.02) return null;

  const maxDist = Math.max(ax, ay);

  if (maxDist === 1) {
    const type = (ax === 0 || ay === 0) ? "cross" : "diag";
    return {
      ring: 1,
      type,
      strength: type === "cross" ? visualPulse * 1.0 : visualPulse * 0.72
    };
  }

  if (maxDist === 2) {
    const type =
      (ax === 0 || ay === 0) ? "cross2" :
      (ax === 2 && ay === 2) ? "corner2" :
      "diag2";

    return {
      ring: 2,
      type,
      strength:
        type === "cross2" ? visualPulse * 0.52 :
        type === "corner2" ? visualPulse * 0.34 :
        visualPulse * 0.24
    };
  }

  return null;
}

function addTrailGhost(x, y) {
  trailGhosts.push({ x, y, life: 1 });
}

function spawnEatParticles(x, y) {
  const centreX = x * tileSize + tileSize / 2;
  const centreY = y * tileSize + tileSize / 2;

  for (let i = 0; i < 10; i++) {
    const angle = (Math.PI * 2 * i) / 10 + (Math.random() * 0.45);
    const speedValue = 0.8 + Math.random() * 1.8;

    eatParticles.push({
      x: centreX + (Math.random() * 4 - 2),
      y: centreY + (Math.random() * 4 - 2),
      vx: Math.cos(angle) * speedValue,
      vy: Math.sin(angle) * speedValue - (Math.random() * 0.5),
      life: 1,
      size: 2 + Math.random() * 3,
      shade: Math.random() < 0.55 ? "bright" : "dark"
    });
  }
}

function spawnBorderParticles() {
  const burstCount = score >= 40 ? 10 : 6;

  for (let i = 0; i < burstCount; i++) {
    const side = Math.floor(Math.random() * 4);
    let x = 0;
    let y = 0;
    let vx = 0;
    let vy = 0;

    if (side === 0) {
      x = Math.random() * canvas.width;
      y = 0;
      vx = (Math.random() - 0.5) * 0.25;
      vy = 0.25 + Math.random() * 0.5;
    } else if (side === 1) {
      x = canvas.width;
      y = Math.random() * canvas.height;
      vx = -(0.25 + Math.random() * 0.5);
      vy = (Math.random() - 0.5) * 0.25;
    } else if (side === 2) {
      x = Math.random() * canvas.width;
      y = canvas.height;
      vx = (Math.random() - 0.5) * 0.25;
      vy = -(0.25 + Math.random() * 0.5);
    } else {
      x = 0;
      y = Math.random() * canvas.height;
      vx = 0.25 + Math.random() * 0.5;
      vy = (Math.random() - 0.5) * 0.25;
    }

    borderParticles.push({
      x,
      y,
      vx,
      vy,
      life: 1,
      size: Math.random() < 0.7 ? 2 : 3,
      bright: Math.random() < 0.7
    });
  }
}

function spawnCrashParticles(x, y, type = "self") {
  const centreX = x * tileSize + tileSize / 2;
  const centreY = y * tileSize + tileSize / 2;
  const count = type === "self" ? 26 : 16;

  for (let i = 0; i < count; i++) {
    const angle = (Math.PI * 2 * i) / count + (Math.random() * 0.65);
    const speedValue = (type === "self" ? 1.2 : 0.8) + Math.random() * (type === "self" ? 3.4 : 1.9);

    crashParticles.push({
      x: centreX + (Math.random() * 6 - 3),
      y: centreY + (Math.random() * 6 - 3),
      vx: Math.cos(angle) * speedValue,
      vy: Math.sin(angle) * speedValue,
      life: 1,
      size: 2 + Math.random() * 4,
      colour: type === "self"
        ? (Math.random() < 0.56 ? "oxide" : Math.random() < 0.5 ? "dark" : "acid")
        : (Math.random() < 0.5 ? "dark" : "acid")
    });
  }
}

function updateParticles() {
  eatParticles = eatParticles.filter((p) => p.life > 0);
  borderParticles = borderParticles.filter((p) => p.life > 0);
  trailGhosts = trailGhosts.filter((g) => g.life > 0);
  crashParticles = crashParticles.filter((p) => p.life > 0);

  for (const p of eatParticles) {
    p.x += p.vx;
    p.y += p.vy;
    p.vy -= 0.02;
    p.vx *= 0.985;
    p.vy *= 0.985;
    p.life -= 0.045;
  }

  for (const p of borderParticles) {
    p.x += p.vx;
    p.y += p.vy;
    p.vx *= 0.99;
    p.vy *= 0.99;
    p.life -= 0.028;
  }

  for (const g of trailGhosts) {
    g.life -= isDrumEraActive() ? 0.06 : 0.075;
  }

  for (const p of crashParticles) {
    p.x += p.vx;
    p.y += p.vy;
    p.vx *= 0.968;
    p.vy *= 0.968;
    p.life -= 0.032;
  }
}

/* =========================
   DRAWING HELPERS
========================= */

function drawTrailGhosts() {
  for (const g of trailGhosts) {
    const px = g.x * tileSize;
    const py = g.y * tileSize;

    const alpha = Math.max(0, g.life);
    const drumBoost = isDrumEraActive() ? 0.018 : 0;
    const pulseBoost = isDrumEraActive() ? framePulse * 0.02 : 0;

    ctx.save();
    ctx.fillStyle = `rgba(15,56,15,${alpha * (0.18 + drumBoost)})`;
    ctx.fillRect(px, py, tileSize, tileSize);

    ctx.fillStyle = `rgba(155,188,15,${alpha * (0.05 + drumBoost + pulseBoost)})`;
    ctx.fillRect(px + 2, py + 2, tileSize - 4, tileSize - 4);
    ctx.restore();
  }
}

function drawParticles() {
  for (const p of eatParticles) {
    const alpha = Math.max(0, p.life);

    ctx.save();
    ctx.fillStyle = p.shade === "bright"
      ? `rgba(184,210,40,${alpha * 0.9})`
      : `rgba(48,98,48,${alpha * 0.9})`;

    ctx.fillRect(p.x - (p.size / 2), p.y - (p.size / 2), p.size, p.size);
    ctx.restore();
  }
}

function drawCrashParticles() {
  for (const p of crashParticles) {
    const alpha = Math.max(0, p.life);

    ctx.save();

    if (p.colour === "oxide") {
      ctx.fillStyle = `rgba(146,47,55,${alpha * 0.92})`;
    } else if (p.colour === "dark") {
      ctx.fillStyle = `rgba(53,16,20,${alpha * 0.88})`;
    } else {
      ctx.fillStyle = `rgba(165,176,52,${alpha * 0.76})`;
    }

    ctx.fillRect(p.x - p.size / 2, p.y - p.size / 2, p.size, p.size);
    ctx.restore();
  }
}

function drawBorderParticles() {
  if (!isBorderParticleEraActive()) return;

  for (const p of borderParticles) {
    const alpha = Math.max(0, p.life);

    ctx.save();
    ctx.fillStyle = p.bright
      ? `rgba(200,235,90,${alpha * 0.44})`
      : `rgba(72,127,30,${alpha * 0.36})`;

    ctx.fillRect(p.x - p.size / 2, p.y - p.size / 2, p.size, p.size);
    ctx.restore();
  }
}

function drawScreenTone() {
  ctx.save();
  ctx.fillStyle = "rgba(255,255,255,0.02)";
  ctx.fillRect(0, 0, canvas.width, canvas.height);

  for (let y = 0; y < canvas.height; y += 2) {
    ctx.fillStyle = "rgba(15,56,15,0.015)";
    ctx.fillRect(0, y, canvas.width, 1);
  }

  ctx.restore();
}

function drawDrumEraRails() {
  if (!isDrumEraActive() && crashPulse <= 0.02 && score < 40) return;

  const pulse = Math.max(framePulse, crashPulse * 0.8, getPsychedelicProgress() * 0.5);
  const alpha = 0.02 + pulse * 0.07;

  ctx.save();
  ctx.fillStyle = crashPulse > 0.12
    ? `rgba(155,56,66,${alpha + crashPulse * 0.03})`
    : `rgba(184,210,40,${alpha})`;

  ctx.fillRect(0, 0, 3, canvas.height);
  ctx.fillRect(canvas.width - 3, 0, 3, canvas.height);
  ctx.fillRect(0, 0, canvas.width, 3);
  ctx.fillRect(0, canvas.height - 3, canvas.width, 3);

  if (pulse > 0.1) {
    ctx.fillStyle = crashPulse > 0.12
      ? `rgba(180,70,78,${pulse * 0.05})`
      : `rgba(200,235,90,${pulse * 0.06})`;

    ctx.fillRect(8, 8, canvas.width - 16, 1);
    ctx.fillRect(8, canvas.height - 9, canvas.width - 16, 1);
    ctx.fillRect(8, 8, 1, canvas.height - 16);
    ctx.fillRect(canvas.width - 9, 8, 1, canvas.height - 16);
  }

  ctx.restore();
}

function drawCornerBrackets() {
  if (!isDrumEraActive() && crashPulse <= 0.02 && score < 40) return;

  const pulse = Math.max(framePulse, crashPulse * 0.7, getPsychedelicProgress() * 0.45);
  const alpha = 0.06 + pulse * 0.13;
  const len = 18;
  const off = 10;

  ctx.save();
  ctx.fillStyle = crashPulse > 0.12
    ? `rgba(175,68,75,${alpha})`
    : `rgba(184,210,40,${alpha})`;

  ctx.fillRect(off, off, len, 2);
  ctx.fillRect(off, off, 2, len);

  ctx.fillRect(canvas.width - off - len, off, len, 2);
  ctx.fillRect(canvas.width - off - 2, off, 2, len);

  ctx.fillRect(off, canvas.height - off - 2, len, 2);
  ctx.fillRect(off, canvas.height - off - len, 2, len);

  ctx.fillRect(canvas.width - off - len, canvas.height - off - 2, len, 2);
  ctx.fillRect(canvas.width - off - 2, canvas.height - off - len, 2, len);

  ctx.restore();
}

function drawFoodBeacon() {
  if (!isFoodBeaconEraActive()) return;

  const pulse = Math.max(visualPulse * 0.55, framePulse * 0.45, getPsychedelicProgress() * 0.35);
  if (pulse <= 0.03) return;

  const px = food.x * tileSize;
  const py = food.y * tileSize;

  ctx.save();
  ctx.strokeStyle = `rgba(184,210,40,${pulse * 0.24})`;
  ctx.lineWidth = 1;
  ctx.strokeRect(px - 2.5, py - 2.5, tileSize + 5, tileSize + 5);

  ctx.strokeStyle = `rgba(255,232,84,${pulse * 0.14})`;
  ctx.strokeRect(px - 5.5, py - 5.5, tileSize + 11, tileSize + 11);

  ctx.restore();
}

function drawBoardPulseWash() {
  const base = isDrumEraActive() ? 0.012 : 0;
  const pulseValue = visualPulse > 0 ? visualPulse * (isDrumEraActive() ? 0.04 : 0.03) : 0;
  const crashWash = crashPulse * 0.12;
  const psychWash = getPsychedelicProgress() * 0.06;
  const total = base + pulseValue + psychWash;

  if (total > 0) {
    ctx.save();
    ctx.fillStyle = `rgba(155,188,15,${total})`;
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.restore();
  }

  if (roundFlashActive) {
    ctx.save();
    ctx.fillStyle = "rgba(245,250,220,0.08)";
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.restore();
  }

  if (crashWash > 0.01) {
    ctx.save();
    ctx.fillStyle = `rgba(110,34,40,${crashWash})`;
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.restore();
  }
}

function spawnFood() {
  do {
    food = {
      x: Math.floor(Math.random() * gridSize),
      y: Math.floor(Math.random() * gridSize)
    };
  } while (snake.some(segment => segment.x === food.x && segment.y === food.y));
}

function drawGrid() {
  ctx.save();

  const alphaBase = isDrumEraActive() || score >= 40 ? 0.15 : 0.12;
  const alphaPulse = isDrumEraActive() ? framePulse * 0.04 : 0;
  const psychAlpha = getPsychedelicProgress() * 0.03;
  const crashAlpha = crashPulse * 0.06;

  ctx.strokeStyle = crashPulse > 0.12
    ? `rgba(70,20,26,${alphaBase + crashAlpha})`
    : `rgba(15,56,15,${alphaBase + alphaPulse + psychAlpha})`;

  ctx.lineWidth = 1;

  for (let i = 1; i < gridSize; i++) {
    const pos = i * tileSize + 0.5;

    ctx.beginPath();
    ctx.moveTo(pos, 0);
    ctx.lineTo(pos, canvas.height);
    ctx.stroke();

    ctx.beginPath();
    ctx.moveTo(0, pos);
    ctx.lineTo(canvas.width, pos);
    ctx.stroke();
  }

  ctx.restore();
}

function drawTile(x, y, isHead = false) {
  const px = x * tileSize;
  const py = y * tileSize;

  const ripple = getFoodRippleStrengthAt(x, y);
  const shimmer = visualPulse * 0.03;
  const tronBoost = isDrumEraActive() ? (0.02 + framePulse * 0.05) : 0;
  const psychBoost = getPsychedelicProgress() * 0.05;
  const crashBoost = crashPulse * 0.06;

  ctx.fillStyle = isHead
    ? (crashPulse > 0.15 ? "#4d181d" : "#143d14")
    : (crashPulse > 0.15 ? "#2a0d10" : "#0f380f");

  ctx.fillRect(px, py, tileSize, tileSize);

  let innerAlpha = 0.08 + shimmer + tronBoost + psychBoost + crashBoost;
  if (isHead) innerAlpha += 0.06 + framePulse * 0.04 + psychBoost * 0.8;

  ctx.fillStyle = crashPulse > 0.15
    ? `rgba(169,68,74,${innerAlpha})`
    : `rgba(155,188,15,${innerAlpha})`;

  ctx.fillRect(px + 2, py + 2, tileSize - 4, tileSize - 4);

  const occupiedBySnake = snake.some(s => s.x === x && s.y === y);

  if (ripple && !occupiedBySnake) {
    const s = ripple.strength;

    ctx.fillStyle = `rgba(15,56,15,${0.08 + s * 0.18})`;
    ctx.fillRect(px + 1, py + 1, tileSize - 2, tileSize - 2);

    ctx.fillStyle = `rgba(184,210,40,${0.08 + s * 0.18})`;
    ctx.fillRect(px + 4, py + 4, tileSize - 8, tileSize - 8);

    ctx.fillStyle = `rgba(210,230,70,${s * 0.16})`;
    ctx.fillRect(px + 7, py + 7, tileSize - 14, tileSize - 14);

    ctx.strokeStyle = `rgba(15,56,15,${s * 0.18})`;
    ctx.lineWidth = 1;
    ctx.strokeRect(px + 3.5, py + 3.5, tileSize - 7, tileSize - 7);
  }

  if (isHead && (visualPulse > 0.15 || framePulse > 0.08 || crashPulse > 0.12 || psychBoost > 0.02)) {
    ctx.fillStyle = crashPulse > 0.15
      ? `rgba(220,108,120,${(crashPulse * 0.18) + 0.04})`
      : `rgba(210,230,70,${(visualPulse * 0.14) + (framePulse * 0.10) + psychBoost})`;

    ctx.fillRect(px + 5, py + 5, tileSize - 10, tileSize - 10);
  }
}

function drawFood(x, y) {
  const px = x * tileSize;
  const py = y * tileSize;
  const pulseValue = Math.max(visualPulse, framePulse * 0.75, getPsychedelicProgress() * 0.45);

  ctx.fillStyle = pulseValue > 0.02 ? "#487f1e" : "#306230";
  ctx.fillRect(px, py, tileSize, tileSize);

  if (pulseValue > 0.02) {
    ctx.fillStyle = `rgba(184,210,40,${pulseValue * 0.30})`;
    ctx.fillRect(px + 1, py + 1, tileSize - 2, tileSize - 2);
  }

  ctx.fillStyle = "#0f380f";
  ctx.fillRect(
    px + tileSize * 0.25,
    py + tileSize * 0.25,
    tileSize * 0.5,
    tileSize * 0.5
  );
}

function noteLabel(note) {
  return note ? note.name : "";
}

/* =========================
   GAME PREVIEW SEQUENCER UI
========================= */

function renderPreviewSequencer() {
  sequencerPreviewEl.innerHTML = "";

  for (let i = 0; i < ACID_MAX_SEQUENCE_STEPS; i++) {
    const stepEl = document.createElement("div");
    stepEl.className = "seq-step";

    const isActiveSlot = i < activeSequenceLength;
    const hasNote = !!sequence[i];

    if (hasNote) {
      stepEl.classList.add("filled");
      stepEl.classList.add(getPreviewStepClass(sequence[i]));
    } else if (isActiveSlot) {
      stepEl.classList.add("active-empty");
    } else {
      stepEl.classList.add("future");
    }

    if (i === displayedGameStep && i < activeSequenceLength && !gameIsOver && appMode === "game") {
      stepEl.classList.add("current");
    }

    const label = document.createElement("div");
    label.className = "seq-step-label";
    label.textContent = noteLabel(sequence[i]);

    stepEl.appendChild(label);
    sequencerPreviewEl.appendChild(stepEl);
  }
}

function renderGameOverSequence() {
  gameOverSequenceEl.innerHTML = "";

  for (let i = 0; i < activeSequenceLength; i++) {
    const note = sequence[i];
    const item = document.createElement("div");
    item.className = "gameover-note";

    if (!note) {
      item.classList.add("empty");
    } else {
      item.classList.add(note.variant === "alt" ? "variant-alt" : "variant-base");
    }

    item.style.animationDelay = `${180 + (i * 55)}ms`;

    const step = document.createElement("div");
    step.className = "gameover-step";
    step.textContent = `Step ${String(i + 1).padStart(2, "0")}`;

    const name = document.createElement("div");
    name.className = "gameover-name";
    name.textContent = note ? note.name : "Empty";

    item.appendChild(step);
    item.appendChild(name);
    gameOverSequenceEl.appendChild(item);
  }
}

/* =========================
   MAIN DRAW
========================= */

function draw() {
  if (appMode !== "game") return;

  updatePsychBlobs();
  drawPsychedelicBackground();

  ctx.clearRect(0, 0, canvas.width, canvas.height);

  drawBoardPulseWash();
  drawGrid();
  drawTrailGhosts();
  drawDrumEraRails();
  drawCornerBrackets();

  snake.forEach((segment, index) => {
    drawTile(segment.x, segment.y, index === 0);
  });

  drawFood(food.x, food.y);
  drawFoodBeacon();

  updateParticles();
  drawBorderParticles();
  drawParticles();
  drawCrashParticles();
  drawScreenTone();
}

/* =========================
   GAME MODE
========================= */

function restartMovementLoop() {
  const nextSpeed = getMoveSpeedMs();
  speed = nextSpeed;

  if (!gameStarted || gameIsOver) return;

  clearInterval(gameInterval);
  gameInterval = setInterval(move, speed);
}

function triggerRoundFlash() {
  roundFlashActive = true;
  roundFlashEl.classList.remove("hidden", "visible");
  void roundFlashEl.offsetWidth;
  roundFlashEl.classList.add("visible");

  setTimeout(() => {
    roundFlashEl.classList.remove("visible");
    roundFlashEl.classList.add("hidden");
    roundFlashActive = false;
  }, 420);
}

function triggerRoundBurstVisuals() {
  for (let i = 0; i < 3; i++) {
    spawnBorderParticles();
  }

  if (score >= 40) {
    for (let i = 0; i < 4; i++) {
      spawnPsychBlob(0.45 + getPsychedelicProgress() * 0.45);
    }
  }
}

function startNextRound() {
  if (gameIsOver) return;

  kickAlwaysOnFromRoundTwo = true;

  fadeOutRoundSequenceAudio();

  round += 1;
  gameBpm = Math.min(BASE_BPM + ((round - 1) * BPM_INCREMENT_PER_ROUND), GAME_MAX_BPM);

  updateHud();

  prepareNextRoundSequenceState();
  restartMovementLoop();

  triggerRoundFlash();
  triggerRoundBurstVisuals();
  draw();
}

function move() {
  if (paused || gameIsOver || !gameStarted || deathSequenceActive || appMode !== "game") return;

  const head = { x: snake[0].x + dx, y: snake[0].y + dy };

  const wallCollision =
    head.x < 0 ||
    head.y < 0 ||
    head.x >= gridSize ||
    head.y >= gridSize;

  const selfCollision = snake.some((s, index) => index > 0 && s.x === head.x && s.y === head.y);

  if (wallCollision) {
    gameOver("wall", snake[0].x, snake[0].y);
    return;
  }

  if (selfCollision) {
    gameOver("self", head.x, head.y);
    return;
  }

  snake.unshift(head);

  if (head.x === food.x && head.y === food.y) {
    spawnEatParticles(food.x, food.y);

    score++;
    updateHud();

    addAcidNoteToSequence();

    if (score >= 40) {
      spawnPsychBlob(0.45 + getPsychedelicProgress() * 0.4);
      framePulse = Math.max(framePulse, 0.44);
      visualPulse = Math.max(visualPulse, 0.60);
      updatePlayfieldFrame();
    }

    spawnFood();
    renderPreviewSequencer();

    if (score % NOTES_PER_ROUND === 0) {
      startNextRound();
    }
  } else {
    const removedTail = snake.pop();
    if (removedTail) {
      addTrailGhost(removedTail.x, removedTail.y);
    }
  }

  draw();
}

async function gameOver(type = "wall", fxX = snake[0].x, fxY = snake[0].y) {
  if (gameIsOver) return;

  clearInterval(gameInterval);
  stopTransport();

  gameIsOver = true;
  deathSequenceActive = true;
  paused = false;

  playfieldEl.classList.add("death-impact");

  if (score > highScore) {
    highScore = score;
    localStorage.setItem("snakeHigh", score);
    highscoreEl.innerText = highScore;
  }

  spawnCrashParticles(fxX, fxY, type);
  crashPulse = 1;
  playDeathTone(type === "self");

  updatePauseButton();
  updatePauseVisuals();
  updateMasterLevel();
  updatePlayfieldFrame();
  draw();

  deathFadeEl.classList.remove("hidden", "self-impact", "wall-impact", "visible");
  deathFadeEl.classList.add(type === "self" ? "self-impact" : "wall-impact");

  await wait(420);

  deathFadeEl.classList.remove("hidden");
  deathFadeEl.classList.add("visible");

  await wait(920);

  renderGameOverSequence();
  overlay.classList.remove("hidden");

  deathSequenceActive = false;
}

function resetSequencerAndFx() {
  sequence = new Array(ACID_MAX_SEQUENCE_STEPS).fill(null);
  notesCollected = 0;
  roundNotesCollected = 0;
  activeSequenceLength = ACID_BASE_SEQUENCE_BLOCK;
  currentStep = 0;
  displayedGameStep = 0;
  drumStep = 0;
  globalStepClock = 0;
  replacementWriteIndex = 0;
  visualPulse = 0;
  framePulse = 0;
  crashPulse = 0;
  kickAlwaysOnFromRoundTwo = false;
  roundFlashActive = false;
  roundTransitionVisualActive = false;
  eatParticles = [];
  borderParticles = [];
  trailGhosts = [];
  crashParticles = [];
  psychBlobs = [];
  psychWavePhase = 0;
  psychReveal = 0;
  bgCanvas.style.opacity = "0";
  clearScheduledUiEvents();

  updatePlayfieldFrame();
  renderPreviewSequencer();
}

function updatePauseButton() {
  pauseBtn.textContent = paused ? "▶" : "II";
}

function setGamePaused(nextPaused) {
  if (gameIsOver || !gameStarted || deathSequenceActive || appMode !== "game") return;

  paused = nextPaused;
  updatePauseButton();
  updatePauseVisuals();
  updateMasterLevel();
  ensureTransportForCurrentMode({ reset: false });
  draw();
}

function togglePause() {
  if (gameIsOver || !gameStarted || deathSequenceActive || appMode !== "game") return;
  setGamePaused(!paused);
}

function startGameMode() {
  appMode = "game";
  showScreen("game");

  snake = [{ x: 10, y: 10 }];
  dx = 1;
  dy = 0;
  score = 0;
  round = 1;
  gameBpm = BASE_BPM;
  speed = getMoveSpeedMs();

  paused = false;
  gameIsOver = false;
  gameStarted = true;
  roundFlashActive = false;
  deathSequenceActive = false;
  roundTransitionVisualActive = false;

  resetSequencerAndFx();
  spawnFood();

  overlay.classList.add("hidden");
  roundFlashEl.classList.add("hidden");
  roundFlashEl.classList.remove("visible");
  deathFadeEl.classList.add("hidden");
  deathFadeEl.classList.remove("visible", "self-impact", "wall-impact");
  playfieldEl.classList.remove("death-impact", "round-transition");

  clearInterval(gameInterval);
  gameInterval = setInterval(move, speed);

  updateHud();
  updateSequencerBpmReadout();
  updatePauseButton();
  updatePauseVisuals();
  updateMasterLevel();

  ensureTransportForCurrentMode({ reset: true });

  updatePlayfieldFrame();
  draw();
  renderPreviewSequencer();
}

function showMenu() {
  appMode = "menu";
  gameStarted = false;
  paused = false;
  sequencerIsPlaying = false;

  clearInterval(gameInterval);
  stopTransport();
  updateMasterLevel();
  stopAllAudioAndSuspend();
  showScreen("menu");
}

function pauseGameForMenuPrompt() {
  if (appMode !== "game" || !gameStarted || gameIsOver) return () => {};

  const wasPaused = paused;

  if (!wasPaused) {
    setGamePaused(true);
  }

  return () => {
    if (appMode === "game" && gameStarted && !gameIsOver && !wasPaused) {
      setGamePaused(false);
    }
  };
}

/* =========================
   SEQUENCER MODE
========================= */

function createEmptySequencerState() {
  seqNoteGrid = sequencerNoteNames.map(() => new Array(SEQ_STEPS).fill(false));
  seqDrumGrid = sequencerDrumNames.map(() => new Array(SEQ_STEPS).fill(false));
  sequencerStepIndex = 0;
  displayedSequencerStep = 0;
}

function seedDefaultDrumPatternOnly() {
  createEmptySequencerState();

  seqDrumGrid[5][0] = true;
  seqDrumGrid[5][4] = true;
  seqDrumGrid[5][8] = true;
  seqDrumGrid[5][12] = true;

  seqDrumGrid[4][4] = true;
  seqDrumGrid[4][12] = true;

  seqDrumGrid[1][2] = true;
  seqDrumGrid[1][6] = true;
  seqDrumGrid[1][10] = true;
  seqDrumGrid[1][14] = true;

  seqDrumGrid[0][7] = true;
  seqDrumGrid[0][15] = true;
}

function clearSequencerModeGrid() {
  sequencerIsPlaying = false;
  createEmptySequencerState();
  renderSequencerGrid();
  ensureTransportForCurrentMode({ reset: false });
}

function wipeSequencerOnExit() {
  sequencerIsPlaying = false;
  createEmptySequencerState();
  renderSequencerGrid();
}

function renderStepNumbers() {
  stepNumbersEl.innerHTML = "";

  for (let i = 0; i < SEQ_STEPS; i++) {
    const cell = document.createElement("div");
    cell.className = "step-number";
    if (sequencerIsPlaying && i === displayedSequencerStep) {
      cell.classList.add("current");
    }
    cell.textContent = String(i + 1);
    stepNumbersEl.appendChild(cell);
  }
}

function renderSequencerGrid() {
  renderStepNumbers();
  seqCurrentStepEl.textContent = String((displayedSequencerStep % SEQ_STEPS) + 1);

  noteGridEl.innerHTML = "";
  drumGridEl.innerHTML = "";

  sequencerNoteNames.forEach((noteName, rowIndex) => {
    const row = document.createElement("div");
    row.className = "grid-row";

    const label = document.createElement("div");
    label.className = "row-label";
    label.textContent = noteName;

    const steps = document.createElement("div");
    steps.className = "row-steps";

    for (let step = 0; step < SEQ_STEPS; step++) {
      const cell = document.createElement("button");
      cell.type = "button";
      cell.className = "cell note-cell";
      cell.dataset.row = String(rowIndex);
      cell.dataset.step = String(step);
      cell.style.setProperty("--cell-on", noteRowColours[rowIndex % noteRowColours.length]);

      if (seqNoteGrid[rowIndex][step]) cell.classList.add("on");
      if (sequencerIsPlaying && step === displayedSequencerStep) cell.classList.add("current");

      steps.appendChild(cell);
    }

    row.appendChild(label);
    row.appendChild(steps);
    noteGridEl.appendChild(row);
  });

  sequencerDrumNames.forEach((drumName, rowIndex) => {
    const row = document.createElement("div");
    row.className = "grid-row";

    const label = document.createElement("div");
    label.className = "row-label";
    label.textContent = drumName;

    const steps = document.createElement("div");
    steps.className = "row-steps";

    for (let step = 0; step < SEQ_STEPS; step++) {
      const cell = document.createElement("button");
      cell.type = "button";
      cell.className = "cell drum-cell";
      cell.dataset.row = String(rowIndex);
      cell.dataset.step = String(step);
      cell.style.setProperty("--cell-on", drumRowColours[rowIndex % drumRowColours.length]);

      if (seqDrumGrid[rowIndex][step]) cell.classList.add("on");
      if (sequencerIsPlaying && step === displayedSequencerStep) cell.classList.add("current");

      steps.appendChild(cell);
    }

    row.appendChild(label);
    row.appendChild(steps);
    drumGridEl.appendChild(row);
  });
}

function renderSequencerCurrentStepOnly() {
  renderStepNumbers();
  seqCurrentStepEl.textContent = String((displayedSequencerStep % SEQ_STEPS) + 1);

  document.querySelectorAll(".cell.current").forEach(cell => {
    cell.classList.remove("current");
  });

  document.querySelectorAll(`.cell[data-step="${displayedSequencerStep}"]`).forEach(cell => {
    cell.classList.add("current");
  });
}

function setNoteStep(rowIndex, stepIndex, isOn) {
  for (let row = 0; row < seqNoteGrid.length; row++) {
    seqNoteGrid[row][stepIndex] = false;
  }

  if (isOn) {
    seqNoteGrid[rowIndex][stepIndex] = true;
  }

  const stepCells = noteGridEl.querySelectorAll(`.note-cell[data-step="${stepIndex}"]`);
  stepCells.forEach(cell => {
    const row = Number(cell.dataset.row);
    cell.classList.toggle("on", seqNoteGrid[row][stepIndex]);
  });
}

function setDrumStep(rowIndex, stepIndex, isOn) {
  seqDrumGrid[rowIndex][stepIndex] = isOn;

  const cell = drumGridEl.querySelector(`.drum-cell[data-row="${rowIndex}"][data-step="${stepIndex}"]`);
  if (cell) {
    cell.classList.toggle("on", isOn);
  }
}

function applySequencerCellFromPointer(cell) {
  if (!cell) return;

  const row = Number(cell.dataset.row);
  const step = Number(cell.dataset.step);
  const cellKey = `${seqPointerType}:${row}:${step}`;

  if (draggedCells.has(cellKey)) return;
  draggedCells.add(cellKey);

  if (seqPointerType === "note") {
    setNoteStep(row, step, seqPointerMode === "draw");
  }

  if (seqPointerType === "drum") {
    setDrumStep(row, step, seqPointerMode === "draw");
  }
}

function startSequencerPointerDraw(cell, pointerId) {
  if (!cell) return;

  isSeqPointerDrawing = true;
  activePointerId = pointerId;
  draggedCells.clear();

  if (cell.classList.contains("note-cell")) {
    seqPointerType = "note";
    const row = Number(cell.dataset.row);
    const step = Number(cell.dataset.step);
    seqPointerMode = seqNoteGrid[row][step] ? "erase" : "draw";
  } else {
    seqPointerType = "drum";
    const row = Number(cell.dataset.row);
    const step = Number(cell.dataset.step);
    seqPointerMode = seqDrumGrid[row][step] ? "erase" : "draw";
  }

  applySequencerCellFromPointer(cell);
}

function stopSequencerPointerDraw() {
  isSeqPointerDrawing = false;
  activePointerId = null;
  seqPointerType = null;
  draggedCells.clear();
}

function openSequencerMode() {
  appMode = "sequencer";
  showScreen("sequencer");
  paused = false;
  gameIsOver = false;
  gameStarted = false;

  clearInterval(gameInterval);
  overlay.classList.add("hidden");

  bpmSlider.min = String(SEQUENCER_MIN_BPM);
  bpmSlider.max = String(SEQUENCER_MAX_BPM);
  bpmSlider.value = String(sequencerBpm);

  updateSequencerBpmReadout();
  updateFilterReadout();

  if (isSequencerGridEmpty()) {
    seedDefaultDrumPatternOnly();
  }

  renderSequencerGrid();
  ensureTransportForCurrentMode({ reset: true });
}

/* =========================
   INPUT
========================= */

document.addEventListener("touchend", unlockAudioOnce, { passive: true });
document.addEventListener("pointerup", unlockAudioOnce);
document.addEventListener("click", unlockAudioOnce);

document.addEventListener("visibilitychange", async () => {
  if (!audioCtx) return;

  if (document.visibilityState === "hidden") {
    if (transportRunning) {
      transportWasRunningBeforeHide = true;
      stopTransport();
    } else {
      transportWasRunningBeforeHide = false;
    }
    return;
  }

  if (document.visibilityState === "visible") {
    if (pendingAudioSuspendTimeout) {
      clearTimeout(pendingAudioSuspendTimeout);
      pendingAudioSuspendTimeout = null;
    }

    if (audioCtx.state === "suspended" && appMode !== "menu") {
      try {
        await audioCtx.resume();
      } catch (err) {
        console.warn("Audio resume failed", err);
      }
    }

    if (transportWasRunningBeforeHide) {
      ensureTransportForCurrentMode({ reset: true });
    }
  }
});

function setDirection(newDx, newDy) {
  if (gameIsOver || paused || !gameStarted || deathSequenceActive || appMode !== "game") return;

  if (newDx === 0 && newDy === -1 && dy !== 1) {
    dx = 0;
    dy = -1;
  }

  if (newDx === 0 && newDy === 1 && dy !== -1) {
    dx = 0;
    dy = 1;
  }

  if (newDx === -1 && newDy === 0 && dx !== 1) {
    dx = -1;
    dy = 0;
  }

  if (newDx === 1 && newDy === 0 && dx !== -1) {
    dx = 1;
    dy = 0;
  }
}

/* Keyboard */
document.addEventListener("keydown", async (e) => {
  await unlockAudioAndResume();

  if (!confirmOverlayEl.classList.contains("hidden")) {
    if (e.key === "Escape") closeConfirmDialog();
    return;
  }

  if (appMode === "menu" && e.key === "Enter") {
    startGameMode();
    return;
  }

  if (appMode === "game") {
    if (e.key.toLowerCase() === "p") {
      togglePause();
      return;
    }

    if (paused) return;

    if (e.key === "ArrowUp") setDirection(0, -1);
    if (e.key === "ArrowDown") setDirection(0, 1);
    if (e.key === "ArrowLeft") setDirection(-1, 0);
    if (e.key === "ArrowRight") setDirection(1, 0);
  }

  if (appMode === "sequencer") {
    if (e.key === " ") {
      e.preventDefault();
      sequencerIsPlaying = !sequencerIsPlaying;

      if (sequencerIsPlaying) {
        sequencerStepIndex = displayedSequencerStep;
        ensureTransportForCurrentMode({ reset: true });
      } else {
        ensureTransportForCurrentMode({ reset: false });
      }

      renderSequencerGrid();
    }
  }
});

/* Game buttons */
document.getElementById("up").onclick = async () => {
  await unlockAudioAndResume();
  setDirection(0, -1);
};

document.getElementById("down").onclick = async () => {
  await unlockAudioAndResume();
  setDirection(0, 1);
};

document.getElementById("left").onclick = async () => {
  await unlockAudioAndResume();
  setDirection(-1, 0);
};

document.getElementById("right").onclick = async () => {
  await unlockAudioAndResume();
  setDirection(1, 0);
};

pauseBtn.onclick = async () => {
  await unlockAudioAndResume();
  togglePause();
};

document.getElementById("restart").onclick = async () => {
  await unlockAudioAndResume();
  startGameMode();
};

/* Menu buttons */
playGameBtn.onclick = async () => {
  await unlockAudioAndResume();
  startGameMode();
};

openSequencerBtn.onclick = async () => {
  await unlockAudioAndResume();
  openSequencerMode();
};

gameBackBtn.onclick = () => {
  const resumeGameIfCancelled = pauseGameForMenuPrompt();

  openConfirmDialog({
    title: "Return to menu?",
    message: "Your current game progress will be lost.",
    confirmText: "Leave",
    cancelText: "Cancel",
    onConfirm: () => {
      closeConfirmDialog({ invokeCancelAction: false });
      showMenu();
    },
    onCancel: () => {
      resumeGameIfCancelled();
    }
  });
};

seqBackBtn.onclick = () => {
  openConfirmDialog({
    title: "Return to menu?",
    message: "Your current sequencer pattern will be cleared.",
    confirmText: "Clear and leave",
    cancelText: "Cancel",
    onConfirm: () => {
      closeConfirmDialog({ invokeCancelAction: false });
      wipeSequencerOnExit();
      showMenu();
    }
  });
};

gameOverMenuBtn.onclick = () => {
  showMenu();
};

/* Shared confirm dialog actions */
confirmCancelBtn.addEventListener("click", () => {
  closeConfirmDialog();
});

confirmAcceptBtn.addEventListener("click", () => {
  if (typeof confirmAction === "function") {
    confirmAction();
  } else {
    closeConfirmDialog({ invokeCancelAction: false });
  }
});

confirmOverlayEl.addEventListener("click", (e) => {
  if (e.target === confirmOverlayEl) {
    closeConfirmDialog();
  }
});

/* Sequencer toolbar */
seqPlayBtn.onclick = async () => {
  await unlockAudioAndResume();

  if (isSequencerGridEmpty()) {
    seedDefaultDrumPatternOnly();
    renderSequencerGrid();
  }

  sequencerIsPlaying = true;
  sequencerStepIndex = displayedSequencerStep;
  ensureTransportForCurrentMode({ reset: true });
  renderSequencerGrid();
};

seqStopBtn.onclick = async () => {
  await unlockAudioAndResume();
  sequencerIsPlaying = false;
  sequencerStepIndex = 0;
  displayedSequencerStep = 0;
  ensureTransportForCurrentMode({ reset: false });
  renderSequencerGrid();
};

seqClearBtn.onclick = () => {
  clearSequencerModeGrid();
};

/* Drag-to-draw sequencer input */
noteGridEl.addEventListener("pointerdown", async (e) => {
  const cell = e.target.closest(".note-cell");
  if (!cell) return;

  e.preventDefault();
  await unlockAudioAndResume();

  if (cell.setPointerCapture) {
    try {
      cell.setPointerCapture(e.pointerId);
    } catch (err) {
      /* ignore */
    }
  }

  startSequencerPointerDraw(cell, e.pointerId);
});

drumGridEl.addEventListener("pointerdown", async (e) => {
  const cell = e.target.closest(".drum-cell");
  if (!cell) return;

  e.preventDefault();
  await unlockAudioAndResume();

  if (cell.setPointerCapture) {
    try {
      cell.setPointerCapture(e.pointerId);
    } catch (err) {
      /* ignore */
    }
  }

  startSequencerPointerDraw(cell, e.pointerId);
});

document.addEventListener("pointerover", (e) => {
  if (!isSeqPointerDrawing) return;

  const cell = e.target.closest(".note-cell, .drum-cell");
  if (!cell) return;

  if (seqPointerType === "note" && !cell.classList.contains("note-cell")) return;
  if (seqPointerType === "drum" && !cell.classList.contains("drum-cell")) return;

  applySequencerCellFromPointer(cell);
});

document.addEventListener("pointerup", () => {
  stopSequencerPointerDraw();
});

document.addEventListener("pointercancel", () => {
  stopSequencerPointerDraw();
});

/* BPM / Filter */
function applyBpmFromSlider() {
  if (appMode === "sequencer") {
    sequencerBpm = Math.max(
      SEQUENCER_MIN_BPM,
      Math.min(Number(bpmSlider.value), SEQUENCER_MAX_BPM)
    );
    bpmSlider.value = String(sequencerBpm);
    updateSequencerBpmReadout();
    return;
  }

  gameBpm = Math.max(
    BASE_BPM,
    Math.min(gameBpm, GAME_MAX_BPM)
  );
  updateHud();
}

bpmSlider.addEventListener("pointerdown", async () => {
  await unlockAudioAndResume();
  applyBpmFromSlider();
});

bpmSlider.addEventListener("input", applyBpmFromSlider);
bpmSlider.addEventListener("change", applyBpmFromSlider);

bpmDownBtn.addEventListener("click", () => {
  const next = Math.max(Number(bpmSlider.min), Number(bpmSlider.value) - 1);
  bpmSlider.value = String(next);
  applyBpmFromSlider();
});

bpmUpBtn.addEventListener("click", () => {
  const next = Math.min(Number(bpmSlider.max), Number(bpmSlider.value) + 1);
  bpmSlider.value = String(next);
  applyBpmFromSlider();
});

filterSlider.addEventListener("pointerdown", async () => {
  await unlockAudioAndResume();
  currentFilterCutoff = Number(filterSlider.value);
  updateMasterFilter();
});

filterSlider.addEventListener("input", () => {
  currentFilterCutoff = Number(filterSlider.value);
  updateMasterFilter();
});

/* Swipe controls */
playfieldEl.addEventListener("touchstart", async (e) => {
  if (!e.touches || !e.touches.length) return;

  await unlockAudioAndResume();

  touchStartX = e.touches[0].clientX;
  touchStartY = e.touches[0].clientY;
}, { passive: true });

playfieldEl.addEventListener("touchend", (e) => {
  if (!e.changedTouches || !e.changedTouches.length) return;
  if (paused || !gameStarted || deathSequenceActive || appMode !== "game") return;

  const touchEndX = e.changedTouches[0].clientX;
  const touchEndY = e.changedTouches[0].clientY;

  const diffX = touchEndX - touchStartX;
  const diffY = touchEndY - touchStartY;

  if (Math.abs(diffX) < swipeThreshold && Math.abs(diffY) < swipeThreshold) {
    return;
  }

  if (Math.abs(diffX) > Math.abs(diffY)) {
    if (diffX > 0) setDirection(1, 0);
    else setDirection(-1, 0);
  } else {
    if (diffY > 0) setDirection(0, 1);
    else setDirection(0, -1);
  }
}, { passive: true });

/* =========================
   INITIALISATION
========================= */

function startBootSequence() {
  setTimeout(() => {
    const loadingEl = bootScreenEl.querySelector(".boot-loading");
    if (loadingEl) {
      loadingEl.innerText = "Loading ACID Snake...";
    }
  }, 900);

  setTimeout(() => {
    bootScreenEl.classList.add("boot-hide");
    appMode = "menu";
    showScreen("menu");

    createEmptySequencerState();
    renderSequencerGrid();
    renderPreviewSequencer();
    updateHud();
    updateSequencerBpmReadout();
    updateFilterReadout();
    drawPsychedelicBackground();
  }, 1800);
}

startBootSequence();