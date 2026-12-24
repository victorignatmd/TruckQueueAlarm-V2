package com.example.truckqueuealarm

import android.Manifest
import android.app.Activity
import android.app.AlertDialog
import android.app.NotificationManager
import android.content.Context
import android.content.Intent
import android.content.SharedPreferences
import android.content.pm.PackageManager
import android.content.res.ColorStateList
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.Rect
import android.graphics.SurfaceTexture
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.hardware.camera2.CameraAccessException
import android.hardware.camera2.CameraCaptureSession
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraDevice
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CaptureRequest
import android.hardware.camera2.params.OutputConfiguration
import android.hardware.camera2.params.SessionConfiguration
import android.media.AudioAttributes
import android.media.AudioFormat
import android.media.AudioManager
import android.media.AudioTrack
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.os.SystemClock
import android.os.VibrationEffect
import android.os.Vibrator
import android.os.VibratorManager
import android.provider.Settings
import android.util.Range
import android.util.Size
import android.view.Gravity
import android.view.MotionEvent
import android.view.Surface
import android.view.TextureView
import android.view.View
import android.view.WindowManager
import android.widget.Button
import android.widget.CheckBox
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.SeekBar
import android.widget.Switch
import android.widget.TextView
import java.util.concurrent.Executors
import kotlin.math.abs
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.sin
import kotlin.math.sqrt

class MainActivity : Activity(), SensorEventListener {

    private companion object {
        const val REQ_CAMERA = 100
        const val ANALYSIS_INTERVAL_MS = 250L
        const val PREVIEW_AI_INTERVAL_MS = 650L
        const val AI_MATCH_HOLD_MS = 1200L
        const val SHAKE_COOLDOWN_MS = 800L
        const val ANALYSIS_WIDTH = 160
        const val AI_INPUT_SIZE = 300
        const val PREFS_NAME = "truck_queue_alarm_v2_prefs"
    }

    private data class CamInfo(
        val id: String,
        val normFocal: Float,
        val zoomRange: Range<Float>?,
        val maxDigitalZoom: Float,
        val physicalIds: Set<String>
    )

    private lateinit var prefs: SharedPreferences
    private lateinit var previewArea: FrameLayout
    private lateinit var previewFrame: FrameLayout
    private lateinit var textureView: TextureView
    private lateinit var overlayView: OverlayView
    private lateinit var statusText: TextView
    private lateinit var btnStopAlarm: Button
    private lateinit var btnArm: Button
    private lateinit var btnDnd: Button
    private lateinit var switchGridMode: Switch
    private lateinit var labelModeTruck: TextView
    private lateinit var labelModeGrid: TextView
    private lateinit var nightRow: LinearLayout
    private lateinit var switchNight: Switch
    private lateinit var switchDim: Switch
    private lateinit var gridControlsContainer: LinearLayout
    private lateinit var labelCols: TextView
    private lateinit var labelRows: TextView
    private lateinit var seekCols: SeekBar
    private lateinit var seekRows: SeekBar
    private lateinit var btnSelectAll: Button
    private lateinit var btnClearAll: Button
    private lateinit var aiStatusText: TextView
    private lateinit var cbPerson: CheckBox
    private lateinit var cbVehicle: CheckBox
    private lateinit var cbAnimal: CheckBox
    private lateinit var aiHint: TextView
    private lateinit var labelAiConf: TextView
    private lateinit var seekAiConf: SeekBar
    private lateinit var labelSensitivity: TextView
    private lateinit var labelDebounce: TextView
    private lateinit var labelGyro: TextView
    private lateinit var btnLanguage: Button
    private val zoomButtons = linkedMapOf<String, Button>()

    private lateinit var cameraManager: CameraManager
    private lateinit var sensorManager: SensorManager
    private lateinit var audioManager: AudioManager
    private lateinit var notificationManager: NotificationManager

    private val mainHandler = Handler(Looper.getMainLooper())
    private var cameraThread: HandlerThread? = null
    private var cameraHandler: Handler? = null

    private val backCameras = mutableListOf<CamInfo>()
    private var wideCam: CamInfo? = null
    private var ultrawideCam: CamInfo? = null
    private var activeCamId: String? = null
    private var selectedPresetLabel = "1x"
    private var currentZoomRatio = 1.0f

    @Volatile
    private var cameraDevice: CameraDevice? = null
    @Volatile
    private var activeCharacteristics: CameraCharacteristics? = null
    private var captureSession: CameraCaptureSession? = null
    private var previewRequestBuilder: CaptureRequest.Builder? = null
    private var previewSize = Size(1280, 720)
    private var sensorOrientation = 90

    private var motionSensor: Sensor? = null
    private var lastShakeTimeMs = 0L
    private var prevAccelMag = -1f

    // Settings
    private var gridMode = false
    private var gridCols = 4
    private var gridRows = 6
    private var detectPerson = false
    private var detectVehicle = false
    private var detectAnimal = false
    private var aiMinConfidence = 0.45f
    private var sensitivityThreshold = 20f // %
    private var confirmMs = 2000L
    private var gyroThreshold = 0.12f // rad/s

    // AI detection
    private val objectDetector = ObjectDetectorHelper()
    private val aiExecutor = Executors.newSingleThreadExecutor()
    @Volatile
    private var aiReady = false
    @Volatile
    private var aiError: String? = null
    @Volatile
    private var aiBusy = false
    private var aiBitmap: Bitmap? = null
    private var lastAiMatchTimeMs = 0L
    private var lastAiMatchSummary = ""
    private var lastAiBoxTimeMs = 0L

    // Monitoring state
    private var armed = false
    private var armedGridMode = false
    private var armedGridRows = 6
    private var armedGridCols = 4
    private var armedSelectedCells = BooleanArray(0)
    private var armedRoiLeft = 0.25f
    private var armedRoiTop = 0.30f
    private var armedRoiRight = 0.75f
    private var armedRoiBottom = 0.65f
    private var analysisBitmap: Bitmap? = null
    private var refPixels: IntArray? = null
    private var curPixels: IntArray? = null
    private var bgLuma: FloatArray? = null
    private var refW = 0
    private var refH = 0
    private var refMeanL = 0f
    private var refRedCount = 0
    private var refRedCx = 0f
    private var refRedCy = 0f
    private var overThresholdStartMs = 0L

    // Alarm state
    @Volatile
    private var alarmActive = false
    private var alarmThread: Thread? = null
    private var prevAlarmVolume = -1
    private var prevInterruptionFilter = -1
    private var stopHoldTriggered = false

    private val stopHoldRunnable = Runnable {
        stopHoldTriggered = true
        stopAlarm()
        disarm(AppStrings.get().disarmManualStop)
    }

    private val analysisRunnable = object : Runnable {
        override fun run() {
            if (armed && !alarmActive) {
                if (armedGridMode) analyzeFrameGrid() else analyzeFrameTruck()
                mainHandler.postDelayed(this, ANALYSIS_INTERVAL_MS)
            }
        }
    }

    private val previewAiRunnable = object : Runnable {
        override fun run() {
            if (!armed && !alarmActive && gridMode && isAnyAiFilterEnabled()) {
                if (aiReady && !aiBusy && textureView.isAvailable) {
                    requestAiScan(
                        isArmedScan = false,
                        hotCells = null,
                        selCopy = overlayView.selectedCells.copyOf(),
                        rows = overlayView.gridRows,
                        cols = overlayView.gridCols
                    )
                }
                mainHandler.postDelayed(this, PREVIEW_AI_INTERVAL_MS)
            }
        }
    }

    private val surfaceListener = object : TextureView.SurfaceTextureListener {
        override fun onSurfaceTextureAvailable(surface: SurfaceTexture, width: Int, height: Int) {
            if (hasCameraPermission()) openCamera()
        }

        override fun onSurfaceTextureSizeChanged(surface: SurfaceTexture, width: Int, height: Int) {}

        override fun onSurfaceTextureDestroyed(surface: SurfaceTexture): Boolean = true

        override fun onSurfaceTextureUpdated(surface: SurfaceTexture) {}
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)

        prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
        loadPrefs()

        cameraManager = getSystemService(Context.CAMERA_SERVICE) as CameraManager
        sensorManager = getSystemService(Context.SENSOR_SERVICE) as SensorManager
        audioManager = getSystemService(Context.AUDIO_SERVICE) as AudioManager
        notificationManager = getSystemService(Context.NOTIFICATION_SERVICE) as NotificationManager

        motionSensor = sensorManager.getDefaultSensor(Sensor.TYPE_GYROSCOPE)
            ?: sensorManager.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)

        loadBackCameras()
        buildUi()
        initAiAsync()

        if (!hasCameraPermission()) {
            requestPermissions(arrayOf(Manifest.permission.CAMERA), REQ_CAMERA)
        }
    }

    private fun loadPrefs() {
        AppStrings.current = AppLang.fromCode(prefs.getString("lang", null))
            ?: AppStrings.detectSystemLanguage()
        gridMode = prefs.getBoolean("grid_mode", false)
        gridCols = prefs.getInt("grid_cols", 4).coerceIn(2, 12)
        gridRows = prefs.getInt("grid_rows", 6).coerceIn(2, 16)
        detectPerson = prefs.getBoolean("ai_person", false)
        detectVehicle = prefs.getBoolean("ai_vehicle", false)
        detectAnimal = prefs.getBoolean("ai_animal", false)
        aiMinConfidence = prefs.getFloat("ai_conf", 0.45f).coerceIn(0.25f, 0.85f)
        sensitivityThreshold = prefs.getFloat("sensitivity", 20f).coerceIn(5f, 60f)
        confirmMs = prefs.getLong("confirm_ms", 2000L).coerceIn(500L, 5000L)
        gyroThreshold = prefs.getFloat("gyro_thresh", 0.12f).coerceIn(0.02f, 0.40f)
    }

    private fun savePrefs() {
        prefs.edit()
            .putBoolean("grid_mode", gridMode)
            .putInt("grid_cols", gridCols)
            .putInt("grid_rows", gridRows)
            .putString("grid_mask", overlayView.exportSelectionString())
            .putBoolean("ai_person", detectPerson)
            .putBoolean("ai_vehicle", detectVehicle)
            .putBoolean("ai_animal", detectAnimal)
            .putFloat("ai_conf", aiMinConfidence)
            .putFloat("sensitivity", sensitivityThreshold)
            .putLong("confirm_ms", confirmMs)
            .putFloat("gyro_thresh", gyroThreshold)
            .apply()
    }

    private fun defaultCenterMask(rows: Int, cols: Int): BooleanArray {
        val arr = BooleanArray(rows * cols)
        val rStart = rows / 3
        val rEnd = ((rows * 2 - 1) / 3).coerceAtLeast(rStart)
        val cStart = cols / 4
        val cEnd = ((cols * 3 - 1) / 4).coerceAtLeast(cStart)
        var anySet = false
        for (r in rStart..rEnd) {
            for (c in cStart..cEnd) {
                arr[r * cols + c] = true
                anySet = true
            }
        }
        if (!anySet) arr[(rows / 2) * cols + (cols / 2)] = true
        return arr
    }

    private fun isAnyAiFilterEnabled(): Boolean =
        detectPerson || detectVehicle || detectAnimal

    private fun initAiAsync() {
        aiExecutor.execute {
            val err = objectDetector.initialize(applicationContext)
            mainHandler.post {
                if (isDestroyed || isFinishing) return@post
                if (err == null) {
                    aiReady = true
                    aiError = null
                    aiStatusText.text = AppStrings.get().aiReady
                    aiStatusText.setTextColor(Color.parseColor("#00E676"))
                    schedulePreviewAiIfNeeded()
                } else {
                    aiReady = false
                    aiError = err
                    aiStatusText.text = AppStrings.get().aiErrorFmt.format(err)
                    aiStatusText.setTextColor(Color.parseColor("#FF5252"))
                }
            }
        }
    }

    private fun buildUi() {
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#111111"))
        }

        previewArea = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
        }
        previewFrame = FrameLayout(this)
        textureView = TextureView(this).apply {
            surfaceTextureListener = surfaceListener
        }
        overlayView = OverlayView(this).apply {
            gridMode = this@MainActivity.gridMode
            val savedMask = prefs.getString("grid_mask", null)?.let { s ->
                if (s.length == gridRows * gridCols) BooleanArray(s.length) { s[it] == '1' } else null
            } ?: defaultCenterMask(gridRows, gridCols)
            setGridSize(gridRows, gridCols, savedMask, remapExisting = false)
            onGridChanged = {
                savePrefs()
                if (!armed) {
                    val selCount = selectedCells.count { it }
                    statusText.text = AppStrings.get().statusGridSelectedFmt.format(gridCols, gridRows, selCount)
                }
            }
        }
        previewFrame.addView(
            textureView,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        )
        previewFrame.addView(
            overlayView,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT
            )
        )
        previewArea.addView(
            previewFrame,
            FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.MATCH_PARENT,
                Gravity.CENTER
            )
        )
        root.addView(
            previewArea,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1.40f)
        )

        statusText = TextView(this).apply {
            setTextColor(Color.WHITE)
            setBackgroundColor(Color.parseColor("#1F1F1F"))
            textSize = 12f
            maxLines = 2
            setPadding(dp(12), dp(6), dp(12), dp(6))
            text = if (gridMode) {
                AppStrings.get().statusGridReadyFmt.format(gridCols, gridRows)
            } else {
                AppStrings.get().statusTruckReady
            }
        }
        root.addView(
            statusText,
            LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            )
        )

        val scroll = ScrollView(this)
        val controls = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dp(12), dp(8), dp(12), dp(12))
        }

        btnStopAlarm = Button(this).apply {
            text = AppStrings.get().btnStopAlarm
            setTextColor(Color.WHITE)
            setBackgroundColor(Color.parseColor("#D50000"))
            textSize = 15f
            visibility = View.GONE
            setOnTouchListener { v, event ->
                when (event.action) {
                    MotionEvent.ACTION_DOWN -> {
                        stopHoldTriggered = false
                        text = AppStrings.get().btnStopHold
                        mainHandler.postDelayed(stopHoldRunnable, 1000L)
                        true
                    }
                    MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                        mainHandler.removeCallbacks(stopHoldRunnable)
                        if (!stopHoldTriggered) {
                            text = AppStrings.get().btnStopAlarm
                        }
                        v.performClick()
                        true
                    }
                    else -> false
                }
            }
        }
        controls.addView(
            btnStopAlarm,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(64)).apply {
                bottomMargin = dp(8)
            }
        )

        val btnRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        btnArm = Button(this).apply {
            text = AppStrings.get().btnArm
            setTextColor(Color.BLACK)
            setBackgroundColor(Color.parseColor("#00E676"))
            setOnClickListener {
                if (armed) disarm(AppStrings.get().disarmUser) else arm()
            }
        }
        btnDnd = Button(this).apply {
            textSize = 12f
            maxLines = 2
            minHeight = dp(48)
            setPadding(dp(8), dp(6), dp(8), dp(6))
            setOnClickListener {
                try {
                    startActivity(Intent(Settings.ACTION_NOTIFICATION_POLICY_ACCESS_SETTINGS))
                } catch (_: Exception) {
                }
            }
        }
        btnRow.addView(btnArm, LinearLayout.LayoutParams(0, dp(50), 1.6f).apply { marginEnd = dp(6) })
        btnRow.addView(btnDnd, LinearLayout.LayoutParams(0, dp(50), 1f))
        controls.addView(btnRow)

        val zoomRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(6), 0, dp(2))
        }
        val presets = listOf("0.6x" to 0.6f, "1x" to 1.0f, "3x" to 3.0f, "5x" to 5.0f)
        presets.forEachIndexed { idx, (label, ratio) ->
            val btn = Button(this).apply {
                text = label
                textSize = 13f
                setPadding(0, 0, 0, 0)
                setOnClickListener { switchPreset(label, ratio) }
            }
            zoomButtons[label] = btn
            zoomRow.addView(
                btn,
                LinearLayout.LayoutParams(0, dp(42), 1f).apply {
                    if (idx < presets.lastIndex) marginEnd = dp(6)
                }
            )
        }
        controls.addView(zoomRow)
        updateZoomButtonStyles()

        // Mode switch: Camion vs Mișcare (grilă)
        val modeRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(8), 0, dp(4))
        }
        labelModeTruck = TextView(this).apply {
            text = AppStrings.get().modeTruck
            textSize = 13f
            gravity = Gravity.END
        }
        switchGridMode = Switch(this).apply {
            isChecked = gridMode
            setPadding(dp(10), 0, dp(10), 0)
            setOnCheckedChangeListener { _, isChecked ->
                val s = AppStrings.get()
                if (armed) disarm(s.disarmModeChanged)
                gridMode = isChecked
                overlayView.gridMode = gridMode
                overlayView.detections = emptyList()
                overlayView.invalidate()
                updateModeUi()
                savePrefs()
                schedulePreviewAiIfNeeded()
                statusText.text = if (gridMode) {
                    val cnt = overlayView.selectedCells.count { it }
                    s.statusGridModeSelectedFmt.format(gridCols, gridRows, cnt)
                } else {
                    s.statusTruckMode
                }
            }
        }
        labelModeGrid = TextView(this).apply {
            text = AppStrings.get().modeGrid
            textSize = 13f
            gravity = Gravity.START
        }
        modeRow.addView(labelModeTruck, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f))
        modeRow.addView(switchGridMode, LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, LinearLayout.LayoutParams.WRAP_CONTENT))
        modeRow.addView(labelModeGrid, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1.25f))
        controls.addView(modeRow)

        nightRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(2), 0, dp(2))
        }
        switchNight = Switch(this).apply {
            text = AppStrings.get().switchNight
            setTextColor(Color.WHITE)
            setOnCheckedChangeListener { _, _ ->
                if (armed) disarm(AppStrings.get().disarmNightChanged)
            }
        }
        nightRow.addView(switchNight, LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT))
        controls.addView(nightRow)

        switchDim = Switch(this).apply {
            text = AppStrings.get().switchDim
            setTextColor(Color.WHITE)
            isChecked = true
            setPadding(0, dp(2), 0, dp(6))
        }
        controls.addView(switchDim)

        // Grid + AI controls (shown in Regim Mișcare)
        gridControlsContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#1A1A1A"))
            setPadding(dp(8), dp(8), dp(8), dp(8))
        }

        labelCols = TextView(this).apply {
            setTextColor(Color.LTGRAY)
            textSize = 12f
            text = AppStrings.get().gridColsFmt.format(gridCols)
        }
        seekCols = SeekBar(this).apply {
            max = 10 // 2..12
            progress = gridCols - 2
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                    val cols = progress + 2
                    gridCols = cols
                    labelCols.text = AppStrings.get().gridColsFmt.format(cols)
                    overlayView.setGridSize(gridRows, gridCols, remapExisting = true)
                }
                override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                override fun onStopTrackingTouch(seekBar: SeekBar?) {
                    savePrefs()
                }
            })
        }
        gridControlsContainer.addView(labelCols)
        gridControlsContainer.addView(seekCols)

        labelRows = TextView(this).apply {
            setTextColor(Color.LTGRAY)
            textSize = 12f
            text = AppStrings.get().gridRowsFmt.format(gridRows)
        }
        seekRows = SeekBar(this).apply {
            max = 14 // 2..16
            progress = gridRows - 2
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                    val rows = progress + 2
                    gridRows = rows
                    labelRows.text = AppStrings.get().gridRowsFmt.format(rows)
                    overlayView.setGridSize(gridRows, gridCols, remapExisting = true)
                }
                override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                override fun onStopTrackingTouch(seekBar: SeekBar?) {
                    savePrefs()
                }
            })
        }
        gridControlsContainer.addView(labelRows)
        gridControlsContainer.addView(seekRows)

        val gridBtnRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(4), 0, dp(6))
        }
        btnSelectAll = Button(this).apply {
            text = AppStrings.get().selectAll
            textSize = 12f
            setBackgroundColor(Color.parseColor("#2E2E2E"))
            setTextColor(Color.WHITE)
            setOnClickListener { overlayView.selectAllCells(true) }
        }
        btnClearAll = Button(this).apply {
            text = AppStrings.get().clearAll
            textSize = 12f
            setBackgroundColor(Color.parseColor("#2E2E2E"))
            setTextColor(Color.WHITE)
            setOnClickListener { overlayView.selectAllCells(false) }
        }
        gridBtnRow.addView(btnSelectAll, LinearLayout.LayoutParams(0, dp(40), 1f).apply { marginEnd = dp(6) })
        gridBtnRow.addView(btnClearAll, LinearLayout.LayoutParams(0, dp(40), 1f))
        gridControlsContainer.addView(gridBtnRow)

        aiStatusText = TextView(this).apply {
            text = AppStrings.get().aiLoading
            setTextColor(Color.parseColor("#FFAB00"))
            textSize = 12f
            setPadding(0, dp(2), 0, dp(2))
        }
        gridControlsContainer.addView(aiStatusText)

        val tint = ColorStateList.valueOf(Color.parseColor("#00E676"))
        val aiCheckRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
        }
        cbPerson = CheckBox(this).apply {
            text = AppStrings.get().catPerson
            textSize = 12f
            setTextColor(Color.WHITE)
            buttonTintList = tint
            isChecked = detectPerson
            setOnCheckedChangeListener { _, checked ->
                detectPerson = checked
                savePrefs()
                if (!checked && !isAnyAiFilterEnabled()) {
                    overlayView.detections = emptyList()
                    overlayView.invalidate()
                }
                schedulePreviewAiIfNeeded()
            }
        }
        cbVehicle = CheckBox(this).apply {
            text = AppStrings.get().cbVehicle
            textSize = 12f
            setTextColor(Color.WHITE)
            buttonTintList = tint
            isChecked = detectVehicle
            setOnCheckedChangeListener { _, checked ->
                detectVehicle = checked
                savePrefs()
                if (!checked && !isAnyAiFilterEnabled()) {
                    overlayView.detections = emptyList()
                    overlayView.invalidate()
                }
                schedulePreviewAiIfNeeded()
            }
        }
        cbAnimal = CheckBox(this).apply {
            text = AppStrings.get().catAnimal
            textSize = 12f
            setTextColor(Color.WHITE)
            buttonTintList = tint
            isChecked = detectAnimal
            setOnCheckedChangeListener { _, checked ->
                detectAnimal = checked
                savePrefs()
                if (!checked && !isAnyAiFilterEnabled()) {
                    overlayView.detections = emptyList()
                    overlayView.invalidate()
                }
                schedulePreviewAiIfNeeded()
            }
        }
        aiCheckRow.addView(cbPerson, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f))
        aiCheckRow.addView(cbVehicle, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f))
        aiCheckRow.addView(cbAnimal, LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f))
        gridControlsContainer.addView(aiCheckRow)

        aiHint = TextView(this).apply {
            text = AppStrings.get().aiHint
            setTextColor(Color.parseColor("#9E9E9E"))
            textSize = 11f
            setPadding(0, 0, 0, dp(4))
        }
        gridControlsContainer.addView(aiHint)

        val confPct = (aiMinConfidence * 100f).toInt()
        labelAiConf = TextView(this).apply {
            setTextColor(Color.LTGRAY)
            textSize = 12f
            text = AppStrings.get().aiConfFmt.format(confPct)
        }
        seekAiConf = SeekBar(this).apply {
            max = 12 // 25..85%, step 5%
            progress = ((confPct - 25) / 5).coerceIn(0, 12)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                    val pct = 25 + progress * 5
                    aiMinConfidence = pct / 100f
                    labelAiConf.text = AppStrings.get().aiConfFmt.format(pct)
                }
                override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                override fun onStopTrackingTouch(seekBar: SeekBar?) {
                    savePrefs()
                }
            })
        }
        gridControlsContainer.addView(labelAiConf)
        gridControlsContainer.addView(seekAiConf)

        controls.addView(
            gridControlsContainer,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, LinearLayout.LayoutParams.WRAP_CONTENT).apply {
                bottomMargin = dp(6)
            }
        )

        labelSensitivity = TextView(this).apply {
            setTextColor(Color.LTGRAY)
            textSize = 12f
            text = AppStrings.get().sensitivityFmt.format(sensitivityThreshold.toInt())
        }
        val seekSensitivity = SeekBar(this).apply {
            max = 55 // 5..60%
            progress = (sensitivityThreshold.toInt() - 5).coerceIn(0, 55)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                    sensitivityThreshold = (progress + 5).toFloat()
                    overlayView.activeMotionThreshold = sensitivityThreshold
                    labelSensitivity.text = AppStrings.get().sensitivityFmt.format(sensitivityThreshold.toInt())
                }
                override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                override fun onStopTrackingTouch(seekBar: SeekBar?) {
                    savePrefs()
                }
            })
        }
        controls.addView(labelSensitivity)
        controls.addView(seekSensitivity)

        labelDebounce = TextView(this).apply {
            setTextColor(Color.LTGRAY)
            textSize = 12f
            text = AppStrings.get().confirmFmt.format(confirmMs / 1000f)
        }
        val seekDebounce = SeekBar(this).apply {
            max = 9 // 0.5..5.0 s
            progress = ((confirmMs / 500L).toInt() - 1).coerceIn(0, 9)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                    val sec = (progress + 1) * 0.5f
                    confirmMs = (sec * 1000f).toLong()
                    labelDebounce.text = AppStrings.get().confirmFmt.format(sec)
                }
                override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                override fun onStopTrackingTouch(seekBar: SeekBar?) {
                    savePrefs()
                }
            })
        }
        controls.addView(labelDebounce)
        controls.addView(seekDebounce)

        labelGyro = TextView(this).apply {
            setTextColor(Color.LTGRAY)
            textSize = 12f
            text = AppStrings.get().gyroFmt.format(gyroThreshold)
        }
        val seekGyro = SeekBar(this).apply {
            max = 19 // 0.02..0.40 rad/s
            progress = ((gyroThreshold / 0.02f).toInt() - 1).coerceIn(0, 19)
            setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(seekBar: SeekBar?, progress: Int, fromUser: Boolean) {
                    gyroThreshold = (progress + 1) * 0.02f
                    labelGyro.text = AppStrings.get().gyroFmt.format(gyroThreshold)
                }
                override fun onStartTrackingTouch(seekBar: SeekBar?) {}
                override fun onStopTrackingTouch(seekBar: SeekBar?) {
                    savePrefs()
                }
            })
        }
        controls.addView(labelGyro)
        controls.addView(seekGyro)

        btnLanguage = Button(this).apply {
            textSize = 12f
            setBackgroundColor(Color.parseColor("#2E2E2E"))
            setTextColor(Color.WHITE)
            text = AppStrings.get().btnLanguageFmt.format(AppStrings.current.nativeName)
            setOnClickListener { showLanguageDialog() }
        }
        controls.addView(
            btnLanguage,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, dp(42)).apply {
                topMargin = dp(8)
            }
        )

        scroll.addView(controls)
        root.addView(
            scroll,
            LinearLayout.LayoutParams(LinearLayout.LayoutParams.MATCH_PARENT, 0, 1.0f)
        )

        setContentView(root)
        updateModeUi()
        updateDndButton()
    }

    private fun showLanguageDialog() {
        val langs = AppLang.entries.toTypedArray()
        val names = langs.map { it.nativeName }.toTypedArray()
        val checkedIdx = langs.indexOf(AppStrings.current).coerceAtLeast(0)
        AlertDialog.Builder(this)
            .setTitle(AppStrings.get().langDialogTitle)
            .setSingleChoiceItems(names, checkedIdx) { dialog, which ->
                val chosen = langs[which]
                if (chosen != AppStrings.current) {
                    AppStrings.current = chosen
                    prefs.edit().putString("lang", chosen.code).apply()
                    applyLanguage()
                }
                dialog.dismiss()
            }
            .show()
    }

    private fun applyLanguage() {
        val s = AppStrings.get()
        btnLanguage.text = s.btnLanguageFmt.format(AppStrings.current.nativeName)
        if (!stopHoldTriggered) {
            btnStopAlarm.text = s.btnStopAlarm
        }
        btnArm.text = if (armed) s.btnDisarm else s.btnArm
        updateDndButton()
        labelModeTruck.text = s.modeTruck
        labelModeGrid.text = s.modeGrid
        switchNight.text = s.switchNight
        switchDim.text = s.switchDim
        labelCols.text = s.gridColsFmt.format(gridCols)
        labelRows.text = s.gridRowsFmt.format(gridRows)
        btnSelectAll.text = s.selectAll
        btnClearAll.text = s.clearAll
        val err = aiError
        aiStatusText.text = when {
            aiReady -> s.aiReady
            err != null -> s.aiErrorFmt.format(err)
            else -> s.aiLoading
        }
        cbPerson.text = s.catPerson
        cbVehicle.text = s.cbVehicle
        cbAnimal.text = s.catAnimal
        aiHint.text = s.aiHint
        labelAiConf.text = s.aiConfFmt.format((aiMinConfidence * 100f).toInt())
        labelSensitivity.text = s.sensitivityFmt.format(sensitivityThreshold.toInt())
        labelDebounce.text = s.confirmFmt.format(confirmMs / 1000f)
        labelGyro.text = s.gyroFmt.format(gyroThreshold)
        if (!armed && !alarmActive) {
            statusText.text = if (gridMode) {
                val cnt = overlayView.selectedCells.count { it }
                s.statusGridModeSelectedFmt.format(gridCols, gridRows, cnt)
            } else {
                s.statusTruckMode
            }
        }
        overlayView.invalidate()
    }

    private fun updateModeUi() {
        if (gridMode) {
            labelModeTruck.setTextColor(Color.parseColor("#888888"))
            labelModeGrid.setTextColor(Color.parseColor("#00E676"))
            nightRow.visibility = View.GONE
            gridControlsContainer.visibility = View.VISIBLE
        } else {
            labelModeTruck.setTextColor(Color.parseColor("#00E676"))
            labelModeGrid.setTextColor(Color.parseColor("#888888"))
            nightRow.visibility = View.VISIBLE
            gridControlsContainer.visibility = View.GONE
        }
    }

    private fun setControlsLocked(locked: Boolean) {
        val enabled = !locked
        switchGridMode.isEnabled = enabled
        switchNight.isEnabled = enabled
        seekCols.isEnabled = enabled
        seekRows.isEnabled = enabled
        btnSelectAll.isEnabled = enabled
        btnClearAll.isEnabled = enabled
        cbPerson.isEnabled = enabled
        cbVehicle.isEnabled = enabled
        cbAnimal.isEnabled = enabled
    }

    private fun schedulePreviewAiIfNeeded() {
        mainHandler.removeCallbacks(previewAiRunnable)
        if (!armed && !alarmActive && gridMode && isAnyAiFilterEnabled() && aiReady) {
            mainHandler.post(previewAiRunnable)
        }
    }

    override fun onResume() {
        super.onResume()
        updateDndButton()
        startCameraThread()
        motionSensor?.let {
            sensorManager.registerListener(this, it, SensorManager.SENSOR_DELAY_UI)
        }
        if (hasCameraPermission() && textureView.isAvailable) {
            openCamera()
        }
        schedulePreviewAiIfNeeded()
    }

    override fun onPause() {
        mainHandler.removeCallbacks(analysisRunnable)
        mainHandler.removeCallbacks(previewAiRunnable)
        if (!alarmActive && armed) {
            disarm(AppStrings.get().disarmBackground)
        }
        closeCamera()
        stopCameraThread()
        sensorManager.unregisterListener(this)
        super.onPause()
    }

    override fun onDestroy() {
        mainHandler.removeCallbacks(analysisRunnable)
        mainHandler.removeCallbacks(previewAiRunnable)
        stopAlarm()
        try {
            aiExecutor.execute {
                objectDetector.close()
                aiBitmap?.recycle()
                aiBitmap = null
            }
        } catch (_: Exception) {
        }
        aiExecutor.shutdown()
        analysisBitmap?.recycle()
        analysisBitmap = null
        super.onDestroy()
    }

    override fun onRequestPermissionsResult(
        requestCode: Int,
        permissions: Array<out String>,
        grantResults: IntArray
    ) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (requestCode == REQ_CAMERA &&
            grantResults.isNotEmpty() &&
            grantResults[0] == PackageManager.PERMISSION_GRANTED
        ) {
            if (textureView.isAvailable) openCamera()
        } else {
            statusText.text = AppStrings.get().camPermDenied
        }
    }

    private fun hasCameraPermission(): Boolean =
        checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED

    private fun updateDndButton() {
        val s = AppStrings.get()
        btnDnd.text = if (notificationManager.isNotificationPolicyAccessGranted) s.dndOk else s.dndAllow
    }

    private fun updateZoomButtonStyles() {
        for ((label, btn) in zoomButtons) {
            if (label == selectedPresetLabel) {
                btn.setBackgroundColor(Color.parseColor("#00E676"))
                btn.setTextColor(Color.BLACK)
            } else {
                btn.setBackgroundColor(Color.parseColor("#333333"))
                btn.setTextColor(Color.WHITE)
            }
        }
    }

    private fun loadBackCameras() {
        backCameras.clear()
        try {
            for (id in cameraManager.cameraIdList) {
                val chars = cameraManager.getCameraCharacteristics(id)
                if (chars.get(CameraCharacteristics.LENS_FACING) != CameraCharacteristics.LENS_FACING_BACK) {
                    continue
                }
                val sensorSize = chars.get(CameraCharacteristics.SENSOR_INFO_PHYSICAL_SIZE)
                val focals = chars.get(CameraCharacteristics.LENS_INFO_AVAILABLE_FOCAL_LENGTHS)
                val normFocal = if (sensorSize != null && sensorSize.width > 0f && focals != null && focals.isNotEmpty()) {
                    focals[0] / sensorSize.width
                } else {
                    0f
                }
                val zoomRange = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                    chars.get(CameraCharacteristics.CONTROL_ZOOM_RATIO_RANGE)
                } else {
                    null
                }
                val maxDigital = (chars.get(CameraCharacteristics.SCALER_AVAILABLE_MAX_DIGITAL_ZOOM) ?: 1.0f)
                    .coerceAtLeast(1.0f)
                val physIds = chars.physicalCameraIds.toSet()
                backCameras.add(CamInfo(id, normFocal, zoomRange, maxDigital, physIds))
            }
        } catch (_: CameraAccessException) {
        }

        val withFocal = backCameras.filter { it.normFocal > 0f }
        wideCam = when {
            withFocal.size == 2 -> withFocal.maxByOrNull { it.normFocal }
            withFocal.size >= 3 -> withFocal.minByOrNull { abs(it.normFocal - 0.64f) }
            withFocal.size == 1 -> withFocal.first()
            else -> backCameras.firstOrNull { it.id == "0" } ?: backCameras.firstOrNull()
        }
        val wf = wideCam?.normFocal ?: 0f
        ultrawideCam = if (wf > 0f) {
            withFocal.filter { it.id != wideCam?.id && it.normFocal < wf * 0.85f }
                .minByOrNull { it.normFocal }
        } else {
            backCameras.firstOrNull { it.id != wideCam?.id }
        }
        activeCamId = wideCam?.id ?: backCameras.firstOrNull()?.id
    }

    private fun findDedicatedCamera(targetRatio: Float): CamInfo? {
        val wf = wideCam?.normFocal ?: 0f
        if (wf <= 0f) return null
        val range = if (targetRatio < 4f) 2.2f..3.8f else 4.0f..6.5f
        return backCameras
            .filter { it.id != wideCam?.id && it.normFocal > 0f && (it.normFocal / wf) in range }
            .minByOrNull { abs((it.normFocal / wf) - targetRatio) }
    }

    private fun switchPreset(label: String, ratio: Float) {
        if (backCameras.isEmpty()) return
        if (armed) disarm(AppStrings.get().disarmZoomChanged)
        selectedPresetLabel = label
        updateZoomButtonStyles()

        val targetPair: Pair<CamInfo, Float> = when (label) {
            "0.6x" -> {
                val wc = wideCam
                val uw = ultrawideCam
                if (wc?.zoomRange != null && wc.zoomRange.lower <= 0.65f) {
                    wc to 0.6f
                } else if (uw != null) {
                    uw to 1.0f
                } else {
                    (wc ?: backCameras.first()) to 0.6f
                }
            }
            "1x" -> (wideCam ?: backCameras.first()) to 1.0f
            else -> {
                val dedicated = findDedicatedCamera(ratio)
                if (dedicated != null) {
                    dedicated to 1.0f
                } else {
                    (wideCam ?: backCameras.first()) to ratio
                }
            }
        }

        val targetCam = targetPair.first
        currentZoomRatio = targetPair.second

        if (targetCam.id == activeCamId && cameraDevice != null && captureSession != null) {
            updateRepeatingZoom()
        } else {
            activeCamId = targetCam.id
            closeCamera()
            if (hasCameraPermission() && textureView.isAvailable) {
                openCamera()
            }
        }
    }

    private fun applyZoomToBuilder(
        builder: CaptureRequest.Builder,
        targetRatio: Float,
        chars: CameraCharacteristics
    ): Float {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            val range = chars.get(CameraCharacteristics.CONTROL_ZOOM_RATIO_RANGE)
            if (range != null) {
                val clamped = targetRatio.coerceIn(range.lower, range.upper)
                builder.set(CaptureRequest.CONTROL_ZOOM_RATIO, clamped)
                return clamped
            }
        }
        val activeArray = chars.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE) ?: return 1.0f
        val maxDigital = (chars.get(CameraCharacteristics.SCALER_AVAILABLE_MAX_DIGITAL_ZOOM) ?: 1.0f)
            .coerceAtLeast(1.0f)
        val clamped = targetRatio.coerceIn(1.0f, maxDigital)
        val cropW = (activeArray.width() / clamped).toInt().coerceAtLeast(1)
        val cropH = (activeArray.height() / clamped).toInt().coerceAtLeast(1)
        val left = activeArray.left + (activeArray.width() - cropW) / 2
        val top = activeArray.top + (activeArray.height() - cropH) / 2
        builder.set(CaptureRequest.SCALER_CROP_REGION, Rect(left, top, left + cropW, top + cropH))
        return clamped
    }

    private fun buildCamStatus(applied: Float, chars: CameraCharacteristics): String {
        val camId = activeCamId ?: "?"
        val rangeText = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            chars.get(CameraCharacteristics.CONTROL_ZOOM_RATIO_RANGE)
                ?.let { "%.1f-%.1fx".format(it.lower, it.upper) }
        } else {
            null
        } ?: "1.0-%.1fx".format((chars.get(CameraCharacteristics.SCALER_AVAILABLE_MAX_DIGITAL_ZOOM) ?: 1f))
        val phys = chars.physicalCameraIds
        val physText = if (phys.isEmpty()) "-" else phys.sorted().joinToString(",")
        return "Cam $camId | Zoom %.1fx (lim %s) | phys: %s".format(applied, rangeText, physText)
    }

    private fun updateRepeatingZoom() {
        val session = captureSession ?: return
        val builder = previewRequestBuilder ?: return
        val chars = activeCharacteristics ?: return
        val handler = cameraHandler ?: return
        val applied = applyZoomToBuilder(builder, currentZoomRatio, chars)
        try {
            session.setRepeatingRequest(builder.build(), null, handler)
            if (!armed && !alarmActive) {
                statusText.text = buildCamStatus(applied, chars)
            }
        } catch (_: CameraAccessException) {
        } catch (_: IllegalStateException) {
        }
    }

    private fun startCameraThread() {
        if (cameraThread != null) return
        cameraThread = HandlerThread("CameraThread").apply { start() }
        cameraHandler = Handler(cameraThread!!.looper)
    }

    private fun stopCameraThread() {
        cameraThread?.quitSafely()
        try {
            cameraThread?.join(500)
        } catch (_: InterruptedException) {
        }
        cameraThread = null
        cameraHandler = null
    }

    private fun openCamera() {
        if (!hasCameraPermission() || backCameras.isEmpty()) return
        if (cameraDevice != null) return
        val camId = activeCamId ?: wideCam?.id ?: backCameras.first().id
        activeCamId = camId
        try {
            val chars = cameraManager.getCameraCharacteristics(camId)
            activeCharacteristics = chars
            sensorOrientation = chars.get(CameraCharacteristics.SENSOR_ORIENTATION) ?: 90
            val map = chars.get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP)
            val sizes = map?.getOutputSizes(SurfaceTexture::class.java) ?: emptyArray()
            previewSize = choosePreviewSize(sizes)
            updatePreviewBounds()

            cameraManager.openCamera(camId, object : CameraDevice.StateCallback() {
                override fun onOpened(camera: CameraDevice) {
                    cameraDevice = camera
                    createPreviewSession(camera)
                }

                override fun onDisconnected(camera: CameraDevice) {
                    camera.close()
                    if (cameraDevice === camera) cameraDevice = null
                }

                override fun onError(camera: CameraDevice, error: Int) {
                    camera.close()
                    if (cameraDevice === camera) cameraDevice = null
                    runOnUiThread {
                        statusText.text = AppStrings.get().camErrorFmt.format(error)
                    }
                }
            }, cameraHandler)
        } catch (e: SecurityException) {
            statusText.text = AppStrings.get().camPermMissing
        } catch (e: CameraAccessException) {
            statusText.text = AppStrings.get().camUnavailable
        }
    }

    private fun choosePreviewSize(sizes: Array<Size>): Size {
        if (sizes.isEmpty()) return Size(1280, 720)
        val filtered = sizes.filter { it.width in 640..1280 && it.height <= 960 }
        return filtered.maxByOrNull { it.width * it.height } ?: sizes.minByOrNull { it.width * it.height }!!
    }

    private fun updatePreviewBounds() {
        previewArea.post {
            val areaW = previewArea.width
            val areaH = previewArea.height
            if (areaW <= 0 || areaH <= 0) return@post

            val displayRatio = if (sensorOrientation == 90 || sensorOrientation == 270) {
                previewSize.height.toFloat() / previewSize.width.toFloat()
            } else {
                previewSize.width.toFloat() / previewSize.height.toFloat()
            }

            val targetW: Int
            val targetH: Int
            if (areaW.toFloat() / areaH.toFloat() > displayRatio) {
                targetH = areaH
                targetW = (areaH * displayRatio).toInt()
            } else {
                targetW = areaW
                targetH = (areaW / displayRatio).toInt()
            }

            previewFrame.layoutParams = FrameLayout.LayoutParams(targetW, targetH, Gravity.CENTER)
        }
    }

    private fun createPreviewSession(device: CameraDevice) {
        val st = textureView.surfaceTexture ?: return
        st.setDefaultBufferSize(previewSize.width, previewSize.height)
        val surface = Surface(st)
        val chars = activeCharacteristics ?: try {
            cameraManager.getCameraCharacteristics(device.id)
        } catch (_: CameraAccessException) {
            return
        }
        try {
            val requestBuilder = device.createCaptureRequest(CameraDevice.TEMPLATE_PREVIEW)
            requestBuilder.addTarget(surface)
            val applied = applyZoomToBuilder(requestBuilder, currentZoomRatio, chars)

            val outputConfig = OutputConfiguration(surface)
            val sessionConfig = SessionConfiguration(
                SessionConfiguration.SESSION_REGULAR,
                listOf(outputConfig),
                mainExecutor,
                object : CameraCaptureSession.StateCallback() {
                    override fun onConfigured(session: CameraCaptureSession) {
                        if (cameraDevice !== device) return
                        captureSession = session
                        previewRequestBuilder = requestBuilder
                        try {
                            session.setRepeatingRequest(requestBuilder.build(), null, cameraHandler)
                            if (!armed && !alarmActive) {
                                statusText.text = buildCamStatus(applied, chars)
                            }
                        } catch (_: CameraAccessException) {
                        } catch (_: IllegalStateException) {
                        }
                    }

                    override fun onConfigureFailed(session: CameraCaptureSession) {
                        statusText.text = AppStrings.get().camPreviewFailed
                    }
                }
            )
            device.createCaptureSession(sessionConfig)
        } catch (_: CameraAccessException) {
        } catch (_: IllegalStateException) {
        }
    }

    private fun closeCamera() {
        previewRequestBuilder = null
        try {
            captureSession?.close()
        } catch (_: Exception) {
        }
        captureSession = null
        try {
            cameraDevice?.close()
        } catch (_: Exception) {
        }
        cameraDevice = null
        activeCharacteristics = null
    }

    override fun onSensorChanged(event: SensorEvent) {
        if (event.sensor.type == Sensor.TYPE_GYROSCOPE) {
            val mag = sqrt(
                event.values[0] * event.values[0] +
                    event.values[1] * event.values[1] +
                    event.values[2] * event.values[2]
            )
            if (mag > gyroThreshold) {
                lastShakeTimeMs = SystemClock.elapsedRealtime()
            }
        } else if (event.sensor.type == Sensor.TYPE_ACCELEROMETER) {
            val mag = sqrt(
                event.values[0] * event.values[0] +
                    event.values[1] * event.values[1] +
                    event.values[2] * event.values[2]
            )
            if (prevAccelMag >= 0f && abs(mag - prevAccelMag) > gyroThreshold * 4f) {
                lastShakeTimeMs = SystemClock.elapsedRealtime()
            }
            prevAccelMag = mag
        }
    }

    override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) {}

    private fun isCabinShaking(): Boolean =
        (SystemClock.elapsedRealtime() - lastShakeTimeMs) < SHAKE_COOLDOWN_MS

    private fun ensureAnalysisBitmap(): Bitmap? {
        val tw = textureView.width
        val th = textureView.height
        if (tw <= 0 || th <= 0) return null
        val aw = ANALYSIS_WIDTH
        val ah = ((th.toFloat() / tw.toFloat()) * aw).toInt().coerceIn(80, 320)
        if (analysisBitmap == null || refW != aw || refH != ah) {
            analysisBitmap?.recycle()
            analysisBitmap = Bitmap.createBitmap(aw, ah, Bitmap.Config.ARGB_8888)
            refPixels = IntArray(aw * ah)
            curPixels = IntArray(aw * ah)
            bgLuma = FloatArray(aw * ah)
            refW = aw
            refH = ah
        }
        return analysisBitmap
    }

    private fun ensureAiBitmap(): Bitmap {
        val existing = aiBitmap
        if (existing != null && !existing.isRecycled) return existing
        return Bitmap.createBitmap(AI_INPUT_SIZE, AI_INPUT_SIZE, Bitmap.Config.ARGB_8888).also {
            aiBitmap = it
        }
    }

    private fun boxIntersectsCellMask(
        det: Detection,
        rows: Int,
        cols: Int,
        mask: BooleanArray
    ): Boolean {
        if (mask.size != rows * cols) return false
        for (r in 0 until rows) {
            val cTop = r.toFloat() / rows
            val cBottom = (r + 1).toFloat() / rows
            if (det.bottom <= cTop || det.top >= cBottom) continue
            for (c in 0 until cols) {
                val idx = r * cols + c
                if (!mask[idx]) continue
                val cLeft = c.toFloat() / cols
                val cRight = (c + 1).toFloat() / cols
                if (det.right > cLeft && det.left < cRight) return true
            }
        }
        return false
    }

    private fun requestAiScan(
        isArmedScan: Boolean,
        hotCells: BooleanArray?,
        selCopy: BooleanArray,
        rows: Int,
        cols: Int
    ) {
        if (aiBusy || !aiReady) return
        val bmp = ensureAiBitmap()
        if (textureView.getBitmap(bmp) == null) return
        aiBusy = true

        val minConf = aiMinConfidence
        val wantPerson = detectPerson
        val wantVehicle = detectVehicle
        val wantAnimal = detectAnimal

        aiExecutor.execute {
            val raw = try {
                objectDetector.detect(bmp, minConf)
            } catch (_: Exception) {
                emptyList()
            } finally {
                aiBusy = false
            }

            val filtered = raw.filter {
                when (it.category) {
                    TargetCategory.PERSON -> wantPerson
                    TargetCategory.VEHICLE -> wantVehicle
                    TargetCategory.ANIMAL -> wantAnimal
                }
            }

            val annotated = filtered.map { det ->
                val hitMask = if (isArmedScan && hotCells != null) hotCells else selCopy
                val matched = boxIntersectsCellMask(det, rows, cols, hitMask)
                det.copy(matched = matched)
            }
            val bestMatch = annotated.firstOrNull { it.matched }

            mainHandler.post {
                if (isDestroyed || isFinishing) return@post
                if (!gridMode || (isArmedScan && (!armed || alarmActive))) return@post
                if (!isArmedScan && (armed || alarmActive)) return@post

                val now = SystemClock.elapsedRealtime()
                overlayView.detections = annotated
                lastAiBoxTimeMs = now
                overlayView.invalidate()

                if (isArmedScan && bestMatch != null) {
                    lastAiMatchTimeMs = now
                    lastAiMatchSummary = "${AppStrings.categoryName(bestMatch.category)} ${(bestMatch.confidence * 100).toInt()}%"
                }
            }
        }
    }

    private fun arm() {
        val s = AppStrings.get()
        val bmp = ensureAnalysisBitmap() ?: run {
            statusText.text = s.camNotReady
            return
        }
        if (textureView.getBitmap(bmp) == null) {
            statusText.text = s.camRefFailed
            return
        }

        val pixels = refPixels ?: return
        bmp.getPixels(pixels, 0, refW, 0, 0, refW, refH)

        if (gridMode) {
            val selCopy = overlayView.selectedCells.copyOf()
            if (!selCopy.any { it }) {
                statusText.text = s.gridSelectOne
                return
            }
            if (isAnyAiFilterEnabled() && !aiReady) {
                statusText.text = s.aiNotReadyFmt.format(aiError ?: s.aiLoadingShort)
                return
            }

            armedGridMode = true
            armedGridRows = overlayView.gridRows
            armedGridCols = overlayView.gridCols
            armedSelectedCells = selCopy

            val bg = bgLuma ?: FloatArray(refW * refH).also { bgLuma = it }
            for (i in 0 until refW * refH) {
                bg[i] = luminance(pixels[i])
            }
            overlayView.cellScores.fill(0f)
            overlayView.activeMotionThreshold = sensitivityThreshold
        } else {
            armedGridMode = false
            armedRoiLeft = overlayView.roiLeft
            armedRoiTop = overlayView.roiTop
            armedRoiRight = overlayView.roiRight
            armedRoiBottom = overlayView.roiBottom

            val x0 = (armedRoiLeft * refW).toInt().coerceIn(0, refW - 1)
            val y0 = (armedRoiTop * refH).toInt().coerceIn(0, refH - 1)
            val x1 = (armedRoiRight * refW).toInt().coerceIn(0, refW - 1)
            val y1 = (armedRoiBottom * refH).toInt().coerceIn(0, refH - 1)
            if (x1 <= x0 || y1 <= y0) return

            var sumL = 0f
            var count = 0
            var redCount = 0
            var redX = 0f
            var redY = 0f

            for (y in y0..y1) {
                val row = y * refW
                for (x in x0..x1) {
                    val p = pixels[row + x]
                    sumL += luminance(p)
                    count++
                    if (isRedTailLight(p)) {
                        redCount++
                        redX += x
                        redY += y
                    }
                }
            }

            if (switchNight.isChecked && redCount < 5) {
                statusText.text = s.nightNoRedFmt.format(redCount)
                return
            }

            refMeanL = if (count > 0) sumL / count else 0f
            refRedCount = redCount
            refRedCx = if (redCount > 0) redX / redCount else 0f
            refRedCy = if (redCount > 0) redY / redCount else 0f
        }

        mainHandler.removeCallbacks(previewAiRunnable)
        armed = true
        overThresholdStartMs = 0L
        lastAiMatchTimeMs = 0L
        lastAiMatchSummary = ""
        overlayView.armed = true
        overlayView.locked = true
        overlayView.alarmTriggered = false
        overlayView.detections = emptyList()
        overlayView.invalidate()

        setControlsLocked(true)
        btnArm.text = s.btnDisarm
        btnArm.setBackgroundColor(Color.parseColor("#FFAB00"))
        if (switchDim.isChecked) setScreenBrightness(0.05f)

        mainHandler.removeCallbacks(analysisRunnable)
        mainHandler.postDelayed(analysisRunnable, ANALYSIS_INTERVAL_MS)
    }

    private fun disarm(message: String) {
        armed = false
        overThresholdStartMs = 0L
        lastAiMatchTimeMs = 0L
        lastAiMatchSummary = ""
        mainHandler.removeCallbacks(analysisRunnable)
        overlayView.armed = false
        overlayView.locked = false
        overlayView.alarmTriggered = false
        overlayView.cellScores.fill(0f)
        overlayView.detections = emptyList()
        overlayView.invalidate()

        setControlsLocked(false)
        btnArm.text = AppStrings.get().btnArm
        btnArm.isEnabled = true
        btnArm.setBackgroundColor(Color.parseColor("#00E676"))
        setScreenBrightness(-1f)
        statusText.text = message
        schedulePreviewAiIfNeeded()
    }

    private fun analyzeFrameGrid() {
        val bmp = analysisBitmap ?: return
        val cPix = curPixels ?: return
        val bg = bgLuma ?: return
        val totalPixels = refW * refH
        if (bg.size != totalPixels || textureView.getBitmap(bmp) == null) return
        bmp.getPixels(cPix, 0, refW, 0, 0, refW, refH)

        var sumCurL = 0f
        var sumBgL = 0f
        for (i in 0 until totalPixels) {
            sumCurL += luminance(cPix[i])
            sumBgL += bg[i]
        }
        val curGlobalMean = if (totalPixels > 0) sumCurL / totalPixels else 0f
        val bgGlobalMean = if (totalPixels > 0) sumBgL / totalPixels else 0f
        val strongLightShift = abs(curGlobalMean - bgGlobalMean) > 18f

        val now = SystemClock.elapsedRealtime()
        val shaking = isCabinShaking()
        val totalCells = armedGridRows * armedGridCols
        val scores = FloatArray(totalCells)
        val hotCells = BooleanArray(totalCells)
        var maxScore = 0f
        var maxCellIdx = -1

        for (r in 0 until armedGridRows) {
            val y0 = (r * refH) / armedGridRows
            val y1 = (((r + 1) * refH) / armedGridRows).coerceIn(y0 + 1, refH)
            for (c in 0 until armedGridCols) {
                val idx = r * armedGridCols + c
                val x0 = (c * refW) / armedGridCols
                val x1 = (((c + 1) * refW) / armedGridCols).coerceIn(x0 + 1, refW)

                if (!armedSelectedCells[idx]) {
                    if (!shaking) {
                        for (y in y0 until y1) {
                            val row = y * refW
                            for (x in x0 until x1) {
                                val pi = row + x
                                bg[pi] += 0.15f * (luminance(cPix[pi]) - bg[pi])
                            }
                        }
                    }
                    continue
                }

                var changed = 0
                var count = 0
                for (y in y0 until y1) {
                    val row = y * refW
                    for (x in x0 until x1) {
                        val pi = row + x
                        val cl = luminance(cPix[pi])
                        val rl = bg[pi]
                        val diffNorm = abs((cl - curGlobalMean) - (rl - bgGlobalMean))
                        val diffRaw = abs(cl - rl)
                        val diff = if (strongLightShift) diffNorm else (0.7f * diffNorm + 0.3f * diffRaw)
                        if (diff > 20f) changed++
                        count++
                    }
                }

                val cellScore = if (count > 0) changed * 100f / count else 0f
                scores[idx] = cellScore
                if (cellScore >= sensitivityThreshold * 0.6f) {
                    hotCells[idx] = true
                }
                if (cellScore > maxScore) {
                    maxScore = cellScore
                    maxCellIdx = idx
                }

                if (!shaking && cellScore < sensitivityThreshold) {
                    for (y in y0 until y1) {
                        val row = y * refW
                        for (x in x0 until x1) {
                            val pi = row + x
                            bg[pi] += 0.06f * (luminance(cPix[pi]) - bg[pi])
                        }
                    }
                }
            }
        }

        if (overlayView.cellScores.size == totalCells) {
            System.arraycopy(scores, 0, overlayView.cellScores, 0, totalCells)
        }
        overlayView.activeMotionThreshold = sensitivityThreshold

        if (overlayView.detections.isNotEmpty() && (now - lastAiBoxTimeMs) > AI_MATCH_HOLD_MS) {
            overlayView.detections = emptyList()
        }
        overlayView.invalidate()

        val useAi = isAnyAiFilterEnabled()
        if (shaking) {
            overThresholdStartMs = 0L
        } else if (useAi) {
            if (maxScore >= sensitivityThreshold) {
                requestAiScan(
                    isArmedScan = true,
                    hotCells = hotCells,
                    selCopy = armedSelectedCells,
                    rows = armedGridRows,
                    cols = armedGridCols
                )
            }
            val aiValid = (now - lastAiMatchTimeMs) <= AI_MATCH_HOLD_MS
            if (maxScore >= sensitivityThreshold && aiValid) {
                if (overThresholdStartMs == 0L) overThresholdStartMs = now
                if (now - overThresholdStartMs >= confirmMs) {
                    startAlarm()
                    statusText.text = AppStrings.get().alarmGridAiFmt.format(lastAiMatchSummary, maxScore)
                    return
                }
            } else {
                overThresholdStartMs = 0L
            }
        } else {
            if (maxScore >= sensitivityThreshold) {
                if (overThresholdStartMs == 0L) overThresholdStartMs = now
                if (now - overThresholdStartMs >= confirmMs) {
                    val rr = (maxCellIdx / armedGridCols) + 1
                    val cc = (maxCellIdx % armedGridCols) + 1
                    startAlarm()
                    statusText.text = AppStrings.get().alarmGridZoneFmt.format(maxScore, rr, cc)
                    return
                }
            } else {
                overThresholdStartMs = 0L
            }
        }

        val s = AppStrings.get()
        val holdSec = if (overThresholdStartMs > 0L) (now - overThresholdStartMs) / 1000f else 0f
        val cabState = if (shaking) s.cabShaking else s.cabOk
        statusText.text = if (useAi) {
            val aiInfo = if ((now - lastAiMatchTimeMs) <= AI_MATCH_HOLD_MS) lastAiMatchSummary else "-"
            s.statusGridLiveAiFmt.format(
                maxScore,
                sensitivityThreshold,
                aiInfo,
                holdSec,
                confirmMs / 1000f,
                cabState
            )
        } else {
            s.statusGridLiveFmt.format(
                maxScore,
                sensitivityThreshold,
                holdSec,
                confirmMs / 1000f,
                cabState
            )
        }
    }

    private fun analyzeFrameTruck() {
        val bmp = analysisBitmap ?: return
        val rPix = refPixels ?: return
        val cPix = curPixels ?: return
        if (textureView.getBitmap(bmp) == null) return
        bmp.getPixels(cPix, 0, refW, 0, 0, refW, refH)

        val x0 = (armedRoiLeft * refW).toInt().coerceIn(0, refW - 1)
        val y0 = (armedRoiTop * refH).toInt().coerceIn(0, refH - 1)
        val x1 = (armedRoiRight * refW).toInt().coerceIn(0, refW - 1)
        val y1 = (armedRoiBottom * refH).toInt().coerceIn(0, refH - 1)
        if (x1 <= x0 || y1 <= y0) return

        val metric: Float
        if (switchNight.isChecked) {
            var curRedCount = 0
            var redX = 0f
            var redY = 0f
            for (y in y0..y1) {
                val row = y * refW
                for (x in x0..x1) {
                    if (isRedTailLight(cPix[row + x])) {
                        curRedCount++
                        redX += x
                        redY += y
                    }
                }
            }
            metric = if (curRedCount < 3) {
                100f
            } else {
                val cx = redX / curRedCount
                val cy = redY / curRedCount
                val areaDrop = max(0f, (refRedCount - curRedCount).toFloat() / max(1, refRedCount)) * 100f
                val diag = hypot((x1 - x0).toFloat(), (y1 - y0).toFloat()).coerceAtLeast(1f)
                val shift = hypot(cx - refRedCx, cy - refRedCy) / diag * 220f
                max(areaDrop, shift).coerceIn(0f, 100f)
            }
        } else {
            var sumL = 0f
            var count = 0
            for (y in y0..y1) {
                val row = y * refW
                for (x in x0..x1) {
                    sumL += luminance(cPix[row + x])
                    count++
                }
            }
            val curMeanL = if (count > 0) sumL / count else 0f
            var changed = 0
            for (y in y0..y1) {
                val row = y * refW
                for (x in x0..x1) {
                    val idx = row + x
                    val rl = luminance(rPix[idx])
                    val cl = luminance(cPix[idx])
                    val diffNorm = abs((cl - curMeanL) - (rl - refMeanL))
                    val diffRaw = abs(cl - rl)
                    if (0.7f * diffNorm + 0.3f * diffRaw > 20f) changed++
                }
            }
            metric = if (count > 0) changed * 100f / count else 0f
        }

        val now = SystemClock.elapsedRealtime()
        val shaking = isCabinShaking()

        if (shaking) {
            overThresholdStartMs = 0L
        } else if (metric >= sensitivityThreshold) {
            if (overThresholdStartMs == 0L) overThresholdStartMs = now
            val elapsed = now - overThresholdStartMs
            if (elapsed >= confirmMs) {
                startAlarm()
                statusText.text = AppStrings.get().alarmTruckFmt.format(metric, sensitivityThreshold)
                return
            }
        } else {
            overThresholdStartMs = 0L
        }

        val s = AppStrings.get()
        val holdSec = if (overThresholdStartMs > 0L) (now - overThresholdStartMs) / 1000f else 0f
        val cabState = if (shaking) s.cabShaking else s.cabOk
        statusText.text = s.statusTruckLiveFmt.format(
            metric,
            sensitivityThreshold,
            holdSec,
            confirmMs / 1000f,
            cabState
        )
    }

    private fun startAlarm() {
        if (alarmActive) return
        alarmActive = true
        mainHandler.removeCallbacks(analysisRunnable)
        mainHandler.removeCallbacks(previewAiRunnable)
        overlayView.alarmTriggered = true
        overlayView.invalidate()
        try {
            setScreenBrightness(1.0f)
        } catch (_: Exception) {
        }
        btnStopAlarm.visibility = View.VISIBLE
        btnStopAlarm.text = AppStrings.get().btnStopAlarm
        btnArm.isEnabled = false

        try {
            if (notificationManager.isNotificationPolicyAccessGranted) {
                prevInterruptionFilter = notificationManager.currentInterruptionFilter
                notificationManager.setInterruptionFilter(NotificationManager.INTERRUPTION_FILTER_ALL)
            }
        } catch (_: Exception) {
        }
        try {
            prevAlarmVolume = audioManager.getStreamVolume(AudioManager.STREAM_ALARM)
            val maxVol = audioManager.getStreamMaxVolume(AudioManager.STREAM_ALARM)
            audioManager.setStreamVolume(AudioManager.STREAM_ALARM, maxVol, 0)
        } catch (_: Exception) {
        }

        try {
            getVibrator()?.vibrate(VibrationEffect.createWaveform(longArrayOf(0, 500, 200), 0))
        } catch (_: Exception) {
        }

        val thread = Thread {
            val sampleRate = 44100
            val minBuf = AudioTrack.getMinBufferSize(
                sampleRate,
                AudioFormat.CHANNEL_OUT_MONO,
                AudioFormat.ENCODING_PCM_16BIT
            )
            val chunkSamples = sampleRate / 10
            val bufSize = if (minBuf > 0) maxOf(minBuf, chunkSamples * 4) else chunkSamples * 4
            var track: AudioTrack? = null
            val buffer = ShortArray(chunkSamples)
            var phase = 0.0
            var sampleIndex = 0L

            try {
                val createdTrack = AudioTrack.Builder()
                    .setAudioAttributes(
                        AudioAttributes.Builder()
                            .setUsage(AudioAttributes.USAGE_ALARM)
                            .setContentType(AudioAttributes.CONTENT_TYPE_SONIFICATION)
                            .build()
                    )
                    .setAudioFormat(
                        AudioFormat.Builder()
                            .setEncoding(AudioFormat.ENCODING_PCM_16BIT)
                            .setSampleRate(sampleRate)
                            .setChannelMask(AudioFormat.CHANNEL_OUT_MONO)
                            .build()
                    )
                    .setBufferSizeInBytes(bufSize)
                    .setTransferMode(AudioTrack.MODE_STREAM)
                    .build()
                track = createdTrack

                if (createdTrack.state != AudioTrack.STATE_INITIALIZED) {
                    throw IllegalStateException(AppStrings.get().audioNotInitFmt.format(createdTrack.state))
                }

                createdTrack.play()
                while (alarmActive) {
                    for (i in 0 until chunkSamples) {
                        val freq = if ((sampleIndex / (sampleRate / 3)) % 2L == 0L) 880.0 else 1520.0
                        phase += 2.0 * Math.PI * freq / sampleRate
                        if (phase > 2.0 * Math.PI) phase -= 2.0 * Math.PI
                        val s = sin(phase)
                        val shaped = when {
                            s > 0.35 -> 0.95
                            s < -0.35 -> -0.95
                            else -> s * 2.7
                        }
                        buffer[i] = (shaped * Short.MAX_VALUE).toInt().toShort()
                        sampleIndex++
                    }
                    val written = createdTrack.write(buffer, 0, chunkSamples)
                    if (written < 0) {
                        throw IllegalStateException(AppStrings.get().audioWriteFailedFmt.format(written))
                    }
                }
            } catch (e: Exception) {
                runOnUiThread {
                    if (alarmActive && !isFinishing && !isDestroyed) {
                        statusText.text = AppStrings.get().audioErrorFmt.format(e.javaClass.simpleName, e.message ?: "")
                    }
                }
            } finally {
                try {
                    if (track?.playState == AudioTrack.PLAYSTATE_PLAYING) {
                        track?.stop()
                    }
                } catch (_: Exception) {
                }
                try {
                    track?.release()
                } catch (_: Exception) {
                }
            }
        }
        alarmThread = thread
        thread.start()
    }

    private fun stopAlarm() {
        if (!alarmActive) return
        alarmActive = false
        try {
            alarmThread?.join(500)
        } catch (_: InterruptedException) {
        }
        alarmThread = null
        try {
            getVibrator()?.cancel()
        } catch (_: Exception) {
        }
        btnStopAlarm.visibility = View.GONE
        btnArm.isEnabled = true

        if (prevAlarmVolume >= 0) {
            try {
                audioManager.setStreamVolume(AudioManager.STREAM_ALARM, prevAlarmVolume, 0)
            } catch (_: Exception) {
            }
            prevAlarmVolume = -1
        }
        if (prevInterruptionFilter >= 0 && notificationManager.isNotificationPolicyAccessGranted) {
            try {
                notificationManager.setInterruptionFilter(prevInterruptionFilter)
            } catch (_: Exception) {
            }
            prevInterruptionFilter = -1
        }
    }

    private fun getVibrator(): Vibrator? =
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) {
            (getSystemService(Context.VIBRATOR_MANAGER_SERVICE) as? VibratorManager)?.defaultVibrator
        } else {
            @Suppress("DEPRECATION")
            getSystemService(Context.VIBRATOR_SERVICE) as? Vibrator
        }

    private fun setScreenBrightness(value: Float) {
        val lp = window.attributes
        lp.screenBrightness = value
        window.attributes = lp
    }

    private fun luminance(pixel: Int): Float =
        0.299f * Color.red(pixel) + 0.587f * Color.green(pixel) + 0.114f * Color.blue(pixel)

    private fun isRedTailLight(pixel: Int): Boolean {
        val r = Color.red(pixel)
        val g = Color.green(pixel)
        val b = Color.blue(pixel)
        return r > 125 && (r - g) > 55 && (r - b) > 55
    }

    private fun dp(value: Int): Int = (value * resources.displayMetrics.density).toInt()
}
