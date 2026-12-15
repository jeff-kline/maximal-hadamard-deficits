import MaxDef.Probe.C1

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c16 : descend [1, -1, 1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c17 : descend [1, -1, 1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c18 : descend [1, -1, 1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c19 : descend [1, -1, 1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c20 : descend [1, -1, 1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c21 : descend [1, -1, 1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c22 : descend [1, -1, 1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c23 : descend [1, -1, 1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
