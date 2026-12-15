import MaxDef.Probe.C0

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c8 : descend [1, 1, -1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c9 : descend [1, 1, -1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c10 : descend [1, 1, -1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c11 : descend [1, 1, -1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c12 : descend [1, 1, -1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c13 : descend [1, 1, -1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c14 : descend [1, 1, -1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c15 : descend [1, 1, -1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
