import MaxDef.Probe.Data

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c0 : descend [1, 1, 1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c1 : descend [1, 1, 1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c2 : descend [1, 1, 1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c3 : descend [1, 1, 1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c4 : descend [1, 1, 1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c5 : descend [1, 1, 1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c6 : descend [1, 1, 1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c7 : descend [1, 1, 1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
