import MaxDef.Probe.C2

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c24 : descend [1, -1, -1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c25 : descend [1, -1, -1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c26 : descend [1, -1, -1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c27 : descend [1, -1, -1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c28 : descend [1, -1, -1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c29 : descend [1, -1, -1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c30 : descend [1, -1, -1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c31 : descend [1, -1, -1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
