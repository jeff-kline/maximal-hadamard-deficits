import MaxDef.Probe.C5

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c48 : descend [-1, -1, 1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c49 : descend [-1, -1, 1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c50 : descend [-1, -1, 1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c51 : descend [-1, -1, 1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c52 : descend [-1, -1, 1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c53 : descend [-1, -1, 1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c54 : descend [-1, -1, 1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c55 : descend [-1, -1, 1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
