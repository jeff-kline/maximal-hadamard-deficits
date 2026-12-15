import MaxDef.Probe.C4

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c40 : descend [-1, 1, -1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c41 : descend [-1, 1, -1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c42 : descend [-1, 1, -1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c43 : descend [-1, 1, -1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c44 : descend [-1, 1, -1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c45 : descend [-1, 1, -1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c46 : descend [-1, 1, -1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c47 : descend [-1, 1, -1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
