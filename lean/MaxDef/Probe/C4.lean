import MaxDef.Probe.C3

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c32 : descend [-1, 1, 1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c33 : descend [-1, 1, 1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c34 : descend [-1, 1, 1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c35 : descend [-1, 1, 1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c36 : descend [-1, 1, 1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c37 : descend [-1, 1, 1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c38 : descend [-1, 1, 1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c39 : descend [-1, 1, 1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
