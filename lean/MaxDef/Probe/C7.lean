import MaxDef.Probe.C6

set_option profiler true
set_option profiler.threshold 100
set_option maxHeartbeats 1000000

namespace MaxDef.Probe

open Matrix

theorem c56 : descend [-1, -1, -1, 1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c57 : descend [-1, -1, -1, 1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c58 : descend [-1, -1, -1, 1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c59 : descend [-1, -1, -1, 1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c60 : descend [-1, -1, -1, -1, 1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c61 : descend [-1, -1, -1, -1, 1, -1] 31 1 S0 P0 = true := by decide +kernel

theorem c62 : descend [-1, -1, -1, -1, -1, 1] 31 1 S0 P0 = true := by decide +kernel

theorem c63 : descend [-1, -1, -1, -1, -1, -1] 31 1 S0 P0 = true := by decide +kernel

end MaxDef.Probe
