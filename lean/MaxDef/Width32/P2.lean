import MaxDef.Width32.Common

/-!
# Width 32, array P2: completeness of the vector set

Array `P2` has 12 rows of length 32.  It is the row array of the width-32 certificate records
with indices [4] of `code/expanded.json` (record index within the width-32 list).

Mirror of this exact search outside Lean: nodes = 365227, pruning rows = 13, solutions up to
sign `|V| = 23`, chunk depth 4 (16 chunks).
-/

set_option profiler true
set_option profiler.threshold 200
set_option maxHeartbeats 1000000

namespace MaxDef.W32.P2

open MaxDef.W32 Matrix

/-- Number of rows of `P2`. -/
def nR : ℕ := 12

/-- Row masks of `P2` (bit `j` set: entry `-1` at column `j`). -/
def mp : List ℕ := [0, 65535, 505267825, 1716397847, 887430514, 393784366, 1902506533, 2040043334, 1524801049, 734612284, 1947990296, 994504128]

/-- Pruning rows `(i, k, s)` denote `(P_i + s P_k)/2`. -/
def Q : List (ℕ × ℕ × ℤ) := [(0, 1, -1), (1, 11, -1), (2, 5, -1), (2, 6, 1), (2, 8, -1), (3, 10, -1), (4, 5, -1), (4, 10, -1), (5, 7, 1), (6, 7, -1), (6, 10, -1), (9, 10, 1), (9, 11, -1)]

/-- Representatives of the solutions with first entry `1`, as masks (bit set: entry `-1`). -/
def V : List ℕ := [97506954, 125014996, 223845014, 489128862, 489577110, 665498352, 665629400, 760648378, 1251441702, 1490248886, 1490379934, 1490444414, 2372515728, 2372580208, 2372711256, 3270632788, 3369462806, 3532113198, 3662755252, 3662950780, 3733222700, 3906266170, 4196492382]

def colP : List ℕ := [309485028268089142434332673, 309489732187827938386837505, 281474976776193, 1208925891954802012782593, 1208944266358702884257793, 1, 79537652246452165531913945089, 79537647542532426735995060225, 1213648186097498836697089, 1, 79537652246452165531913945089, 1208925819615732998144001, 1103806595073, 79228162514336676662558654465, 18518802767259107329, 79228162514336677762070216705, 18446745173221179392, 79229371458602753894777880832, 79537647542532426735978283264, 1213648258436567834558464, 1213648258437667346186240, 309485009821345073019813888, 4295033088, 4722366482873956958208, 281474976776448, 281474976710912, 1208925819614629174706176, 4722366482869645213952, 79228162514264338693055578368, 256, 72057598332895232, 309485028268089142451109888]

def colN : List ℕ := [1213648186098598348390656, 18518802767259107584, 79229371458530697395939836160, 79537647524085682662268731648, 79537647524085964137245507840, 79229376162522492690713542912, 72339073309671424, 0, 309485009821626543701491712, 79229371440083953322247127296, 18518802767259107328, 309485009821345068724781056, 281474976710912, 4722366482869645213696, 309489732187827942681804800, 18446744073726328832, 79537652246452447011202465792, 0, 1213648258437671657996288, 79537647542532426740273250304, 18446744078004518912, 1213648258155092857847808, 1213648258156192369475584, 79228162514336676662558588928, 1208944266358702884257792, 1099511627776, 4294967296, 65536, 18446744073726328832, 309485009821626543701491712, 0, 0]

def colA : List ℕ := [310698676454187740782723329, 309489750706630705645945089, 79229371458530978870916612353, 79538856449977637464281514241, 79538856468352322840129765633, 79229376162522492690713542913, 79537652246524504605223616513, 79537647542532426735995060225, 310698658007724042538188801, 79229371440083953322247127297, 79537652264970968299173052417, 310693935640960801722925057, 282578783305985, 79228167236703159532203868161, 309489750706630709940912129, 79228162532783421835796545537, 79537652264899192184423645184, 79229371458602753894777880832, 79538861190790864407636279552, 79538861190790863308107808768, 1213666705181745350705152, 310698658079500165877661696, 1213648258156196664508672, 79228167236703159536515547136, 1208944266640177861034240, 282574488338688, 1208925819614633469673472, 4722366482869645279488, 79228162532711082766781907200, 309485009821626543701491968, 72057598332895232, 309485028268089142451109888]

def S1 : ℕ := 5090795387590697312632807833409

def Rm1 : ℕ := 1272311080376199642781397749519

/-- The search with the tables of `P2`. -/
abbrev goP : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  go Q.length (fun j => colP.getD j 0) (fun j => colN.getD j 0) (fun j => colA.getD j 0) V

theorem hQi : ∀ t, t < Q.length →
    (Q.getD t (0, 0, 0)).1 < nR ∧ (Q.getD t (0, 0, 0)).2.1 < nR := by
  decide +kernel

theorem hQ2 : ∀ t, t < Q.length → ∀ k, k < 32 → 2 * uOf mp Q t k =
    eP mp (Q.getD t (0, 0, 0)).1 k + (Q.getD t (0, 0, 0)).2.2 * eP mp (Q.getD t (0, 0, 0)).2.1 k := by
  decide +kernel

theorem hu : ∀ t, t < Q.length → ∀ k, k < 32 →
    uOf mp Q t k = 0 ∨ uOf mp Q t k = 1 ∨ uOf mp Q t k = -1 := by
  decide +kernel

theorem hP : ∀ j, j < 32 → colP.getD j 0 =
    packF Q.length (fun t => if uOf mp Q t j = 1 then 1 else 0) := by
  decide +kernel

theorem hN : ∀ j, j < 32 → colN.getD j 0 =
    packF Q.length (fun t => if uOf mp Q t j = -1 then 1 else 0) := by
  decide +kernel

theorem hA : ∀ j, j < 32 → colA.getD j 0 =
    packF Q.length (fun t => if uOf mp Q t j = 0 then 0 else 1) := by
  decide +kernel

theorem hS1 : S1 = packF Q.length (fun t => (64 + uOf mp Q t 0).toNat) := by
  decide +kernel

theorem hR1 : Rm1 = packF Q.length (fun t => (absFrom (uOf mp Q) t 1 31).toNat) := by
  decide +kernel

theorem Vvalid : ∀ v ∈ V, (∀ i : Fin 32, ofMaskV v i = 1 ∨ ofMaskV v i = -1) ∧
    PmM nR mp *ᵥ ofMaskV v = 0 := by
  decide +kernel

/-- The whole search, assembled from the chunk statements. -/
theorem search_of (c0 : goP 27 5 4852802628667822588588355304261 1033694506248632072900423912203 0 = true) (c1 : goP 27 5 5011875505827461799457077804355 1033694506248632072900423912203 16 = true) (c2 : goP 27 5 5011875505864210044308867202371 1033694506248632072900423912203 8 = true) (c3 : goP 27 5 5170948383023849255177589702465 1033694506248632072900423912203 24 = true) (c4 : goP 27 5 5011261371584883420430281424195 1033694506248632072900423912203 4 = true) (c5 : goP 27 5 5170334248744522631299003924289 1033694506248632072900423912203 20 = true) (c6 : goP 27 5 5170334248781270876150793322305 1033694506248632072900423912203 12 = true) (c7 : goP 27 5 5329407125940910087019515822399 1033694506248632072900423912203 28 = true) (c8 : goP 27 5 4852183649240484538246099844419 1033694506248632072900423912203 2 = true) (c9 : goP 27 5 5011256526400123749114822344513 1033694506248632072900423912203 18 = true) (c10 : goP 27 5 5011256526436871993966611742529 1033694506248632072900423912203 10 = true) (c11 : goP 27 5 5170329403596511204835334242623 1033694506248632072900423912203 26 = true) (c12 : goP 27 5 5010642392157545370088025964353 1033694506248632072900423912203 6 = true) (c13 : goP 27 5 5169715269317184580956748464447 1033694506248632072900423912203 22 = true) (c14 : goP 27 5 5169715269353932825808537862463 1033694506248632072900423912203 14 = true) (c15 : goP 27 5 5328788146513572036677260362557 1033694506248632072900423912203 30 = true) :
    goP 31 1 S1 Rm1 0 = true :=
  go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c0, c1⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c2, c3⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c4, c5⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c6, c7⟩)⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c8, c9⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c10, c11⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c12, c13⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c14, c15⟩)⟩)⟩)⟩)

theorem c0 : goP 27 5 4852802628667822588588355304261 1033694506248632072900423912203 0 = true := by decide +kernel

theorem c1 : goP 27 5 5011875505827461799457077804355 1033694506248632072900423912203 16 = true := by decide +kernel

theorem c2 : goP 27 5 5011875505864210044308867202371 1033694506248632072900423912203 8 = true := by decide +kernel

theorem c3 : goP 27 5 5170948383023849255177589702465 1033694506248632072900423912203 24 = true := by decide +kernel

theorem c4 : goP 27 5 5011261371584883420430281424195 1033694506248632072900423912203 4 = true := by decide +kernel

theorem c5 : goP 27 5 5170334248744522631299003924289 1033694506248632072900423912203 20 = true := by decide +kernel

theorem c6 : goP 27 5 5170334248781270876150793322305 1033694506248632072900423912203 12 = true := by decide +kernel

theorem c7 : goP 27 5 5329407125940910087019515822399 1033694506248632072900423912203 28 = true := by decide +kernel

theorem c8 : goP 27 5 4852183649240484538246099844419 1033694506248632072900423912203 2 = true := by decide +kernel

theorem c9 : goP 27 5 5011256526400123749114822344513 1033694506248632072900423912203 18 = true := by decide +kernel

theorem c10 : goP 27 5 5011256526436871993966611742529 1033694506248632072900423912203 10 = true := by decide +kernel

theorem c11 : goP 27 5 5170329403596511204835334242623 1033694506248632072900423912203 26 = true := by decide +kernel

theorem c12 : goP 27 5 5010642392157545370088025964353 1033694506248632072900423912203 6 = true := by decide +kernel

theorem c13 : goP 27 5 5169715269317184580956748464447 1033694506248632072900423912203 22 = true := by decide +kernel

theorem c14 : goP 27 5 5169715269353932825808537862463 1033694506248632072900423912203 14 = true := by decide +kernel

theorem c15 : goP 27 5 5328788146513572036677260362557 1033694506248632072900423912203 30 = true := by decide +kernel

theorem search : goP 31 1 S1 Rm1 0 = true := search_of c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15

/-- Completeness: every `±1` vector in the kernel of `P2` is, up to sign, listed. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 →
    x ∈ Vset V ∨ -x ∈ Vset V :=
  complete_of_go nR mp Q V _ _ _ S1 Rm1 hQi hQ2 hu hP hN hA hS1 hR1 search

/-- Every listed vector is a `±1` vector in the kernel of `P2`. -/
theorem Vset_valid : ∀ y ∈ Vset V, IsSignVec y ∧ PmM nR mp *ᵥ y = 0 :=
  Vset_valid_of nR mp V Vvalid

end MaxDef.W32.P2
