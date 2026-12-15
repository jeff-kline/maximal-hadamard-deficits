import MaxDef.Width32.Common

/-!
# Width 32, array P1: completeness of the vector set

Array `P1` has 12 rows of length 32.  It is the row array of the width-32 certificate records
with indices [3] of `code/expanded.json` (record index within the width-32 list).

Mirror of this exact search outside Lean: nodes = 321643, pruning rows = 12, solutions up to
sign `|V| = 71`, chunk depth 4 (16 chunks).
-/

set_option profiler true
set_option profiler.threshold 200
set_option maxHeartbeats 1000000

namespace MaxDef.W32.P1

open MaxDef.W32 Matrix

/-- Number of rows of `P1`. -/
def nR : ℕ := 12

/-- Row masks of `P1` (bit `j` set: entry `-1` at column `j`). -/
def mp : List ℕ := [0, 65535, 1431022649, 1156933783, 1850929745, 1907914292, 1499845411, 594420087, 264849138, 129816681, 691751833, 1831448782]

/-- Pruning rows `(i, k, s)` denote `(P_i + s P_k)/2`. -/
def Q : List (ℕ × ℕ × ℤ) := [(0, 1, -1), (1, 10, -1), (2, 3, -1), (2, 6, -1), (3, 9, -1), (4, 5, 1), (4, 11, -1), (5, 8, 1), (6, 9, 1), (7, 10, -1), (8, 9, -1), (10, 11, -1)]

/-- Representatives of the solutions with first entry `1`, as masks (bit set: entry `-1`). -/
def V : List ℕ := [183237892, 216983308, 362230618, 393377162, 400745356, 444198212, 451602958, 490114646, 505116966, 511224740, 610260388, 618371878, 818903626, 844880038, 852357528, 878525408, 878625454, 895930052, 925298306, 930127250, 931387670, 1088369640, 1135849282, 1139971482, 1216253668, 1245621922, 1251711286, 1256881418, 1264360852, 1285456702, 1302761300, 1315708700, 1401385432, 1402192222, 1511864816, 1511964862, 1517841738, 1529269460, 1657526692, 1683903914, 1691272108, 1918487012, 1990377914, 2114767284, 2205406238, 2239051608, 2473671258, 2581755994, 2641377776, 2777149872, 2808208660, 2828007474, 2893606178, 3038110192, 3076573726, 3088967794, 3279013212, 3286317912, 3339931966, 3346039740, 3383143152, 3396090552, 3396897342, 3411601828, 3442634082, 3462949676, 3560620530, 3764198010, 3782397154, 3881852186, 3901614448]

def colP : List ℕ := [1208925891672223212634113, 309485009821627643229962241, 309485028268370617411108865, 1213648258437671641153537, 18446744073709551617, 4294967297, 309485009821345073019748353, 4740813509517843169281, 72058693566332929, 4722366482869661990913, 18446744073709551617, 1213648258156192369475585, 310693935640959702211231745, 309485028268089142434332673, 4722366482869662056449, 310693935713017296232382465, 4722366765444133552384, 18518801667747479808, 1208925891673322741104640, 281479271678208, 1213648186097498819985664, 1208925819896104168259840, 0, 65536, 281479271678208, 4294967296, 309485009821345068724781056, 4722366482869661991168, 0, 18446744073709551872, 309485009821345068724781056, 18518802767259107328]

def colN : List ℕ := [309485028268370617411043328, 1213648186097503114887424, 4722366482873940181248, 16842752, 310693935713299870737498112, 4740885284537392759040, 4722366482869645213952, 1208925819614633469673472, 309485009821345068724781056, 310693935713299866425753600, 1208925891672223229477120, 309485009821345068741558272, 18446745173221179648, 4722366483973468586240, 309485028340429310960599040, 18446744073709617408, 1208925819614633469673472, 309485009821626543718334464, 4740813226943354765312, 72057594054770688, 309485009821627643213119488, 18446744073709551616, 1213648186378978091597824, 72057594037927936, 18518801667747545088, 4722366764344621924352, 16777216, 1208925819614629174706176, 65536, 1099511627776, 1103806595072, 0]

def colA : List ℕ := [310693954160042840623677441, 310698658007725146344849665, 309489750634853491351290113, 1213648258437671657996289, 310693954160043944447049729, 4740885284541687726337, 309489732187827942664962305, 1213666633124151312842753, 309485009893403762291113985, 310698658079782736087744513, 1208944338416296939028737, 310698658079501261111033857, 310693954087704875432411393, 309489750634573115902918913, 309489750706912180622655489, 310693954159761369941999873, 1213648186380077603225856, 309485028340428211465814272, 1213666704900266095869952, 72339073326448896, 310698658007725142033105152, 1208944266640177877811456, 1213648186378978091597824, 72057594037993472, 18519083147019223296, 4722366764348916891648, 309485009821345068741558272, 1213648186097498836697344, 65536, 18446745173221179648, 309485009821346172531376128, 18518802767259107328]

def S1 : ℕ := 19576439195321017707710660673

def Rm1 : ℕ := 4660484870264386184853590031

/-- The search with the tables of `P1`. -/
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
theorem search_of (c0 : goP 27 5 19884710593850317465893027397 3728388859203325931052404235 0 = true) (c1 : goP 27 5 20506098428383429059948920387 3728388859203325931052404235 16 = true) (c2 : goP 27 5 19882283297333442122644405827 3728388859203325931052404235 8 = true) (c3 : goP 27 5 20503671131866553716700298817 3728388859203325931052404235 24 = true) (c4 : goP 27 5 19265749982046541978951172163 3728388859203325931052404235 4 = true) (c5 : goP 27 5 19887137816579653573007065153 3728388859203325931052404235 20 = true) (c6 : goP 27 5 19263322685529666635702550593 3728388859203325931052404235 12 = true) (c7 : goP 27 5 19884710520062778229758443583 3728388859203325931052404235 28 = true) (c8 : goP 27 5 19268167870579257185662877763 3728388859203325931052404235 2 = true) (c9 : goP 27 5 19889555705112368779718770753 3728388859203325931052404235 18 = true) (c10 : goP 27 5 19265740574062381842414256193 3728388859203325931052404235 10 = true) (c11 : goP 27 5 19887128408595493436470149183 3728388859203325931052404235 26 = true) (c12 : goP 27 5 18649207258775481698721022529 3728388859203325931052404235 6 = true) (c13 : goP 27 5 19270595093308593292776915519 3728388859203325931052404235 22 = true) (c14 : goP 27 5 18646779962258606355472400959 3728388859203325931052404235 14 = true) (c15 : goP 27 5 19268167796791717949528293949 3728388859203325931052404235 30 = true) :
    goP 31 1 S1 Rm1 0 = true :=
  go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c0, c1⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c2, c3⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c4, c5⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c6, c7⟩)⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c8, c9⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c10, c11⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c12, c13⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c14, c15⟩)⟩)⟩)⟩)

theorem c0 : goP 27 5 19884710593850317465893027397 3728388859203325931052404235 0 = true := by decide +kernel

theorem c1 : goP 27 5 20506098428383429059948920387 3728388859203325931052404235 16 = true := by decide +kernel

theorem c2 : goP 27 5 19882283297333442122644405827 3728388859203325931052404235 8 = true := by decide +kernel

theorem c3 : goP 27 5 20503671131866553716700298817 3728388859203325931052404235 24 = true := by decide +kernel

theorem c4 : goP 27 5 19265749982046541978951172163 3728388859203325931052404235 4 = true := by decide +kernel

theorem c5 : goP 27 5 19887137816579653573007065153 3728388859203325931052404235 20 = true := by decide +kernel

theorem c6 : goP 27 5 19263322685529666635702550593 3728388859203325931052404235 12 = true := by decide +kernel

theorem c7 : goP 27 5 19884710520062778229758443583 3728388859203325931052404235 28 = true := by decide +kernel

theorem c8 : goP 27 5 19268167870579257185662877763 3728388859203325931052404235 2 = true := by decide +kernel

theorem c9 : goP 27 5 19889555705112368779718770753 3728388859203325931052404235 18 = true := by decide +kernel

theorem c10 : goP 27 5 19265740574062381842414256193 3728388859203325931052404235 10 = true := by decide +kernel

theorem c11 : goP 27 5 19887128408595493436470149183 3728388859203325931052404235 26 = true := by decide +kernel

theorem c12 : goP 27 5 18649207258775481698721022529 3728388859203325931052404235 6 = true := by decide +kernel

theorem c13 : goP 27 5 19270595093308593292776915519 3728388859203325931052404235 22 = true := by decide +kernel

theorem c14 : goP 27 5 18646779962258606355472400959 3728388859203325931052404235 14 = true := by decide +kernel

theorem c15 : goP 27 5 19268167796791717949528293949 3728388859203325931052404235 30 = true := by decide +kernel

theorem search : goP 31 1 S1 Rm1 0 = true := search_of c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15

/-- Completeness: every `±1` vector in the kernel of `P1` is, up to sign, listed. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 →
    x ∈ Vset V ∨ -x ∈ Vset V :=
  complete_of_go nR mp Q V _ _ _ S1 Rm1 hQi hQ2 hu hP hN hA hS1 hR1 search

/-- Every listed vector is a `±1` vector in the kernel of `P1`. -/
theorem Vset_valid : ∀ y ∈ Vset V, IsSignVec y ∧ PmM nR mp *ᵥ y = 0 :=
  Vset_valid_of nR mp V Vvalid

end MaxDef.W32.P1
