import MaxDef.Width32.Common

/-!
# Width 32, array P4: completeness of the vector set

Array `P4` has 13 rows of length 32.  It is the row array of the width-32 certificate records
with indices [11] of `code/expanded.json` (record index within the width-32 list).

Mirror of this exact search outside Lean: nodes = 238843, pruning rows = 14, solutions up to
sign `|V| = 29`, chunk depth 4 (16 chunks).
-/

set_option profiler true
set_option profiler.threshold 200
set_option maxHeartbeats 1000000

namespace MaxDef.W32.P4

open MaxDef.W32 Matrix

/-- Number of rows of `P4`. -/
def nR : ℕ := 13

/-- Row masks of `P4` (bit `j` set: entry `-1` at column `j`). -/
def mp : List ℕ := [0, 65535, 345986215, 230085209, 913392443, 66740716, 1806748711, 242851468, 1038104290, 678414578, 1546888564, 859125973, 785166645]

/-- Pruning rows `(i, k, s)` denote `(P_i + s P_k)/2`. -/
def Q : List (ℕ × ℕ × ℤ) := [(0, 1, -1), (1, 9, -1), (2, 6, 1), (2, 10, -1), (3, 7, -1), (3, 8, -1), (3, 10, -1), (4, 7, -1), (4, 11, -1), (5, 10, 1), (5, 11, -1), (7, 12, -1), (8, 12, -1), (9, 12, -1)]

/-- Representatives of the solutions with first entry `1`, as masks (bit set: entry `-1`). -/
def V : List ℕ := [524708894, 902155596, 969104668, 983178586, 1165786386, 1168976446, 1373239856, 1398576250, 1520824714, 1633137198, 1641255830, 1690070928, 1763513198, 1922860792, 1960102852, 2018933292, 2027051924, 2329241174, 2461710898, 2472973374, 2562468414, 2578012980, 2705192736, 2794698858, 2997257916, 3172524190, 3269809780, 3604011248, 4113092796]

def colP : List ℕ := [20361948464823942204108339937281, 4722366483969156841473, 20361637766184453844687814393857, 65537, 79538856449905297291460280321, 309485009821627643213119489, 18446744073726394369, 18518802771554074625, 20361947251175756388084513570817, 4722366482869645279233, 72340172821233665, 1213666704899170862366721, 20282410817318375323113818685441, 20282719088679938795664190799873, 1, 79228162514336395187598655489, 1208925819896108446384384, 256, 79538861190718524234798203136, 79228162514336395191876845824, 0, 16777472, 1103806660864, 20282719088661491769015976067072, 18446744073709551616, 20361637766165934761545090203648, 20282409603651670423947251286016, 72057594054705408, 1208925819897203663044608, 310698658007443667056328960, 281474993487872, 4722366482869645279232]

def colN : List ℕ := [72340172838076672, 20361637766184453563208559558656, 4722366482869645279488, 310693954087986346097377536, 72058697844523008, 1213666704899166567464960, 20361637770888301244414735417344, 20361947251175756106609536794624, 1213666704899166567399680, 79537647542532708210954993920, 79537647524085682662268797184, 20282719088661491769015976067072, 281474993488128, 4722366482869645213952, 20282410812596009122822973620224, 1099511627776, 20282719088661491769015976067072, 20282410817299856522549877800960, 282578800082944, 1208925819614629191483392, 309489732187829037881688064, 20361947255898122589479165231104, 1208944266358702884257792, 1208925819896108463226880, 79228162514264619072815628288, 0, 18446744073709551616, 0, 79228162514336395187581878272, 72057594037927936, 0, 0]

def colA : List ℕ := [20361948464824014544281178013953, 20361637770906820047177716400129, 20361637770906820327557459673345, 310693954087986346097443073, 79538856449977355989304803329, 310698676526526809780584449, 20361637770906747988488461811713, 20361947251194274909381090869249, 20361948464842461287251080970497, 79537652264899191080600273153, 79537647524158022835090030849, 20282720302328196668186838433793, 20282410817318375604588812173569, 20282719093402305278533836013825, 20282410812596009122822973620225, 79228162514336396287110283265, 20282720297587311665124422451456, 20282410817299856522549877801216, 79538861190718806813598286080, 79229371440156009821068329216, 309489732187829037881688064, 20361947255898122589479182008576, 1208944266359806690918656, 20282720297587311665124439293952, 79228162532711363146525179904, 20361637766165934761545090203648, 20282409603670117168020960837632, 72057594054705408, 79229371440156292391244922880, 310698658079501261094256896, 281474993487872, 4722366482869645279232]

def S1 : ℕ := 1323526650214741392318648306057025

def Rm1 : ℕ := 305429226972655366069397023035151

/-- The search with the tables of `P4`. -/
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
theorem search_of (c0 : goP 27 5 1323605878377237137853474590899525 264626101880437660352326444715275 0 = true) (c1 : goP 27 5 1323446800664337471376287359384899 264626101880437660352326444715275 16 = true) (c2 : goP 27 5 1323606499765145313826166785523523 264626101880437660352326444715275 8 = true) (c3 : goP 27 5 1323447422052245647348979554008897 264626101880437660352326444715275 24 = true) (c4 : goP 27 5 1282882602854312963129838252670787 264626101880437660352326444715275 4 = true) (c5 : goP 27 5 1282723525141413296652651021156161 264626101880437660352326444715275 20 = true) (c6 : goP 27 5 1282883224242221139102530447294785 264626101880437660352326444715275 12 = true) (c7 : goP 27 5 1282724146529321472625343215780159 264626101880437660352326444715275 28 = true) (c8 : goP 27 5 1364329153900161312011953396333891 264626101880437660352326444715275 2 = true) (c9 : goP 27 5 1364170076187261645534766164819265 264626101880437660352326444715275 18 = true) (c10 : goP 27 5 1364329775288069487984645590957889 264626101880437660352326444715275 10 = true) (c11 : goP 27 5 1364170697575169821507458359443263 264626101880437660352326444715275 26 = true) (c12 : goP 27 5 1323605878377237137288317058105153 264626101880437660352326444715275 6 = true) (c13 : goP 27 5 1323446800664337470811129826590527 264626101880437660352326444715275 22 = true) (c14 : goP 27 5 1323606499765145313261009252729151 264626101880437660352326444715275 14 = true) (c15 : goP 27 5 1323447422052245646783822021214525 264626101880437660352326444715275 30 = true) :
    goP 31 1 S1 Rm1 0 = true :=
  go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c0, c1⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c2, c3⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c4, c5⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c6, c7⟩)⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c8, c9⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c10, c11⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c12, c13⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c14, c15⟩)⟩)⟩)⟩)

theorem c0 : goP 27 5 1323605878377237137853474590899525 264626101880437660352326444715275 0 = true := by decide +kernel

theorem c1 : goP 27 5 1323446800664337471376287359384899 264626101880437660352326444715275 16 = true := by decide +kernel

theorem c2 : goP 27 5 1323606499765145313826166785523523 264626101880437660352326444715275 8 = true := by decide +kernel

theorem c3 : goP 27 5 1323447422052245647348979554008897 264626101880437660352326444715275 24 = true := by decide +kernel

theorem c4 : goP 27 5 1282882602854312963129838252670787 264626101880437660352326444715275 4 = true := by decide +kernel

theorem c5 : goP 27 5 1282723525141413296652651021156161 264626101880437660352326444715275 20 = true := by decide +kernel

theorem c6 : goP 27 5 1282883224242221139102530447294785 264626101880437660352326444715275 12 = true := by decide +kernel

theorem c7 : goP 27 5 1282724146529321472625343215780159 264626101880437660352326444715275 28 = true := by decide +kernel

theorem c8 : goP 27 5 1364329153900161312011953396333891 264626101880437660352326444715275 2 = true := by decide +kernel

theorem c9 : goP 27 5 1364170076187261645534766164819265 264626101880437660352326444715275 18 = true := by decide +kernel

theorem c10 : goP 27 5 1364329775288069487984645590957889 264626101880437660352326444715275 10 = true := by decide +kernel

theorem c11 : goP 27 5 1364170697575169821507458359443263 264626101880437660352326444715275 26 = true := by decide +kernel

theorem c12 : goP 27 5 1323605878377237137288317058105153 264626101880437660352326444715275 6 = true := by decide +kernel

theorem c13 : goP 27 5 1323446800664337470811129826590527 264626101880437660352326444715275 22 = true := by decide +kernel

theorem c14 : goP 27 5 1323606499765145313261009252729151 264626101880437660352326444715275 14 = true := by decide +kernel

theorem c15 : goP 27 5 1323447422052245646783822021214525 264626101880437660352326444715275 30 = true := by decide +kernel

theorem search : goP 31 1 S1 Rm1 0 = true := search_of c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15

/-- Completeness: every `±1` vector in the kernel of `P4` is, up to sign, listed. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 →
    x ∈ Vset V ∨ -x ∈ Vset V :=
  complete_of_go nR mp Q V _ _ _ S1 Rm1 hQi hQ2 hu hP hN hA hS1 hR1 search

/-- Every listed vector is a `±1` vector in the kernel of `P4`. -/
theorem Vset_valid : ∀ y ∈ Vset V, IsSignVec y ∧ PmM nR mp *ᵥ y = 0 :=
  Vset_valid_of nR mp V Vvalid

end MaxDef.W32.P4
