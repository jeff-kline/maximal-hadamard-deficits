import MaxDef.Width32.Common

/-!
# Width 32, array P3: completeness of the vector set

Array `P3` has 13 rows of length 32.  It is the row array of the width-32 certificate records
with indices [5, 7, 9, 10] of `code/expanded.json` (record index within the width-32 list).

Mirror of this exact search outside Lean: nodes = 303075, pruning rows = 13, solutions up to
sign `|V| = 28`, chunk depth 4 (16 chunks).
-/

set_option profiler true
set_option profiler.threshold 200
set_option maxHeartbeats 1000000

namespace MaxDef.W32.P3

open MaxDef.W32 Matrix

/-- Number of rows of `P3`. -/
def nR : ℕ := 13

/-- Row masks of `P3` (bit `j` set: entry `-1` at column `j`). -/
def mp : List ℕ := [0, 65535, 594420087, 1831241374, 932495801, 1763143136, 1850929745, 1431022649, 1156933783, 1012483422, 426636176, 1519275795, 216945897]

/-- Pruning rows `(i, k, s)` denote `(P_i + s P_k)/2`. -/
def Q : List (ℕ × ℕ × ℤ) := [(0, 1, -1), (1, 12, -1), (2, 4, -1), (2, 11, 1), (3, 5, -1), (3, 6, -1), (4, 12, 1), (6, 9, -1), (6, 10, 1), (7, 8, -1), (7, 10, -1), (8, 12, -1), (9, 12, -1)]

/-- Representatives of the solutions with first entry `1`, as masks (bit set: entry `-1`). -/
def V : List ℕ := [389704394, 394785862, 510798762, 819899082, 837967412, 851942612, 899897970, 1205978978, 1264375854, 1303943538, 1336469836, 1369370702, 1373291238, 1396332764, 1490465070, 1517427132, 1522050292, 1659215192, 1982495116, 2268884568, 2389978936, 2393105716, 2960579634, 3192143026, 3252471412, 3367690556, 3527885564, 3838633764]

def colP : List ℕ := [79228162514264338693055578113, 4740885566012369403905, 4740885566012369403905, 309485028340146736489103361, 1, 79537647542532426740273250305, 309485009821346172531376129, 79229376162450435092380712961, 1208925891672227507601409, 1208925819896104151416833, 309485028340146736472260609, 18447025552981229569, 79538856449905298390971842561, 282578783305729, 1213648186098602626580481, 16842753, 72339073326383104, 79537647524085682662268731648, 79229376162450435092363870464, 309485009893402662762709248, 4722366483973468651520, 79229376162450435092363870464, 1099511628032, 79228167255077564536898781440, 0, 1099511627776, 16843008, 310693935640959697899487488, 72057594037993472, 0, 281474976710656, 18447025548703039488]

def colN : List ℕ := [1208925891953698206121984, 79537647524085683766092169472, 79537647524085683766075392256, 1213648186380077603225600, 79537647542532426740290027776, 1213648186378973796630528, 65536, 282574488338432, 79228162514264337593560727808, 18518801672042447104, 1213648186098598331547648, 310693935640959697899487488, 18518801667747479552, 309485028340146736472326400, 18447025548686262272, 4740885284541687660800, 79537647524085682662268731392, 1213648258155092874690560, 282574505115648, 4722366482869662056448, 79537647524085682662268731392, 1103806660608, 18446744073709617152, 281474976710656, 4722366483969156841472, 72057594054705152, 1208925819896108446384128, 18446744073709551616, 79228167236630820463189164032, 79228162514264337593543950336, 310693935713017291937415168, 0]

def colA : List ℕ := [79229371440156292391261700097, 79537652264971249778461573377, 79537652264971249778444796161, 310698676526526814092328961, 79537647542532426740290027777, 79538861190718805714069880833, 309485009821346172531441665, 79229376162450717666869051393, 79229371440156009821068329217, 1208944338697776193863937, 310698676526245334803808257, 310693954087985250880717057, 79538856468424100058719322113, 309485028340429315255632129, 1213666633124151312842753, 4740885284541704503553, 79537647524158021735595114496, 79538861172343837755143422208, 79229376162450717666868986112, 309489732259885532424765696, 79537652246452166635737382912, 79229376162450436196170531072, 18446745173221245184, 79228167255077846011875492096, 4722366483969156841472, 72058693566332928, 1208925819896108463227136, 310693954087703771609039104, 79228167236702878057227157504, 79228162514264337593543950336, 310693935713298766914125824, 18447025548703039488]

def S1 : ℕ := 5169714069798987707083571347521

def Rm1 : ℕ := 1193392407612497538130918772751

/-- The search with the tables of `P3`. -/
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
theorem search_of (c0 : goP 27 5 4931409408070208811494738443589 954468756863496085019630046475 0 = true) (c1 : goP 27 5 5090484703155273664975318499139 954468756863496085019630046475 16 = true) (c2 : goP 27 5 4930792865309901278176966688067 954468756863496085019630046475 8 = true) (c3 : goP 27 5 5089868160394966131657546743617 954468756863496085019630046475 24 = true) (c4 : goP 27 5 5090484693636609047002150420291 954468756863496085019630046475 4 = true) (c5 : goP 27 5 5249559988721673900482730475841 954468756863496085019630046475 20 = true) (c6 : goP 27 5 5089868150876301513684378664769 954468756863496085019630046475 12 = true) (c7 : goP 27 5 5248943445961366367164958720319 954468756863496085019630046475 28 = true) (c8 : goP 27 5 5090484693636609047002183974723 954468756863496085019630046475 2 = true) (c9 : goP 27 5 5249559988721673900482764030273 954468756863496085019630046475 18 = true) (c10 : goP 27 5 5089868150876301513684412219201 954468756863496085019630046475 10 = true) (c11 : goP 27 5 5248943445961366367164992274751 954468756863496085019630046475 26 = true) (c12 : goP 27 5 5249559979203009282509595951425 954468756863496085019630046475 6 = true) (c13 : goP 27 5 5408635274288074135990176006975 954468756863496085019630046475 22 = true) (c14 : goP 27 5 5248943436442701749191824195903 954468756863496085019630046475 14 = true) (c15 : goP 27 5 5408018731527766602672404251453 954468756863496085019630046475 30 = true) :
    goP 31 1 S1 Rm1 0 = true :=
  go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c0, c1⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c2, c3⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c4, c5⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c6, c7⟩)⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c8, c9⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c10, c11⟩)⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c12, c13⟩), go_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr ⟨c14, c15⟩)⟩)⟩)⟩)

theorem c0 : goP 27 5 4931409408070208811494738443589 954468756863496085019630046475 0 = true := by decide +kernel

theorem c1 : goP 27 5 5090484703155273664975318499139 954468756863496085019630046475 16 = true := by decide +kernel

theorem c2 : goP 27 5 4930792865309901278176966688067 954468756863496085019630046475 8 = true := by decide +kernel

theorem c3 : goP 27 5 5089868160394966131657546743617 954468756863496085019630046475 24 = true := by decide +kernel

theorem c4 : goP 27 5 5090484693636609047002150420291 954468756863496085019630046475 4 = true := by decide +kernel

theorem c5 : goP 27 5 5249559988721673900482730475841 954468756863496085019630046475 20 = true := by decide +kernel

theorem c6 : goP 27 5 5089868150876301513684378664769 954468756863496085019630046475 12 = true := by decide +kernel

theorem c7 : goP 27 5 5248943445961366367164958720319 954468756863496085019630046475 28 = true := by decide +kernel

theorem c8 : goP 27 5 5090484693636609047002183974723 954468756863496085019630046475 2 = true := by decide +kernel

theorem c9 : goP 27 5 5249559988721673900482764030273 954468756863496085019630046475 18 = true := by decide +kernel

theorem c10 : goP 27 5 5089868150876301513684412219201 954468756863496085019630046475 10 = true := by decide +kernel

theorem c11 : goP 27 5 5248943445961366367164992274751 954468756863496085019630046475 26 = true := by decide +kernel

theorem c12 : goP 27 5 5249559979203009282509595951425 954468756863496085019630046475 6 = true := by decide +kernel

theorem c13 : goP 27 5 5408635274288074135990176006975 954468756863496085019630046475 22 = true := by decide +kernel

theorem c14 : goP 27 5 5248943436442701749191824195903 954468756863496085019630046475 14 = true := by decide +kernel

theorem c15 : goP 27 5 5408018731527766602672404251453 954468756863496085019630046475 30 = true := by decide +kernel

theorem search : goP 31 1 S1 Rm1 0 = true := search_of c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15

/-- Completeness: every `±1` vector in the kernel of `P3` is, up to sign, listed. -/
theorem vP_complete : ∀ x : Fin 32 → ℤ, IsSignVec x → PmM nR mp *ᵥ x = 0 →
    x ∈ Vset V ∨ -x ∈ Vset V :=
  complete_of_go nR mp Q V _ _ _ S1 Rm1 hQi hQ2 hu hP hN hA hS1 hR1 search

/-- Every listed vector is a `±1` vector in the kernel of `P3`. -/
theorem Vset_valid : ∀ y ∈ Vset V, IsSignVec y ∧ PmM nR mp *ᵥ y = 0 :=
  Vset_valid_of nR mp V Vvalid

end MaxDef.W32.P3
