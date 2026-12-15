import MaxDef.Width32.P0
import MaxDef.Width32.P1
import MaxDef.Width32.P2
import MaxDef.Width32.P3
import MaxDef.Width32.P4
import MaxDef.Width32.Basis
import MaxDef.Width32.Cover
import MaxDef.Mix.Pair
import MaxDef.Mix.Double

/-!
# The twelve width-32 certificate records

Records are indexed as in the `proofs` list of the width-32 entry of `code/expanded.json`.
Eleven are `pair` records and one (index 11) is a `double` record.  Each pair record is checked
against `V(P)` through the completeness theorem `vP_complete` of the module of its array `P`.
-/

namespace MaxDef.W32

open Matrix MaxDef

/-- The pair record with deficits `(d, e)` supplies `I d + J e` for `I + J ≤ h`. -/
def PairOK (d e : ℕ) : Prop :=
  ∀ h, IsHadamardOrder h → ∀ I J, I + J ≤ h → DeficitOccurs (32 * h) (I * d + J * e)

/-! ### Record 0: pair, `P0`, deficits `(14, 15)` -/

namespace Rec0

def Alist : List ℕ := [1659460937, 183742244, 970089867, 1014548590, 1015749399, 545232538]

def Blist : List ℕ := [1192713572, 1252758933, 1685685228, 1839468377, 586358315]

def Tlist : List ℤ := [2, 18, 2, 8, 16, -9, 14, -5, -12, 33, -12, 5, -6, -13, -11, -3, -7, 27, -25, -10, -19, 26, -7, 8, 11, -15, 21, 27, -3, 2]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 5 + b) 0

theorem posV : ∀ v ∈ P0.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P0.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P0.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 14
  e := 15
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P0.vP_complete posV

/-- Pair record 0: deficits `I * 14 + J * 15` with `I + J ≤ h`. -/
theorem ok : PairOK 14 15 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec0

/-! ### Record 1: pair, `P0`, deficits `(15, 16)` -/

namespace Rec1

def Alist : List ℕ := [1192713572, 1252758933, 1685685228, 1839468377, 586358315]

def Blist : List ℕ := [911823277, 2087206338, 545232538, 1189911148]

def Tlist : List ℤ := [-19, -3, -10, 15, -2, -8, 8, -16, 11, 15, 10, 17, -21, 3, 0, 5, 15, -7, 18, 19]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 4 + b) 0

theorem posV : ∀ v ∈ P0.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P0.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P0.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 15
  e := 16
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P0.vP_complete posV

/-- Pair record 1: deficits `I * 15 + J * 16` with `I + J ≤ h`. -/
theorem ok : PairOK 15 16 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec1

/-! ### Record 2: pair, `P0`, deficits `(16, 17)` -/

namespace Rec2

def Alist : List ℕ := [1192713572, 2022426966, 492452742, 1685685228]

def Blist : List ℕ := [1295410664, 492452742, 1720139554]

def Tlist : List ℤ := [13, 2, 18, -5, 0, -3, -5, 34, 5, 1, -2, -8]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 3 + b) 0

theorem posV : ∀ v ∈ P0.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P0.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P0.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 16
  e := 17
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P0.vP_complete posV

/-- Pair record 2: deficits `I * 16 + J * 17` with `I + J ≤ h`. -/
theorem ok : PairOK 16 17 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec2

/-! ### Record 3: pair, `P1`, deficits `(17, 18)` -/

namespace Rec3

def Alist : List ℕ := [451602958, 2114767284, 911824143]

def Blist : List ℕ := [451602958, 1008649383]

def Tlist : List ℤ := [35, 4, 1, 3, -3, 5]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 2 + b) 0

theorem posV : ∀ v ∈ P1.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P1.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P1.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 17
  e := 18
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P1.vP_complete posV

/-- Pair record 3: deficits `I * 17 + J * 18` with `I + J ≤ h`. -/
theorem ok : PairOK 17 18 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec3

/-! ### Record 4: pair, `P2`, deficits `(18, 19)` -/

namespace Rec4

def Alist : List ℕ := [1490379934, 760648378]

def Blist : List ℕ := [762854097]

def Tlist : List ℤ := [-11, 3]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 1 + b) 0

theorem posV : ∀ v ∈ P2.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P2.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P2.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 18
  e := 19
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P2.vP_complete posV

/-- Pair record 4: deficits `I * 18 + J * 19` with `I + J ≤ h`. -/
theorem ok : PairOK 18 19 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec4

/-! ### Record 5: pair, `P3`, deficits `(8, 12)` -/

namespace Rec5

def Alist : List ℕ := [1264375854, 394785862, 819899082, 1102824269, 1522050292, 837967412, 2026082727, 1982495116, 1659215192, 767081731, 456333531]

def Blist : List ℕ := [1904988359, 1205978978, 389704394, 1522050292, 1264375854, 837967412, 767081731]

def Tlist : List ℤ := [0, 0, 0, 0, 64, 0, 0, 24, 16, 8, 0, 0, 0, 0, 8, -16, 24, 0, 0, 0, 0, 24, 16, 8, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 32, 0, -32, 0, 0, 0, 0, 8, -16, 24, 0, 0, 0, 0, -8, 16, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 8, -16, 24, 0, 0, 0, 0]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 7 + b) 0

theorem posV : ∀ v ∈ P3.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P3.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P3.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 8
  e := 12
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P3.vP_complete posV

/-- Pair record 5: deficits `I * 8 + J * 12` with `I + J ≤ h`. -/
theorem ok : PairOK 8 12 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec5

/-! ### Record 6: pair, `P0`, deficits `(12, 15)` -/

namespace Rec6

def Alist : List ℕ := [1731760003, 911078788, 631752269, 183742244, 1015749399, 1808047134, 970089867, 1014548590]

def Blist : List ℕ := [1192713572, 1252758933, 1685685228, 1839468377, 586358315]

def Tlist : List ℤ := [-2, 9, 4, 6, 3, 4, -3, 6, -31, -7, 8, 2, 4, 23, -2, -6, 18, 0, -4, 24, -18, 18, 8, 0, 4, 6, 17, 0, 4, 3, -8, 5, -18, 6, -15, -6, -5, 18, -16, -11]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 5 + b) 0

theorem posV : ∀ v ∈ P0.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P0.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P0.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 12
  e := 15
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P0.vP_complete posV

/-- Pair record 6: deficits `I * 12 + J * 15` with `I + J ≤ h`. -/
theorem ok : PairOK 12 15 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec6

/-! ### Record 7: pair, `P3`, deficits `(8, 17)` -/

namespace Rec7

def Alist : List ℕ := [1264375854, 394785862, 819899082, 1102824269, 1522050292, 837967412, 2026082727, 1982495116, 1659215192, 767081731, 456333531]

def Blist : List ℕ := [1517427132, 389704394]

def Tlist : List ℤ := [20, 0, -6, 8, 2, 24, -2, 8, 4, 0, 16, 0, 0, -32, 2, 24, -2, -24, -8, 0, 6, 24]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 2 + b) 0

theorem posV : ∀ v ∈ P3.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P3.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P3.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 8
  e := 17
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P3.vP_complete posV

/-- Pair record 7: deficits `I * 8 + J * 17` with `I + J ≤ h`. -/
theorem ok : PairOK 8 17 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec7

/-! ### Record 8: pair, `P0`, deficits `(12, 14)` -/

namespace Rec8

def Alist : List ℕ := [1731760003, 911078788, 631752269, 183742244, 1015749399, 1808047134, 970089867, 1014548590]

def Blist : List ℕ := [1659460937, 183742244, 970089867, 1014548590, 1015749399, 545232538]

def Tlist : List ℤ := [-3, 1, 2, 1, 3, 8, 1, 5, 2, 5, -1, 8, 8, -5, -5, -8, -3, 8, 7, 9, 4, 3, 3, 0, -7, 3, 8, -3, 17, 0, 3, -1, -2, -1, -3, 8, -3, 4, 5, 1, 8, 0, -2, 3, 1, 6, -3, 0]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 6 + b) 0

theorem posV : ∀ v ∈ P0.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P0.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P0.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 12
  e := 14
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P0.vP_complete posV

/-- Pair record 8: deficits `I * 12 + J * 14` with `I + J ≤ h`. -/
theorem ok : PairOK 12 14 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec8

/-! ### Record 9: pair, `P3`, deficits `(8, 14)` -/

namespace Rec9

def Alist : List ℕ := [1264375854, 394785862, 819899082, 1102824269, 1522050292, 837967412, 2026082727, 1982495116, 1659215192, 767081731, 456333531]

def Blist : List ℕ := [927276739, 837967412, 510798762, 767081731, 2026082727]

def Tlist : List ℤ := [-8, 0, 0, 0, 0, 19, 0, -12, 0, -4, 9, 0, 12, 0, -12, -13, 0, -12, 0, -4, -32, 0, 0, 0, 0, 0, 64, 0, 0, 0, -4, 0, -16, 0, 16, -7, 0, 12, 0, -12, 7, 0, -12, 0, 12, 0, 0, 0, 64, 0, 1, 0, 12, 0, -12]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 5 + b) 0

theorem posV : ∀ v ∈ P3.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P3.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P3.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 8
  e := 14
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P3.vP_complete posV

/-- Pair record 9: deficits `I * 8 + J * 14` with `I + J ≤ h`. -/
theorem ok : PairOK 8 14 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec9

/-! ### Record 10: pair, `P3`, deficits `(8, 15)` -/

namespace Rec10

def Alist : List ℕ := [1264375854, 394785862, 819899082, 1102824269, 1522050292, 837967412, 2026082727, 1982495116, 1659215192, 767081731, 456333531]

def Blist : List ℕ := [1336469836, 1490465070, 1042495883, 1904988359]

def Tlist : List ℤ := [7, 7, 2, -1, 4, -9, 0, 32, -5, 4, 6, 11, 15, 2, -6, 3, 13, 13, -2, -3, -12, 4, -12, 0, -12, 16, -4, -8, 17, 2, 10, 1, -1, 6, -2, -9, 12, -4, 12, 0, 8, -7, 16, 4]

def Tf (a b : ℕ) : ℤ := Tlist.getD (a * 4 + b) 0

theorem posV : ∀ v ∈ P3.V,
    0 < Fq Alist.length Blist.length (rowOf Alist) (rowOf Blist) Tf (ofMaskV v) := by
  decide +kernel

def pd : PairData where
  nP := P3.nR
  nA := Alist.length
  nB := Blist.length
  P := rowOf P3.mp
  A := rowOf Alist
  B := rowOf Blist
  T := Tf
  d := 8
  e := 15
  hdA := by decide
  hdB := by decide
  sP := fun p _ => rowOf_sign _ _
  sA := fun a _ => rowOf_sign _ _
  sB := fun b _ => rowOf_sign _ _
  orthA := by decide +kernel
  orthB := by decide +kernel
  pos := pos_of_V _ _ _ _ _ P3.vP_complete posV

/-- Pair record 10: deficits `I * 8 + J * 15` with `I + J ≤ h`. -/
theorem ok : PairOK 8 15 := fun h hh I J hIJ =>
  pair_occurs pd hh HB32 HB32_sign HB32_orth HB32_col I J hIJ

end Rec10

/-! ### Record 11: double, `P4`, deficit 21 -/

namespace Rec11

/-- Pairs of masks `(x_j, y_j)`, flattened. -/
def Clist : List ℕ := [1833256397, 3311788709, 1690070928, 2329241174, 1965726121, 1641255830, 1641255830, 902155596, 1520824714, 2997257916, 1122443105, 1520824714, 690956047, 3125990849, 1122443105, 2774142581, 1297709379, 2794698858, 2018933292, 2018933292, 1520824714, 1297709379, 983178586, 2896391045, 1716954315, 1589774559, 1965726121, 2653711465, 1690070928, 1965726121, 1641255830, 3392811699, 2018933292, 2276034003]

def Cx (j : ℕ) : Fin 32 → ℤ := rowOf Clist (2 * j)

def Cy (j : ℕ) : Fin 32 → ℤ := rowOf Clist (2 * j + 1)

theorem hmax : ∀ v1 ∈ P4.V, ∀ v2 ∈ P4.V,
    ∀ x ∈ [ofMaskV v1, -ofMaskV v1], ∀ y ∈ [ofMaskV v2, -ofMaskV v2],
    ∃ j < 17, Cx j ⬝ᵥ x + Cy j ⬝ᵥ y ≠ 0 := by
  decide +kernel

def dd : DoubleData where
  nP := P4.nR
  nC := 17
  P := rowOf P4.mp
  Cx := Cx
  Cy := Cy
  d := 21
  hd := by decide
  sP := fun p _ => rowOf_sign _ _
  sCx := fun j _ => rowOf_sign _ _
  sCy := fun j _ => rowOf_sign _ _
  orthP := by decide +kernel
  CP := by decide +kernel
  orthC := by decide +kernel
  maxC := by
    intro u v hu hv hPu hPv
    obtain ⟨v1, hv1, e1⟩ := vcomplete' P4.vP_complete u hu hPu
    obtain ⟨v2, hv2, e2⟩ := vcomplete' P4.vP_complete v hv hPv
    have := hmax v1 hv1 v2 hv2 u (by rcases e1 with h | h <;> simp [h]) v
      (by rcases e2 with h | h <;> simp [h])
    exact this

/-- The double record: deficit `21` at every length `32 h` with `h ≥ 2`. -/
theorem ok : ∀ h, 2 ≤ h → IsHadamardOrder h → DeficitOccurs (32 * h) 21 :=
  fun h hh2 hh => double_occurs dd hh2 hh HB32 HB32_sign HB32_orth HB32_col

end Rec11

theorem pairOK_all : ∀ p ∈ pairList, PairOK p.1 p.2 := by
  intro p hp
  simp [pairList] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rec0.ok
  · exact Rec1.ok
  · exact Rec2.ok
  · exact Rec3.ok
  · exact Rec4.ok
  · exact Rec5.ok
  · exact Rec6.ok
  · exact Rec7.ok
  · exact Rec8.ok
  · exact Rec9.ok
  · exact Rec10.ok

end MaxDef.W32
