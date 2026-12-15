import Mathlib
import MaxDef.Basic
import MaxDef.Mix.Had
import MaxDef.Mix.Family
import MaxDef.Mix.Cols

/-!
# Pair records (paper Proposition bilinear, with Lemma columns)

`P` over `A` in `I` blocks, `P` over `B` in `J` blocks and a Hadamard matrix of order `32` in the
other blocks of a Hadamard matrix of order `h` give a maximal set of length `32 h` and deficit
`I d + J e`.
-/

namespace MaxDef

open Matrix

/-- The array `P` over `A`, as a function of the row index. -/
def rowC (nP : ℕ) (P A : ℕ → Fin 32 → ℤ) (a : ℕ) : Fin 32 → ℤ :=
  if a < nP then P a else A (a - nP)

/-- The data of a pair record at width `32`. -/
structure PairData where
  nP : ℕ
  nA : ℕ
  nB : ℕ
  P : ℕ → Fin 32 → ℤ
  A : ℕ → Fin 32 → ℤ
  B : ℕ → Fin 32 → ℤ
  T : ℕ → ℕ → ℤ
  d : ℕ
  e : ℕ
  hdA : nP + nA + d = 32
  hdB : nP + nB + e = 32
  sP : ∀ p < nP, IsSignVec (P p)
  sA : ∀ a < nA, IsSignVec (A a)
  sB : ∀ b < nB, IsSignVec (B b)
  orthA : ∀ a < nP + nA, ∀ b < nP + nA, a ≠ b →
    rowC nP P A a ⬝ᵥ rowC nP P A b = 0
  orthB : ∀ a < nP + nB, ∀ b < nP + nB, a ≠ b →
    rowC nP P B a ⬝ᵥ rowC nP P B b = 0
  pos : ∀ x, IsSignVec x → (∀ p < nP, P p ⬝ᵥ x = 0) → 0 < Fq nA nB A B T x

theorem rowC_sign (pd : PairData) (nA : ℕ) (A : ℕ → Fin 32 → ℤ)
    (hA : ∀ a < nA, IsSignVec (A a)) (a : ℕ) (ha : a < pd.nP + nA) (r : Fin 32) :
    rowC pd.nP pd.P A a r = 1 ∨ rowC pd.nP pd.P A a r = -1 := by
  unfold rowC
  by_cases h1 : a < pd.nP
  · rw [if_pos h1]; exact pd.sP a h1 r
  · rw [if_neg h1]; exact hA (a - pd.nP) (by omega) r

theorem sum_range_two (I d e : ℕ) :
    ∀ J, ∑ i ∈ Finset.range (I + J), (if i < I then d else e) = I * d + J * e
  | 0 => by
    have h0 : ∀ i ∈ Finset.range I, (if i < I then d else e) = d :=
      fun i hi => if_pos (Finset.mem_range.mp hi)
    rw [add_zero, Finset.sum_congr rfl h0]
    simp
  | J + 1 => by
    rw [← add_assoc, Finset.sum_range_succ, sum_range_two I d e J, if_neg (by omega)]
    ring

theorem sum_delta (h I J d e : ℕ) (hIJ : I + J ≤ h) :
    ∑ i : Fin h, (if i.val < I then d else if i.val < I + J then e else 0) = I * d + J * e := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if i < I then d else if i < I + J then e else 0) h]
  have h1 : ∑ i ∈ Finset.range (I + J), (if i < I then d else if i < I + J then e else 0)
      = ∑ i ∈ Finset.range h, (if i < I then d else if i < I + J then e else 0) :=
    Finset.sum_subset (fun i hi => by
      simp only [Finset.mem_range] at hi ⊢
      omega) (fun i hi hni => by
      simp only [Finset.mem_range] at hi hni
      rw [if_neg (by omega), if_neg (by omega)])
  rw [← h1, ← sum_range_two I d e J]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases h2 : i < I
  · rw [if_pos h2, if_pos h2]
  · rw [if_neg h2, if_neg h2, if_pos hi]

theorem pair_occurs (pd : PairData) {h : ℕ} (hh : IsHadamardOrder h)
    (HB : ℕ → Fin 32 → ℤ) (hBs : ∀ a < 32, IsSignVec (HB a))
    (hBo : ∀ a < 32, ∀ b < 32, a ≠ b → HB a ⬝ᵥ HB b = 0)
    (hBc : ∀ r s, ∑ a ∈ Finset.range 32, HB a r * HB a s = if r = s then 32 else 0)
    (I J : ℕ) (hIJ : I + J ≤ h) :
    DeficitOccurs (32 * h) (I * pd.d + J * pd.e) := by
  obtain ⟨hpos, H, hs, hH⟩ := hh
  let m : Fin h → ℕ := fun i =>
    if i.val < I then pd.nP + pd.nA else if i.val < I + J then pd.nP + pd.nB else 32
  let C : Fin h → ℕ → Fin 32 → ℤ := fun i =>
    if i.val < I then rowC pd.nP pd.P pd.A
    else if i.val < I + J then rowC pd.nP pd.P pd.B else HB
  let δ : Fin h → ℕ := fun i =>
    if i.val < I then pd.d else if i.val < I + J then pd.e else 0
  have hblk : ∀ i, (m i = pd.nP + pd.nA ∧ C i = rowC pd.nP pd.P pd.A) ∨
      (m i = pd.nP + pd.nB ∧ C i = rowC pd.nP pd.P pd.B) ∨ (m i = 32 ∧ C i = HB) := by
    intro i
    simp only [m, C]
    split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hpt : ∀ i, m i + δ i = 32 := by
    intro i
    simp only [m, δ]
    have := pd.hdA
    have := pd.hdB
    split_ifs <;> omega
  have hsumδ : ∑ i : Fin h, δ i = I * pd.d + J * pd.e := sum_delta h I J pd.d pd.e hIJ
  have hmδ : ∑ i : Fin h, m i + ∑ i : Fin h, δ i = 32 * h := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hF : ∀ (i : Fin h) (z : Fin 32 → ℤ), (∀ a < m i, C i a ⬝ᵥ z = 0) →
      (∀ p < pd.nP, pd.P p ⬝ᵥ z = 0) ∧ Fq pd.nA pd.nB pd.A pd.B pd.T z = 0 := by
    intro i z hz
    rcases hblk i with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hz
      refine ⟨fun p hp => ?_, ?_⟩
      · have := hz p (by have := pd.hdA; omega)
        unfold rowC at this
        rwa [if_pos hp] at this
      · have hA0 : ∀ a < pd.nA, pd.A a ⬝ᵥ z = 0 := by
          intro a ha
          have := hz (pd.nP + a) (by omega)
          unfold rowC at this
          rwa [if_neg (by omega), Nat.add_sub_cancel_left] at this
        unfold Fq
        exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
          rw [hA0 a (Finset.mem_range.mp ha), zero_mul, zero_mul]
    · rw [e1, e2] at hz
      refine ⟨fun p hp => ?_, ?_⟩
      · have := hz p (by have := pd.hdB; omega)
        unfold rowC at this
        rwa [if_pos hp] at this
      · have hB0 : ∀ b < pd.nB, pd.B b ⬝ᵥ z = 0 := by
          intro b hb
          have := hz (pd.nP + b) (by omega)
          unfold rowC at this
          rwa [if_neg (by omega), Nat.add_sub_cancel_left] at this
        unfold Fq
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => by
          rw [hB0 b (Finset.mem_range.mp hb), mul_zero]
    · rw [e1, e2] at hz
      have hz0 : z = 0 := kill_full HB hBc z hz
      subst hz0
      refine ⟨fun p _ => by simp, ?_⟩
      unfold Fq
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp
  refine occurs_of_family (32 * h) (I * pd.d + J * pd.e) (by simp) ?_ (by omega)
    (Dvd.dvd.mul_right (by norm_num) h) (mixRow H C m) ?_ ?_ ?_
  · simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  · intro p q
    refine mixRow_sign hs C m ?_ p q
    intro i a r ha
    rcases hblk i with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2]; exact rowC_sign pd pd.nA pd.A pd.sA a (by rw [e1] at ha; exact ha) r
    · rw [e2]; exact rowC_sign pd pd.nB pd.B pd.sB a (by rw [e1] at ha; exact ha) r
    · rw [e2]; rw [e1] at ha; exact hBs a ha r
  · intro p q hpq
    refine mixRow_orth hH C m ?_ p q hpq
    intro i a b ha hb hab
    rcases hblk i with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1] at ha hb
      rw [e2]
      exact pd.orthA a ha b hb hab
    · rw [e1] at ha hb
      rw [e2]
      exact pd.orthB a ha b hb hab
    · rw [e1] at ha hb
      rw [e2]
      exact hBo a ha b hb hab
  · intro x hx
    exact mix_maximal hpos hH C m pd.nP pd.P pd.nA pd.nB pd.A pd.B pd.T
      (fun i z hz => (hF i z hz).1) (fun i z hz => (hF i z hz).2) pd.pos x hx

end MaxDef
