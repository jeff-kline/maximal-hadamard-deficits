import Mathlib
import MaxDef.Basic
import MaxDef.Mix.Had
import MaxDef.Mix.Family
import MaxDef.Mix.Cols

/-!
# The two-block lift (paper Section 3.2)

`s = (w₁ + w₂)/2`, `t = (w₁ - w₂)/2`, `Φ(u, v) = u ⊗ s + v ⊗ t`; Lemma lift.
-/

namespace MaxDef

open Matrix

section Lift

variable {h : ℕ} (H : Matrix (Fin h) (Fin h) ℤ) (i0 i1 : Fin h)

/-- `s = (w₁ + w₂)/2`: equals `w₁` where `w₁ = w₂` and vanishes elsewhere. -/
def sH (k : Fin h) : ℤ := if H i0 k = H i1 k then H i0 k else 0

/-- `t = (w₁ - w₂)/2`. -/
def tH (k : Fin h) : ℤ := if H i0 k = H i1 k then 0 else H i0 k

/-- `Φ(u, v) = u ⊗ s + v ⊗ t`. -/
def Phi (u v : Fin 32 → ℤ) (q : Fin 32 × Fin h) : ℤ :=
  u q.1 * sH H i0 i1 q.2 + v q.1 * tH H i0 i1 q.2

variable {H i0 i1}

theorem st_facts (hs : IsSignMat H) (k : Fin h) :
    sH H i0 i1 k * tH H i0 i1 k = 0 ∧ 2 * sH H i0 i1 k = H i0 k + H i1 k ∧
    2 * tH H i0 i1 k = H i0 k - H i1 k ∧
    sH H i0 i1 k * sH H i0 i1 k + tH H i0 i1 k * tH H i0 i1 k = 1 ∧
    sH H i0 i1 k * sH H i0 i1 k - tH H i0 i1 k * tH H i0 i1 k = H i0 k * H i1 k := by
  rcases hs i0 k with h0 | h0 <;> rcases hs i1 k with h1 | h1 <;> norm_num [sH, tH, h0, h1]

theorem Phi_sign (hs : IsSignMat H) {u v : Fin 32 → ℤ} (hu : IsSignVec u) (hv : IsSignVec v)
    (q : Fin 32 × Fin h) : Phi H i0 i1 u v q = 1 ∨ Phi H i0 i1 u v q = -1 := by
  rcases hu q.1 with a | a <;> rcases hv q.1 with b | b <;> rcases hs i0 q.2 with c | c <;>
    rcases hs i1 q.2 with d | d <;> simp [Phi, sH, tH, a, b, c, d]

theorem cs_eq (hs : IsSignMat H) (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (hne : i0 ≠ i1) :
    ∑ k, sH H i0 i1 k * sH H i0 i1 k = ∑ k, tH H i0 i1 k * tH H i0 i1 k := by
  have e := orth_entries hH i0 i1
  rw [if_neg hne] at e
  have h2 : ∑ k, (sH H i0 i1 k * sH H i0 i1 k - tH H i0 i1 k * tH H i0 i1 k) = 0 := by
    rw [← e]
    exact Finset.sum_congr rfl fun k _ => (st_facts hs k).2.2.2.2
  rw [Finset.sum_sub_distrib] at h2
  linarith

theorem cs_sum (hs : IsSignMat H) :
    ∑ k, sH H i0 i1 k * sH H i0 i1 k + ∑ k, tH H i0 i1 k * tH H i0 i1 k = (h : ℤ) := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => (st_facts (i0 := i0) (i1 := i1) hs k).2.2.2.1]
  simp

theorem cs_pos (hpos : 0 < h) (hs : IsSignMat H)
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (hne : i0 ≠ i1) :
    0 < ∑ k, sH H i0 i1 k * sH H i0 i1 k := by
  have a := cs_eq hs hH hne
  have b := cs_sum (H := H) (i0 := i0) (i1 := i1) hs
  have : (0 : ℤ) < h := by exact_mod_cast hpos
  linarith

theorem Phi_dot (hs : IsSignMat H) (u v u' v' : Fin 32 → ℤ) :
    ∑ q, Phi H i0 i1 u v q * Phi H i0 i1 u' v' q
      = (∑ k, sH H i0 i1 k * sH H i0 i1 k) * (u ⬝ᵥ u')
        + (∑ k, tH H i0 i1 k * tH H i0 i1 k) * (v ⬝ᵥ v') := by
  rw [Fintype.sum_prod_type]
  have hr : ∀ r : Fin 32, ∑ k, Phi H i0 i1 u v (r, k) * Phi H i0 i1 u' v' (r, k)
      = u r * u' r * (∑ k, sH H i0 i1 k * sH H i0 i1 k)
        + v r * v' r * (∑ k, tH H i0 i1 k * tH H i0 i1 k) := by
    intro r
    have hp : ∀ k, Phi H i0 i1 u v (r, k) * Phi H i0 i1 u' v' (r, k)
        = u r * u' r * (sH H i0 i1 k * sH H i0 i1 k)
          + v r * v' r * (tH H i0 i1 k * tH H i0 i1 k) := by
      intro k
      have h0 := (st_facts (i0 := i0) (i1 := i1) hs k).1
      simp only [Phi]
      linear_combination (u r * v' r + v r * u' r) * h0
    rw [Finset.sum_congr rfl fun k _ => hp k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  simp only [dotProduct]
  ring

theorem Phi_full (hs : IsSignMat H) (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (i : Fin h) (hi0 : i ≠ i0) (hi1 : i ≠ i1) (u v c : Fin 32 → ℤ) :
    ∑ q, Phi H i0 i1 u v q * (c q.1 * H i q.2) = 0 := by
  have e0 := orth_entries hH i0 i
  have e1 := orth_entries hH i1 i
  rw [if_neg (Ne.symm hi0)] at e0
  rw [if_neg (Ne.symm hi1)] at e1
  have hS : ∑ k, sH H i0 i1 k * H i k = 0 := by
    have h2 : 2 * ∑ k, sH H i0 i1 k * H i k = 0 := by
      rw [Finset.mul_sum]
      have : ∑ k, 2 * (sH H i0 i1 k * H i k) = ∑ k, H i0 k * H i k + ∑ k, H i1 k * H i k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          linear_combination (H i k) * (st_facts (i0 := i0) (i1 := i1) hs k).2.1
      rw [this, e0, e1] <;> norm_num
    omega
  have hT : ∑ k, tH H i0 i1 k * H i k = 0 := by
    have h2 : 2 * ∑ k, tH H i0 i1 k * H i k = 0 := by
      rw [Finset.mul_sum]
      have : ∑ k, 2 * (tH H i0 i1 k * H i k) = ∑ k, H i0 k * H i k - ∑ k, H i1 k * H i k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          linear_combination (H i k) * (st_facts (i0 := i0) (i1 := i1) hs k).2.2.1
      rw [this, e0, e1] <;> norm_num
    omega
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hp : ∀ k, Phi H i0 i1 u v (r, k) * (c r * H i k)
      = u r * c r * (sH H i0 i1 k * H i k) + v r * c r * (tH H i0 i1 k * H i k) := by
    intro k
    simp only [Phi]
    ring
  rw [Finset.sum_congr rfl fun k _ => hp k, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hS, hT]
  simp

theorem exists_eq (hpos : 0 < h) (hs : IsSignMat H)
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (hne : i0 ≠ i1) :
    ∃ k, H i0 k = H i1 k := by
  by_contra hall
  push_neg at hall
  have e := orth_entries hH i0 i1
  rw [if_neg hne] at e
  have hk : ∀ k, H i0 k * H i1 k = -1 := by
    intro k
    rcases hs i0 k with a | a <;> rcases hs i1 k with b | b
    · exact absurd (by rw [a, b]) (hall k)
    · rw [a, b] <;> norm_num
    · rw [a, b] <;> norm_num
    · exact absurd (by rw [a, b]) (hall k)
  rw [Finset.sum_congr rfl fun k _ => hk k] at e
  simp at e
  omega

theorem exists_ne (hpos : 0 < h) (hs : IsSignMat H)
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (hne : i0 ≠ i1) :
    ∃ k, H i0 k ≠ H i1 k := by
  by_contra hall
  push_neg at hall
  have e := orth_entries hH i0 i1
  rw [if_neg hne] at e
  have hk : ∀ k, H i0 k * H i1 k = 1 := by
    intro k
    rw [← hall k]
    rcases hs i0 k with a | a <;> rw [a] <;> norm_num
  rw [Finset.sum_congr rfl fun k _ => hk k] at e
  simp at e
  omega

/-- A sign vector on `32 × h` coordinates whose components in blocks other than `i0`, `i1`
vanish is `Φ(u, v)` for sign vectors `u`, `v`. -/
theorem decomp (hpos : 0 < h) (hs : IsSignMat H)
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (hne : i0 ≠ i1)
    (y : Fin 32 × Fin h → ℤ) (hy : IsSignVec y)
    (hz : ∀ i, i ≠ i0 → i ≠ i1 → ∀ r, ∑ k, H i k * y (r, k) = 0) :
    ∃ u v : Fin 32 → ℤ, IsSignVec u ∧ IsSignVec v ∧
      ∀ r k, y (r, k) = u r * sH H i0 i1 k + v r * tH H i0 i1 k := by
  have hhne : (h : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsq : ∀ k, H i0 k * H i0 k = 1 := fun k => by
    rcases hs i0 k with h0 | h0 <;> rw [h0] <;> norm_num
  have key : ∀ r k, (h : ℤ) * (y (r, k) * H i0 k)
      = (∑ k', H i0 k' * y (r, k')) + (H i0 k * H i1 k) * (∑ k', H i1 k' * y (r, k')) := by
    intro r k
    have hl : ∑ i, H i k * (∑ k', H i k' * y (r, k')) = (h : ℤ) * y (r, k) :=
      H_lin hpos hH (fun k' => y (r, k')) k
    have hsum : ∑ i, H i k * (∑ k', H i k' * y (r, k'))
        = H i0 k * (∑ k', H i0 k' * y (r, k')) + H i1 k * (∑ k', H i1 k' * y (r, k')) := by
      have hsub : ∑ i ∈ ({i0, i1} : Finset (Fin h)), H i k * (∑ k', H i k' * y (r, k'))
          = ∑ i, H i k * (∑ k', H i k' * y (r, k')) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have h1 : i ≠ i0 := fun e => hi (by simp [e])
        have h2 : i ≠ i1 := fun e => hi (by simp [e])
        rw [hz i h1 h2 r, mul_zero]
      rw [← hsub]
      exact Finset.sum_pair hne
    have h3 : (h : ℤ) * y (r, k)
        = H i0 k * (∑ k', H i0 k' * y (r, k')) + H i1 k * (∑ k', H i1 k' * y (r, k')) := by
      rw [← hl]; exact hsum
    calc (h : ℤ) * (y (r, k) * H i0 k) = H i0 k * ((h : ℤ) * y (r, k)) := by ring
      _ = H i0 k * (H i0 k * (∑ k', H i0 k' * y (r, k'))
            + H i1 k * (∑ k', H i1 k' * y (r, k'))) := by rw [h3]
      _ = (H i0 k * H i0 k) * (∑ k', H i0 k' * y (r, k'))
            + (H i0 k * H i1 k) * (∑ k', H i1 k' * y (r, k')) := by ring
      _ = _ := by rw [hsq k]; ring
  obtain ⟨k0, hk0⟩ := exists_eq hpos hs hH hne
  obtain ⟨k1, hk1⟩ := exists_ne hpos hs hH hne
  refine ⟨fun r => y (r, k0) * H i0 k0, fun r => y (r, k1) * H i0 k1, ?_, ?_, ?_⟩
  · intro r
    rcases hy (r, k0) with a | a <;> rcases hs i0 k0 with b | b <;> simp [a, b]
  · intro r
    rcases hy (r, k1) with a | a <;> rcases hs i0 k1 with b | b <;> simp [a, b]
  · intro r k
    show y (r, k) = y (r, k0) * H i0 k0 * sH H i0 i1 k + y (r, k1) * H i0 k1 * tH H i0 i1 k
    by_cases e : H i0 k = H i1 k
    · have es : sH H i0 i1 k = H i0 k := if_pos e
      have et : tH H i0 i1 k = 0 := if_pos e
      have p1 : H i0 k * H i1 k = 1 := by rw [← e]; exact hsq k
      have p0 : H i0 k0 * H i1 k0 = 1 := by rw [← hk0]; exact hsq k0
      have a1 := key r k
      have a0 := key r k0
      rw [p1] at a1
      rw [p0] at a0
      have hh : (h : ℤ) * (y (r, k) * H i0 k) = (h : ℤ) * (y (r, k0) * H i0 k0) := by
        rw [a1, a0]
      have h4 := mul_left_cancel₀ hhne hh
      rw [es, et]
      calc y (r, k) = (y (r, k) * H i0 k) * H i0 k := by rw [mul_assoc, hsq k, mul_one]
        _ = (y (r, k0) * H i0 k0) * H i0 k := by rw [h4]
        _ = _ := by ring
    · have es : sH H i0 i1 k = 0 := if_neg e
      have et : tH H i0 i1 k = H i0 k := if_neg e
      have p1 : H i0 k * H i1 k = -1 := by
        rcases hs i0 k with a | a <;> rcases hs i1 k with b | b <;>
          first
          | (exfalso; apply e; rw [a, b]; done)
          | (rw [a, b] <;> norm_num)
      have p0 : H i0 k1 * H i1 k1 = -1 := by
        rcases hs i0 k1 with a | a <;> rcases hs i1 k1 with b | b <;>
          first
          | (exfalso; apply hk1; rw [a, b]; done)
          | (rw [a, b] <;> norm_num)
      have a1 := key r k
      have a0 := key r k1
      rw [p1] at a1
      rw [p0] at a0
      have hh : (h : ℤ) * (y (r, k) * H i0 k) = (h : ℤ) * (y (r, k1) * H i0 k1) := by
        rw [a1, a0]
      have h4 := mul_left_cancel₀ hhne hh
      rw [es, et]
      calc y (r, k) = (y (r, k) * H i0 k) * H i0 k := by rw [mul_assoc, hsq k, mul_one]
        _ = (y (r, k1) * H i0 k1) * H i0 k := by rw [h4]
        _ = _ := by ring

end Lift

/-- A row of a full block: `c ⊗ w_i`. -/
theorem sum_cH {h : ℕ} (H : Matrix (Fin h) (Fin h) ℤ) (c c' : Fin 32 → ℤ) (i i' : Fin h) :
    ∑ q : Fin 32 × Fin h, (c q.1 * H i q.2) * (c' q.1 * H i' q.2)
      = (c ⬝ᵥ c') * ∑ k, H i k * H i' k := by
  rw [dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

/-- Lemma lift (paper): a maximal array `D` of width `64` and deficit `d` gives a maximal set of
length `32 h` and deficit `d`, for `h ≥ 2`. -/
theorem lift_occurs {h : ℕ} (hh2 : 2 ≤ h) {H : Matrix (Fin h) (Fin h) ℤ} (hs : IsSignMat H)
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (nD d : ℕ) (hnD : nD + d = 64) (Du Dv : ℕ → Fin 32 → ℤ)
    (hDs : ∀ a < nD, IsSignVec (Du a) ∧ IsSignVec (Dv a))
    (hDo : ∀ a b, a < nD → b < nD → a ≠ b → Du a ⬝ᵥ Du b + Dv a ⬝ᵥ Dv b = 0)
    (hDm : ∀ u v, IsSignVec u → IsSignVec v → ∃ a < nD, Du a ⬝ᵥ u + Dv a ⬝ᵥ v ≠ 0)
    (HB : ℕ → Fin 32 → ℤ) (hBs : ∀ a < 32, IsSignVec (HB a))
    (hBo : ∀ a < 32, ∀ b < 32, a ≠ b → HB a ⬝ᵥ HB b = 0)
    (hBc : ∀ r s, ∑ a ∈ Finset.range 32, HB a r * HB a s = if r = s then 32 else 0) :
    DeficitOccurs (32 * h) d := by
  have hpos : 0 < h := by omega
  let i0 : Fin h := ⟨0, by omega⟩
  let i1 : Fin h := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let idx : Fin (h - 2) → Fin h := fun j => ⟨j.val + 2, by have := j.isLt; omega⟩
  have hidx0 : ∀ j, idx j ≠ i0 := by intro j; simp [idx, i0, Fin.ext_iff]
  have hidx1 : ∀ j, idx j ≠ i1 := by intro j; simp [idx, i1, Fin.ext_iff]
  have hidxinj : ∀ j j', idx j = idx j' → j = j' := by
    intro j j' e
    have := congrArg Fin.val e
    simp only [idx] at this
    exact Fin.ext (by omega)
  let R : (Fin nD ⊕ (Fin (h - 2) × Fin 32)) → Fin 32 × Fin h → ℤ :=
    Sum.elim (fun a q => Phi H i0 i1 (Du a.val) (Dv a.val) q)
      (fun p q => HB p.2.val q.1 * H (idx p.1) q.2)
  have hcS := cs_eq hs hH hne
  have hcpos := cs_pos hpos hs hH hne
  refine occurs_of_family (32 * h) d (by simp) ?_ (by omega) (Dvd.dvd.mul_right (by norm_num) h)
    R ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rintro (a | ⟨j, a⟩) q
    · exact Phi_sign hs (hDs a.val a.2).1 (hDs a.val a.2).2 q
    · simp only [R, Sum.elim_inr]
      rcases hBs a.val a.2 q.1 with h1 | h1 <;> rcases hs (idx j) q.2 with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) hne'
    · have hab : a.val ≠ b.val := fun e => hne' (by rw [Fin.ext e])
      simp only [R, Sum.elim_inl]
      rw [Phi_dot hs, ← hcS, ← mul_add, hDo a.val b.val a.2 b.2 hab, mul_zero]
    · simp only [R, Sum.elim_inl, Sum.elim_inr]
      exact Phi_full hs hH (idx j') (hidx0 j') (hidx1 j') _ _ _
    · simp only [R, Sum.elim_inl, Sum.elim_inr]
      calc ∑ q, (HB a.val q.1 * H (idx j) q.2) * Phi H i0 i1 (Du b.val) (Dv b.val) q
          = ∑ q, Phi H i0 i1 (Du b.val) (Dv b.val) q * (HB a.val q.1 * H (idx j) q.2) :=
            Finset.sum_congr rfl fun q _ => mul_comm _ _
        _ = 0 := Phi_full hs hH (idx j) (hidx0 j) (hidx1 j) _ _ _
    · simp only [R, Sum.elim_inr]
      rw [sum_cH H (HB a.val) (HB b.val) (idx j) (idx j')]
      by_cases hjj : j = j'
      · subst hjj
        have hab : a.val ≠ b.val := fun e => hne' (by rw [Fin.ext e])
        rw [hBo a.val a.2 b.val b.2 hab, zero_mul]
      · rw [orth_entries hH (idx j) (idx j'), if_neg (fun e => hjj (hidxinj _ _ e)), mul_zero]
  · intro x hx
    by_contra hall
    push_neg at hall
    let zi : Fin h → Fin 32 → ℤ := fun i r => ∑ k, H i k * x (r, k)
    have hzi : ∀ j : Fin (h - 2), zi (idx j) = 0 := by
      intro j
      apply kill_full HB hBc
      intro a ha
      have e : HB a ⬝ᵥ zi (idx j) = ∑ q, R (Sum.inr (j, ⟨a, ha⟩)) q * x q := by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, zi, R, Sum.elim_inr, Finset.mul_sum, Fin.val_mk]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      exact hall _
    have hz : ∀ i, i ≠ i0 → i ≠ i1 → ∀ r, ∑ k, H i k * x (r, k) = 0 := by
      intro i h0 h1 r
      have hi2 : 2 ≤ i.val := by
        have a : i.val ≠ 0 := fun e => h0 (Fin.ext e)
        have b : i.val ≠ 1 := fun e => h1 (Fin.ext e)
        omega
      have hlt : i.val - 2 < h - 2 := by have := i.isLt; omega
      have hi : idx ⟨i.val - 2, hlt⟩ = i := Fin.ext (by simp [idx]; omega)
      have := congrFun (hzi ⟨i.val - 2, hlt⟩) r
      rw [hi] at this
      exact this
    obtain ⟨u, v, hu, hv, hxu⟩ := decomp hpos hs hH hne x hx hz
    have hxe : x = fun q => Phi H i0 i1 u v q := by
      funext q
      exact hxu q.1 q.2
    obtain ⟨a, ha, hne2⟩ := hDm u v hu hv
    apply hne2
    have := hall (Sum.inl ⟨a, ha⟩)
    simp only [R, Sum.elim_inl, hxe, Fin.val_mk] at this
    rw [Phi_dot hs, ← hcS, ← mul_add] at this
    rcases mul_eq_zero.mp this with h5 | h5
    · exact absurd h5 hcpos.ne'
    · exact h5

end MaxDef
