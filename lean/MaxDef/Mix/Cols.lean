import Mathlib
import MaxDef.Basic
import MaxDef.Mix.Had

/-!
# Block construction (paper Section 3): Lemma columns and Proposition bilinear

Coordinates `Fin 32 × Fin h`.  Block `i` carries rows `c ⊗ w_i`, `c = C i a` for `a < m i`.
-/

namespace MaxDef

open Matrix

theorem H_lin {h : ℕ} (hpos : 0 < h) {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (u : Fin h → ℤ) (k : Fin h) :
    ∑ i, H i k * (∑ k', H i k' * u k') = (h : ℤ) * u k := by
  have e : ∀ k', ∑ i, H i k * H i k' = if k = k' then (h : ℤ) else 0 :=
    fun k' => col_entries hpos hH k k'
  calc ∑ i, H i k * (∑ k', H i k' * u k') = ∑ i, ∑ k', (H i k * H i k') * u k' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k' _ => by ring
    _ = ∑ k', ∑ i, (H i k * H i k') * u k' := Finset.sum_comm
    _ = ∑ k', (∑ i, H i k * H i k') * u k' :=
        Finset.sum_congr rfl fun k' _ => by rw [Finset.sum_mul]
    _ = ∑ k', (if k = k' then (h : ℤ) else 0) * u k' :=
        Finset.sum_congr rfl fun k' _ => by rw [e k']
    _ = (h : ℤ) * u k := by simp

theorem H_quad {h : ℕ} (hpos : 0 < h) {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ)) (u v : Fin h → ℤ) :
    ∑ i, (∑ k, H i k * u k) * (∑ k, H i k * v k) = (h : ℤ) * ∑ k, u k * v k := by
  calc ∑ i, (∑ k, H i k * u k) * (∑ k, H i k * v k)
      = ∑ i, ∑ k, u k * (H i k * ∑ k', H i k' * v k') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ i, u k * (H i k * ∑ k', H i k' * v k') := Finset.sum_comm
    _ = ∑ k, u k * ∑ i, H i k * ∑ k', H i k' * v k' :=
        Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ k, u k * ((h : ℤ) * v k) :=
        Finset.sum_congr rfl fun k _ => by rw [H_lin hpos hH v k]
    _ = (h : ℤ) * ∑ k, u k * v k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

theorem sum3_comm {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℤ) :
    ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c = ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The row of block `i`, index `a`: `c ⊗ w_i` with `c = C i a`. -/
def mixRow {h : ℕ} (H : Matrix (Fin h) (Fin h) ℤ) (C : Fin h → ℕ → Fin 32 → ℤ)
    (m : Fin h → ℕ) (p : Σ i : Fin h, Fin (m i)) (q : Fin 32 × Fin h) : ℤ :=
  C p.1 p.2.val q.1 * H p.1 q.2

theorem mixRow_sign {h : ℕ} {H : Matrix (Fin h) (Fin h) ℤ} (hHs : IsSignMat H)
    (C : Fin h → ℕ → Fin 32 → ℤ) (m : Fin h → ℕ)
    (hs : ∀ i a r, a < m i → C i a r = 1 ∨ C i a r = -1)
    (p : Σ i : Fin h, Fin (m i)) (q : Fin 32 × Fin h) :
    mixRow H C m p q = 1 ∨ mixRow H C m p q = -1 := by
  obtain ⟨i, a⟩ := p
  simp only [mixRow]
  rcases hs i a q.1 a.2 with h1 | h1 <;> rcases hHs i q.2 with h2 | h2 <;> rw [h1, h2] <;>
    norm_num

theorem mixRow_orth {h : ℕ} {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (C : Fin h → ℕ → Fin 32 → ℤ) (m : Fin h → ℕ)
    (hco : ∀ i a b, a < m i → b < m i → a ≠ b → ∑ r, C i a r * C i b r = 0)
    (p q : Σ i : Fin h, Fin (m i)) (hpq : p ≠ q) :
    ∑ x, mixRow H C m p x * mixRow H C m q x = 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  have hsplit : ∑ x : Fin 32 × Fin h, mixRow H C m ⟨i, a⟩ x * mixRow H C m ⟨j, b⟩ x
      = (∑ r, C i a r * C j b r) * (∑ k, H i k * H j k) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by
      simp only [mixRow]; ring
  rw [hsplit]
  by_cases hij : i = j
  · subst hij
    have hab : a.val ≠ b.val := fun e => hpq (by rw [Fin.ext e])
    rw [hco i a b a.2 b.2 hab, zero_mul]
  · rw [orth_entries hH i j, if_neg hij, mul_zero]

/-- The test form `Fq z = ∑ₐ ∑_b (A a · z) T a b (B b · z)`. -/
def Fq (nA nB : ℕ) (A B : ℕ → Fin 32 → ℤ) (T : ℕ → ℕ → ℤ) (z : Fin 32 → ℤ) : ℤ :=
  ∑ a ∈ Finset.range nA, ∑ b ∈ Finset.range nB, (A a ⬝ᵥ z) * T a b * (B b ⬝ᵥ z)

/-- Lemma columns and Proposition bilinear in one: if every block kills `P` and the form `Fq`,
and `Fq` is positive on the sign vectors orthogonal to `P`, the block array is maximal. -/
theorem mix_maximal {h : ℕ} (hpos : 0 < h) {H : Matrix (Fin h) (Fin h) ℤ}
    (hH : H * Hᵀ = (h : ℤ) • (1 : Matrix (Fin h) (Fin h) ℤ))
    (C : Fin h → ℕ → Fin 32 → ℤ) (m : Fin h → ℕ) (nP : ℕ) (P : ℕ → Fin 32 → ℤ)
    (nA nB : ℕ) (A B : ℕ → Fin 32 → ℤ) (T : ℕ → ℕ → ℤ)
    (hKill : ∀ i z, (∀ a < m i, C i a ⬝ᵥ z = 0) → ∀ p < nP, P p ⬝ᵥ z = 0)
    (hFz : ∀ i z, (∀ a < m i, C i a ⬝ᵥ z = 0) → Fq nA nB A B T z = 0)
    (hpos' : ∀ x, IsSignVec x → (∀ p < nP, P p ⬝ᵥ x = 0) → 0 < Fq nA nB A B T x)
    (y : Fin 32 × Fin h → ℤ) (hy : IsSignVec y) :
    ∃ p : Σ i : Fin h, Fin (m i), ∑ q, mixRow H C m p q * y q ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  let xk : Fin h → Fin 32 → ℤ := fun k r => y (r, k)
  let zi : Fin h → Fin 32 → ℤ := fun i r => ∑ k, H i k * y (r, k)
  have lin : ∀ (c : Fin 32 → ℤ) i, c ⬝ᵥ zi i = ∑ k, H i k * (c ⬝ᵥ xk k) := by
    intro c i
    simp only [dotProduct, zi, xk, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
  have hzero : ∀ i, ∀ a < m i, C i a ⬝ᵥ zi i = 0 := by
    intro i a ha
    have e : C i a ⬝ᵥ zi i = ∑ q, mixRow H C m ⟨i, ⟨a, ha⟩⟩ q * y q := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct, zi, mixRow, Finset.mul_sum, Fin.val_mk]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact hcon _
  have hP0 : ∀ i, ∀ p < nP, P p ⬝ᵥ zi i = 0 := fun i p hp => hKill i (zi i) (hzero i) p hp
  have hhne : (h : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hPx : ∀ k, ∀ p < nP, P p ⬝ᵥ xk k = 0 := by
    intro k p hp
    have hl : ∑ i, H i k * (∑ k', H i k' * (P p ⬝ᵥ xk k')) = (h : ℤ) * (P p ⬝ᵥ xk k) :=
      H_lin hpos hH (fun k' => P p ⬝ᵥ xk k') k
    have e : (h : ℤ) * (P p ⬝ᵥ xk k) = ∑ i, H i k * (P p ⬝ᵥ zi i) := by
      rw [← hl]
      exact Finset.sum_congr rfl fun i _ => by rw [lin (P p) i]
    have e0 : ∑ i, H i k * (P p ⬝ᵥ zi i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hP0 i p hp, mul_zero]
    have e1 : (h : ℤ) * (P p ⬝ᵥ xk k) = 0 := e.trans e0
    rcases mul_eq_zero.mp e1 with h0 | h0
    · exact absurd h0 hhne
    · exact h0
  have hxs : ∀ k, IsSignVec (xk k) := fun k r => hy (r, k)
  have hFx : ∀ k, 0 < Fq nA nB A B T (xk k) := fun k => hpos' (xk k) (hxs k) (hPx k)
  have hFzi : ∀ i, Fq nA nB A B T (zi i) = 0 := fun i => hFz i (zi i) (hzero i)
  have step : ∀ a b, ∑ i, (A a ⬝ᵥ zi i) * T a b * (B b ⬝ᵥ zi i)
      = (h : ℤ) * ∑ k, (A a ⬝ᵥ xk k) * T a b * (B b ⬝ᵥ xk k) := by
    intro a b
    have hq : ∑ i, (∑ k, H i k * (A a ⬝ᵥ xk k)) * (∑ k, H i k * (B b ⬝ᵥ xk k))
        = (h : ℤ) * ∑ k, (A a ⬝ᵥ xk k) * (B b ⬝ᵥ xk k) :=
      H_quad hpos hH (fun k => A a ⬝ᵥ xk k) (fun k => B b ⬝ᵥ xk k)
    calc ∑ i, (A a ⬝ᵥ zi i) * T a b * (B b ⬝ᵥ zi i)
        = T a b * ∑ i, (∑ k, H i k * (A a ⬝ᵥ xk k)) * (∑ k, H i k * (B b ⬝ᵥ xk k)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [lin (A a) i, lin (B b) i]; ring
      _ = T a b * ((h : ℤ) * ∑ k, (A a ⬝ᵥ xk k) * (B b ⬝ᵥ xk k)) := by rw [hq]
      _ = (h : ℤ) * ∑ k, (A a ⬝ᵥ xk k) * T a b * (B b ⬝ᵥ xk k) := by
          have e : ∑ k, (A a ⬝ᵥ xk k) * T a b * (B b ⬝ᵥ xk k)
              = T a b * ∑ k, (A a ⬝ᵥ xk k) * (B b ⬝ᵥ xk k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [e]
          ring
  have trace : ∑ i, Fq nA nB A B T (zi i) = (h : ℤ) * ∑ k, Fq nA nB A B T (xk k) := by
    unfold Fq
    rw [sum3_comm (Finset.range nA) (Finset.range nB) Finset.univ
      (fun a b i => (A a ⬝ᵥ zi i) * T a b * (B b ⬝ᵥ zi i))]
    rw [sum3_comm (Finset.range nA) (Finset.range nB) Finset.univ
      (fun a b k => (A a ⬝ᵥ xk k) * T a b * (B b ⬝ᵥ xk k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => step a b
  have hsum0 : ∑ i, Fq nA nB A B T (zi i) = 0 := Finset.sum_eq_zero fun i _ => hFzi i
  have hpos2 : 0 < ∑ k, Fq nA nB A B T (xk k) :=
    Finset.sum_pos (fun k _ => hFx k) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hhpos : (0 : ℤ) < h := by exact_mod_cast hpos
  have e2 : (h : ℤ) * ∑ k, Fq nA nB A B T (xk k) = 0 := trace.symm.trans hsum0
  exact (mul_pos hhpos hpos2).ne' e2

/-- A full block: if the rows of an orthogonal matrix of order `32` (its columns are orthogonal
too) are orthogonal to `z`, then `z = 0`. -/
theorem kill_full (HB : ℕ → Fin 32 → ℤ)
    (hcol : ∀ r s, ∑ a ∈ Finset.range 32, HB a r * HB a s = if r = s then 32 else 0)
    (z : Fin 32 → ℤ) (hz : ∀ a < 32, HB a ⬝ᵥ z = 0) : z = 0 := by
  funext s
  have e : ∑ a ∈ Finset.range 32, HB a s * (HB a ⬝ᵥ z) = 0 :=
    Finset.sum_eq_zero fun a ha => by rw [hz a (Finset.mem_range.mp ha), mul_zero]
  have e2 : ∑ a ∈ Finset.range 32, HB a s * (HB a ⬝ᵥ z) = 32 * z s := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ r : Fin 32, ∑ a ∈ Finset.range 32, HB a s * (HB a r * z r)
        = (if r = s then (32 : ℤ) else 0) * z r := by
      intro r
      rw [← hcol r s, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl fun r _ => h1 r]
    simp
  have e3 : (32 : ℤ) * z s = 0 := e2.symm.trans e
  show z s = 0
  omega

end MaxDef
