import Mathlib
import MaxDef.Lattice.Setup

/-!
# Lemma ambient, part 1: quaternion block rows (milestone L2)
-/

open Matrix

namespace MaxDef.Lattice

/-- The quaternion block of the paper. -/
def Hq (a b f g : ℤ) : Fin 4 → Fin 4 → ℤ :=
  ![![a, -b, -f, -g], ![b, a, -g, f], ![f, g, a, -b], ![g, -f, b, a]]

theorem Hq_orth (a b f g : ℤ) (s s' : Fin 4) :
    ∑ t, Hq a b f g s t * Hq a b f g s' t = if s = s' then a ^ 2 + b ^ 2 + f ^ 2 + g ^ 2 else 0 := by
  fin_cases s <;> fin_cases s' <;> simp [Hq, Fin.sum_univ_four] <;> ring

/-- Row `p` of `k` copies of the quaternion block on the diagonal. -/
def blockRow (k : ℕ) (a b f g : ℤ) (p : Fin k × Fin 4) : Fin (k * 4) → ℚ :=
  fun j => if (finProdFinEquiv.symm j).1 = p.1 then
    (Hq a b f g p.2 (finProdFinEquiv.symm j).2 : ℚ) else 0

theorem ite_mul_ite_sum {k : ℕ} (a b : Fin k) (x y : ℚ) :
    ∑ t : Fin k, (if t = a then x else 0) * (if t = b then y else 0) =
      if a = b then x * y else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem blockRow_dot (k : ℕ) (a b f g : ℤ) (p p' : Fin k × Fin 4) :
    blockRow k a b f g p ⬝ᵥ blockRow k a b f g p' =
      if p = p' then ((a ^ 2 + b ^ 2 + f ^ 2 + g ^ 2 : ℤ) : ℚ) else 0 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin k × Fin 4 ≃ Fin (k * 4))]
  simp only [blockRow, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have h1 : ∀ s : Fin 4, ∑ t : Fin k,
      (if t = p.1 then (Hq a b f g p.2 s : ℚ) else 0) *
        (if t = p'.1 then (Hq a b f g p'.2 s : ℚ) else 0) =
      if p.1 = p'.1 then (Hq a b f g p.2 s : ℚ) * (Hq a b f g p'.2 s : ℚ) else 0 :=
    fun s => ite_mul_ite_sum p.1 p'.1 _ _
  simp only [h1]
  have hq := Hq_orth a b f g p.2 p'.2
  have hq' : ∑ s : Fin 4, (Hq a b f g p.2 s : ℚ) * (Hq a b f g p'.2 s : ℚ) =
      if p.2 = p'.2 then ((a ^ 2 + b ^ 2 + f ^ 2 + g ^ 2 : ℤ) : ℚ) else 0 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hq
    simp only [Int.cast_sum, Int.cast_mul] at this
    rw [this]
    split_ifs <;> simp
  by_cases h : p.1 = p'.1
  · simp only [h, if_true]
    rw [hq']
    by_cases h2 : p.2 = p'.2
    · have : p = p' := Prod.ext h h2
      simp [h2, this]
    · have : ¬ p = p' := fun e => h2 (by rw [e])
      simp [h2, this]
  · have : ¬ p = p' := fun e => h (by rw [e])
    simp [h, this]

end MaxDef.Lattice
