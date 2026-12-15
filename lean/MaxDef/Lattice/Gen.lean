import Mathlib
import MaxDef.Lattice.Dual
import MaxDef.Lattice.Setup

/-!
# Integral lattices and characteristic vectors in `ℚⁿ` (generic facts)
-/

open Matrix

namespace MaxDef.Lattice

variable {n : ℕ}

theorem mem_dual_iff (N : Submodule ℤ (Fin n → ℚ)) (x : Fin n → ℚ) :
    x ∈ (Bn n).dualSubmodule N ↔ ∀ y ∈ N, ∃ z : ℤ, Bn n x y = z := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  refine forall₂_congr fun y _ => ?_
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa using hz.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa using hz.symm⟩

/-- All pairings of vectors of `N` are integers. -/
def IntegralOn (n : ℕ) (N : Submodule ℤ (Fin n → ℚ)) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, ∃ z : ℤ, Bn n x y = z

/-- `c` is characteristic on `N`: `B(c,x) ≡ Q(x) mod 2` for `x ∈ N`. -/
def CharOn (n : ℕ) (N : Submodule ℤ (Fin n → ℚ)) (c : Fin n → ℚ) : Prop :=
  ∀ x ∈ N, ∃ m : ℤ, Bn n c x - Bn n x x = 2 * m

theorem le_dual_of_integral {N : Submodule ℤ (Fin n → ℚ)} (h : IntegralOn n N) :
    N ≤ (Bn n).dualSubmodule N :=
  fun x hx => (mem_dual_iff N x).2 fun y hy => h x hx y hy

theorem integralOn_span (S : Set (Fin n → ℚ))
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ z : ℤ, Bn n x y = z) : IntegralOn n (Submodule.span ℤ S) := by
  intro x hx y hy
  refine Submodule.span_induction₂ (p := fun x y _ _ => ∃ z : ℤ, Bn n x y = z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · intro x y hx hy
    exact h x hx y hy
  · intro y _
    exact ⟨0, by simp⟩
  · intro x _
    exact ⟨0, by simp [Bn_zero_right]⟩
  · rintro x y z _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [Bn_add_left, ha, hb]; push_cast; ring⟩
  · rintro x y z _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [Bn_add_right, ha, hb]; push_cast; ring⟩
  · rintro r x y _ _ ⟨a, ha⟩
    exact ⟨r * a, by rw [map_zsmul, LinearMap.smul_apply, ha, zsmul_eq_mul]; push_cast; ring⟩
  · rintro r x y _ _ ⟨a, ha⟩
    exact ⟨r * a, by rw [map_zsmul, ha, zsmul_eq_mul]; push_cast; ring⟩

theorem charOn_span (c : Fin n → ℚ) (S : Set (Fin n → ℚ))
    (hint : IntegralOn n (Submodule.span ℤ S))
    (hS : ∀ x ∈ S, ∃ m : ℤ, Bn n c x - Bn n x x = 2 * m) :
    CharOn n (Submodule.span ℤ S) c := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => ∃ m : ℤ, Bn n c x - Bn n x x = 2 * m)
    ?_ ?_ ?_ ?_ hx
  · intro x hx
    exact hS x hx
  · exact ⟨0, by simp [Bn_zero_right]⟩
  · intro x y hx hy ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨z, hz⟩ := hint x hx y hy
    refine ⟨a + b - z, ?_⟩
    have hyx : Bn n y x = Bn n x y := Bn_comm n y x
    rw [Bn_add_right, Bn_add_left, Bn_add_left, Bn_add_right, Bn_add_right, hyx, hz]
    push_cast
    linear_combination ha + hb
  · intro r x hx ⟨m, hm⟩
    obtain ⟨z, hz⟩ := hint x hx x hx
    obtain ⟨t, ht⟩ := Int.even_mul_pred_self r
    have ht' : (r : ℚ) * ((r : ℚ) - 1) = t + t := by exact_mod_cast ht
    refine ⟨r * m - z * t, ?_⟩
    rw [map_zsmul, LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply, map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul]
    push_cast
    linear_combination (r : ℚ) * hm + ((r : ℚ) - (r : ℚ) ^ 2) * hz - (z : ℚ) * ht'

theorem integralOn_sup {N₁ N₂ : Submodule ℤ (Fin n → ℚ)} (h1 : IntegralOn n N₁)
    (h2 : IntegralOn n N₂) (hx : ∀ x ∈ N₁, ∀ y ∈ N₂, ∃ z : ℤ, Bn n x y = z) :
    IntegralOn n (N₁ ⊔ N₂) := by
  intro x hx' y hy'
  obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy'
  obtain ⟨a, ha⟩ := h1 x1 hx1 y1 hy1
  obtain ⟨b, hb⟩ := hx x1 hx1 y2 hy2
  obtain ⟨c, hc⟩ := hx y1 hy1 x2 hx2
  obtain ⟨e, he⟩ := h2 x2 hx2 y2 hy2
  refine ⟨a + b + c + e, ?_⟩
  rw [Bn_add_left, Bn_add_right, Bn_add_right, ha, hb, Bn_comm n x2 y1, hc, he]
  push_cast
  ring

theorem charOn_sup {c : Fin n → ℚ} {N₁ N₂ : Submodule ℤ (Fin n → ℚ)} (h1 : CharOn n N₁ c)
    (h2 : CharOn n N₂ c) (hx : ∀ x ∈ N₁, ∀ y ∈ N₂, ∃ z : ℤ, Bn n x y = z) :
    CharOn n (N₁ ⊔ N₂) c := by
  intro x hx'
  obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨a, ha⟩ := h1 x1 hx1
  obtain ⟨b, hb⟩ := h2 x2 hx2
  obtain ⟨z, hz⟩ := hx x1 hx1 x2 hx2
  refine ⟨a + b - z, ?_⟩
  rw [Bn_add_right, Bn_add_left, Bn_add_left, Bn_add_right, Bn_add_right, Bn_comm n x2 x1, hz]
  push_cast
  linear_combination ha + hb

theorem integralOn_mono {N₁ N₂ : Submodule ℤ (Fin n → ℚ)} (h : N₁ ≤ N₂)
    (h2 : IntegralOn n N₂) : IntegralOn n N₁ :=
  fun x hx y hy => h2 x (h hx) y (h hy)

end MaxDef.Lattice
