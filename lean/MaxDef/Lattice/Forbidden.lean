import Mathlib
import MaxDef.Basic
import MaxDef.Lattice.KGram

/-!
# Paper Theorem 2, lattice part (milestone L6)
-/

namespace MaxDef

open Matrix MaxDef.Lattice

theorem forbidden_lattice (n d : ℕ) (hn : 4 ∣ n) (hK : KneserNormOne d)
    (A : Matrix (Fin (n - d)) (Fin n) ℤ) (hA : IsOrthSign A) (hpos : 0 < n) (hdn : d ≤ n) :
    ∃ x : Fin n → ℤ, IsSignVec x ∧ A *ᵥ x = 0 := by
  obtain ⟨m, hm⟩ := hn
  let i₀ : Fin n := ⟨0, hpos⟩
  obtain ⟨u, hu, hc⟩ := ambient_family n ⟨m, hm⟩ hpos i₀
  have hd : n - (n - d) = d := by omega
  obtain ⟨k, hk, hKk⟩ := Klat_basis hA hpos m hm i₀ u hd
  choose G0 hG0 using fun i j => gram_exists hA hpos m hm i₀ u hu k hKk i j
  let G : Matrix (Fin d) (Fin d) ℤ := Matrix.of G0
  have hG : ∀ i j, Bn n (k i) (k j) = (G i j : ℚ) := hG0
  have hsymm : G.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    have h : (G j i : ℚ) = (G i j : ℚ) := by rw [← hG, ← hG, Bn_comm]
    exact_mod_cast h
  have hP : ∀ v : Fin d → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v) := fun v hv =>
    quad_pos k G hG hpos hk v hv
  have hPD : G.PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.2 hsymm, fun x hx => by simpa using hP x hx⟩
  have hdet : G.det = 1 := gram_det_one hA hpos m hm i₀ u hu k hKk hk G hG hPD.det_pos
  obtain ⟨v, hv⟩ := hK G hsymm hdet hP
  set x : Fin n → ℚ := xv k (fun i => (v i : ℚ)) with hxdef
  have hxK : x ∈ Klat A m i₀ u := by
    rw [hKk]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hq : Bn n x x = 1 := by
    rw [hxdef, quad k G hG]
    have h2 : (fun i => (v i : ℚ)) ⬝ᵥ ((G.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (v i : ℚ))) =
        ((v ⬝ᵥ (G *ᵥ v) : ℤ) : ℚ) := by
      simp [dotProduct, Matrix.mulVec, Matrix.map_apply]
    rw [h2, hv]
    simp
  obtain ⟨y, hy, hxy⟩ := Mlat_unit hA hpos m hm i₀ u hu hc x (mem_Klat.1 hxK).1 hq
  refine ⟨y, hy, ?_⟩
  funext a
  have h := (mem_Klat.1 hxK).2 a
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [Bn_apply, div_eq_zero_iff] at h
  rcases h with h | h
  · have h' : ((∑ j, A a j * y j : ℤ) : ℚ) = 0 := by
      push_cast
      simpa [dotProduct, rowQ, hxy, mul_comm] using h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact_mod_cast h'
  · exact absurd h hnq

end MaxDef
