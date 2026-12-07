import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.nondegenerate_ABD`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.nondegenerate_ABD`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/nondegenerate_ABD/`
belong to this obligation.
-/

namespace Submission.Obl.nondegenerate_ABD

open Affine Affine.Simplex EuclideanGeometry FiniteDimensional Module
open scoped Affine EuclideanGeometry Real InnerProductSpace

section

variable {V : Type*} {Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- The vertices of an affinely independent triangle are pairwise distinct. -/
lemma ne_of_affineIndependent_three {A B C : Pt}
    (h : AffineIndependent ℝ ![A, B, C]) {i j : Fin 3} (hij : i ≠ j) :
    ![A, B, C] i ≠ ![A, B, C] j :=
  fun hEq => hij (h.injective hEq)

/-- If `p'` lies on the line through the point `p ∈ Ω` and a point `q`, then `p' ∈ Ω` forces
`p' = p` or `p'` is the second intersection of that line with `Ω`. -/
lemma eq_or_eq_secondInter_of_mem_line {Ω : Sphere Pt} {p q p' : Pt} (hp : p ∈ Ω)
    (hp' : p' ∈ line[ℝ, p, q]) (hp'Ω : p' ∈ Ω) :
    p' = p ∨ p' = Ω.secondInter p (q -ᵥ p) :=
  (Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hp hp').mpr hp'Ω

end

end Submission.Obl.nondegenerate_ABD

open Submission.Obl.nondegenerate_ABD

theorem Submission.nondegenerate_ABD : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] (A B C D E L S P : Pt) (Ω ω : EuclideanGeometry.Sphere Pt) (perp_A_BC prll_D_BC : AffineSubspace ℝ Pt) (h_ABC : AffineIndependent ℝ ![A, B, C]) (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled) (h_AB_lt_BC : dist A B < dist A C) (h_Ω : {A, B, C} ⊆ (Ω : Set Pt)) (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt)) (h_S_A : (EuclideanGeometry.oangle C B S).sign = (EuclideanGeometry.oangle C B A).sign) (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC) (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S]) (h_E : E ∈ (perp_A_BC : Set Pt) ∩ (Ω : Set Pt)) (h_E_ne_A : E ≠ A) (h_prll_D_BC : D ∈ prll_D_BC ∧ AffineSubspace.Parallel prll_D_BC line[ℝ, B, C]) (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E]) (h_ω : {B, D, L} ⊆ (ω : Set Pt)) (h_P : P ∈ (ω : Set Pt) ∩ (Ω : Set Pt)) (h_P_ne_B : P ≠ B), B ≠ D ∧ ¬ Collinear ℝ ({A, B, D} : Set Pt) := by
  intro V Pt _ _ _ _ _ _ A B C D E L S P Ω ω perp_A_BC prll_D_BC h_ABC h_acute_ABC h_AB_lt_BC h_Ω h_S_Ω h_S_A h_perp_A_BC h_D h_E h_E_ne_A h_prll_D_BC h_L h_ω h_P h_P_ne_B
  have hAB_ne : A ≠ B :=
    ne_of_affineIndependent_three h_ABC (i := 0) (j := 1) (by decide)
  have hBC_ne : B ≠ C :=
    ne_of_affineIndependent_three h_ABC (i := 1) (j := 2) (by decide)
  have hB_Ω : B ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hA_Ω : A ∈ (Ω : Set Pt) := h_Ω (by simp)
  have hS_Ω_mem : S ∈ (Ω : Set Pt) := h_S_Ω.2
  -- `B ≠ D`: otherwise `D = B` lies on the perpendicular to `BC` through `A`, so `AB ⟂ BC`.
  have hBD : B ≠ D := by
    intro hBD
    have hB_perp : B ∈ perp_A_BC := hBD ▸ h_D.1
    have hAB_mem : A -ᵥ B ∈ perp_A_BC.direction :=
      AffineSubspace.vsub_mem_direction h_perp_A_BC.2 hB_perp
    have hCB_mem : C -ᵥ B ∈ line[ℝ, B, C].direction :=
      AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
        (left_mem_affineSpan_pair ℝ B C)
    have hinner : inner ℝ (A -ᵥ B) (C -ᵥ B) = 0 :=
      h_perp_A_BC.1.inner_eq hAB_mem hCB_mem
    have hangle : EuclideanGeometry.angle A B C = Real.pi / 2 := by
      rw [EuclideanGeometry.angle,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      exact hinner
    have hlt : EuclideanGeometry.angle A B C < Real.pi / 2 := by
      simpa using h_acute_ABC 0 1 2 (by decide) (by decide) (by decide)
    linarith
  refine ⟨hBD, ?_⟩
  -- `A ∉ line B D`, because `line B D = line B S` and `line B S` meets `Ω` only in `B` and `S`.
  intro hcol
  have hA_line_BD : A ∈ line[ℝ, B, D] :=
    hcol.mem_affineSpan_of_mem_of_ne (p₁ := B) (p₂ := D) (p₃ := A)
      (by simp) (by simp) (by simp) hBD
  have hle : line[ℝ, B, D] ≤ line[ℝ, B, S] := by
    rw [affineSpan_le]
    intro x hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxB | hxD
    · rw [hxB]; exact left_mem_affineSpan_pair ℝ B S
    · rw [hxD]; exact h_D.2
  have hA_line_BS : A ∈ line[ℝ, B, S] := hle hA_line_BD
  have hS_line : S ∈ line[ℝ, B, S] := right_mem_affineSpan_pair ℝ B S
  have hBS_ne : B ≠ S := by
    intro hBS
    have h0 : dist B C = 0 := by
      have h1 := h_S_Ω.1
      rw [← hBS] at h1
      simpa using h1
    exact hBC_ne (dist_eq_zero.mp h0)
  have hAS_ne : A ≠ S := by
    intro hAS
    subst hAS
    linarith [h_AB_lt_BC, h_S_Ω.1]
  have hS_second : S = Ω.secondInter B (S -ᵥ B) := by
    rcases eq_or_eq_secondInter_of_mem_line (Ω := Ω) (p := B) (q := S) (p' := S)
      hB_Ω hS_line hS_Ω_mem with h | h
    · exact absurd h.symm hBS_ne
    · exact h
  have hA_second : A = B ∨ A = Ω.secondInter B (S -ᵥ B) :=
    eq_or_eq_secondInter_of_mem_line (Ω := Ω) (p := B) (q := S) (p' := A)
      hB_Ω hA_line_BS hA_Ω
  rcases hA_second with h | h
  · exact hAB_ne h
  · exact hAS_ne (h.trans hS_second.symm)
