import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.incenter_barycentric`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.incenter_barycentric`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/incenter_barycentric/`
belong to this obligation.
-/

open scoped RealInnerProductSpace

namespace Submission.Obl.incenter_barycentric

open Affine

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Base–height formula for a triangle, with the base written as the distance between the two
points of the face opposite to a vertex. -/
lemma triangle_volume_eq (s : Affine.Triangle ℝ Pt) (i : Fin 3) :
    s.volume = (2 : ℝ)⁻¹ * s.height i *
      dist ((s.faceOpposite i).points 0) ((s.faceOpposite i).points 1) := by
  rw [Affine.Simplex.volume_eq s i, Affine.Simplex.volume_eq_dist]
  norm_num

/-- The incenter weight of a vertex of a triangle, written in terms of the heights. -/
lemma excenterWeights_empty_apply (s : Affine.Triangle ℝ Pt) (i : Fin 3) :
    s.excenterWeights ∅ i = (∑ j, (s.height j)⁻¹)⁻¹ * (s.height i)⁻¹ := by
  simp [Affine.Simplex.excenterWeights, Affine.Simplex.excenterWeightsUnnorm, Pi.smul_apply,
    smul_eq_mul]

/-- The lengths of the sides opposite the vertices of the triangle `![A, B, C]`. -/
lemma faceOpposite_dist_triangle {A B C : Pt} (hABC : AffineIndependent ℝ ![A, B, C]) :
    ∀ i : Fin 3,
      dist (((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).faceOpposite i).points 0)
        (((⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).faceOpposite i).points 1) =
      ![dist B C, dist C A, dist A B] i := by
  intro i
  fin_cases i
  · simp [Affine.Simplex.faceOpposite, Affine.Simplex.face]
  · simp [Affine.Simplex.faceOpposite, Affine.Simplex.face, dist_comm]
  · have h : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by decide
    simp [Affine.Simplex.faceOpposite, Affine.Simplex.face, h]

end Submission.Obl.incenter_barycentric

open Submission.Obl.incenter_barycentric in
theorem Submission.incenter_barycentric : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] (A B C I : Pt) (hABC : AffineIndependent ℝ ![A, B, C]), (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ Pt).incenter = I → (I -ᵥ A = (dist C A / (dist B C + dist C A + dist A B)) • (B -ᵥ A) + (dist A B / (dist B C + dist C A + dist A B)) • (C -ᵥ A) ∧ dist A I ^ 2 = dist C A * dist A B * (dist C A + dist A B - dist B C) / (dist B C + dist C A + dist A B)) := by
  intro V Pt _ _ _ _ _ A B C I hABC hI
  classical
  let s : Affine.Triangle ℝ Pt := ⟨![A, B, C], hABC⟩
  let e : Fin 3 → ℝ := ![dist B C, dist C A, dist A B]
  have hI' : s.incenter = I := hI
  -- positivity of the side lengths
  have hBneC : B ≠ C := by
    have h := hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    simpa using h
  have hCneA : C ≠ A := by
    have h := hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)
    simpa using h
  have hAneB : A ≠ B := by
    have h := hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    simpa using h
  have he0 : 0 < e 0 := by
    simp [e, dist_pos, hBneC]
  have he1 : 0 < e 1 := by
    simp [e, dist_pos, hCneA]
  have he2 : 0 < e 2 := by
    simp [e, dist_pos, hAneB]
  have hEpos : 0 < e 0 + e 1 + e 2 := by linarith
  -- the side lengths realise the distances of the opposite faces
  have hface := faceOpposite_dist_triangle (A := A) (B := B) (C := C) hABC
  -- heights in terms of the volume and the opposite side
  have hvol : ∀ i : Fin 3, s.height i = 2 * s.volume / e i := by
    intro i
    have h := triangle_volume_eq s i
    rw [hface i] at h
    have hei : e i ≠ 0 := by
      fin_cases i
      · simpa using he0.ne'
      · simpa using he1.ne'
      · simpa using he2.ne'
    rw [eq_div_iff hei]
    linarith
  have hinv : ∀ i : Fin 3, (s.height i)⁻¹ = e i / (2 * s.volume) := by
    intro i
    rw [hvol i, inv_div]
  have hsuminv : ∑ j, (s.height j)⁻¹ = (e 0 + e 1 + e 2) / (2 * s.volume) := by
    simp_rw [hinv]
    rw [← Finset.sum_div, Fin.sum_univ_three]
  have hvolne : s.volume ≠ 0 := (Affine.Simplex.volume_pos s).ne'
  have hEne : e 0 + e 1 + e 2 ≠ 0 := hEpos.ne'
  -- the incenter weights are the side lengths divided by the perimeter
  have hw : ∀ i : Fin 3, s.excenterWeights ∅ i = e i / (e 0 + e 1 + e 2) := by
    intro i
    rw [excenterWeights_empty_apply, hsuminv, hinv i]
    field_simp
  -- the affine combination formula
  have hsum : ∑ i, s.excenterWeights ∅ i = 1 :=
    Affine.Simplex.ExcenterExists.sum_excenterWeights_eq_one s s.excenterExists_empty
  have hkey := Finset.sum_smul_vsub_const_eq_affineCombination_vsub (s := Finset.univ)
    (w := s.excenterWeights ∅) (p₁ := s.points) (p₂ := A) hsum
  have hIa : I -ᵥ A = (e 1 / (e 0 + e 1 + e 2)) • (B -ᵥ A) +
      (e 2 / (e 0 + e 1 + e 2)) • (C -ᵥ A) := by
    have h1 : I = Finset.univ.affineCombination ℝ s.points (s.excenterWeights ∅) := by
      rw [← hI', Affine.Simplex.incenter_eq_affineCombination]
    rw [h1, ← hkey, Fin.sum_univ_three]
    simp [hw, s]
  -- the squared distance
  have hdistI : dist A I ^ 2 = ‖(e 1 / (e 0 + e 1 + e 2)) • (B -ᵥ A) +
      (e 2 / (e 0 + e 1 + e 2)) • (C -ᵥ A)‖ ^ 2 := by
    rw [dist_eq_norm_vsub' V A I, hIa]
  have he0' : e 0 = dist B C := by simp [e]
  have he1' : e 1 = dist C A := by simp [e]
  have he2' : e 2 = dist A B := by simp [e]
  have hnormB : ‖B -ᵥ A‖ = e 2 := by
    rw [he2', dist_eq_norm_vsub' V A B]
  have hnormC : ‖C -ᵥ A‖ = e 1 := by
    rw [he1', dist_eq_norm_vsub V C A]
  have hnormBC : ‖(B -ᵥ A) - (C -ᵥ A)‖ = e 0 := by
    rw [he0', dist_eq_norm_vsub V B C]
    congr 1
    rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  have hinner2 : 2 * inner ℝ (B -ᵥ A) (C -ᵥ A) =
      ‖B -ᵥ A‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 - ‖(B -ᵥ A) - (C -ᵥ A)‖ ^ 2 := by
    have h := norm_sub_sq_real (B -ᵥ A) (C -ᵥ A)
    linarith
  have hinner3 : inner ℝ (B -ᵥ A) (C -ᵥ A) = (e 2 ^ 2 + e 1 ^ 2 - e 0 ^ 2) / 2 := by
    rw [hnormB, hnormC, hnormBC] at hinner2
    linarith
  have hmain : ‖(e 1 / (e 0 + e 1 + e 2)) • (B -ᵥ A) +
      (e 2 / (e 0 + e 1 + e 2)) • (C -ᵥ A)‖ ^ 2 =
      e 1 * e 2 * (e 1 + e 2 - e 0) / (e 0 + e 1 + e 2) := by
    have hbt : 0 < e 1 / (e 0 + e 1 + e 2) := div_pos he1 hEpos
    have hct : 0 < e 2 / (e 0 + e 1 + e 2) := div_pos he2 hEpos
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hbt.le,
      Real.norm_of_nonneg hct.le, real_inner_smul_left, real_inner_smul_right,
      hnormB, hnormC, hinner3]
    field_simp
    ring
  constructor
  · simpa [e] using hIa
  · have h2 : dist A I ^ 2 = e 1 * e 2 * (e 1 + e 2 - e 0) / (e 0 + e 1 + e 2) := by
      rw [hdistI, hmain]
    simpa [e] using h2
