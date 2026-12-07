import Submission.Helpers

open scoped InnerProductSpace
open Set Submodule

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

section PlaneRotation

variable {ι : Type v}

/-- Apply a real rotation to two vectors of a Hilbert basis. -/
noncomputable def planeRotationFamily (b : HilbertBasis ι ℂ H) (i₀ i₁ : ι)
    (a d : ℝ) : ι → H := by
  classical
  exact Function.update
    (Function.update b i₀ ((a : ℂ) • b i₀ + (d : ℂ) • b i₁)) i₁
    ((-(d : ℂ)) • b i₀ + (a : ℂ) • b i₁)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem planeRotationFamily_orthonormal (b : HilbertBasis ι ℂ H) (i₀ i₁ : ι)
    (hi : i₀ ≠ i₁) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) :
    Orthonormal ℂ (planeRotationFamily b i₀ i₁ a d) := by
  classical
  have hb : ∀ i j, inner ℂ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hadC : (a : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by
    exact_mod_cast had
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hi0 : i = i₀
  · subst i
    by_cases hj0 : j = i₀
    · subst j
      simp only [planeRotationFamily, Function.update_of_ne hi,
        Function.update_self, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, hb, if_pos, if_neg hi,
        if_neg (Ne.symm hi)]
      linear_combination hadC
    · by_cases hj1 : j = i₁
      · subst j
        simp only [planeRotationFamily, Function.update_of_ne hi,
          Function.update_self, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, hb, if_pos, if_neg hi,
          if_neg (Ne.symm hi)]
        ring
      · simp only [planeRotationFamily, Function.update_of_ne hi,
          Function.update_of_ne hj0, Function.update_of_ne hj1,
          Function.update_self, inner_add_left, inner_smul_left,
          Complex.conj_ofReal, hb, if_neg (Ne.symm hj0), if_neg (Ne.symm hj1)]
        ring
  · by_cases hi1 : i = i₁
    · subst i
      by_cases hj0 : j = i₀
      · subst j
        simp only [planeRotationFamily, Function.update_of_ne hi,
          Function.update_self, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, map_neg, hb, if_pos, if_neg hi,
          if_neg (Ne.symm hi)]
        ring
      · by_cases hj1 : j = i₁
        · subst j
          simp only [planeRotationFamily, Function.update_self,
            inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal, map_neg, hb, if_pos, if_neg hi,
            if_neg (Ne.symm hi)]
          linear_combination hadC
        · simp only [planeRotationFamily, Function.update_of_ne hj0,
            Function.update_of_ne hj1, Function.update_self, inner_add_left,
            inner_smul_left, Complex.conj_ofReal, map_neg, hb,
            if_neg (Ne.symm hj0), if_neg (Ne.symm hj1)]
          ring
    · by_cases hj0 : j = i₀
      · subst j
        simp only [planeRotationFamily, Function.update_of_ne hi,
          Function.update_of_ne hi0, Function.update_of_ne hi1,
          Function.update_self, inner_add_right, inner_smul_right, hb,
          if_neg hi0, if_neg hi1]
        ring
      · by_cases hj1 : j = i₁
        · subst j
          simp only [planeRotationFamily, Function.update_of_ne hi0,
          Function.update_of_ne hi1, Function.update_self, inner_add_right,
          inner_smul_right, hb, if_neg hi0, if_neg hi1]
          ring
        · simp only [planeRotationFamily, Function.update_of_ne hi0,
            Function.update_of_ne hi1, Function.update_of_ne hj0,
            Function.update_of_ne hj1]
          exact hb i j

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem span_planeRotationFamily_ge (b : HilbertBasis ι ℂ H) (i₀ i₁ : ι)
    (hi : i₀ ≠ i₁) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) :
    span ℂ (range b) ≤ span ℂ (range (planeRotationFamily b i₀ i₁ a d)) := by
  classical
  let S := span ℂ (range (planeRotationFamily b i₀ i₁ a d))
  have hu : (a : ℂ) • b i₀ + (d : ℂ) • b i₁ ∈ S := by
    exact subset_span ⟨i₀, by simp [planeRotationFamily, hi]⟩
  have hv : (-(d : ℂ)) • b i₀ + (a : ℂ) • b i₁ ∈ S := by
    exact subset_span ⟨i₁, by simp [planeRotationFamily]⟩
  have hzero : (a : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by
    exact_mod_cast had
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi0 : i = i₀
  · subst i
    have h := S.add_mem (S.smul_mem (a : ℂ) hu) (S.smul_mem (-(d : ℂ)) hv)
    have hvec :
          (a : ℂ) • ((a : ℂ) • b i₀ + (d : ℂ) • b i₁) +
          (-(d : ℂ)) • ((-(d : ℂ)) • b i₀ + (a : ℂ) • b i₁) = b i₀ := by
      match_scalars
      · simpa [pow_two] using hzero
      · ring
    rw [← hvec]
    exact h
  · by_cases hi1 : i = i₁
    · subst i
      have h := S.add_mem (S.smul_mem (d : ℂ) hu) (S.smul_mem (a : ℂ) hv)
      have hvec :
          (d : ℂ) • ((a : ℂ) • b i₀ + (d : ℂ) • b i₁) +
            (a : ℂ) • ((-(d : ℂ)) • b i₀ + (a : ℂ) • b i₁) = b i₁ := by
        match_scalars
        · ring
        · simpa [pow_two, add_comm] using hzero
      rw [← hvec]
      exact h
    · exact subset_span ⟨i, by simp [planeRotationFamily, hi0, hi1]⟩

/-- Rotating a two-dimensional coordinate plane of a Hilbert basis gives another basis. -/
noncomputable def planeRotationHilbertBasis (b : HilbertBasis ι ℂ H) (i₀ i₁ : ι)
    (hi : i₀ ≠ i₁) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) : HilbertBasis ι ℂ H :=
  HilbertBasis.mk (planeRotationFamily_orthonormal b i₀ i₁ hi a d had) (by
    rw [← b.dense_span]
    exact topologicalClosure_mono (span_planeRotationFamily_ge b i₀ i₁ hi a d had))

omit [TopologicalSpace.SeparableSpace H] in
@[simp]
theorem planeRotationHilbertBasis_apply (b : HilbertBasis ι ℂ H) (i₀ i₁ : ι)
    (hi : i₀ ≠ i₁) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) (i : ι) :
    planeRotationHilbertBasis b i₀ i₁ hi a d had i =
      planeRotationFamily b i₀ i₁ a d i := by
  simp [planeRotationHilbertBasis]

open LeanEval.Analysis

omit [TopologicalSpace.SeparableSpace H] in
/-- The sum of a frame function over two basis vectors is invariant under a real plane
rotation. -/
theorem sphereFrameFunction_planeRotation_pair
    (f : SphereFrameFunction.{u, v} H) (b : HilbertBasis ι ℂ H) (i₀ i₁ : ι)
    (hi : i₀ ≠ i₁) (a d : ℝ) (had : a ^ 2 + d ^ 2 = 1) :
    f.f (basisPoint (planeRotationHilbertBasis b i₀ i₁ hi a d had) i₀) +
        f.f (basisPoint (planeRotationHilbertBasis b i₀ i₁ hi a d had) i₁) =
      f.f (basisPoint b i₀) + f.f (basisPoint b i₁) := by
  classical
  let b' := planeRotationHilbertBasis b i₀ i₁ hi a d had
  let g : ι → ℝ := fun i => f.f (basisPoint b i)
  let x₀ : ℝ := f.f (basisPoint b' i₀)
  let x₁ : ℝ := f.f (basisPoint b' i₁)
  have hfun :
      (fun i => f.f (basisPoint b' i)) =
        Function.update (Function.update g i₀ x₀) i₁ x₁ := by
    funext i
    by_cases hi1 : i = i₁
    · subst i
      rw [Function.update_self]
    · by_cases hi0 : i = i₀
      · subst i
        rw [Function.update_of_ne hi, Function.update_self]
      · rw [Function.update_of_ne hi1, Function.update_of_ne hi0]
        change f.f (basisPoint b' i) = f.f (basisPoint b i)
        congr 1
        apply Subtype.ext
        change b' i = b i
        simp [b', planeRotationFamily, hi0, hi1]
  have hs : HasSum g 1 := f.basis_sum b
  have hs' : HasSum (Function.update (Function.update g i₀ x₀) i₁ x₁) 1 := by
    rw [← hfun]
    exact f.basis_sum b'
  have hs₀ := hs.update i₀ x₀
  have hs₁ := hs₀.update i₁ x₁
  have heq := hs₁.unique hs'
  simp only [Function.update_of_ne (Ne.symm hi)] at heq
  change x₀ + x₁ = g i₀ + g i₁
  linarith

end PlaneRotation

end Submission.Helpers
