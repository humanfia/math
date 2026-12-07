import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SymmetricFrame

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame contMDiffOn_partialChartField partialChartField_apply)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

lemma contDiff_partialChartGram_circle
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source) (v w : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun θ => diskGram (I := I) RiemannianBundle.g φ
      (Real.cos θ, Real.sin θ) v w) := by
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun θ => (Real.cos θ, Real.sin θ)) :=
    (Real.contDiff_cos.prodMk Real.contDiff_sin).contMDiff
  have hcD (θ : ℝ) : (Real.cos θ, Real.sin θ) ∈ φ.source :=
    hD (Real.cos_sq_add_sin_sq θ).le
  have hφc := φ.contMDiffOn_toFun.comp_contMDiff hc hcD
  have hi := contMDiffOn_inner_fields φ.open_target
    (contMDiffOn_partialChartField φ v) (contMDiffOn_partialChartField φ w)
  have h := (hi.comp_contMDiff hφc (fun θ => φ.map_source (hcD θ))).contDiff
  convert h using 1
  funext θ
  dsimp only [Function.comp_def]
  rw [partialChartField_apply φ (hcD θ), partialChartField_apply φ (hcD θ)]
  rfl

noncomputable def frameBoundaryFirst (s : SurfaceFrame (I := I) φ.target) (θ : ℝ) : ℝ :=
  inner ℝ (s.first (φ (Real.cos θ, Real.sin θ)))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ))

noncomputable def frameBoundarySecond (s : SurfaceFrame (I := I) φ.target) (θ : ℝ) : ℝ :=
  inner ℝ (s.second (φ (Real.cos θ, Real.sin θ)))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ))

variable {φ}

theorem IsSymmetricChartFrame.boundary_data {s : SurfaceFrame (I := I) φ.target}
    (hs : IsSymmetricChartFrame φ s)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source) :
    ContDiff ℝ ∞ (frameBoundaryFirst φ s) ∧ ContDiff ℝ ∞ (frameBoundarySecond φ s) ∧
    ∀ θ : ℝ, 0 < -Real.sin θ * frameBoundaryFirst φ s θ +
      Real.cos θ * frameBoundarySecond φ s θ := by
  let A := fun θ => diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ) (1, 0) (1, 0)
  let B := fun θ => diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ) (1, 0) (0, 1)
  let C := fun θ => diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ) (0, 1) (0, 1)
  let d := fun θ => Real.sqrt (A θ * C θ - B θ ^ 2)
  let l := fun θ => Real.sqrt (A θ + C θ + 2 * d θ)
  have hcD (θ : ℝ) : (Real.cos θ, Real.sin θ) ∈ φ.source := hD (Real.cos_sq_add_sin_sq θ).le
  have hAD (θ : ℝ) : 0 < A θ ∧ 0 < A θ * C θ - B θ ^ 2 := by
    have h := partialChart_principal_minors φ (φ.map_source (hcD θ))
    dsimp only at h
    rw [partialChartField_apply φ (hcD θ), partialChartField_apply φ (hcD θ)] at h
    exact h
  have hA : ContDiff ℝ ∞ A := contDiff_partialChartGram_circle φ hD _ _
  have hB : ContDiff ℝ ∞ B := contDiff_partialChartGram_circle φ hD _ _
  have hC : ContDiff ℝ ∞ C := contDiff_partialChartGram_circle φ hD _ _
  have hd : ContDiff ℝ ∞ d := ((hA.mul hC).sub (hB.pow 2)).sqrt (fun θ => (hAD θ).2.ne')
  have htrace (θ : ℝ) : 0 < A θ + C θ + 2 * d θ :=
    (positive_symmetric_metric_frame (hAD θ).1 (hAD θ).2).1
  have hl : ContDiff ℝ ∞ l := ((hA.add hC).add (contDiff_const.mul hd)).sqrt
    (fun θ => (htrace θ).ne')
  have hlp (θ : ℝ) : 0 < l θ := Real.sqrt_pos.mpr (htrace θ)
  have he1 : frameBoundaryFirst φ s = fun θ =>
      ((A θ + d θ) * (-Real.sin θ) + B θ * Real.cos θ) / l θ := by
    funext θ
    exact (hs _ (hcD θ) (-Real.sin θ, Real.cos θ)).1
  have he2 : frameBoundarySecond φ s = fun θ =>
      (B θ * (-Real.sin θ) + (C θ + d θ) * Real.cos θ) / l θ := by
    funext θ
    exact (hs _ (hcD θ) (-Real.sin θ, Real.cos θ)).2
  rw [he1, he2]
  refine ⟨?_, ?_, ?_⟩
  · exact (((hA.add hd).mul Real.contDiff_sin.neg).add
      (hB.mul Real.contDiff_cos)).div hl (fun θ => (hlp θ).ne')
  · exact ((hB.mul Real.contDiff_sin.neg).add
      ((hC.add hd).mul Real.contDiff_cos)).div hl (fun θ => (hlp θ).ne')
  · intro θ
    have hpos := positive_symmetric_metric_frame (hAD θ).1 (hAD θ).2
    have hcoords : -Real.sin θ ≠ 0 ∨ Real.cos θ ≠ 0 := by
      by_contra! hz
      have := Real.sin_sq_add_cos_sq θ
      rw [neg_eq_zero.mp hz.1, hz.2] at this
      norm_num at this
    have hquad := positive_quadratic_of_principal_minors hpos.2.1 hpos.2.2.1 hcoords
    have he : -Real.sin θ * (((A θ + d θ) * (-Real.sin θ) + B θ * Real.cos θ) / l θ) +
        Real.cos θ * ((B θ * (-Real.sin θ) + (C θ + d θ) * Real.cos θ) / l θ) =
        ((A θ + d θ) * (-Real.sin θ) ^ 2 + 2 * B θ * (-Real.sin θ) * Real.cos θ +
          (C θ + d θ) * Real.cos θ ^ 2) / l θ := by ring
    rw [he]
    exact div_pos hquad (hlp θ)

set_option maxHeartbeats 20000000 in
theorem IsSymmetricChartFrame.boundary_turning {s : SurfaceFrame (I := I) φ.target}
    (hs : IsSymmetricChartFrame φ s)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source) :
    let a := frameBoundaryFirst φ s
    let b := frameBoundarySecond φ s
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (a θ * deriv b θ - b θ * deriv a θ) / (a θ ^ 2 + b θ ^ 2)) = 2 * Real.pi := by
  have h := hs.boundary_data hD
  exact integral_angularSpeed_of_tangent_pairing
    (h.1.of_le (by simp)) (h.2.1.of_le (by simp))
    (by
      let f : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p v =>
        inner ℝ (s.first (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)
      change f (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi))
          (-Real.sin (2 * Real.pi), Real.cos (2 * Real.pi)) =
        f (Real.cos 0, Real.sin 0) (-Real.sin 0, Real.cos 0)
      congr 1 <;> simp)
    (by
      let f : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p v =>
        inner ℝ (s.second (φ p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p v)
      change f (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi))
          (-Real.sin (2 * Real.pi), Real.cos (2 * Real.pi)) =
        f (Real.cos 0, Real.sin 0) (-Real.sin 0, Real.cos 0)
      congr 1 <;> simp) (fun θ _ => h.2.2 θ)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
