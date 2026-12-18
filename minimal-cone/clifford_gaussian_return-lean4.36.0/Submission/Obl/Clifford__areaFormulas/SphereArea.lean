import Submission.Obl.Clifford__areaFormulas.DiskArea

/-! # The spherical area formula for a homogeneous immersion preserving radii -/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__areaFormulas
open CliffordGaussianReturn ProbabilityTheory Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift Submission.Lib.CliffordMean

open scoped RealInnerProductSpace
open Metric

variable {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
theorem extend_normDet {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ U)
    (c : OrthonormalBasis (Option ι) ℝ W)
    (A : U →ₗ[ℝ] V) (D : W →ₗ[ℝ] V)
    (h₁ : ‖D (c none)‖ = 1) (h₂ : ∀ u, ⟪A u, D (c none)⟫ = 0)
    (h₃ : ∀ i, D (c (some i)) = A (b i)) :
    D.normDet = A.normDet := by
  let G := Matrix.gram ℝ fun i => D (c i)
  have he : G.submatrix some some = Matrix.gram ℝ (fun i => A (b i)) := by
    ext i j
    simp only [G, Matrix.submatrix_apply, Matrix.gram_apply, h₃]
  have hd : D.normDet ^ 2 = A.normDet ^ 2 := by
    have h : G none none = 1 := by
      simp [G, Matrix.gram_apply, h₁]
    have h' (i : ι) : G (some i) none = 0 := by
      simp only [G, Matrix.gram_apply, h₃, h₂]
    exact (D.normDet_sq_eq_det_gram c).trans ((option_det G h h').trans
      (he ▸ (A.normDet_sq_eq_det_gram b).symm))
  exact (sq_eq_sq₀ D.normDet_nonneg A.normDet_nonneg).mp hd

omit [FiniteDimensional ℝ W] in
theorem normal_normDet (A : U →ₗ[ℝ] V) (B : V →ₗ[ℝ] W) (y : V)
    (hd : finrank ℝ V = finrank ℝ U + 1)
    (hy : ‖y‖ = 1) (hby : ‖B y‖ = 1)
    (ha : ∀ u, ⟪A u, y⟫ = 0) (hb : ∀ u, ⟪B (A u), B y⟫ = 0) :
    (B ∘ₗ A).normDet = A.normDet * B.normDet := by
  let b := stdOrthonormalBasis ℝ U
  let ι := Option (Fin (finrank ℝ U))
  let c := EuclideanSpace.basisFun ι ℝ
  let D : EuclideanSpace ℝ ι →ₗ[ℝ] V := c.toBasis.constr ℝ (fun i => i.elim y fun j => A (b j))
  have hc (i : ι) : D (c i) = i.elim y (fun j => A (b j)) :=
    c.toBasis.constr_basis ℝ _ i
  have h₀ : D (c none) = y := hc none
  have h₁ : D.normDet = A.normDet := extend_normDet b c A D
    (by rw [h₀,hy]) (by rw [h₀]; exact ha) (fun i => hc (some i))
  have h₂ : (B ∘ₗ D).normDet = (B ∘ₗ A).normDet := extend_normDet b c (B ∘ₗ A) (B ∘ₗ D)
    (by rw [LinearMap.comp_apply,h₀,hby]) (by simp only [LinearMap.comp_apply,h₀]; exact hb)
    (fun i => congrArg B (hc (some i)))
  rw [← h₂, D.normDet_comp_of_finrank_eq B (by simp [ι,hd]), h₁, mul_comm]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
theorem tangent_orthogonal {f : U → V} {p : U} (hf : DifferentiableAt ℝ f p)
    (hs : ∀ x, ‖f x‖ = 1) (u : U) : ⟪fderiv ℝ f p u, f p⟫ = 0 := by
  have h := hf.hasFDerivAt.inner ℝ hf.hasFDerivAt
  simp_rw [real_inner_self_eq_norm_sq, hs, one_pow] at h
  have he := DFunLike.congr_fun (h.unique (hasFDerivAt_const _ _)) u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at he
  rw [real_inner_comm _ (f p)] at he
  linarith

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem radial_deriv {f : V → W} {p : V} (hf : DifferentiableAt ℝ f p)
    (hh : ∀ t : ℝ, 0 < t → f (t • p) = t • f p) : fderiv ℝ f p p = f p := by
  have h : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
  have h' : HasDerivAt (fun t : ℝ => t • f p) (f p) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (f p)
  have he := (show HasFDerivAt f (fderiv ℝ f p) ((1 : ℝ) • p) by
    rw [one_smul]; exact hf.hasFDerivAt).comp_hasDerivAt 1 h
  exact he.unique (h'.congr_of_eventuallyEq ((lt_mem_nhds zero_lt_one).mono hh))


omit [FiniteDimensional ℝ W] in
theorem chart_factor {φ : U → V} {f : V → W} {p : U}
    (hd : finrank ℝ V = finrank ℝ U + 1)
    (hφ : DifferentiableAt ℝ φ p) (hs : ∀ x, ‖φ x‖ = 1)
    (hf : DifferentiableAt ℝ f (φ p)) (hn : ∀ y, ‖f y‖ = ‖y‖)
    (hh : ∀ t : ℝ, 0 < t → f (t • φ p) = t • f (φ p)) :
    volumeFactor (f ∘ φ) p = volumeFactor φ p * volumeFactor f (φ p) := by
  have h := radial_deriv hf hh
  have h' := tangent_orthogonal (hf.comp p hφ) (fun x => (hn _).trans (hs x))
  rw [fderiv_comp p hf hφ] at h'
  have he := normal_normDet (fderiv ℝ φ p).toLinearMap (fderiv ℝ f (φ p)).toLinearMap (φ p)
    hd (hs p) ((congrArg norm h).trans ((hn _).trans (hs p))) (tangent_orthogonal hφ hs)
    (by rw [show (fderiv ℝ f (φ p)).toLinearMap (φ p) = _ from h]; exact h')
  unfold volumeFactor
  rw [fderiv_comp p hf hφ, ← ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]
  exact congrArg ENNReal.ofReal he

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem stereo_rank {v : V} (hv : ‖v‖ = 1) (p : (ℝ ∙ v)ᗮ) :
    Function.Injective (fderiv ℝ (stereoInvFunAux v ∘ (ℝ ∙ v)ᗮ.subtypeL) p) := by
  let φ := stereoInvFunAux v ∘ (ℝ ∙ v)ᗮ.subtypeL
  have hp : ‖φ p‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv p.property)
  have hne : φ p ≠ v := Subtype.coe_ne_coe.mpr (stereoInvFun_ne_north_pole hv p)
  have he : innerSL ℝ v (φ p) ≠ 1 :=
    ((inner_lt_one_iff_real_of_norm_eq_one hv hp).mpr hne.symm).ne
  have h₁ : DifferentiableAt ℝ (stereoToFun v) (φ p) :=
    (contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne_fun (innerSL ℝ v).continuous continuous_const).mem_nhds he)).differentiableAt
        one_ne_zero
  have h₂ : ContDiff ℝ 1 φ := contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff
  have hh : stereoToFun v ∘ φ = id := funext (stereo_right_inv hv)
  have hr := fderiv_comp p h₁ (h₂.differentiable one_ne_zero p)
  rw [hh,fderiv_id] at hr
  intro x y h
  have h' := congrArg (fderiv ℝ (stereoToFun v) (φ p)) h
  change ((fderiv ℝ (stereoToFun v) (φ p)).comp (fderiv ℝ φ p)) x =
    ((fderiv ℝ (stereoToFun v) (φ p)).comp (fderiv ℝ φ p)) y at h'
  rw [← hr] at h'
  exact h'


/-- The normal direction contributes exactly one to the dilation of a homogeneous
radial immersion. Thus the full Jacobian integrates to the area of the link. -/
theorem sphere_image {n : ℕ} (hn : 0 < n) (hd : finrank ℝ V = n+1) {v : V} (hv : ‖v‖ = 1)
    {f : V → W} (hf : ∀ x ∈ sphere (0 : V) 1, ContDiffAt ℝ 1 f x)
    (hr : ∀ x ∈ sphere (0 : V) 1, Function.Injective (fderiv ℝ f x))
    (hi : InjOn f (sphere (0 : V) 1)) (hnorm : ∀ x, ‖f x‖ = ‖x‖)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t • f x) :
    μH[n] (f '' sphere (0 : V) 1) =
      ∫⁻ x in sphere (0 : V) 1, volumeFactor f x ∂μH[n] := by
  have : Fact (finrank ℝ V = n+1) := ⟨hd⟩
  have : NullSingletonClass (μH[(n : ℝ)] : Measure V) :=
    nullSingletonClass_hausdorff V (by positivity)
  have : NullSingletonClass (μH[(n : ℝ)] : Measure W) :=
    nullSingletonClass_hausdorff W (by positivity)
  let P := (ℝ ∙ v)ᗮ
  have hp : finrank ℝ P = n := Submodule.finrank_orthogonal_span_singleton
    (norm_ne_zero_iff.mp (by rw [hv]; norm_num) : v ≠ 0)
  let φ : P → V := stereoInvFunAux v ∘ P.subtypeL
  have hφ : ContDiff ℝ 1 φ := contDiff_stereoInvFunAux.comp P.subtypeL.contDiff
  have hs (p : P) : φ p ∈ sphere (0 : V) 1 := stereoInvFunAux_mem hv p.property
  have he : φ '' univ = sphere 0 1 \ {v} := by
    ext x
    constructor
    · rintro ⟨p,_,rfl⟩
      exact ⟨hs p,Subtype.coe_ne_coe.mpr (stereoInvFun_ne_north_pole hv p)⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨stereoToFun v x,mem_univ _,congrArg Subtype.val
        (stereo_left_inv hv (x := ⟨x,hx⟩) hx')⟩
  have hj : InjOn φ univ := (show Function.LeftInverse (stereoToFun v) φ from
    stereo_right_inv hv).injective.injOn
  have hdφ (p : P) := hφ.differentiable one_ne_zero p
  have hdf (p : P) := (hf (φ p) (hs p)).differentiableAt one_ne_zero
  have hm : Measurable (volumeFactor f) :=
    (continuous_normDet.measurable.comp (measurable_fderiv ℝ f)).ennreal_ofReal
  have h₁ := volume_image_integral MeasurableSet.univ (fun _ _ => hφ.contDiffAt)
    (fun p _ => stereo_rank hv p) hj hφ.continuous.measurable hm
  have h₂ := volume_image (f := f ∘ φ) MeasurableSet.univ
    (fun p _ => (hf _ (hs p)).comp p hφ.contDiffAt)
    (fun p _ => by rw [fderiv_comp p (hdf p) (hdφ p)]
                   exact (hr _ (hs p)).comp (stereo_rank hv p))
    (hi.comp hj fun x _ => hs x)
  have hc (p : P) := chart_factor (hd.trans (by rw [hp])) (hdφ p)
    (fun q => mem_sphere_zero_iff_norm.mp (hs q)) (hdf p) hnorm (fun t ht => hh t ht (φ p))
  have hsub : {v} ⊆ sphere (0 : V) 1 := singleton_subset_iff.mpr
    (mem_sphere_zero_iff_norm.mpr hv)
  have hnull : sphere 0 1 \ {v} =ᵐ[μH[(n : ℝ)]] sphere 0 1 :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton v))
  rw [hp, he, restrict_congr_set hnull] at h₁
  rw [hp, image_comp, he, hi.image_sdiff_subset hsub, image_singleton,
    measure_sdiff_null (measure_singleton (f v))] at h₂
  simp_rw [hc] at h₂
  exact h₂.trans h₁.symm

end Submission.Obl.Clifford__areaFormulas
