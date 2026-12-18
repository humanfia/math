import Submission.Obl.Clifford__areaFormulas.Area
import Submission.Lib.CliffordMean

/-! # Gaussian Hausdorff measure as an expectation of the four-dimensional Jacobian -/
open MeasureTheory MeasureTheory.Measure Module Filter Set
open scoped ContDiff Topology ENNReal NNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__areaFormulas
open CliffordGaussianReturn ProbabilityTheory Submission.Lib.CliffordProfile
  Submission.Lib.CliffordReturn Submission.Lib.CliffordLift Submission.Lib.CliffordMean

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

def weight {V : Type*} [Norm V] (x : V) := ENNReal.ofReal (Real.exp (-‖x‖^2 / 2))

def prodDensity {n : ℕ} (v : E (Fin n)) :=
  ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (v i))

theorem standard_density (n : ℕ) :
    standard n = (volume : Measure (E (Fin n))).withDensity prodDensity := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply']
  change (∫⁻ v : E (Fin n), ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (v i))
    ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hf : Integrable (fun v : E (Fin n) => ∏ i, gaussianPDFReal 0 1 (v i))
      (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod_dep (f := fun _ : Fin n => gaussianPDFReal 0 1)
      (fun i => (integrable_gaussianPDFReal _ _).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ =>
    Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)),
    integral_fintype_prod_eq_prod (fun _ : Fin n => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

theorem prodDensity_val {n : ℕ} (x : Rn n) :
    prodDensity x.ofLp =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n) * weight x := by
  delta prodDensity weight
  rw [← ENNReal.ofReal_mul (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    Real.norm_eq_abs, sq_abs, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem weight_measurable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] : Measurable (weight (V := V)) := by
  delta weight
  fun_prop

theorem standard_by_weight (n : ℕ) :
    ∃ c : ℝ≥0∞, ∀ g : E (Fin n) → ℝ≥0∞, Measurable g →
      (∫⁻ v, g v ∂standard n) =
        c * ∫⁻ x : Rn n, g x.ofLp * weight x ∂μH[n] := by
  let μ : Measure (Rn n) := μH[n]
  have : μ.IsAddHaarMeasure := by
    have he : μ = μH[finrank ℝ (Rn n)] := by simp [μ, Rn]
    rw [he]
    infer_instance
  let c : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n)
  let d : ℝ≥0∞ := addHaarScalarFactor volume μ
  have he : volume = d • μ := isAddLeftInvariant_eq_smul volume μ
  refine ⟨c*d, fun g hg => ?_⟩
  have hm : Measurable (prodDensity (n := n)) := by
    delta prodDensity
    fun_prop
  rw [standard_density, lintegral_withDensity_eq_lintegral_mul _ hm hg,
    ← (PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp (hm.mul hg)]
  have heq : (fun x : Rn n => ((prodDensity (n := n)) * g) x.ofLp) =
      fun x => c * (g x.ofLp * weight x) := by
    funext x
    rw [Pi.mul_apply, prodDensity_val, mul_assoc, mul_comm (weight x)]
  change (∫⁻ x : Rn n, ((prodDensity (n := n)) * g) x.ofLp) = _
  rw [heq, lintegral_const_mul' _ _ (show c ≠ ⊤ from ENNReal.ofReal_ne_top), he,
    lintegral_smul_measure, smul_eq_mul, mul_assoc]


theorem coord_isometry {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (n : ℕ)
    (hn : Fintype.card ι = n+1) :
    ∃ L : Rn n →ₗᵢ[ℝ] EuclideanSpace ℝ ι, range L = {x | x.ofLp i = 0} := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let P := (ℝ ∙ e)ᗮ
  have h : Fact (finrank ℝ (EuclideanSpace ℝ ι) = n+1) := ⟨by simpa using hn⟩
  have hp : finrank ℝ P = n :=
    Submodule.finrank_orthogonal_span_singleton (by simp [e] : e ≠ 0)
  let T : Rn n ≃ₗᵢ[ℝ] P := (EuclideanSpace.basisFun (Fin n) ℝ).equiv
    (stdOrthonormalBasis ℝ P) (finCongr hp.symm)
  refine ⟨P.subtypeₗᵢ.comp T.toLinearIsometry, ?_⟩
  have ht (x : EuclideanSpace ℝ ι) : x ∈ P ↔ x.ofLp i = 0 := by
    simp [P, Submodule.mem_orthogonal_singleton_iff_inner_left, e,
      EuclideanSpace.inner_single_right]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (ht _).mp (T y).property
  · intro hx
    obtain ⟨y,hy⟩ := T.surjective ⟨x,(ht x).mpr hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩

theorem plane_integral : gaussianMass (fun x => x 4) =
    ∫⁻ y : Rn 4, weight y ∂μH[4] := by
  obtain ⟨L,hL⟩ := coord_isometry (4 : Fin 5) 4 (by simp)
  change (∫⁻ x in {x : Rn 5 | x.ofLp 4 = 0}, weight x ∂μH[4]) = _
  rw [← hL, ← L.isometry.map_hausdorffMeasure (.inl (by norm_num)),
    lintegral_map weight_measurable L.continuous.measurable]
  simp [weight]

theorem gaussian_expectation (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g v ∂standard 4) =
      (∫⁻ x : Rn 4, g x.ofLp * weight x ∂μH[4]) / gaussianMass (fun x => x 4) := by
  have := prob_standard 4
  obtain ⟨c,hc⟩ := standard_by_weight 4
  have h := hc (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul, Nat.cast_ofNat,
    ← plane_integral] at h
  rw [hc g hg, ENNReal.eq_inv_of_mul_eq_one_left h.symm, mul_comm, div_eq_mul_inv, Nat.cast_ofNat]

theorem option_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Option ι) (Option ι) ℝ)
    (h : G none none = 1) (h' : ∀ i, G (some i) none = 0) :
    G.det = (G.submatrix some some).det := by
  let e : Option ι ≃ ι ⊕ Unit := Equiv.optionEquivSumPUnit ι
  have he : Matrix.reindex e e G = Matrix.fromBlocks (G.submatrix some some) 0
      (Matrix.of fun _ i => G none (some i)) (1 : Matrix Unit Unit ℝ) := by
    ext (i|⟨⟩) (j|⟨⟩)
    · rfl
    · exact h' i
    · rfl
    · change G none none = (1 : Matrix Unit Unit ℝ) () ()
      simp [h]
  rw [← Matrix.det_reindex_self e, he, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]


def forget (n : ℕ) : Rn n ≃L[ℝ] E (Fin n) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def surface (J : Param) (x : Rn 4) : Rn 5 := (forget 5).symm (J (x.ofLp,1))

variable {H : Profile} {J : Param}

theorem surface_smooth (hj : Parametrizes H J) : ContDiff ℝ ∞ (surface J) :=
  (forget 5).symm.contDiff.comp ((smooth_slice_one hj.smooth).comp (forget 4).contDiff)

theorem surface_deriv (hj : Parametrizes H J) (x v : Rn 4) :
    fderiv ℝ (surface J) x v =
      (forget 5).symm (fderiv ℝ J (x.ofLp,1) (v.ofLp,0)) := by
  have hd := (away hj.smooth (one_ne x.ofLp)).differentiableAt (by simp)
  have h := (forget 4).hasFDerivAt (x := x) |>.prodMk (hasFDerivAt_const (1 : ℝ) x)
  have h' := (forget 5).symm.hasFDerivAt.comp x (hd.hasFDerivAt.comp x h)
  rw [show fderiv ℝ (surface J) x = _ from h'.fderiv]
  rfl

theorem surface_rank (hj : Parametrizes H J) (x : Rn 4) :
    Function.Injective (fderiv ℝ (surface J) x) := by
  intro v w h
  rw [surface_deriv hj, surface_deriv hj] at h
  have hd := (away hj.smooth (one_ne x.ofLp)).differentiableAt (by simp)
  have h' := hd.hasFDerivAt.comp x.ofLp
    ((hasFDerivAt_id (𝕜 := ℝ) x.ofLp).prodMk (hasFDerivAt_const (1 : ℝ) x.ofLp))
  apply (forget 4).injective
  apply hj.rank x.ofLp 1 zero_le_one (one_ne _)
  rw [show fderiv ℝ (fun w => J (w,1)) x.ofLp = _ from h'.fderiv]
  exact (forget 5).symm.injective h

theorem surface_jac (hj : Parametrizes H J) (x : Rn 4) :
    volumeFactor (surface J) x = jac J 0 x.ofLp 1 := by
  let D := fderiv ℝ (surface J) x
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let c := column J 0 x.ofLp 1
  let G : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ :=
    Matrix.of fun i j => dot (c i) (c j) + if i = none ∧ j = none then 1 else 0
  have hc : c none = 0 := by
    change (2 * Real.sqrt ((0 : ℝ) * 1)) • fderiv ℝ J (x.ofLp,1) (0,1) = 0
    simp
  have he (i : Fin 4) : (D (b i)).ofLp = c (some i) := by
    dsimp only [D, b]
    rw [surface_deriv hj, EuclideanSpace.basisFun_apply]
    rfl
  have hG : G.submatrix some some = Matrix.gram ℝ (fun i => D (b i)) := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply, he, he]
    simp [G, dot_def, mul_comm]
  have hd : G.det = D.toLinearMap.normDet^2 := by
    rw [option_det G (by simp [G,hc,dot_def]) (fun i => by simp [G,hc,dot_def]), hG]
    exact (D.toLinearMap.normDet_sq_eq_det_gram b).symm
  change ENNReal.ofReal (D.toLinearMap.normDet) = ENNReal.ofReal (Real.sqrt G.det)
  rw [hd, Real.sqrt_sq D.toLinearMap.normDet_nonneg]

theorem surface_mass (hj : Parametrizes H J) :
    gaussianMass (slice H) = ∫⁻ x : Rn 4, jac J 0 x.ofLp 1 * weight x ∂μH[4] := by
  have he : surface J '' univ = {x : Rn 5 | slice H x.ofLp = 0} := by
    ext y
    change (∃ x, x ∈ univ ∧ surface J x = y) ↔ y.ofLp ∈ {x | H (x,1) = 0}
    rw [← hj.image _ zero_le_one]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x.ofLp,rfl⟩
    · rintro ⟨v,hv⟩
      exact ⟨(forget 4).symm v,mem_univ _,congrArg (forget 5).symm hv⟩
  have hi : InjOn (surface J) univ := fun x _ y _ h =>
    (forget 4).injective (hj.inj _ zero_le_one ((forget 5).symm.injective h))
  have hs := surface_smooth hj
  have h := volume_image_integral MeasurableSet.univ
    (fun x _ => (hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).contDiffAt)
    (fun x _ => surface_rank hj x) hi hs.continuous.measurable weight_measurable
  have hw (x : Rn 4) : weight (surface J x) = weight x := by
    have hsq : ‖surface J x‖^2 = ‖x‖^2 :=
      (norm_toLp_sq (J (x.ofLp,1))).trans
        ((hj.radius x.ofLp _ zero_le_one).trans (norm_toLp_sq x.ofLp).symm)
    rw [weight, weight, hsq]
  rw [he, setLIntegral_univ, show finrank ℝ (Rn 4) = 4 by simp [Rn], Nat.cast_ofNat] at h
  simp_rw [surface_jac hj, hw] at h
  exact h

theorem disk_area (hj : Parametrizes H J) :
    gaussianArea (slice H) = diskMean J := by
  have aux (g : Y → ℝ → ℝ≥0∞) (hg : Measurable (fun p : Y × ℝ => g p.1 p.2)) :
      Measurable (fun v => g v 1) :=
    hg.comp (measurable_id.prodMk (measurable_const (a := (1 : ℝ))))
  have hm := aux _ (measurable_jac J 0)
  exact (congrArg (· / gaussianMass (fun x => x 4)) (surface_mass hj)).trans
    (gaussian_expectation _ hm).symm

end Submission.Obl.Clifford__areaFormulas

