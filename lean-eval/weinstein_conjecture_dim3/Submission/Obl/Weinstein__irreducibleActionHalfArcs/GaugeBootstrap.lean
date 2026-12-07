import Submission.Obl.Weinstein__irreducibleActionHalfArcs.PowerRegularity

/-! # Smoothness of a Sobolev minimizing phase by the scalar equation -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open VariationHilbert HessianGradient MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "A" => operator g hu 0 0

private def imagSpin : Spinor →L[ℝ] Spinor := (Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ

private def baseSource (b : Domain g) (P : C(M,Spinor)) (x : M) : ℝ :=
  -(field g (A b) x).2.2 + spinPair (imagSpin (P x)) (P x)

private def reactionCoeff (P Q : C(M,Spinor)) (x : M) : ℂ →L[ℝ] ℝ :=
  -(spinPair (imagSpin (P x))).comp (smulSpin.flip (Q x))

private def angleSource (b : Domain g) (P Q : C(M,Spinor)) (v : Domain g) (x : M) : ℝ :=
  baseSource g hu b P x + reactionCoeff P Q x (circlePhase ((field g v x).2.2))

omit [T2Space M] [I.Boundaryless] [CompactSpace M] [BorelSpace M] in
private theorem baseSource_smooth (b : Domain g) {P : C(M,Spinor)} (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P) :
    ContMDiff I 𝓘(ℝ) ∞ (baseSource g hu b P) :=
  (scalarRowSmooth g (A b)).neg.add ((spinPair.contDiff.contMDiff.comp (imagSpin.contDiff.contMDiff.comp hP)).clm_apply hP)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace M] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
private theorem reactionCoeff_smooth {P Q : C(M,Spinor)} (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P)
    (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) : ContMDiff I 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞ (reactionCoeff P Q) :=
  ((spinPair.contDiff.contMDiff.comp (imagSpin.contDiff.contMDiff.comp hP)).clm_comp
    (smulSpin.flip.contDiff.contMDiff.comp hQ)).neg

omit [T2Space M] [I.Boundaryless] [CompactSpace M] [BorelSpace M] in
private theorem angleSource_smooth (b : Domain g) {P Q : C(M,Spinor)} (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P)
    (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) (v : Domain g) : ContMDiff I 𝓘(ℝ) ∞ (angleSource g hu b P Q v) :=
  (baseSource_smooth g hu b hP).add ((reactionCoeff_smooth hP hQ).clm_apply
    (circlePhase_smooth.contMDiff.comp (scalarRowSmooth g v)))

private def sourceTest (b : Domain g) {P Q : C(M,Spinor)} (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P)
    (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) (v : Domain g) : Domain g :=
  scalarDomain g (angleSource_smooth g hu b hP hQ v)

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem angleSource_apply (b : Domain g) (P Q : C(M,Spinor)) (d : Domain g) (x : M) :
    angleSource g hu b P Q d x = -(field g (A b) x).2.2 -
      realPair (Complex.I • P x) (circlePhase ((field g d x).2.2) • Q x - P x) := by
  rw [← spinPair_value,map_sub]
  change -_ + spinPair (Complex.I • P x) (P x) +
    -(spinPair (Complex.I • P x) (circlePhase ((field g d x).2.2) • Q x)) = _
  ring

section Measured
variable [IsFiniteMeasure g.vol]

private def sourceMap (b : Domain g) (P Q : C(M,Spinor)) (W : SectionL2 g) : L2 g :=
  -(scalarDomain g (scalarRowSmooth g (A b)) : L2 g) -
    (physicalEquiv g).symm (scalarFiber.compLpL 2 g.vol (gaugeReaction g P (ContinuousMap.toLp ⊤ g.vol ℝ Q) W))

omit [I.Boundaryless] in
private theorem sourceMap_continuous (b : Domain g) (P Q : C(M,Spinor)) : Continuous (sourceMap g hu b P Q) :=
  continuous_const.sub ((physicalEquiv g).symm.continuous.comp ((scalarFiber.compLpL 2 g.vol).continuous.comp
    (gaugeReaction_continuous g P (ContinuousMap.toLp ⊤ g.vol ℝ Q))))

omit [I.Boundaryless] in
private theorem sourceTest_measured (b v : Domain g) {P Q : C(M,Spinor)} (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P)
    (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) :
    (sourceTest g hu b hP hQ v : L2 g) = sourceMap g hu b P Q (smoothAsLp g v) := by
  let W := smoothAsLp g v
  let Z := gaugeReaction g P (ContinuousMap.toLp ⊤ g.vol ℝ Q) W
  let e := scalarDomain g (scalarRowSmooth g (A b))
  change _ = -(e:L2 g) - (physicalEquiv g).symm (scalarFiber.compLpL 2 g.vol Z)
  apply (physicalEquiv g).injective
  rw [map_sub,map_neg,(physicalEquiv g).apply_symm_apply,physicalEquiv_coe,physicalEquiv_coe]
  apply Lp.ext
  filter_upwards [smoothAsLp_ae g (sourceTest g hu b hP hQ v),
    Lp.coeFn_sub (-smoothAsLp g e) (scalarFiber.compLpL 2 g.vol Z),Lp.coeFn_neg (smoothAsLp g e),
    smoothAsLp_ae g e,scalarFiber.coeFn_compLpL Z,gaugeReaction_ae g P (ContinuousMap.toLp ⊤ g.vol ℝ Q) W,
    gaugedSpin_ae g.vol (ContinuousMap.toLp ⊤ g.vol ℝ Q) W,
    P.coeFn_toLp (p := 2) g.vol (𝕜 := ℝ),Q.coeFn_toLp (p := ⊤) g.vol (𝕜 := ℝ),smoothAsLp_ae g v] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rw [h₁,h₂,Pi.sub_apply,h₃,Pi.neg_apply,h₄,h₅,h₆,h₇,h₈,h₉]
  change fiberEquiv (0,0,angleSource g hu b P Q v x) = -fiberEquiv (0,0,(field g (A b) x).2.2) -
    fiberEquiv (0,0,realPair (Complex.I • P x) (circlePhase (angleRow (W x)) • Q x - P x))
  rw [show W x = fiberEquiv (field g v x) from h₁₀,angleRow,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,← map_neg,← map_sub]
  rw [angleSource_apply]
  congr 1
  ext <;> simp

omit [T2Space M] [I.Boundaryless] in
private theorem sourceTest_order (m : ℕ) (b : Domain g) {P Q : C(M,Spinor)}
    (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P) (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) (v : ℕ → Domain g)
    (h : UniformOrder g.frame g.vol (m+1) (fun n => field g (v n))) :
    UniformOrder g.frame g.vol m (fun n => field g (sourceTest g hu b hP hQ (v n))) := by
  let θ := fun n x => (field g (v n) x).2.2
  have hθ n : ContMDiff I 𝓘(ℝ) ∞ (θ n) := scalarRowSmooth g (v n)
  have uθ : UniformOrder g.frame g.vol (m+1) θ :=
    uniformOrder_coefficient _ _ _ (contMDiff_const (c := gaugePart)) (fun n => field_smooth g _) h
  have uexp := uniformOrder_circlePhase g m hθ uθ
  have hphase n := circlePhase_smooth.contMDiff.comp (hθ n)
  let R := reactionCoeff P Q
  let U := fun n => angleSource g hu b P Q (v n)
  have hU n := angleSource_smooth g hu b hP hQ (v n)
  have hR := reactionCoeff_smooth hP hQ
  have ur : UniformOrder g.frame g.vol m (fun n x => R x (circlePhase (θ n x))) :=
    uniformOrder_coefficient _ _ m hR hphase uexp
  have u : UniformOrder g.frame g.vol m U := uniformOrder_add _ _ m (fun _ => baseSource_smooth g hu b hP)
    (fun n => hR.clm_apply (hphase n)) (uniformOrder_fixed _ _ m _) ur
  let L : ℝ →L[ℝ] Variation := (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (Spinor × ℝ)).comp
    (ContinuousLinearMap.inr ℝ Spinor ℝ)
  exact uniformOrder_coefficient _ _ m (contMDiff_const (c := L)) hU u

/-- From k+1 spectral derivatives of the angle obtain k of the scalar source,
by approximating the angle with its finite spectral sums. -/
theorem gauge_source_power (res : DiscreteSpectral.Resolution A) (m : ℕ) (b : Domain g)
    {P Q : C(M,Spinor)} (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P) (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q)
    (w : scalarGraph g hu) (hx : SpectralApproximation.HasPower res (m+1) (GraphHilbert.inclusion A w.val)) :
    SpectralApproximation.HasPower res m
      (gaugePoissonSource g hu b P (ContinuousMap.toLp ⊤ g.vol ℝ Q) w) := by
  let x := GraphHilbert.inclusion A w.val
  let T := SpectralApproximation.trunc res x
  let S := fun n => sourceTest g hu b hP hQ (T n)
  have huT := trunc_uniformOrder g hu res hx
  obtain ⟨C,hC⟩ := bounded_power_of_order g hu m S (sourceTest_order g hu m b hP hQ T huT)
  apply SpectralApproximation.of_approx res (v := S) _ (operator_symmetric g hu 0 0) hC
  have hT : Tendsto (fun n => smoothAsLp g (T n)) atTop (𝓝 (physicalEquiv g x)) := by
    simpa only [Function.comp_def,physicalEquiv_coe,T] using
      ((physicalEquiv g).continuous.tendsto x).comp (SpectralApproximation.trunc_tendsto res x)
  have hs := ((sourceMap_continuous g hu b P Q).tendsto (physicalEquiv g x)).comp hT
  change Tendsto (fun n => (S n : L2 g)) atTop (𝓝 (sourceMap g hu b P Q (physicalEquiv g x)))
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  exact (sourceTest_measured g hu b (T n) hP hQ).symm

/-- The scalar minimizer has a smooth representative when the original
connection and both spinors are smooth. -/
theorem smooth_minimizing_angle (b : Domain g) {P Q : C(M,Spinor)}
    (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P) (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) {w : scalarGraph g hu}
    (hmin : ∀ y : scalarGraph g hu,
      ‖scalarAction g hu w + smoothAsLp g b‖^2 +
        ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) (ContinuousMap.toLp ⊤ g.vol ℝ Q)
          (scalarValue g hu w)‖^2 ≤
      ‖scalarAction g hu y + smoothAsLp g b‖^2 +
        ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) (ContinuousMap.toLp ⊤ g.vol ℝ Q)
          (scalarValue g hu y)‖^2) :
    ∃ (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ), w = scalarTest g hu hθ := by
  obtain ⟨res⟩ := hessian_resolution_of_weak_eigen g hu 0 0 (fun e W h => weakEigen_smooth_rep g 0 u 0 e hu h)
  let x := GraphHilbert.inclusion A w.val
  have hp : ∀ m, SpectralApproximation.HasPower res (m+1) x := by
    intro m
    induction m with
    | zero => exact SpectralApproximation.power_le res (by decide : 1 ≤ 2) (gauge_minimizer_order_two g hu res b P _ hmin)
    | succ m ih =>
      exact scalar_poisson_power g hu res (weak_gauge_poisson g hu b P _ hmin)
        (gauge_source_power g hu res m b hP hQ w ih)
  obtain ⟨d,hd⟩ := smooth_rep_of_all_powers g hu res (x := x) (fun m => by
    cases m with
    | zero => exact SpectralApproximation.zero_power res x
    | succ m => exact hp m)
  refine ⟨_,scalarRowSmooth g d,Subtype.ext ?_⟩
  apply GraphHilbert.inclusion_injective A (operator_symmetric g hu 0 0)
  apply (physicalEquiv g).injective
  change scalarValue g hu w = scalarValue g hu (scalarTest g hu (scalarRowSmooth g d))
  have hw : scalarValue g hu w = smoothAsLp g d := by
    change physicalEquiv g x = _
    rw [← hd,physicalEquiv_coe]
  apply Lp.ext
  filter_upwards [scalarValue_ae g hu w,scalarTest_value g hu (scalarRowSmooth g d),
    show ⇑(scalarValue g hu w) =ᵐ[g.vol] (fun z => fiberEquiv (field g d z)) by
      rw [hw]; exact smoothAsLp_ae g d] with z h₁ h₂ h₃
  rw [h₁,h₃,ContinuousLinearEquiv.symm_apply_apply,h₂]

/-- The squared physical distance for a real Sobolev gauge acting on the
specified smooth connection displacement and spinor. -/
def gaugeEnergy (b : Domain g) (P Q : C(M,Spinor)) (w : scalarGraph g hu) : ℝ :=
  ‖scalarAction g hu w + smoothAsLp g b‖^2 +
    ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) (ContinuousMap.toLp ⊤ g.vol ℝ Q)
      (scalarValue g hu w)‖^2

/-- The attained minimum simultaneously satisfies a pointwise Coulomb equation
and the distance comparison with the identity gauge. -/
theorem exists_minimizing_angle [ConnectedSpace M] (b : Domain g) {P Q : C(M,Spinor)}
    (hP : ContMDiff I 𝓘(ℝ,Spinor) ∞ P) (hQ : ContMDiff I 𝓘(ℝ,Spinor) ∞ Q) :
    ∃ (θ : M → ℝ) (hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
      gaugeEnergy g hu b P Q (scalarTest g hu hθ) ≤
        gaugeEnergy g hu b P Q (scalarTest g hu (contMDiff_const (c := (0:ℝ)))) ∧
      ∀ x, (field g (A (A (scalarDomain g hθ) + b)) x).2.2 +
        realPair (Complex.I • P x) (circlePhase (θ x) • Q x - P x) = 0 := by
  obtain ⟨w,hmin⟩ := exists_weak_gauge_min g hu (smoothAsLp g b)
    (ContinuousMap.toLp 2 g.vol ℝ P) (ContinuousMap.toLp ⊤ g.vol ℝ Q)
  obtain ⟨θ,hθ,rfl⟩ := smooth_minimizing_angle g hu b hP hQ hmin
  let d := scalarDomain g hθ
  let S := sourceTest g hu b hP hQ d
  refine ⟨θ,hθ,hmin _,fun x => ?_⟩
  have hg := weak_gauge_poisson g hu b P (ContinuousMap.toLp ⊤ g.vol ℝ Q) hmin
  have he : scalarValue g hu (scalarTest g hu hθ) = smoothAsLp g d := graphField_test g hu d
  have hy : gaugePoissonSource g hu b P (ContinuousMap.toLp ⊤ g.vol ℝ Q) (scalarTest g hu hθ) = (S:L2 g) := by
    change sourceMap g hu b P Q (scalarValue g hu (scalarTest g hu hθ)) = _
    rw [he]
    exact (sourceTest_measured g hu b d hP hQ).symm
  have hd : A (A d) = S := by
    apply ext_inner_right ℝ
    intro k
    have h := hg k
    change inner ℝ (GraphHilbert.inclusion A (GraphHilbert.testGraph A d)) (A (A k) : L2 g) = _ at h
    rw [GraphHilbert.inclusion_testGraph,hy,Completion.inner_coe,Completion.inner_coe] at h
    rw [operator_symmetric g hu 0 0,operator_symmetric g hu 0 0 d]
    exact h
  change (field g (A (A d+b)) x).2.2 + _ = 0
  rw [map_add,map_add,hd]
  change angleSource g hu b P Q d x + (field g (A b) x).2.2 + _ = 0
  rw [angleSource_apply]
  change (-_ - realPair (Complex.I • P x) (circlePhase (θ x) • Q x - P x)) + _ + _ = 0
  ring

end Measured

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
