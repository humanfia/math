import Submission.Obl.Weinstein__irreducibleActionHalfArcs.WeakGauge
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SpectralApproximation

/-! # The scalar Poisson equation for a minimizing gauge -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient ContactSpinConnection MeasureTheory Set Filter UniformSpace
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

def scalarDomain {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : Domain g :=
  ofSmooth g (v := fun x => (0,0,φ x)) (contMDiff_const.prodMk_space (contMDiff_const.prodMk_space hφ))

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
theorem scalarRowSmooth (d : Domain g) : ContMDiff I 𝓘(ℝ) ∞ (fun x => (field g d x).2.2) :=
  gaugePart.contDiff.contMDiff.comp (field_smooth g d)

private theorem zero_row_square (d : Domain g) (h : ∀ x, (field g d x).2.2 = 0) (x : M) :
    (field g (A (A d)) x).2.2 = 0 := by
  let b := fun y => (field g d y).1
  have hb (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => b y j) :=
    (((ContinuousLinearMap.proj j).comp formPart : Variation →L[ℝ] ℝ).contDiff.contMDiff).comp (field_smooth g d)
  let P := oneFormOfComponents g.frame b hb
  have hc : g.frame.components P = b := components_oneFormOfComponents ..
  have h₁ : (fun y => (field g (A d) y).1) = g.frame.curl b := by
    funext y j
    rw [operator_field,hessian_at_zero]
    change g.frame.curl b y j - g.frame.deriv j (fun p => (field g d p).2.2) y = _
    rw [funext h]
    simp [Frame.deriv,mfderiv_const]
    exact sub_zero _
  rw [operator_field,hessian_at_zero]
  change g.frame.divergence (fun y => (field g (A d) y).1) x = 0
  rw [h₁,← hc]
  exact framed_divergence_curl_zero g P x

/-- Testing the scalar part of the square only sees the scalar part of the test.
This is the divergence-of-curl identity for the unperturbed operator. -/
theorem scalar_row_square (d : Domain g) (x : M) :
    (field g (A (A d)) x).2.2 = (field g (A (A (scalarDomain g (scalarRowSmooth g d)))) x).2.2 := by
  let e := scalarDomain g (scalarRowSmooth g d)
  have h (y : M) : (field g (d-e) y).2.2 = 0 := by
    change (field g d y).2.2 - (field g d y).2.2 = 0
    exact sub_self _
  have h₂ := zero_row_square g hu (d-e) h x
  simp only [map_sub] at h₂
  exact sub_eq_zero.mp h₂

private theorem scalar_inner (t : ℝ) (v : Variation) :
    inner ℝ (fiberEquiv (0,0,t)) (fiberEquiv v) = t*v.2.2 := by
  rw [physical_inner_pair]
  simp [variationPair,realPair]

/-- Weak action on a scalar test is the pairing of the value against the square
on any smooth test with the same scalar row. -/
theorem scalar_action_test_pair (w : scalarGraph g hu) (d : Domain g) :
    inner ℝ (scalarAction g hu w) (scalarAction g hu (scalarTest g hu (scalarRowSmooth g d))) =
      inner ℝ (GraphHilbert.inclusion A w.val) (A (A d) : L2 g) := by
  let e := scalarDomain g (scalarRowSmooth g d)
  change inner ℝ (physicalEquiv g (GraphHilbert.action A w.val))
    (physicalEquiv g (GraphHilbert.action A (GraphHilbert.testGraph A e))) = _
  rw [(physicalEquiv g).inner_map_map,GraphHilbert.action_testGraph,
    ← GraphHilbert.inclusion_testGraph A (A e),GraphHilbert.green A (operator_symmetric g hu 0 0),
    GraphHilbert.action_testGraph,inner_test_section,inner_test_section]
  apply integral_congr_ae
  filter_upwards [scalarValue_ae g hu w] with x hx
  change inner ℝ (scalarValue g hu w x) _ = inner ℝ (scalarValue g hu w x) _
  conv_lhs => rw [hx,scalar_inner]
  conv_rhs => rw [hx,scalar_inner]
  rw [scalar_row_square g hu d]

/-- Insert a scalar source into the Euclidean field metric. -/
def scalarFiber : ℝ →L[ℝ] Fiber :=
  fiberEquiv.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) (Spinor × ℝ)).comp
    (ContinuousLinearMap.inr ℝ Spinor ℝ))

omit [I.Boundaryless] in
private theorem scalar_source_pair (q : Lp ℝ 2 g.vol) (d : Domain g) :
    inner ℝ ((physicalEquiv g).symm (scalarFiber.compLpL 2 g.vol q)) (d : L2 g) =
      ∫ x, q x * (field g d x).2.2 ∂g.vol := by
  rw [inner_test_section,(physicalEquiv g).apply_symm_apply]
  apply integral_congr_ae
  filter_upwards [scalarFiber.coeFn_compLpL q] with x hx
  rw [hx]
  exact scalar_inner ..

omit [I.Boundaryless] in
private theorem connection_test_pair (b d : Domain g) :
    inner ℝ (smoothAsLp g b) (scalarAction g hu (scalarTest g hu (scalarRowSmooth g d))) =
      inner ℝ (scalarDomain g (scalarRowSmooth g (A b)) : L2 g) (d : L2 g) := by
  let e := scalarDomain g (scalarRowSmooth g d)
  rw [← physicalEquiv_coe]
  change inner ℝ (physicalEquiv g (b:L2 g))
    (physicalEquiv g (GraphHilbert.action A (GraphHilbert.testGraph A e))) = _
  rw [(physicalEquiv g).inner_map_map,GraphHilbert.action_testGraph,Completion.inner_coe,
    Completion.inner_coe,← operator_symmetric g hu 0 0 b e,inner_eq,inner_eq]
  apply integral_congr_ae
  filter_upwards with x
  change SpectralBands.fiberPair (field g (A b) x) (0,0,(field g d x).2.2) =
    SpectralBands.fiberPair (0,0,(field g (A b) x).2.2) (field g d x)
  simp [SpectralBands.fiberPair_apply,variationPair,realPair]

section Source
variable [IsFiniteMeasure g.vol]

private def spinI : Spinor →L[ℝ] Spinor := (Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ

/-- The spinor term in the gauge Euler equation is a scalar L² function. -/
def gaugeReaction (P : C(M,Spinor)) (Q : Lp Spinor ⊤ g.vol) (w : SectionL2 g) : Lp ℝ 2 g.vol :=
  spinPair.holderL g.vol ⊤ 2 2 (spinI.compLpL ⊤ g.vol (ContinuousMap.toLp ⊤ g.vol ℝ P))
    (gaugedSpin g.vol Q w - ContinuousMap.toLp 2 g.vol ℝ P)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem gaugeReaction_continuous (P : C(M,Spinor)) (Q : Lp Spinor ⊤ g.vol) :
    Continuous (gaugeReaction g P Q) := by
  have hR : Continuous (gaugedSpin g.vol Q) :=
    ((smulSpin.holderL g.vol 2 ⊤ 2).continuous.comp (phaseField_continuous _)).clm_apply continuous_const
  exact ((spinPair.holderL g.vol ⊤ 2 2) _).continuous.comp (hR.sub continuous_const)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
theorem gaugeReaction_ae (P : C(M,Spinor)) (Q : Lp Spinor ⊤ g.vol) (w : SectionL2 g) :
    ⇑(gaugeReaction g P Q w) =ᵐ[g.vol] fun x =>
      realPair (Complex.I • (ContinuousMap.toLp 2 g.vol ℝ P x))
        (gaugedSpin g.vol Q w x - ContinuousMap.toLp 2 g.vol ℝ P x) := by
  let v := ContinuousMap.toLp ⊤ g.vol ℝ P
  let p := ContinuousMap.toLp 2 g.vol ℝ P
  let R := gaugedSpin g.vol Q w
  filter_upwards [spinPair.coeFn_holder (r := 2) (spinI.compLpL ⊤ g.vol v) (R-p),
    spinI.coeFn_compLpL v,Lp.coeFn_sub R p,P.coeFn_toLp (p := ⊤) g.vol (𝕜 := ℝ),
    P.coeFn_toLp (p := 2) g.vol (𝕜 := ℝ)] with x h₁ h₂ h₃ h₄ h₅
  change spinPair.holderL g.vol ⊤ 2 2 (spinI.compLpL ⊤ g.vol v) (R-p) x = _
  refine h₁.trans ?_
  rw [h₂,h₃,Pi.sub_apply,spinPair_value]
  change realPair (Complex.I • v x) (R x-p x) = realPair (Complex.I • p x) (R x-p x)
  rw [show v x = p x from h₄.trans h₅.symm]

/-- The right hand side is the negative divergence of the initial connection
displacement minus the spinor reaction of the rotated field. -/
def gaugePoissonSource (b : Domain g) (P : C(M,Spinor)) (Q : Lp Spinor ⊤ g.vol)
    (w : scalarGraph g hu) : L2 g :=
  -(scalarDomain g (scalarRowSmooth g (A b)) : L2 g) -
    (physicalEquiv g).symm (scalarFiber.compLpL 2 g.vol (gaugeReaction g P Q (scalarValue g hu w)))

/-- The full distributional square equation follows from the phase variations. -/
theorem weak_gauge_poisson (b : Domain g) (P : C(M,Spinor)) (Q : Lp Spinor ⊤ g.vol)
    {w : scalarGraph g hu}
    (hmin : ∀ y : scalarGraph g hu,
      ‖scalarAction g hu w + smoothAsLp g b‖^2 +
        ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) Q (scalarValue g hu w)‖^2 ≤
      ‖scalarAction g hu y + smoothAsLp g b‖^2 +
        ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) Q (scalarValue g hu y)‖^2)
    (d : Domain g) :
    inner ℝ (GraphHilbert.inclusion A w.val) (A (A d) : L2 g) =
      inner ℝ (gaugePoissonSource g hu b P Q w) (d : L2 g) := by
  let φ := fun x => (field g d x).2.2
  have h := weak_gauge_euler g hu (smoothAsLp g b) (ContinuousMap.toLp 2 g.vol ℝ P) Q hmin (scalarRowSmooth g d)
  rw [inner_add_left,scalar_action_test_pair,connection_test_pair] at h
  rw [gaugePoissonSource,inner_sub_left,inner_neg_left,scalar_source_pair]
  have hr : (∫ x, gaugeReaction g P Q (scalarValue g hu w) x * φ x ∂g.vol) =
      ∫ x, φ x * realPair (Complex.I • (ContinuousMap.toLp 2 g.vol ℝ P x))
        (gaugedSpin g.vol Q (scalarValue g hu w) x - ContinuousMap.toLp 2 g.vol ℝ P x) ∂g.vol := by
    apply integral_congr_ae
    filter_upwards [gaugeReaction_ae g P Q (scalarValue g hu w)] with x hx
    rw [hx,mul_comm]
  dsimp only [φ] at hr
  linarith only [h,hr]

omit [T2Space M] [I.Boundaryless] [IsFiniteMeasure g.vol] in
/-- An L² right side controls two powers of the Hessian, with the same
gain at every order already known for the source. -/
theorem scalar_poisson_power (res : DiscreteSpectral.Resolution A) {x y : L2 g}
    (h : ∀ d : Domain g, inner ℝ x (A (A d) : L2 g) = inner ℝ y (d : L2 g))
    {k : ℕ} (hy : SpectralApproximation.HasPower res k y) :
    SpectralApproximation.HasPower res (k+2) x := by
  apply SpectralApproximation.two_more res _ hy
  intro i
  have hi := h (res.vector i)
  rw [res.eigen,map_smul,res.eigen,smul_smul,Completion.coe_smul,real_inner_smul_right] at hi
  simp only [res.basis.repr_apply_apply,← res.included i]
  change res.value i ^ 2 * inner ℝ (res.vector i : L2 g) x = inner ℝ (res.vector i : L2 g) y
  rw [real_inner_comm x,real_inner_comm y,pow_two]
  exact hi

/-- In particular the minimizing angle is in the domain of the squared
unperturbed Hessian. -/
theorem gauge_minimizer_order_two (res : DiscreteSpectral.Resolution A)
    (b : Domain g) (P : C(M,Spinor)) (Q : Lp Spinor ⊤ g.vol) {w : scalarGraph g hu}
    (hmin : ∀ y : scalarGraph g hu,
      ‖scalarAction g hu w + smoothAsLp g b‖^2 +
        ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) Q (scalarValue g hu w)‖^2 ≤
      ‖scalarAction g hu y + smoothAsLp g b‖^2 +
        ‖rotatedField g.vol (ContinuousMap.toLp 2 g.vol ℝ P) Q (scalarValue g hu y)‖^2) :
    SpectralApproximation.HasPower res 2 (GraphHilbert.inclusion A w.val) :=
  scalar_poisson_power g hu res (weak_gauge_poisson g hu b P Q hmin) (SpectralApproximation.zero_power res _)

end Source

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
