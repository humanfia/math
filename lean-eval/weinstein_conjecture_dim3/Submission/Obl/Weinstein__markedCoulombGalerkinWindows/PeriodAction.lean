-- Adapted from this LOT tree, o070/x0171 at deb4397, PeriodAction.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, PeriodAction.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, PeriodAction.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ActionDensity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty

/-! # Uniform action bounds in period gauges and on harmonic sublevels -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ActionConfinement

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves formTest contact_curl contactLinear)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_stokes framed_volume_finite)
open MeasureTheory SpectralBands HessianGradient UniformSpace
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A

omit [I.Boundaryless] in
/-- The contact test annihilates all harmonic forms in the measured metric. -/
theorem contact_harmonic (p : harmonicSpace g) : ⟪couplingTest g,harmonicDomain g p⟫ = 0 := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let P := harmonicPotential g p
  have closed (x : M) : g.frame.curl (g.frame.components P) x = 0 := by
    rw [show g.frame.components P = p.val from harmonic_components g p]
    exact ((mem_harmonic g _).mp p.property).2.1 x
  have zero : pairing g a (frameExterior g.frame P) = 0 := by
    unfold pairing
    simp_rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame P),closed]
    simp
  have eq := framed_stokes g (frameExterior_derivative g.frame P) (frameExterior_derivative g.frame a)
  have cf := contact_curl g P
  have hc : contactLinear g P = 0 := by linarith only [cf,eq,zero]
  rw [inner_eq,← hc]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [show g.frame.components P = p.val from harmonic_components g p]
  change fiberPair (g.frame.components a x,0,0) (p.val x,0,0) = _
  simp [fiberPair_apply,variationPair,realPair]

/-- The period action at a fixed time uses a smooth unitary gauge and the
corresponding translation of the connection. -/
def periodShift (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (v : Domain g) : Domain g := abelianPart g v - harmonicDomain g p + spinPhase g hq v

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
theorem periodShift_rows (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (v : Domain g) (x : M) : field g (periodShift g p hq v) x =
      ((field g v x).1-p.val x,q x • (field g v x).2.1,(field g v x).2.2) := by
  change (((field g v x).1-p.val x)+0,(0-0)+(q x • (field g v x).2.1),((field g v x).2.2-0)+0) = _
  simp

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
/-- Covariance of the full Dirac row with background connection h under
a static spatial period. -/
theorem period_dirac (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x) (v : Domain g) (x : M) :
    let w := periodShift g p hq v
    g.frame.dirac (fun y j => g.frame.components h y j + (field g w y).1 j)
      (fun y => (field g w y).2.1) x =
      q x • g.frame.dirac (fun y j => g.frame.components h y j + (field g v y).1 j)
        (fun y => (field g v y).2.1) x := by
  intro w
  have row (y : M) := periodShift_rows g p hq v y
  have spin (x : M) : (field g w x).2.1 = q x • (field g v x).2.1 := congrArg (fun z : Variation => z.2.1) (row x)
  have conn : (fun y j => g.frame.components h y j + (field g w y).1 j) =
      (fun y j => (g.frame.components h y j + (field g v y).1 j) + -(p.val y j)) := by
    funext y j
    rw [show (field g w y).1 = _ from congrArg Prod.fst (row y)]
    change g.frame.components h y j + ((field g v y).1 j - p.val y j) =
      (g.frame.components h y j + (field g v y).1 j) + -(p.val y j)
    ring
  simp_rw [conn,spin]
  exact dirac_phase (s := fun y => (field g v y).2.1) g.frame (fun y j => -(p.val y j))
      (fun y j => g.frame.components h y j + (field g v y).1 j) hq
      (spinPart.contDiff.contMDiff.comp (field_smooth g v)) (fun j y => by simpa using dq j y) x

/-- Off-shell period invariance includes the spinorial Dirac energy, even
when the trial is far from a critical point. -/
theorem period_action (s : ℝ) (p : harmonicSpace g) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x)
    (v : Domain g) (sp : ∀ x, (field g v x).2.2 = 0) :
    CoulombAction.action g h₀ 0 s (G (periodShift g p hq v)) = CoulombAction.action g h₀ 0 s (G v) := by
  let w := periodShift g p hq v
  have row (x : M) := periodShift_rows g p hq v x
  have sw (x : M) : (field g w x).2.2 = 0 := (congrArg (fun z : Variation => z.2.2) (row x)).trans (sp x)
  have form : formTest g w = formTest g v - harmonicDomain g p := by
    apply field_injective g
    funext x
    change ((field g w x).1,0,0) = ((field g v x).1-p.val x,0-0,0-0)
    rw [show (field g w x).1 = _ from congrArg Prod.fst (row x)]
    simp
  have hz := referenceHessian_harmonic g p
  have hy := referenceHessian_symmetric g (formTest g v) (harmonicDomain g p)
  rw [hz,inner_zero_right] at hy
  have spin (x : M) : (field g w x).2.1 = q x • (field g v x).2.1 := congrArg (fun z : Variation => z.2.1) (row x)
  have dir : diracTerm g h w = diracTerm g h v := by
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [period_dirac g h p hq dq v x,spin,realPair_unit_phase (unit x)]
  change CoulombAction.action g h₀ 0 s (G w) = _
  rw [smooth_action g h s w sw,smooth_action g h s v sp,dir,form,map_sub,hz,sub_zero,
    inner_sub_right,hy,sub_zero,inner_sub_right,contact_harmonic,sub_zero]

private theorem polynomial_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (J T : X →L[ℝ] Y)
    (B : X →L[ℝ] X →L[ℝ] Y) (F : ℝ →L[ℝ] Y) (L R : ℝ≥0) :
    ∃ C ≥ (0:ℝ), ∀ (s : ℝ) (x : X), |s| ≤ L → ‖x‖ ≤ R → |GalerkinAction.energy J T B (F s) x| ≤ C := by
  let total := (‖T‖*R/2 + ‖B‖*R*R/3 + ‖F‖*L)*(‖J‖*R)
  refine ⟨total,by dsimp only [total]; positivity,?_⟩
  intro s x hs hv
  have j : ‖J x‖ ≤ ‖J‖*R := (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg J))
  have t : ‖T x‖ ≤ ‖T‖*R := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg T))
  have b : ‖B x x‖ ≤ ‖B‖*R*R :=
    ((B x).le_opNorm x).trans (mul_le_mul ((B.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) hv (norm_nonneg _) (by positivity))
  have k : ‖F s‖ ≤ ‖F‖*L :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  have it := (abs_real_inner_le_norm (T x) (J x)).trans (mul_le_mul t j (norm_nonneg _) (by positivity))
  have ib := (abs_real_inner_le_norm (B x x) (J x)).trans (mul_le_mul b j (norm_nonneg _) (by positivity))
  have ik := (abs_real_inner_le_norm (F s) (J x)).trans (mul_le_mul k j (norm_nonneg _) (by positivity))
  change |(1/2:ℝ)*⟪T x,J x⟫+(1/3:ℝ)*⟪B x x,J x⟫+⟪F s,J x⟫| ≤ total
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_of_pos (by norm_num : (0:ℝ)<1/3)]
  dsimp only [total]
  linarith only [it,ib,ik]

/-- A graph radius in any period gauge bounds the original Coulomb action
uniformly over bounded coupling parameters. -/
theorem action_bound (L R : ℝ≥0) : ∃ C ≥ (0:ℝ), ∀ (s : ℝ) (p : harmonicSpace g)
    {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) →
    (∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x) →
    ∀ v : Domain g, (∀ x, (field g v x).2.2 = 0) → |s| ≤ L → ‖G (periodShift g p hq v)‖ ≤ R →
      |CoulombAction.action g h₀ 0 s (G v)| ≤ C := by
  obtain ⟨C,hC,bound⟩ := polynomial_bound (graphValue g h₀ 0 1) (graphAction g h₀ 0 1)
    (graphBilinear g h₀ 0 1 SpatialCubic.spatialFiber) (couplingColumn g) L R
  refine ⟨C,hC,fun s p q hq unit dq v sp hs hv => ?_⟩
  rw [← period_action g h s p hq unit dq v sp]
  exact bound s _ hs hv

/-- A common lower bound for the unpenalized action controls harmonic lift
on a sublevel for every penalty coefficient above a positive floor. -/
theorem lift_of_sublevel {Y : Type*} [NormedAddCommGroup Y] (y : Y)
    {base C V m μ : ℝ} (lower : -C ≤ base) (hm : 0 < m) (floor : m ≤ μ)
    (sublevel : base + μ * HarmonicPenalty.height y ≤ V) : ‖y‖ ≤ (V+C)/m := by
  apply (le_div_iff₀ hm).mpr
  have h := mul_le_mul floor (HarmonicPenalty.norm_le_height y) (norm_nonneg _) (hm.le.trans floor)
  linarith only [h,lower,sublevel]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ActionConfinement
