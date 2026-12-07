-- Adapted from this LOT tree, o070/x0183 at fb27250, ForcedAction.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, ForcedAction.lean.
-- Adapted from this LOT tree, o060/x0156 at b60acfb, ForcedAction.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.IntervalAction
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticGauge
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabRows
import Submission.Lib.CoulombTrialData

/-! # Recovering a forced comparison from a smooth covariant limit and its collar budgets -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open Set MeasureTheory Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def contactPower (ρ : ℝ → ℝ) (B : ℝ × M → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  deriv ρ t / 2 * ∫ x, ∑ j, g.frame.components a x j * g.frame.curl (fun y => B (t,y)) x j ∂g.vol

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem continuous_contact_density {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) :
    Continuous (fun z : ℝ × M => ∑ j, g.frame.components a z.2 j *
      g.frame.curl (fun y => B (z.1,y)) z.2 j) :=
  continuous_finsetSum _ fun j _ =>
    ((contMDiff_oneForm_apply a (g.frame.vec j)).continuous.comp continuous_snd).mul
      ((contMDiff_pi_module_iff.mp (TimePath.smooth_curl g.frame hB) j).continuous)

omit [I.Boundaryless] in
theorem continuous_contactPower {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) : Continuous (contactPower g ρ B) :=
  ((hρ.continuous_deriv (by simp)).div_const 2).mul
    (SlabApproximation.density_cont g (continuous_contact_density g hB))

omit [CompactSpace M] [BorelSpace M] [T2Space M] in
theorem power_gauged (ρ : ℝ → ℝ) (Q : Lorenz.Angle I M) (u : Cylinder I M) (t : ℝ) :
    contactPower g ρ (fun z => (Extended.gauged g Q u z).1) t = contactPower g ρ u.B t := by
  unfold contactPower
  congr 1
  apply integral_congr_ae (.of_forall fun x => ?_)
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (g.frame.components a x j * ·) (Q.curl_translate g.frame u.smoothB t x j)

omit [I.Boundaryless] in
private theorem rate_density (ρ : ℝ → ℝ) (u : Cylinder I M) (t : ℝ) :
    contactPower g ρ u.B t - SlabApproximation.density g u.kinetic t =
    ∫ x, -(∑ j, (u.velocity (t,x) j)^2) - realPair (u.spinVelocity (t,x)) (u.spinVelocity (t,x)) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * u.curl g (t,x) j ∂g.vol := by
  let b := deriv ρ t/2
  let c₀ := fun x : M => ∑ j, g.frame.components a x j * u.curl g (t,x) j
  let k₀ := fun x : M => u.kinetic (t,x)
  have hc : Integrable (fun x => b*c₀ x) g.vol :=
    (SlabApproximation.slice_integrable g (continuous_contact_density g u.smoothB) t).const_mul b
  have hk : Integrable k₀ g.vol := SlabApproximation.slice_integrable g (SlabApproximation.kinetic_cont u) t
  change b*(∫ x, c₀ x ∂g.vol) - (∫ x, k₀ x ∂g.vol) = _
  rw [← integral_const_mul,← integral_sub hc hk]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change b*c₀ x - ((∑ j, (u.velocity (t,x) j)^2) + realPair (u.spinVelocity (t,x)) (u.spinVelocity (t,x))) =
    -(∑ j, (u.velocity (t,x) j)^2) - realPair (u.spinVelocity (t,x)) (u.spinVelocity (t,x)) + b*c₀ x
  ring

/-- A smooth based limit with bounded magnetic row and exact spinor row gives a
genuine temporal forced crossing as soon as its kinetic energy satisfies the
work bound across each pair of collars. -/
theorem forced_of_gauged_budget (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {W : ℝ × M → Variation} (hW : TimePath.Smooth I W) (δ l v : ℝ)
    (mag : ∀ t x j, |(Extended.residual g h ρ W (t,x)).1 j| ≤ δ)
    (spin : ∀ t x, (Extended.residual g h ρ W (t,x)).2.1 = 0)
    (budget : ∀ s ≤ 0, ∀ t ≥ 1, v-l +
      (∫ u in s..t, ‖KineticTests.path g (KineticTests.smooth_velocity g hW) u‖^2) ≤
        ∫ u in s..t, contactPower g ρ (fun z => (W z).1) u) :
    ForcedCrossing g h ρ δ l v := by
  obtain ⟨Q,cyl,eqn⟩ := KineticTests.temporal_representation g hW
  subst W
  let w := contactPower g ρ cyl.B
  let k := SlabApproximation.density g cyl.kinetic
  have cw : Continuous w := continuous_contactPower g hρ cyl.smoothB
  have ck : Continuous k := SlabApproximation.density_cont g (SlabApproximation.kinetic_cont cyl)
  have collars (s : ℝ) (hs : s ≤ 0) (t : ℝ) (ht : 1 ≤ t) : v-l ≤ ∫ u in s..t, w u - k u := by
    have b := budget s hs t ht
    simp only [KineticTests.gauged_kinetic,power_gauged] at b
    rw [intervalIntegral.integral_sub (cw.intervalIntegrable ..) (ck.intervalIntegrable ..)]
    exact le_sub_iff_add_le.mpr b
  obtain ⟨A,low,high,der⟩ := action_of_collar_integrals (fun u => w u-k u) (cw.sub ck) collars
  refine ⟨cyl.B,cyl.Φ,A,cyl.smoothB,cyl.smoothΦ,?_,?_,low,high,fun t => ⟨_,der t,(rate_density g ρ cyl t).le⟩⟩
  · intro t x j
    exact ((congrArg abs ((Extended.residual_gauged g Q cyl h ρ t x).1 j)).symm.le).trans (mag t x j)
  · intro t x
    exact norm_eq_zero.mp ((Extended.residual_gauged g Q cyl h ρ t x).2.1.symm.trans (by rw [spin,norm_zero]))

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
