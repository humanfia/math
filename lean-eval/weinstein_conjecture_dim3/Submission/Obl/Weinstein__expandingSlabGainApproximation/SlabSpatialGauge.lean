-- Adapted from this LOT tree, o060/x0158 at 8e5139c, SlabSpatialGauge.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabNormalization

/-! # Static spatial normalization of the measured fields on an expanding slab -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedRampEstimate Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open ReferenceFlow PhysicalGain MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

theorem spatial_gauge (u : Cylinder I M) (h : OneForm I (M := M)) (ρ : ℝ → ℝ)
    {d : M → Row} {q : M → ℂ} (hd : ContMDiff I 𝓘(ℝ,Row) ∞ d) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = -(Complex.I*(d x j:ℂ))*q x)
    (curl : ∀ B : M → Row, ContMDiff I 𝓘(ℝ,Row) ∞ B →
      ∀ x, g.frame.curl (fun y => B y + d y) x = g.frame.curl B x) :
    ∃ v : Cylinder I M, v.B = (fun z => u.B z+d z.2) ∧
      (∀ z, realPair (v.Φ z) (v.Φ z) = realPair (u.Φ z) (u.Φ z)) ∧
      v.kinetic = u.kinetic ∧ defect g h ρ v = defect g h ρ u ∧ v.gain g ρ = u.gain g ρ := by
  let v : Cylinder I M := ⟨fun z => u.B z+d z.2,fun z => q z.2 • u.Φ z,u.smoothB.add (hd.comp contMDiff_snd),
    ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp
      (hq.comp contMDiff_snd)).clm_apply u.smoothΦ⟩
  have dv (z : ℝ × M) (j : Fin 3) : v.velocity z j = u.velocity z j := by
    change deriv (fun s => u.B (s,z.2) j+d z.2 j) z.1 = _
    exact deriv_add_const (d z.2 j)
  have cv (z : ℝ × M) : v.curl g z = u.curl g z :=
    curl _ (u.smoothB.comp (contMDiff_const.prodMk contMDiff_id)) z.2
  have ds (z : ℝ × M) : v.spinVelocity z = q z.2 • u.spinVelocity z :=
    ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor) (q z.2)).hasFDerivAt.comp_hasDerivAt z.1
      (TimePath.hasDerivAt_slice u.smoothΦ z.1 z.2)).deriv
  have q1 (x : M) : ‖q x‖ = 1 := by
    have hn := congrArg norm (unit x)
    rw [norm_mul,norm_star,norm_one] at hn
    nlinarith only [hn,norm_nonneg (q x)]
  have err (z : ℝ × M) : spinError g v z = q z.2 • spinError g u z := by
    have phase := dirac_phase (s := fun y => u.Φ (z.1,y)) g.frame d (fun y => u.B (z.1,y)) hq
      (u.smoothΦ.comp (contMDiff_const.prodMk contMDiff_id)) dq z.2
    change v.spinVelocity z + g.frame.dirac (fun y j => u.B (z.1,y) j+d y j)
      (fun y => q y • u.Φ (z.1,y)) z.2 = _
    rw [ds,phase,← smul_add]
    rfl
  have mag (z : ℝ × M) (j : Fin 3) : magnetic g h ρ v z j = magnetic g h ρ u z j := by
    simp only [magnetic,dv,cv]
    rw [show v.Φ z = q z.2 • u.Φ z from rfl,moment_unit_phase (unit _)]
  refine ⟨v,rfl,fun z => realPair_unit_phase (unit z.2) _ _,?_,?_,?_⟩
  · funext z
    simp only [Cylinder.kinetic,dv,ds,realPair_unit_phase (unit _)]
  · funext z
    simp only [defect,mag,err,norm_smul,q1,one_mul]
  · simp only [Cylinder.gain,dv,cv]

theorem motion {h : OneForm I (M := M)} {ρ : ℝ → ℝ} {u : Cylinder I M} {T K ε : ℝ}
    (obs : Observed g h ρ u K ε T) {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) :
    dist (row g u.smoothB.continuous t) (row g u.smoothB.continuous s)^2 ≤ |t-s| * K := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm (row g u.smoothB.continuous s),abs_sub_comm s t] using this ht hs (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  refine (KineticCompact.dist_sq (deriv_row g u.smoothB) (row g _).continuous hst).trans
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hst))
  refine (intervalIntegral.integral_mono_on hst (((row g _).continuous.norm.pow 2).intervalIntegrable ..)
    ((density_cont g (kinetic_cont u)).intervalIntegrable ..) fun r _ => ?_).trans
    ((restrict_integral g hs.1 hst ht.2 (kinetic_cont u) (kinetic_nonneg u)).trans obs.kinetic)
  change ‖row g (smooth_velocity u.smoothB).continuous r‖^2 ≤ density g u.kinetic r
  rw [norm_row_sq]
  apply integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (slice_integrable g (kinetic_cont u) r)
  filter_upwards with y
  apply le_add_of_nonneg_right
  rw [realPair_self_eq_sq_norms]
  positivity

variable [ConnectedSpace M] [I.Boundaryless] [Fact (Module.finrank ℝ E = 3)]

/-- The connection is uniformly bounded on each smaller slab after one
spatial gauge, with the spinor bound, integrated observations and gain preserved. -/
theorem normalized (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ (u : Cylinder I M) {T ε : ℝ}, 1 ≤ T → ε ≤ 1 →
      (∀ z, realPair (u.Φ z) (u.Φ z) ≤ K) → Observed g h ρ u K ε T →
      ∃ v : Cylinder I M, (∀ z, realPair (v.Φ z) (v.Φ z) ≤ K) ∧ Observed g h ρ v K ε T ∧
        v.gain g ρ = u.gain g ρ ∧
        ∀ t ∈ Icc (-T) T, ‖row g v.smoothB.continuous t‖ ≤ C+Real.sqrt ((|t|+1)*K) := by
  obtain ⟨R,hR,slice⟩ := curvature_slice g h cρ K
  obtain ⟨D,_,normalize⟩ := ReferenceFlow.SpatialGauge.normalize g R hR
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro u T ε hT hε cap obs
  obtain ⟨s,hs,hcurv⟩ := slice u hε hT obs
  obtain ⟨d,q,hd,hq,unit,dp,cu,_,base⟩ := normalize _ (u.smoothB.comp (contMDiff_const.prodMk contMDiff_id)) hcurv
  obtain ⟨v,B,Φ,kin,de,gain⟩ := spatial_gauge g u h ρ hd hq unit dp cu
  have caps (z) := (Φ z).le.trans (cap z)
  have obs' : Observed g h ρ v K ε T := ⟨fun t _ y => caps _,
    by simpa only [kin] using obs.kinetic,by simpa only [de] using obs.errors⟩
  refine ⟨v,caps,obs',gain,fun t ht => ?_⟩
  have anchor : ‖row g v.smoothB.continuous s‖ ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_row_sq]
    simpa only [B] using! base
  have hs' : s ∈ Icc (-T) T := ⟨by linarith [hs.1],hs.2.trans hT⟩
  have step := motion g obs' hs' ht
  have gap : |t-s| ≤ |t|+1 := by
    have := abs_sub t s
    rw [abs_of_nonneg hs.1] at this
    linarith only [this,hs.2]
  have dst := Real.le_sqrt_of_sq_le (step.trans (mul_le_mul_of_nonneg_right gap hK))
  have tri := dist_triangle (row g v.smoothB.continuous t) (row g v.smoothB.continuous s) 0
  simp only [dist_zero_right] at tri
  linarith only [tri,dst,anchor]

end Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation
