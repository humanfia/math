import Submission.Obl.Clifford__gaussianDriveStep.Reconstruct
import Submission.Obl.Clifford__prescribedLocalStep

/-! Keep the full smoothness bounds of the normalized increments from
Gaussian continuation. Interpolate after division by the signed coordinate. -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Lib.CliffordStrip (Signed Regular strip)
open Submission.Lib.CliffordAngularProfile (change total change_angular change_domain)
open Submission.Lib.CliffordCenterDrive (normSq operator)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordImplicit (e)
open Submission.Obl.Clifford__prescribedLocalStep
open Submission.Obl.Clifford__angularPerturbation (small_derivative)
open Submission.Obl.Clifford__triangleFirstBound
  (Bounds graph_bounds Reciprocal forcing forcing_bounds forcing_even reflectQ)
open Submission.Obl.Clifford__triangleScaleInterpolation (node)
open Submission.Obl.Clifford__roundDescent.Borel
  (spatialCutoff spatialCutoff_contDiff spatialCutoff_eventually_one spatialCutoff_zero)
open Submission.Obl.Clifford__stripDrivenStep.Trace (Box interpolate)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveStep

variable {G f A : Shape} {t : ℝ} {m : Triple → ℝ}

/-- Use the interior, collar, and continuation theorems of prescribedLocalStep
up to its compactness passage, before restricting the number of derivatives. -/
theorem ambient_sequence {g : Shape} (hf : CliffordGraph.SmoothOdd f)
    (hg : CliffordGraph.Shape g) (he : CliffordGraph.Prescribed f t g)
    (hk : CliffordTransport.KernelTest f t g) :
    ∃ V : ℕ → CliffordProfile.Profile,
      (∀ i, CliffordReturn.Variation (V i)) ∧ CliffordGauge.JetBounds (range V) 0 ∧
      ∀ᶠ i in atTop, CliffordPrescribedPath.Forced f (t-e i)
        (CliffordGraph.profile g + e i • V i) := by
  let H := CliffordGraph.profile g
  have ha := CliffordGraph.admissible hg
  have ht := CliffordGraph.transverse hg
  have hs : CliffordPrescribedPath.Forced f t H := initial hg he
  have hcover := Submission.Clifford.prescribedCollar f t H hf ha ht hs
  have hc := (ForcedRim.rimLaws hf ha hs).mp hcover
  have hi := Interior.prescribedInterior f t H hf ha ht hs
  -- Choose the same tube for the interior bounds as for the collar.
  obtain ⟨δ,hu,hv,hw⟩ := (hi.and (hc.and (openness f t H hf ha ht hs))).exists
  obtain ⟨N,hN,hb,hopen⟩ :=
    ((eventually_ge_atTop 2).and ((hu.mp hv).and hw)).exists
  obtain ⟨d,hd,hclear⟩ := exclusion hf ha hs (detectsAtZero hf hg he hk) δ N hb
  apply passage f t H hf ha ht hs δ N hN hb d hd
  filter_upwards [hclear] with a hfree k had θ hθ hreach
  rcases hreach with ⟨W,hW,hpath⟩
  have hstep : a*d ∈ Icc 0 a :=
    ⟨mul_nonneg had.2.2.1.le hd.1.le,mul_le_of_le_one_right had.2.2.1.le hd.2⟩
  exact hopen k a had _ hstep θ hθ W hW hpath (hfree k had θ hθ W hW hpath)

/-- The normalized changes of angular height are smooth, odd and bounded
in every derivative on compact sets. -/
theorem angular_sequence (hf : Signed f) (hg : Regular G)
    (hs : ∀ w ∈ strip G, operator f t G w = 0)
    (hk : CliffordTransport.KernelTest (change f) t (change G)) :
    ∃ U : ℕ → Shape, (∀ i, Signed (U i)) ∧ Bounds U ∧
      ∀ᶠ i in atTop, ∀ y ∈ strip (G - e i • U i),
        operator f (t-e i) (G - e i • U i) y = 0 := by
  have h0 : CliffordGraph.SmoothOdd (change f) :=
    ⟨CliffordAngularProfile.smooth_change hf.smooth,CliffordAngularProfile.change_turn hf⟩
  obtain ⟨V,hv,hj,hsol⟩ := ambient_sequence h0 (CliffordAngularProfile.shape hg)
    ((prescribed_iff hg.smooth).mpr hs) hk
  obtain ⟨B,hb,ho,hb',hval⟩ :=
    Submission.Obl.Clifford__angularPerturbation.Representation.family hv hj
  obtain ⟨H,hH,hlim,hfix⟩ := CliffordImplicit.implicit_graph hg.toSigned hb ho hb'
  let U (i : ℕ) := B i ∘ CliffordImplicit.start (H i)
  have hB : Bounds B := Bounds.of_bound hb fun _ _ j => by
    obtain ⟨C,hC⟩ := hb' j
    exact ⟨C,fun i x _ => hC i x⟩
  have hU : Bounds U := hB.comp (graph_bounds
    (Bounds.of_uniform (fun i => (hH i).smooth) hg.smooth hlim))
  refine ⟨U,fun i => ⟨hU.smooth i,?_⟩,hU,?_⟩
  · intro r q
    simp only [U,Function.comp_apply,CliffordImplicit.start,(hH i).odd,ho]
  filter_upwards [hfix,hsol,small_derivative hb'] with i hi hi' hsmall
  have he (r y : ℝ) := (hi r y _).mp rfl
  rw [show G - e i • U i = H i from funext fun x => (he x.1 x.2).symm]
  exact (prescribed_iff (hH i).smooth).mp
    (transfer hg.smooth (hH i).smooth (hv i) (hb i) (hval i) hsmall he hi')

/-- The reciprocal is supported in the ball of radius two. A cutoff in
the extra coordinate permits interpolation on the whole space. -/
theorem interpolate_drive (h : Chart A G) (hm : Reciprocal A G m)
    {U : ℕ → Shape} (hu : ∀ i, Signed (U i)) (hb : Bounds U) :
    ∃ (F : ℝ × Triple → ℝ) (j : ℕ → ℕ), EvenDrive F ∧ Tendsto j atTop atTop ∧
      ∀ i x, F (node i,x) = forcing A (U (j i)) m x := by
  let W := fun i (x : Box) => spatialCutoff 1 x.1 * forcing A (U i) m x.2
  have hw : Bounds W := (Bounds.fixed ((spatialCutoff_contDiff 1).comp contDiff_fst)).mul
    ((forcing_bounds h.data hm hb).comp (Bounds.fixed contDiff_snd))
  have hcut (i) (x : Box) (hx : 3 ≤ |x.1|) : W i x = 0 :=
    mul_eq_zero_of_left (spatialCutoff_zero 1 (by norm_num; exact hx)) _
  have hout (i) (x : Box) (hx : 3 < ‖x‖) : W i x = 0 := by
    rw [Prod.norm_def,Real.norm_eq_abs,lt_max_iff] at hx
    rcases hx with hx|hx
    · exact hcut i x hx.le
    simp [W,forcing,hm.outside x.2 (by linarith)]
  obtain ⟨g,j,hg,hj,hg'⟩ := interpolate hw.smooth (hw.jets _ (isCompact_closedBall _ _)) hcut hout
  have hnode (i x) : g (node i,x) = forcing A (U (j i)) m x := by
    have h1 := (spatialCutoff_eventually_one 1 (x := (0:ℝ)) (by norm_num)).eq_of_nhds
    rw [hg']
    simp only [W,h1,one_mul]
  let F := fun x : Box => (g x + g (x.1,reflectQ x.2))/2
  have hs : ContDiff ℝ ∞ F := by unfold F reflectQ; fun_prop
  refine ⟨F,j,⟨hs,fun s r q d => by simp [F,reflectQ,add_comm]⟩,hj,?_⟩
  rintro i ⟨r,q,d⟩
  simp only [F,hnode,reflectQ,forcing_even h.data (hu _) hm]
  ring

end Submission.Obl.Clifford__gaussianDriveStep
