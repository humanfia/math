-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/DonorRim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleGerms
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SpliceModel
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarRim

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Function LeanEval.KnotTheory BallPlaneFrame
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

/-- A setwise unknotting with one PL chart germ on the lower crosscut
realizes both original ambient pole germs at any intermediate collar radius. -/
theorem chart_polarRim_from_one_germ (h q : R3 ≃ₜ R3) {a r b : ℝ}
    (ha : 0 < a) (ar : a < r) (rb : r < b) (f : ℝ → R3) (cf : Continuous f)
    (fi : InjOn f (Icc 0 1)) (poly : TraceFormulasOn f (Icc 0 1))
    (fl : f 0 = h (axialPoint (-a))) (fr : f 1 = h (axialPoint a))
    (apart : Disjoint (f '' Icc 0 1) ((h ∘ axialPoint) '' {t | |t| ∈ Ioc a b}))
    (ends : TraceFormulasOn (h ∘ axialPoint) {t | |t| ∈ Icc a b}) {B : Set R3}
    (rim : q '' modelRectangle = polarRim h a b (f '' Icc 0 1) B)
    (donor : ∃ y ∈ f '' Icc 0 1, PLAt q (q.symm y))
    (pl : PLAt h (axialPoint (-r))) (pr : PLAt h (axialPoint r)) :
    ∃ Q : R3 ≃ₜ R3, Q '' modelRectangle = q '' modelRectangle ∧
      (⇑Q =ᶠ[𝓝 (axialPoint (-1))] fun x => h (r • x)) ∧
      (⇑Q =ᶠ[𝓝 (axialPoint 1)] fun x => h (r • x)) := by
  let k := h ∘ axialPoint
  let γ := polarSplice k f a
  have hr := ha.trans ar
  let c := min b (2*r)
  have rc : r < c := lt_min rb (by linarith)
  have cp := hr.trans rc
  have cb : c ≤ b := min_le_left .. 
  let d := c/r
  have rd : 1 < d := (one_lt_div hr).mpr rc
  have d₂ : d ≤ 2 := (div_le_iff₀ hr).mpr (min_le_right ..)
  have mulD : r*d = c := by dsimp [d]; field_simp
  have scaled {s : ℝ} (hs : s ∈ Icc (-d) d) : r*s ∈ Icc (-c) c := by
    rw [← mulD,← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left hs.1 hr.le,mul_le_mul_of_nonneg_left hs.2 hr.le⟩
  have ca : Continuous axialPoint := by change Continuous fun t : ℝ => WithLp.toLp 2 ![0,t,0]; fun_prop
  have iK : Injective k := h.injective.comp (fun _ _ eq => congrArg (fun x : R3 => x 1) eq)
  have γc : Continuous γ := continuous_polarSplice (k := k) ha (h.continuous.comp ca) cf fl fr
  have γi : InjOn γ (Icc (-c) c) := (polarSplice_injOn ha iK fi apart).mono (Icc_subset_Icc (neg_le_neg cb) cb)
  obtain ⟨F,forms⟩ := polarSplice_formulas ha poly ends
  have γf : TraceFormulasOn γ (Icc (-c) c) := ⟨F,fun t ht => forms t (Icc_subset_Icc (neg_le_neg cb) cb ht)⟩
  obtain ⟨P,cP,vals⟩ := realize_axial_interval γ (by linarith : -c < c) γc γi γf
  let D := (LinearEquiv.smulOfNeZero ℝ R3 r hr.ne').toAffineEquiv
  let e := affineAmbient D
  let M := e.trans P
  have de : AffineCharts e := ⟨Formulas.affine D.toAffineMap,Formulas.affine D.symm.toAffineMap⟩
  have along (t : ℝ) : e (axialPoint t) = axialPoint (r*t) := axial_smul .. 
  have clock (t : ℝ) (ht : t ∈ Icc (-d) d) : M (axialPoint t) = γ (r*t) := by
    change P (e (axialPoint t)) = _
    rw [along,vals _ (scaled ht)]
  have maps (s : ℝ) (hs : s ∈ Icc (-d) d) : M (axialPoint s) ∈ q '' modelRectangle := by
    rw [rim,clock s hs]
    have ax := polarSplice_image (k := k) ha (ar.trans rc).le fl fr
    have mem : γ (r*s) ∈ f '' Icc 0 1 ∪ k '' {t | |t| ∈ Icc a c} :=
      ax ▸ mem_image_of_mem γ (scaled hs)
    rcases mem with l | ⟨u,hu,eu⟩
    · exact Or.inl (Or.inl l)
    · exact Or.inr ⟨u,⟨hu.1,hu.2.trans cb⟩,eu⟩
  obtain ⟨y,hy,good⟩ := donor
  have yγ : y ∈ γ '' Icc (-a) a := by
    rw [polarSplice_image (k := k) ha le_rfl fl fr]
    exact Or.inl hy
  obtain ⟨u,hu,eu⟩ := yγ
  let t := u/r
  have mark : t ∈ Icc (-1:ℝ) 1 := abs_le.mp (show |u/r| ≤ 1 by
    rw [abs_div,abs_of_pos hr,div_le_one hr]; exact (abs_le.mpr hu).trans ar.le)
  have wider : Icc (-1:ℝ) 1 ⊆ Icc (-d) d := Icc_subset_Icc (neg_le_neg rd.le) rd.le
  have val : M (axialPoint t) = y := (clock t (wider mark)).trans (by
    dsimp [t]; rw [show r*(u/r) = u by field_simp]; exact eu)
  have regular (s : ℝ) (old : PLAt h (axialPoint (r*s))) : PLAt (e.trans h) (axialPoint s) := by
    have outer : HasAffineFormulasAt h (e (axialPoint s)) := (along s).symm ▸ old
    exact outer.comp (affine_PLAt D _) e.continuous.continuousAt
  have near {s : ℝ} (one : |s| = 1) : ∀ᶠ z in 𝓝 s, M (axialPoint z) = (e.trans h) (axialPoint z) := by
    have ht : s ∈ Ioo (-d) d := abs_lt.mp (one ▸ rd)
    have lt : a < |r*s| := by rwa [abs_mul,abs_of_pos hr,one,mul_one]
    have cn : Continuous (fun z : ℝ => |r*z|) := (continuous_const.mul continuous_id).abs
    filter_upwards [Icc_mem_nhds ht.1 ht.2,cn.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds lt)] with z hz hit
    have hlarge : a ≤ |r*z| := le_of_lt (show a < |r*z| from hit)
    change M (axialPoint z) = h (e (axialPoint z))
    rw [clock z hz,along]
    exact polarSplice_eq_connector (k := k) (f := f) ha fl fr hlarge
  obtain ⟨Q,im,_,ql,qr⟩ := marked_rectangle_chart_of_donor q M (e.trans h) (de.trans cP)
    (by linarith : -5 ≤ -d) (by linarith : -d < -1) rd (by linarith : d ≤ 3) mark maps
    (val.symm ▸ good) (regular _ (by simpa only [mul_neg_one] using pl))
    (regular _ (by simpa only [mul_one] using pr)) (near (by norm_num)) (near (by norm_num))
  exact ⟨Q,im,ql,qr⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
