-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SetwiseRim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarRim
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarSplice
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleClock

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Function LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

private theorem rectangle_in_ball_axial {x : R3} (member : x ∈ modelRectangle) (small : ‖x‖ ≤ 1) :
    x ∈ closedAxis := by
  have bd (i : Fin 3) : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans small
  refine ⟨mem_closedBall_zero_iff.mpr small,axial_mem.mpr ⟨?_,member.1⟩⟩
  rcases member.2 with ⟨left | right,hy⟩ | ⟨hx,hy⟩
  · exact left
  · have h := bd 0
    rw [right] at h
    norm_num at h
  · have h := abs_le.mp (bd 1)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 4)).mp hy with e | e <;> linarith [h.1,h.2]

/-- A setwise unknot chart of the entire physical rim, with its two prescribed
germs, gives a marked diameter. No clock on the original unknot chart is
assumed. The lower measured arc and the straight polar connectors supply it. -/
theorem marked_rectangle_of_setwise_rim (h Q : R3 ≃ₜ R3) {a r b : ℝ}
    (ha : 0 < a) (ar : a < r) (rb : r ≤ b) (f : ℝ → R3) (cf : Continuous f)
    (ij : InjOn f (Icc 0 1)) (poly : TraceFormulasOn f (Icc 0 1))
    (fl : f 0 = h (axialPoint (-a))) (fr : f 1 = h (axialPoint a))
    (apart : Disjoint (f '' Icc 0 1) ((h ∘ axialPoint) '' {t | |t| ∈ Ioc a r}))
    (ends : TraceFormulasOn (h ∘ axialPoint) {t | |t| ∈ Icc a r}) {B : Set R3}
    (inner : ∀ y ∈ f '' Icc 0 1, ‖h.symm y‖ < r) (outer : ∀ y ∈ B, r < ‖h.symm y‖)
    (rim : Q '' modelRectangle = polarRim h a b (f '' Icc 0 1) B)
    (left : ⇑Q =ᶠ[𝓝 (axialPoint (-1))] fun x => h (r • x))
    (right : ⇑Q =ᶠ[𝓝 (axialPoint 1)] fun x => h (r • x)) : Nonempty (MarkedRectangleAt h r) := by
  classical
  let k := h ∘ axialPoint
  let γ (t : ℝ) := polarSplice k f a (r*t)
  have hr := ha.trans ar
  have ca : Continuous axialPoint := by change Continuous fun t : ℝ => WithLp.toLp 2 ![0,t,0]; fun_prop
  have ck : Continuous k := h.continuous.comp ca
  have cγ : Continuous γ := (continuous_polarSplice (k := k) ha ck cf fl fr).comp (continuous_const.mul continuous_id)
  have scaled {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : r*t ∈ Icc (-r) r := by
    constructor <;> nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ht.2),mul_nonneg hr.le (sub_nonneg.mpr ht.1)]
  have ik : Injective k := h.injective.comp (fun _ _ eq => congrArg (fun z : R3 => z 1) eq)
  have iγ : InjOn γ (Icc (-1:ℝ) 1) := fun _ ht _ hs eq => mul_left_cancel₀ hr.ne'
    (polarSplice_injOn ha ik ij apart (scaled ht) (scaled hs) eq)
  have mapped : MapsTo Q modelRectangle (polarRim h a b (f '' Icc 0 1) B) := fun _ hx => rim ▸ mem_image_of_mem _ hx
  have leftVal : Q (axialPoint (-1)) = h (axialPoint (-r)) := by
    simpa only [axial_smul,mul_neg_one] using left.self_of_nhds
  have rightVal : Q (axialPoint 1) = h (axialPoint r) := by
    simpa only [axial_smul,mul_one] using right.self_of_nhds
  have sides := rectangle_crossing_sides (fun x => ‖h.symm (Q x)‖) (h.symm.continuous.comp Q.continuous).norm hr
    (by filter_upwards [right] with x eq; rw [eq,h.symm_apply_apply,norm_smul,Real.norm_of_nonneg hr.le])
    (polarRim_chart_crossings h Q hr ar.le rb inner outer mapped leftVal rightVal)
  have into : MapsTo γ (Icc (-1:ℝ) 1) (Q '' closedAxis) := by
    intro t ht
    have val : γ t ∈ f '' Icc 0 1 ∪ k '' {s | |s| ∈ Icc a r} :=
      polarSplice_image (k := k) ha ar.le fl fr ▸ mem_image_of_mem _ (scaled ht)
    have data : γ t ∈ polarRim h a b (f '' Icc 0 1) B ∧ ‖h.symm (γ t)‖ ≤ r := by
      rcases val with low | ⟨s,hs,eq⟩
      · exact ⟨Or.inl (Or.inl low),(inner _ low).le⟩
      · refine ⟨Or.inr ⟨s,⟨hs.1,hs.2.trans rb⟩,eq⟩,?_⟩
        rw [← eq]; change ‖h.symm (h (axialPoint s))‖ ≤ r
        rw [h.symm_apply_apply,axial_norm]
        exact hs.2
    obtain ⟨x,hx,eq⟩ := (rim.symm ▸ data.1 : γ t ∈ Q '' modelRectangle)
    refine ⟨x,rectangle_in_ball_axial hx (le_of_not_gt fun large => ?_),eq⟩
    exact (sides.2 _ hx large).not_ge (eq.symm ▸ data.2)
  have near {t : ℝ} (one : |t| = 1) (germ : ⇑Q =ᶠ[𝓝 (axialPoint t)] fun x => h (r • x)) :
      γ =ᶠ[𝓝 t] fun s => Q (axialPoint s) := by
    have lt : a < |r*t| := by rwa [abs_mul,abs_of_pos hr,one,mul_one]
    have con : Continuous (fun s : ℝ => |r*s|) := (continuous_const.mul continuous_id).abs
    filter_upwards [ca.continuousAt.preimage_mem_nhds germ,con.continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds lt)] with s eq big
    change polarSplice k f a (r*s) = Q (axialPoint s)
    change Q (axialPoint s) = h (r • axialPoint s) at eq
    change a < |r*s| at big
    rw [polarSplice_eq_connector (k := k) (f := f) (t := r*s) ha fl fr big.le,eq,axial_smul]
    rfl
  obtain ⟨E,eInto,el,er,clock⟩ := replace_rectangle_clock Q γ cγ iγ into (near (by norm_num) left) (near (by norm_num) right)
  apply marked_rectangle_of_polarRim h E hr ar.le rb inner outer (fun x hx => rim ▸ eInto hx)
    (el.trans left) (er.trans right)
  let scale : ℝ →ᵃ[ℝ] ℝ := r • AffineMap.id ℝ ℝ
  obtain ⟨F,hF⟩ := polarSplice_formulas ha poly ends
  refine ⟨F.image (fun L => L.comp scale),fun t ht => ?_⟩
  obtain ⟨L,hL,eq⟩ := hF (r*t) (scaled ht)
  exact ⟨_,Finset.mem_image_of_mem _ hL,(clock ht).trans eq⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
