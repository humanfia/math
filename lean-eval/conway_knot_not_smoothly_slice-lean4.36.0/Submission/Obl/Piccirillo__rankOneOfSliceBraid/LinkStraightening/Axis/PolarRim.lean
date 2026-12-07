-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarRim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleCrossing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

/-- Two physical level arcs joined by the original axial polar intervals. -/
def polarRim (h : R3 ≃ₜ R3) (a b : ℝ) (A B : Set R3) : Set R3 :=
  A ∪ B ∪ (h ∘ axialPoint) '' {t | |t| ∈ Icc a b}

/-- For a true radius separating the two levels, the only sphere crossings
are the two points on the original pole connectors. -/
theorem polarRim_sphere (h : R3 ≃ₜ R3) {a r b : ℝ} (hr : 0 < r) (ar : a ≤ r) (rb : r ≤ b)
    {A B : Set R3} (inner : ∀ x ∈ A, ‖h.symm x‖ < r) (outer : ∀ x ∈ B, r < ‖h.symm x‖) :
    polarRim h a b A B ∩ {y | ‖h.symm y‖ = r} = {h (axialPoint (-r)),h (axialPoint r)} := by
  ext y
  constructor
  · rintro ⟨((ha | hb) | ⟨t,ht,rfl⟩),eq⟩
    · exact False.elim ((inner y ha).ne eq)
    · exact False.elim ((outer y hb).ne' eq)
    · change ‖h.symm (h (axialPoint t))‖ = r at eq
      rw [h.symm_apply_apply,axial_norm] at eq
      rcases (abs_eq hr.le).mp eq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  · have hit (t : ℝ) (eq : |t| = r) : h (axialPoint t) ∈ polarRim h a b A B ∩ {z | ‖h.symm z‖ = r} :=
      ⟨Or.inr ⟨t,(show |t| ∈ Icc a b by rw [eq]; exact ⟨ar,rb⟩),rfl⟩,by change ‖h.symm (h (axialPoint t))‖ = r; rwa [h.symm_apply_apply,axial_norm]⟩
    rintro (rfl | e)
    · exact hit _ (by rw [abs_neg,abs_of_pos hr])
    · exact e ▸ hit _ (abs_of_pos hr)

/-- Near each of the two marked points the physical rim has the full local
set germ of the original axis. -/
theorem polarRim_axial_germ (h : R3 ≃ₜ R3) {a r b t : ℝ} (ar : a < r) (rb : r < b)
    (mark : |t| = r) {A B : Set R3} (ca : IsClosed A) (cb : IsClosed B)
    (inner : ∀ x ∈ A, ‖h.symm x‖ < r) (outer : ∀ x ∈ B, r < ‖h.symm x‖) :
    ∀ᶠ y in 𝓝 (h (axialPoint t)), y ∈ polarRim h a b A B ↔ h.symm y ∈ range axialPoint := by
  have radius : ‖h.symm (h (axialPoint t))‖ = r := by rw [h.symm_apply_apply,axial_norm,mark]
  have away : h (axialPoint t) ∉ A ∪ B := by
    rintro (ha | hb)
    · exact (inner _ ha).ne radius
    · exact (outer _ hb).ne' radius
  have bb : ‖h.symm (h (axialPoint t))‖ ∈ Ioo a b := radius ▸ ⟨ar,rb⟩
  filter_upwards [(ca.union cb).isOpen_compl.mem_nhds away,
    h.symm.continuous.norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds bb)] with y off band
  constructor
  · rintro (old | ⟨s,hs,rfl⟩)
    · exact False.elim (off old)
    · exact ⟨s,(h.symm_apply_apply _).symm⟩
  · rintro ⟨s,eq⟩
    obtain ⟨lo,hi⟩ : |s| ∈ Ioo a b := by
      change ‖h.symm y‖ ∈ Ioo a b at band
      rwa [← eq,axial_norm] at band
    exact Or.inr ⟨s,⟨lo.le,hi.le⟩,h.toEquiv.eq_symm_apply.mp eq⟩

/-- A chart taking the two source marks to the center points of the
connectors has no further preimages of the dividing sphere on its rim. -/
theorem polarRim_chart_crossings (h Q : R3 ≃ₜ R3) {a r b : ℝ} (hr : 0 < r)
    (ar : a ≤ r) (rb : r ≤ b) {A B : Set R3} (inner : ∀ y ∈ A, ‖h.symm y‖ < r)
    (outer : ∀ y ∈ B, r < ‖h.symm y‖) (rim : MapsTo Q modelRectangle (polarRim h a b A B))
    (left : Q (axialPoint (-1)) = h (axialPoint (-r))) (right : Q (axialPoint 1) = h (axialPoint r)) :
    ∀ x ∈ modelRectangle, ‖h.symm (Q x)‖ = r → ‖x‖ = 1 := by
  intro x hx hit
  have eq := polarRim_sphere h hr ar rb inner outer
  have side : Q x ∈ ({h (axialPoint (-r)),h (axialPoint r)} : Set R3) := by
    rw [← eq]
    exact ⟨rim hx,hit⟩
  rcases side with e | e
  · rw [Q.injective (e.trans left.symm),axial_norm]; norm_num
  · rw [Q.injective (e.trans right.symm),axial_norm]; norm_num

/-- A parametrized ambient chart which maps the rectangle into the two
crosscuts and their polar connectors yields the inner-radius comparison. -/
theorem marked_rectangle_of_polarRim (h Q : R3 ≃ₜ R3) {a r b : ℝ} (hr : 0 < r)
    (ar : a ≤ r) (rb : r ≤ b) {A B : Set R3} (inner : ∀ y ∈ A, ‖h.symm y‖ < r)
    (outer : ∀ y ∈ B, r < ‖h.symm y‖) (rim : MapsTo Q modelRectangle (polarRim h a b A B))
    (left : ⇑Q =ᶠ[𝓝 (axialPoint (-1))] fun x => h (r • x))
    (right : ⇑Q =ᶠ[𝓝 (axialPoint 1)] fun x => h (r • x))
    (polygon : TraceFormulasOn (fun t : ℝ => Q (axialPoint t)) (Icc (-1) 1)) :
    Nonempty (MarkedRectangleAt h r) := by
  have l : Q (axialPoint (-1)) = h (axialPoint (-r)) := by
    simpa only [axial_smul,mul_neg_one] using left.self_of_nhds
  have p : Q (axialPoint 1) = h (axialPoint r) := by
    simpa only [axial_smul,mul_one] using right.self_of_nhds
  exact marked_rectangle_of_crossings h Q hr left right polygon
    (polarRim_chart_crossings h Q hr ar rb inner outer rim l p)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
