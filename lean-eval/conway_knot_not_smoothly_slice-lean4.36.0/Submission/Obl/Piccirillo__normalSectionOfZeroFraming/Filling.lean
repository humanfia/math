import Submission.Obl.Piccirillo__normalSectionOfZeroFraming.Bidisk
import Submission.Lib.Bidisk

namespace Submission.Obl.Piccirillo__normalSectionOfZeroFraming

open Set Function Filter Topology Submission.Lib.KnotTrace LeanEval.KnotTheory
open Submission.Lib.Bidisk
open scoped ContinuousMap

noncomputable section

theorem mem_faces {z : Plane × Plane} :
    z ∈ (circle1 ×ˢ disk2) ∪ (disk2 ×ˢ circle1) ↔ z ∈ boundary := by
  constructor
  · rintro (h|h)
    · exact ⟨circle_disk h.1, h.2, Or.inl h.1⟩
    · exact ⟨h.1, circle_disk h.2, Or.inr h.2⟩
  · rintro ⟨hp,hq,h|h⟩
    · exact Or.inl ⟨h,hq⟩
    · exact Or.inr ⟨hp,h⟩

theorem null_of_filling {E : Type} [TopologicalSpace E] [Zero E] {f : Plane × Plane → E}
    (h : HasNonzeroFilling f) : NullOffZero (fun z : boundary => f z.val) := by
  obtain ⟨F, cF, nF, bd⟩ := h
  have center : (0 : Plane × Plane) ∈ disk2 ×ˢ disk2 := by norm_num [disk2]
  let P (z : unitInterval × boundary) := (1-z.1.val) • z.2.val
  have hP (z : unitInterval × boundary) : P z ∈ disk2 ×ˢ disk2 :=
    ⟨disk_scale z.2.2.1 ⟨by linarith [z.1.2.2], by linarith [z.1.2.1]⟩,
     disk_scale z.2.2.2.1 ⟨by linarith [z.1.2.2], by linarith [z.1.2.1]⟩⟩
  apply (nullOffZero_const (nF 0 center)).deform (fun z => F (P z))
    (cF.comp_continuous (by dsimp [P]; fun_prop) hP) (fun z => nF _ (hP z))
  · intro x
    simpa [P] using bd (mem_faces.mpr x.2)
  · intro x
    simp [P]

private def size (z : Plane × Plane) := max (radius z.1) (radius z.2)

private theorem size_boundary (z : Plane × Plane) : z ∈ boundary ↔ size z = 1 := by
  change z.1 ∈ disk2 ∧ z.2 ∈ disk2 ∧ (z.1 ∈ circle1 ∨ z.2 ∈ circle1) ↔ _
  simp only [mem_disk, mem_circle, size]
  constructor
  · rintro ⟨h,k,h'|h'⟩
    · simp [h',k]
    · simp [h',h]
  · intro h
    exact ⟨h ▸ le_max_left .., h ▸ le_max_right ..,
      (le_total (radius z.1) (radius z.2)).elim (fun e => Or.inr ((max_eq_right e).symm.trans h))
        (fun e => Or.inl ((max_eq_left e).symm.trans h))⟩

private theorem boundary_closed : IsClosed boundary := by
  have h : boundary = (size ⁻¹' {1}) := Set.ext size_boundary
  exact h ▸ isClosed_singleton.preimage ((radius_continuous.comp continuous_fst).max
    (radius_continuous.comp continuous_snd))

/-- Thicken the cone on the boundary nullhomotopy by a constant central bidisk. -/
theorem filling_of_null {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Plane × Plane → E} (h : NullOffZero (fun z : boundary => f z.val)) :
    HasNonzeroFilling f := by
  obtain ⟨F, hF, y, ⟨H⟩⟩ := h
  let K : C(unitInterval × boundary, E) := ⟨fun z => (H z).val,
    continuous_subtype_val.comp H.continuous⟩
  have emb : IsClosedEmbedding (fun z : unitInterval × boundary => (z.1,z.2.val)) :=
    IsClosedEmbedding.id.prodMap boundary_closed.isClosedEmbedding_subtypeVal
  obtain ⟨L,hL⟩ := K.exists_extension' emb
  have side (t : unitInterval) (z) (hz : z ∈ boundary) : L (t,z) = (H (t,⟨z,hz⟩)).val :=
    congrFun hL (t,⟨z,hz⟩)
  let time (z : Plane × Plane) := projIcc (0 : ℝ) 1 zero_le_one (2-2*size z)
  let q (z : Plane × Plane) := (max (1/2 : ℝ) (size z))⁻¹ • z
  let g (z : Plane × Plane) := L (time z,q z) - L (1,q z) + y.val
  have cs : Continuous size := (radius_continuous.comp continuous_fst).max (radius_continuous.comp continuous_snd)
  have cq : Continuous q := (continuous_const.max cs).inv₀
    (fun z => ne_of_gt (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1/2))) |>.smul continuous_id
  have ct : Continuous time := continuous_projIcc.comp (continuous_const.sub (continuous_const.mul cs))
  refine ⟨g, ((L.continuous.comp (ct.prodMk cq)).sub
    (L.continuous.comp (continuous_const.prodMk cq))).add continuous_const |>.continuousOn, ?_, ?_⟩
  · intro z _
    by_cases hz : size z ≤ 1/2
    · have ht : time z = 1 := Subtype.ext (by
        change max 0 (min 1 (2 - 2*size z)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one])
      simpa [g,ht] using y.property
    · have hs : 0 < size z := by linarith [lt_of_not_ge hz]
      have hq : q z ∈ boundary := (size_boundary _).mpr (by
        change max (radius (_ • z.1)) (radius (_ • z.2)) = 1
        rw [max_eq_right (le_of_not_ge hz), radius_smul, radius_smul, abs_of_pos (inv_pos.mpr hs),
          ← mul_max_of_nonneg _ _ (inv_pos.mpr hs).le]
        exact inv_mul_cancel₀ hs.ne')
      have h1 : L (1, q z) = y.val := (side 1 _ hq).trans (congrArg Subtype.val (H.map_one_left _))
      simpa [g, h1, side (time z) _ hq] using (H (time z, ⟨q z,hq⟩)).property
  · intro z hz
    have hb := mem_faces.mp hz
    have hs := (size_boundary _).mp hb
    have ht : time z = 0 := Subtype.ext (by norm_num [time,hs,projIcc])
    have hq : q z = z := by norm_num [q,hs]
    change L (time z,q z) - L (1,q z) + y.val = f z
    rw [ht,hq,(side 0 z hb).trans (congrArg Subtype.val (H.map_zero_left _)),(side 1 z hb).trans (congrArg Subtype.val (H.map_one_left _))]
    exact (sub_add_cancel _ _).trans (hF ⟨z,hb⟩)

theorem cancel_bidisk_filling {b : Plane → Plane} (cb : ContinuousOn b disk2)
    (hn : ∀ u ∈ circle1, b u ≠ 0) (h : HasNonzeroFilling (fun z => (z.1,b z.2))) :
    ∃ g : C(Plane,Plane), (∀ x, g x ≠ 0) ∧ EqOn g b circle1 := by
  obtain ⟨f,hf,hfn⟩ := exists_cone b (cb.mono circle_disk) hn
  have I : NullOffZero (fun z : boundary => (z.val.1, f z.val.2)) := by
    let H (z : unitInterval × boundary) : Plane × Plane :=
      (z.2.val.1,(1-z.1.val) • f z.2.val.2 + z.1.val • b z.2.val.2)
    apply (null_of_filling h).deform H
    · dsimp [H]
      have c := cb.comp_continuous (show Continuous (fun z : unitInterval × boundary => z.2.val.2) by fun_prop)
        (fun z => z.2.2.2.1)
      exact (show Continuous (fun z : unitInterval × boundary => z.2.val.1) by fun_prop).prodMk
        (((show Continuous (fun z : unitInterval × boundary => 1-z.1.val) by fun_prop).smul
          (f.continuous.comp (by fun_prop))).add ((by fun_prop : Continuous (fun z : unitInterval × boundary => z.1.val)).smul c))
    · rintro ⟨t,z⟩ eq
      have hp := congrArg Prod.fst eq
      change z.val.1 = 0 at hp
      have hq := z.2.2.2.resolve_left (fun h => circle_ne h hp)
      have eq' := congrArg Prod.snd eq
      change (1-t.val) • f z.val.2 + t.val • b z.val.2 = 0 at eq'
      rw [hf hq, ← add_smul, sub_add_cancel, one_smul] at eq'
      exact hn _ hq eq'
    · intro x
      simp [H]
    · intro x
      simp [H]
  obtain ⟨g,hg,hgf⟩ := extend_from_bidisk hfn I
  exact ⟨g,hg,hgf.trans hf⟩

end
end Submission.Obl.Piccirillo__normalSectionOfZeroFraming
