-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/DiskSlide.lean.
-- Adapted from o108/x0322, DiskSlide.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.DiskTube
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.ArcSlide

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Function Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk (disk_iff_dist planeDist)
open scoped unitInterval

noncomputable section

private theorem strict_disk : StrictConvex ℝ disk2 := by
  let z := Complex.equivRealProdCLM.symm
  have hd : disk2 = z ⁻¹' Metric.closedBall 0 1 := by
    ext p; rw [disk_iff_dist]; simp [z,planeDist,Metric.mem_closedBall]
  rw [hd]
  exact (strictConvex_closedBall ℝ (0 : ℂ) 1).linear_preimage z.toLinearMap z.continuous z.injective

/-- Two of the arcs of a theta graph in a topological disk are interchangeable
in its normal thickening whenever the third lies on the frontier. -/
theorem replace_in_chart_disk (E : OpenPartialHomeomorph (Plane × ℝ) R3)
    {K : Set Plane} (e : ↥disk2 ≃ₜ K) (T : ArcSlide.Theta)
    (sub : ∀ k t, T.edge k t ∈ K) (rim : ∀ t, T.edge 2 t ∈ frontier K)
    {V : Set R3} (oV : IsOpen V)
    (room : ∀ x ∈ K, (x,(0:ℝ)) ∈ E.source ∧ E (x,0) ∈ V) :
    ∃ f : R3 ≃ₜ R3, GraphSlide.Supported f V ∧
      (∀ t, f (E (T.edge 0 t,0)) = E (T.edge 1 t,0)) ∧
      ∀ t, f (E (T.edge 2 t,0)) = E (T.edge 2 t,0) := by
  let p (k : Fin 3) (t : I) : ↥disk2 := e.symm ⟨T.edge k t,sub k t⟩
  have cp (k) : Continuous (p k) := e.symm.continuous.comp ((T.edge k).continuous.subtype_mk _)
  let v (s t : I) : Plane := (1-(s:ℝ)) • (p 0 t).val + (s:ℝ) • (p 1 t).val
  have cv : Continuous (uncurry v) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((cp 0).comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp ((cp 1).comp continuous_snd)))
  have hv (s t) : v s t ∈ disk2 := strict_disk.convex (p 0 t).property (p 1 t).property
    (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 _)
  let A (s t : I) := (e ⟨v s t,hv s t⟩).val
  have ca : Continuous (uncurry A) := continuous_subtype_val.comp
    (e.continuous.comp (cv.subtype_mk _))
  have ep k t : (e (p k t)).val = T.edge k t := congrArg Subtype.val (e.apply_symm_apply _)
  have first (t) : A 0 t = T.edge 0 t := by
    change (e _).val = _
    rw [← ep 0 t]
    exact congrArg (fun x => (e x).val) (Subtype.ext (by simp [v]))
  have last (t) : A 1 t = T.edge 1 t := by
    change (e _).val = _
    rw [← ep 1 t]
    exact congrArg (fun x => (e x).val) (Subtype.ext (by simp [v]))
  have const {t : I} (eq : T.edge 1 t = T.edge 0 t) (s : I) : A s t = T.edge 0 t := by
    have pe : p 1 t = p 0 t := congrArg e.symm (Subtype.ext eq)
    rw [← ep 0 t]
    exact congrArg (fun x => (e x).val) (Subtype.ext (by simp [v,pe,← add_smul]))
  have miss (s t u : I) (hu : (u : ℝ) ∈ Icc (1/4:ℝ) (3/4)) : A s t ≠ T.edge 2 u := by
    have ends (k : Fin 3) (hk : k ≠ 2) : T.edge k t ≠ T.edge 2 u := by
      intro eq
      obtain rfl := T.time_eq eq
      rcases T.end_eq hk eq with he | he <;> subst_vars <;> norm_num at hu
    by_cases h0 : s = 0
    · simpa [h0,first] using ends 0 (by decide)
    by_cases h1 : s = 1
    · simpa [h1,last] using ends 1 (by decide)
    by_cases eq : T.edge 1 t = T.edge 0 t
    · simpa [const eq] using ends 0 (by decide)
    have diff : (p 0 t).val ≠ (p 1 t).val := fun he => eq
      ((ep 1 t).symm.trans ((congrArg (fun x => (e x).val) (Subtype.ext he).symm).trans (ep 0 t)))
    have hv' : v s t ∈ interior disk2 := strict_disk (p 0 t).property (p 1 t).property diff
      (sub_pos.mpr (lt_of_le_of_ne s.2.2 (fun h => h1 (Subtype.ext h))))
      (lt_of_le_of_ne s.2.1 (fun h => h0 (Subtype.ext h.symm))) (sub_add_cancel 1 _)
    have hi := (interior_map_iff e ⟨v s t,hv s t⟩).mpr hv'
    intro eq
    exact (rim u).2 (eq ▸ (hi : A s t ∈ interior K))
  exact ArcSlide.replace E T A ca first last
    (fun s => (const (T.start 1) s).trans (first 0).symm)
    (fun s => (const (T.finish 1) s).trans (first 1).symm) miss oV
    (fun s t => room (A s t) (e _).property) (fun t => (room _ (sub 2 t)).1)

/-- The replacement in the actual lower zero-handle of a spatial presentation. -/
theorem replace_disk_arc {d : ℕ} (B : Presentation d) (i : Fin B.disks) (T : ArcSlide.Theta)
    (sub : ∀ k t, T.edge k t ∈ diskSet B i)
    (rim : ∀ t, T.edge 2 t ∈ frontier (diskSet B i)) {V : Set R3} (oV : IsOpen V)
    (room : B.spatial '' diskSet B i ⊆ V) :
    ∃ f : R3 ≃ₜ R3, GraphSlide.Supported f V ∧
      (∀ t, f (B.spatial (T.edge 0 t)) = B.spatial (T.edge 1 t)) ∧
      ∀ t, f (B.spatial (T.edge 2 t)) = B.spatial (T.edge 2 t) := by
  obtain ⟨E,atZero,inside⟩ := lower_normal_chart B
  have ds : diskSet B i ⊆ diskPart d B.band := diskSet_cover B ▸ subset_iUnion _ i
  have h := replace_in_chart_disk E (diskChart B i) T sub rim oV (fun x hx =>
    ⟨inside ⟨ds hx,rfl⟩,atZero x ▸ room (mem_image_of_mem _ hx)⟩)
  simpa only [atZero] using h

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
