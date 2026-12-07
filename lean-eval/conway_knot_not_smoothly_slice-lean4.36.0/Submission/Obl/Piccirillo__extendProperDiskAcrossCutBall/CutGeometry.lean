-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CutGeometry.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CutGeometry.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.BoundaryMarking

open Set Function Metric Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Properties of one half of a convex body cut through an interior point. -/
theorem convex_cut_side {K : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K)
    (L : R3 →ᵃ[ℝ] ℝ) (hop : IsOpenMap L) {c : R3} (inside : c ∈ interior K) (zero : L c = 0) :
    let H := L ⁻¹' Ici 0
    IsCompact (K ∩ H) ∧ Convex ℝ (K ∩ H) ∧ (interior (K ∩ H)).Nonempty ∧
      frontier (K ∩ H) = (frontier K ∩ H) ∪ (K ∩ L ⁻¹' {0}) := by
  dsimp only
  have cont := L.continuous_of_finiteDimensional
  have cl : IsClosed (L ⁻¹' Ici 0) := isClosed_Ici.preimage cont
  have intr : interior (K ∩ L ⁻¹' Ici 0) = interior K ∩ L ⁻¹' Ioi 0 := by
    rw [interior_inter,← hop.preimage_interior_eq_interior_preimage cont,interior_Ici]
  have op := hop (interior K) isOpen_interior
  have h₀ : (0:ℝ) ∈ L '' interior K := ⟨c,inside,zero⟩
  have root : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by simp
  obtain ⟨y,hy,hpos⟩ := mem_closure_iff.mp root _ op h₀
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨cmp.inter_right cl,cv.inter ((convex_Ici 0).affine_preimage L),⟨x,intr ▸ ⟨hx,hpos⟩⟩,?_⟩
  rw [frontier,(cmp.isClosed.inter cl).closure_eq,intr,frontier,cmp.isClosed.closure_eq]
  ext z
  change (z ∈ K ∧ 0 ≤ L z) ∧ ¬ (z ∈ interior K ∧ 0 < L z) ↔
    ((z ∈ K ∧ z ∉ interior K) ∧ 0 ≤ L z) ∨ (z ∈ K ∧ L z = 0)
  constructor
  · rintro ⟨⟨hz,hle⟩,hn⟩
    rcases hle.eq_or_lt with he | hp
    · exact Or.inr ⟨hz,he.symm⟩
    · exact Or.inl ⟨⟨hz,fun hi => hn ⟨hi,hp⟩⟩,hle⟩
  · rintro (⟨⟨hz,hn⟩,hle⟩ | ⟨hz,he⟩)
    · exact ⟨⟨hz,hle⟩,fun h => hn h.1⟩
    · exact ⟨⟨hz,he.ge⟩,fun h => (he.not_gt h.2)⟩

/-- A cut meeting the interior at height zero has a strictly negative point on the outer surface. -/
theorem negative_frontier_point {K : Set R3} (cmp : IsCompact K) (L : R3 →ᵃ[ℝ] ℝ)
    (hop : IsOpenMap L) {c : R3} (hc : c ∈ interior K) (zero : L c = 0) :
    ∃ x ∈ frontier K, L x < 0 := by
  have lower (x : R3) (hx : x ∈ interior K) : ∃ y ∈ K, L y < L x := by
    have lim : L x ∈ closure (Iio (L x)) := by simp
    obtain ⟨r,⟨y,hy,rfl⟩,hr⟩ := mem_closure_iff.mp lim _ (hop _ isOpen_interior) (mem_image_of_mem L hx)
    exact ⟨y,interior_subset hy,hr⟩
  obtain ⟨z,hz,hmin⟩ := cmp.exists_isMinOn ⟨c,interior_subset hc⟩ L.continuous_of_finiteDimensional.continuousOn
  obtain ⟨x,hx,neg⟩ := lower c hc
  refine ⟨z,⟨subset_closure hz,?_⟩,((hmin hx).trans_lt neg).trans_eq zero⟩
  intro hin
  obtain ⟨y,hy,hyz⟩ := lower z hin
  exact hyz.not_ge (hmin hy)

theorem convex_region_ball {A : Set R3} (hc : IsCompact A) (cv : Convex ℝ A)
    (hi : (interior A).Nonempty) : Nonempty (A ≃ₜ closedBall (0:R3) 1) := by
  obtain ⟨e,_,h,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv hi hc.isBounded
  rw [hc.isClosed.closure_eq] at h
  exact ⟨(e.image A).trans (Homeomorph.setCongr h)⟩

/-- The given outer chart and a proper marked disk give a single continuous
injection on the union of the boundary and the disk. -/
theorem boundary_and_disk_map {K D P : Set R3} (disk : IsClosed D)
    (h : R3 ≃ₜ R3) (f : D ≃ₜ P)
    (rim : ∀ x : D, x.val ∈ frontier K → (f x).val = h x.val)
    (proper : ∀ x : D, x.val ∉ frontier K → (f x).val ∈ h '' interior K) :
    ∃ F : R3 → R3, ContinuousOn F (frontier K ∪ D) ∧ InjOn F (frontier K ∪ D) ∧
      EqOn F h (frontier K) ∧ (∀ x : D, F x.val = (f x).val) ∧ F '' D = P := by
  classical
  let F (x : R3) := if hx : x ∈ D then (f ⟨x,hx⟩).val else h x
  have fd (x : D) : F x.val = (f x).val := dite_eq_left x.2
  have fr : EqOn F h (frontier K) := by
    intro x hx
    by_cases hd : x ∈ D
    · exact (fd ⟨x,hd⟩).trans (rim ⟨x,hd⟩ hx)
    · exact dite_eq_right hd
  have cd : ContinuousOn F D := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp f.continuous).congr fun x => (fd x).symm)
  have injd {x y : R3} (hx : x ∈ D) (hy : y ∈ D) (he : F x = F y) : x = y :=
    congrArg ((↑) : D → R3) (f.injective (Subtype.ext ((fd ⟨x,hx⟩).symm.trans (he.trans (fd ⟨y,hy⟩)))))
  have cross {x y : R3} (hx : x ∈ D) (hy : y ∈ frontier K) (he : F x = F y) : x = y := by
    by_cases hx' : x ∈ frontier K
    · exact h.injective ((fr hx').symm.trans (he.trans (fr hy)))
    · have hi := proper ⟨x,hx⟩ hx'
      rw [← fd ⟨x,hx⟩,he,fr hy] at hi
      exact (hy.2 (h.injective.mem_set_image.mp hi)).elim
  refine ⟨F,(h.continuous.continuousOn.congr fr).union_of_isClosed cd isClosed_frontier disk,?_,fr,fd,?_⟩
  · intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h.injective ((fr hx).symm.trans (he.trans (fr hy)))
    · exact (cross hy hx he.symm).symm
    · exact cross hx hy he
    · exact injd hx hy he
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [fd ⟨x,hx⟩]
      exact (f _).2
    · intro y hy
      let x := f.symm ⟨y,hy⟩
      exact ⟨x.val,x.2,(fd x).trans (congrArg Subtype.val (f.apply_symm_apply _))⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
