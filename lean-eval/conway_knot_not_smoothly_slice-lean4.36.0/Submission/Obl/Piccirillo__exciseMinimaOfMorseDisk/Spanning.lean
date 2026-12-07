import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Lower

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory
open Submission.Lib.RibbonSurface (domain hole rim RibbonHeight SplitInnerRims Spans)
open Set Function Filter
open scoped Topology ContDiff

noncomputable section

private theorem in_collar_of_inner {d : ℕ} {i : Fin d} {x : Plane}
    (he : planeDist x (center i) = 4 * unitLen d) : x ∈ patchDisk i 5 :=
  patchDisk_mono i (by norm_num : (4:ℝ) ≤ 5) he.le

private theorem rim_on {d : ℕ} {i : Fin d} {x : Plane} (hx : x ∈ patchDisk i 5) :
    x ∈ rim d ↔ planeDist x (center i) = 4 * unitLen d := by
  rw [rim_iff]
  constructor
  · rintro (hc | ⟨j,hj⟩)
    · exact (circle_out hc (patchDisk_interior i (patchDisk_mono i (by norm_num) hx))).elim
    · by_cases e : i = j
      · simpa [e] using hj
      exact (Set.disjoint_left.mp (patchDisk_disjoint e)
        (patchDisk_mono i (by norm_num) hx) (patchDisk_mono j (by norm_num) (in_collar_of_inner hj))).elim
  · exact fun h => Or.inr ⟨i,h⟩

private theorem rim_off {d : ℕ} {x : Plane} (hx : x ∉ collarDisks d) : x ∈ rim d ↔ x ∈ circle1 := by
  rw [rim_iff]
  constructor
  · rintro (hc | ⟨i,hi⟩)
    · exact hc
    · exact (hx (mem_iUnion.mpr ⟨i,in_collar_of_inner hi⟩)).elim
  · exact Or.inl

/-- The retained critical points have the original Morse germs. All centers
with semidefinite Hessian have been removed and both kinds of rim are regular. -/
theorem ribbon_of_lowering {K : Knot} {D : TransverseSliceDisk K} {d : ℕ} (H : Prepared D d)
    {g : Plane → ℝ} (L : Lowering D d g) : RibbonHeight d g := by
  let C := {p ∈ domain d | fderiv ℝ g p = 0}
  have off {x : Plane} (hx : x ∈ C) : x ∉ collarDisks d := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (L.annulus i x hi ((domain_iff.mp hx.1).2 i)).2.2 hx.2
  have sub : C ⊆ critical (height D) := by
    intro x hx
    exact ⟨(domain_iff.mp hx.1).1, (L.outside x (off hx)).fderiv_eq.symm.trans hx.2⟩
  refine ⟨?_, ?_, H.morse.finite.subset sub, ?_, ?_⟩
  · intro x hx
    by_cases hc : x ∈ collarDisks d
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      obtain ⟨hn,he,_⟩ := L.annulus i x hi ((domain_iff.mp hx).2 i)
      exact ⟨hn, he.trans (rim_on hi).symm⟩
    · rw [(L.outside x hc).eq_of_nhds, rim_off hc]
      exact ⟨D.height_nonneg _ (domain_iff.mp hx).1, D.height_zero _ (domain_iff.mp hx).1⟩
  · intro x hx
    by_cases hc : x ∈ collarDisks d
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      exact (L.annulus i x hi ((rim_on hi).mp hx).ge).2.2
    · have ht := D.transverse x ((rim_off hc).mp hx)
      change fderiv ℝ (height D) x x < 0 at ht
      rw [(L.outside x hc).fderiv_eq]
      intro eq
      rw [eq] at ht
      exact (lt_irrefl 0) ht
  · intro x hx y hy e
    exact H.morse.distinct (sub hx) (sub hy)
      (((L.outside x (off hx)).eq_of_nhds.symm.trans e).trans (L.outside y (off hy)).eq_of_nhds)
  · intro x hx
    rw [((L.outside x (off hx)).fderiv (𝕜 := ℝ)).fderiv_eq]
    refine ⟨H.morse.regular _ (sub hx), ?_⟩
    by_contra! hall
    obtain ⟨i,hi⟩ := H.centers (show x ∈ minima (height D) from ⟨sub hx,hall⟩)
    apply off hx
    apply mem_iUnion.mpr
    exact ⟨i, hi ▸ patchDisk_mono i (by norm_num : (0:ℝ) ≤ 5) (center_mem i)⟩

/-- Each split floor disk is the spatial projection of the entire corresponding
hole disk. Singleton spatial fibers give all required disjointness statements. -/
theorem split_inner {K : Knot} {D : TransverseSliceDisk K} {d : ℕ} (H : Prepared D d) :
    SplitInnerRims d (space D) := by
  let cap (i : Fin d) := space D ∘ hole i
  have inside (i : Fin d) : MapsTo (hole i) disk2 (patchDisk i 5) := by
    apply mapsTo_iff_image_subset.mpr
    rw [hole_disk]
    exact patchDisk_mono i (by norm_num)
  have disk (i : Fin d) {p : Plane} (hp : p ∈ patchDisk i 5) : p ∈ disk2 :=
    openDisk_sub (patchDisk_interior i (patchDisk_mono i (by norm_num) hp))
  refine ⟨cap, ?_, ?_⟩
  · intro i
    refine ⟨D.smooth.fst.comp (hole_smooth i), ?_, ?_, image_comp _ _ _, ?_⟩
    · intro p hp q hq he
      exact hole_injective i ((H.patches i _ (inside i hp)).2 _ (disk i (inside i hq)) he)
    · intro x hx
      rw [show fderiv ℝ (cap i) x = _ from fderiv_comp (g := space D) x
        (D.smooth.fst.differentiable (by decide) _) ((hole_smooth i).differentiable (by decide) _)]
      exact (H.patches i _ (inside i hx)).1.comp (hole_reg i x)
    · apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      have e := (H.patches i _ (inside i hx)).2 y (le_of_eq hy) eq.symm
      exact circle_out hy (e ▸ patchDisk_interior i (patchDisk_mono i (by norm_num) (inside i hx)))
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have e := (H.patches i _ (inside i hx)).2 _ (disk j (inside j hy)) eq.symm
    exact Set.disjoint_left.mp (patchDisk_disjoint hij)
      (patchDisk_mono i (by norm_num) (inside i hx))
      (e.symm ▸ patchDisk_mono j (by norm_num : (5:ℝ) ≤ 7) (inside j hy))

theorem Prepared.spans {K : Knot} {D : TransverseSliceDisk K} {d : ℕ} (H : Prepared D d) :
    Spans K d := by
  obtain ⟨g,L⟩ := lower H
  have patch : ∀ x ∈ collarDisks d, SingleSheet D x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact H.patches i x hi
  obtain ⟨hi,hr⟩ := embedded_after_height_change D (U := collarDisks d) L.smooth patch
    (fun x _ hx => L.outside x hx)
  exact ⟨fun x => (space D x, g x), D.smooth.fst.prodMk L.smooth,
    hi.mono (fun _ h => h.1), fun x hx => hr x hx.1,
    ribbon_of_lowering H L, D.boundary, split_inner H⟩

end
end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
