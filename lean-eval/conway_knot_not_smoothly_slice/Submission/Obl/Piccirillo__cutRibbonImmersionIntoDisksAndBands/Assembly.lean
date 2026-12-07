import Submission.Lib.RibbonImmersion
import Submission.Lib.BranchedCoverSheets.SheetCharts

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff

noncomputable section

abbrev width : Set Plane := Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem width_subset_strip : width ⊆ strip :=
  Set.prod_mono Ioo_subset_Icc_self Subset.rfl

def bandsImage {ι : Type*} (b : ι → Plane → Plane) (S : Set Plane) : Set Plane :=
  ⋃ i, b i '' S

/-- A finite disjoint family of parametrized closed disks. -/
def DiskFamily (S : Set Plane) : Prop :=
  ∃ (k : ℕ) (f : Fin k → C(↥disk2, Plane)),
    Injective (fun u : Fin k × ↥disk2 => f u.1 u.2) ∧
    range (fun u : Fin k × ↥disk2 => f u.1 u.2) = S

theorem DiskFamily.isCompact {S : Set Plane} (h : DiskFamily S) : IsCompact S := by
  obtain ⟨k, f, -, rfl⟩ := h
  let : CompactSpace (↥disk2) := isCompact_iff_compactSpace.mp Lib.SliceHandle.disk2_compact
  exact isCompact_range (continuous_prod_of_discrete_left.mpr fun i => (f i).continuous)

structure Cuts (K R : Set Plane) where
  count : ℕ
  band : Fin count → Plane → Plane
  smooth : ∀ i, ContDiff ℝ ∞ (band i)
  regular : ∀ i, ∀ x ∈ strip, Injective (fderiv ℝ (band i) x)
  location : ∀ i, ∀ x ∈ strip, band i x ∈ K ∧
    (band i x ∈ R ↔ x.2 = 0 ∨ x.2 = 1)
  injective : Injective (fun u : Fin count × ↥strip => band u.1 u.2)
  disks : DiskFamily (K \ bandsImage band width)

theorem Cuts.closed_bands {K R : Set Plane} (C : Cuts K R) :
    IsClosed (bandsImage C.band strip) :=
  isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image (C.smooth i).continuous).isClosed

/-- Once the proper double arcs lie in deleted widths and their partners
miss the closed bands, the ribbon coincidence equation supplies all spatial
embedding and frontier conditions. -/
theorem presentation_of_cuts {d n : ℕ} {g : Plane → R3}
    (sg : ContDiff ℝ ∞ g) (rg : ∀ x ∈ domain d, Injective (fderiv ℝ g x))
    (q : Bool → Fin n → Plane → Plane)
    (pairs : ∀ x ∈ domain d, ∀ y ∈ domain d, x ≠ y → g x = g y →
      ∃ (b : Bool) (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
        x = q b i (1/2,t) ∧ y = q (!b) i (1/2,t))
    (C : Cuts (domain d) (rim d))
    (proper : ∀ i t, t ∈ Icc (0 : ℝ) 1 → q true i (1/2,t) ∈ bandsImage C.band width)
    (partner : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      q false i (1/2,t) ∈ interior (domain d) \ bandsImage C.band strip) :
    ∃ B : Presentation d, B.spatial = g := by
  let D := diskPart d C.band
  have clD : IsClosed D := C.disks.isCompact.isClosed
  obtain ⟨k, f, injf, cover⟩ := C.disks
  change range (fun u : Fin k × ↥disk2 => f u.1 u.2) = D at cover
  have fd (u : Fin k × ↥disk2) : f u.1 u.2 ∈ D := cover ▸ mem_range_self u
  have fb (u : Fin C.count × ↥strip) : C.band u.1 u.2 ∈ bandsImage C.band strip :=
    mem_iUnion_of_mem u.1 (mem_image_of_mem _ u.2.2)
  have prot (i : Fin n) (t : ℝ) (ht : t ∈ Icc 0 1) : q false i (1/2,t) ∈ interior D := by
    let A := interior (domain d) \ bandsImage C.band strip
    have op : IsOpen A := isOpen_interior.sdiff C.closed_bands
    apply interior_maximal (s := D) _ op (partner i t ht)
    rintro x ⟨hx,hn⟩
    refine ⟨interior_subset hx, fun h => hn ?_⟩
    obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp h
    exact mem_iUnion_of_mem j ⟨y,width_subset_strip hy,he⟩
  refine ⟨{
    spatial := g
    smooth := sg
    immersion := rg
    disks := k
    bands := C.count
    disk := f
    band := C.band
    bandSmooth := C.smooth
    bandRegular := C.regular
    bandLocation := C.location
    embeddedBands := ?_
    diskCover := cover
    embeddedDisks := ?_
    feet := ?_ }, rfl⟩
  · intro u v h
    apply C.injective
    by_contra ne
    obtain ⟨b,i,t,ht,hx,hy⟩ := pairs _ (C.location _ _ u.2.2).1 _
      (C.location _ _ v.2.2).1 ne h
    cases b
    · exact (partner i t ht).2 (hx ▸ fb u)
    · exact (partner i t ht).2 (hy ▸ fb v)
  · intro u v h
    apply injf
    by_contra ne
    obtain ⟨b,i,t,ht,hx,hy⟩ := pairs _ (fd u).1 _ (fd v).1 ne h
    cases b
    · exact (fd v).2 (hy ▸ proper i t ht)
    · exact (fd u).2 (hx ▸ proper i t ht)
  · intro j x hx y hy h
    have yd := clD.frontier_subset hy
    by_contra ne
    obtain ⟨b,i,t,ht,he,he'⟩ := pairs _ (C.location _ _ hx).1 _ yd.1 ne h
    cases b
    · exact (partner i t ht).2 (he ▸ fb (j,⟨x,hx⟩))
    · exact hy.2 (he' ▸ prot i t ht)

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
