import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.FoldDisks

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff

noncomputable section

theorem bandsImage_mono {ι : Type*} (f : ι → Plane → Plane) {A B : Set Plane} (h : A ⊆ B) :
    bandsImage f A ⊆ bandsImage f B := iUnion_mono fun _ => image_mono h

structure Layout (K R : Set Plane) (P F : Set ℝ) (a b : ℝ) where
  lt : a < b
  cuts : Cuts (slabSet K a b) R
  inside : ∀ p ∈ bandsImage cuts.band strip, p.1 ∈ Ioo a b
  proper : ∀ p ∈ slabSet K a b, p.1 ∈ P → p ∈ bandsImage cuts.band width
  avoid : ∀ p ∈ bandsImage cuts.band strip, p.1 ∉ F

theorem Layout.of_disks {K R : Set Plane} {P F : Set ℝ} {a b : ℝ} (ab : a < b)
    (d : DiskFamily (slabSet K a b)) (miss : Disjoint (Icc a b) P) : Nonempty (Layout K R P F a b) := by
  let f : Fin 0 → Plane → Plane := Fin.elim0
  have none (S : Set Plane) : bandsImage f S = ∅ := by simp [bandsImage]
  let C : Cuts (slabSet K a b) R := ⟨0,f,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
    fun p _ _ => p.1.elim0,by simpa only [none,sdiff_empty] using d⟩
  exact ⟨⟨ab,C,fun p hp => (none strip ▸ hp : p ∈ (∅ : Set Plane)).elim,
    fun _ hp h => (disjoint_left.mp miss hp.2 h).elim,fun p hp => (none strip ▸ hp : p ∈ (∅ : Set Plane)).elim⟩⟩

private theorem joined_image {ι κ η : Type*} (f : ι → Plane → Plane) (g : κ → Plane → Plane)
    (e : η ≃ ι ⊕ κ) (S : Set Plane) :
    bandsImage (fun i => Sum.elim f g (e i)) S = bandsImage f S ∪ bandsImage g S := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hp
    cases h : e i with
    | inl j => exact Or.inl (mem_iUnion_of_mem j ⟨u,hu,by simpa [h] using he⟩)
    | inr j => exact Or.inr (mem_iUnion_of_mem j ⟨u,hu,by simpa [h] using he⟩)
  · rintro (hf | hg)
    · obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hf
      exact mem_iUnion_of_mem (e.symm (.inl i)) ⟨u,hu,by simpa using he⟩
    · obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp hg
      exact mem_iUnion_of_mem (e.symm (.inr i)) ⟨u,hu,by simpa using he⟩

private theorem joined_injective {ι κ η : Type*} (f : ι → Plane → Plane) (g : κ → Plane → Plane)
    (e : η ≃ ι ⊕ κ) (S : Set Plane)
    (fi : Injective (fun p : ι × ↥S => f p.1 p.2)) (gi : Injective (fun p : κ × ↥S => g p.1 p.2))
    (dis : Disjoint (bandsImage f S) (bandsImage g S)) :
    Injective (fun p : η × ↥S => Sum.elim f g (e p.1) p.2) := by
  have both (i : ι) (j : κ) (u v : ↥S) : f i u ≠ g j v := fun h => disjoint_left.mp dis
    (mem_iUnion_of_mem i (mem_image_of_mem _ u.2))
    (h ▸ mem_iUnion_of_mem j (mem_image_of_mem _ v.2))
  have inj : Injective (fun p : (ι ⊕ κ) × ↥S => Sum.elim f g p.1 p.2) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have he := fi (a₁ := (i,u)) (a₂ := (j,v)) eq
        exact congrArg (fun p : ι × ↥S => (Sum.inl p.1,p.2)) he
      | inr j => exact (both i j u v eq).elim
    | inr i =>
      cases j with
      | inl j => exact (both j i v u eq.symm).elim
      | inr j =>
        have he := gi (a₁ := (i,u)) (a₂ := (j,v)) eq
        exact congrArg (fun p : κ × ↥S => (Sum.inr p.1,p.2)) he
  exact inj.comp (e.prodCongr (Equiv.refl (↥S))).injective

/-- Append a full band slab and a disk slab. Their common cross-sections
are precisely their shared feet. -/
theorem Layout.extend {K R : Set Plane} {P F : Set ℝ} {a x y b : ℝ}
    (L : Layout K R P F a x) (xy : x < y) (yb : y < b) (B : BandSlab K R x y)
    (d : DiskFamily (slabSet K y b)) (free : Disjoint (Icc x y) F)
    (noProper : Disjoint (Icc y b) P) : Nonempty (Layout K R P F a b) := by
  let e := (Finite.equivFin (Fin L.cuts.count ⊕ Fin B.count)).symm
  let f (i) := Sum.elim L.cuts.band B.band (e i)
  let old := bandsImage L.cuts.band
  let new := bandsImage B.band
  have im (S : Set Plane) : bandsImage f S = old S ∪ new S := joined_image _ _ e S
  have bx {p : Plane} (h : p ∈ new strip) : p ∈ K ∧ p.1 ∈ Icc x y := B.cover.subset h
  have dis : Disjoint (old strip) (new strip) := disjoint_left.mpr fun p ho hn =>
    (L.inside p ho).2.not_ge (bx hn).2.1
  have lo {p : Plane} (hp : p ∈ old width) : p.1 < x :=
    (L.inside _ (bandsImage_mono _ width_subset_strip hp)).2
  have nw {p : Plane} : p ∈ new width ↔ p ∈ K ∧ p.1 ∈ Ioo x y :=
    Set.ext_iff.mp (B.width_image xy) p
  let oldD := slabSet K a x \ old width
  have disks : DiskFamily (slabSet K a b \ bandsImage f width) := by
    have cdis : Disjoint oldD (slabSet K y b) := disjoint_left.mpr fun _ h k =>
      xy.not_ge (k.2.1.trans h.1.2.2)
    have cov : slabSet K a b \ bandsImage f width = oldD ∪ slabSet K y b := by
      ext p
      rw [im]
      constructor
      · rintro ⟨⟨hp,h1,h2⟩,out⟩
        by_cases h : p.1 ≤ x
        · exact Or.inl ⟨⟨hp,h1,h⟩,fun v => out (Or.inl v)⟩
        · exact Or.inr ⟨hp,le_of_not_gt (fun hy => out (Or.inr (nw.mpr ⟨hp,lt_of_not_ge h,hy⟩))),h2⟩
      · rintro (⟨⟨hp,h1,h2⟩,hn⟩ | ⟨hp,h1,h2⟩)
        · exact ⟨⟨hp,h1,h2.trans (xy.trans yb).le⟩,fun q => q.elim hn (fun n => h2.not_gt (nw.mp n).2.1)⟩
        · exact ⟨⟨hp,(L.lt.trans xy).le.trans h1,h2⟩,fun q => q.elim
            (fun v => (lo v).not_ge (xy.le.trans h1)) (fun v => (nw.mp v).2.2.not_ge h1)⟩
    rw [cov]
    exact L.cuts.disks.union d cdis
  have bandloc (i) (u : Plane) (hu : u ∈ strip) : B.band i u ∈ slabSet K x y :=
    B.cover.subset (mem_iUnion_of_mem i (mem_image_of_mem _ hu))
  let C : Cuts (slabSet K a b) R := {
    count := _
    band := f
    smooth := fun i => by
      unfold f; cases e i with
      | inl j => exact L.cuts.smooth j
      | inr j => exact B.smooth j
    regular := fun i => by
      unfold f; cases e i with
      | inl j => exact L.cuts.regular j
      | inr j => exact B.reg j
    injective := joined_injective _ _ e strip L.cuts.injective B.inj dis
    location := fun i u hu => by
      unfold f
      cases e i with
      | inl j =>
        obtain ⟨⟨hk,h1,h2⟩,hr⟩ := L.cuts.location j u hu
        exact ⟨⟨hk,h1,h2.trans (xy.trans yb).le⟩,hr⟩
      | inr j =>
        obtain ⟨hk,h1,h2⟩ := bandloc j u hu
        exact ⟨⟨hk,L.lt.le.trans h1,h2.trans yb.le⟩,B.rim _ _ hu⟩
    disks := disks }
  refine ⟨⟨L.lt.trans (xy.trans yb),C,?_,?_,?_⟩⟩
  · intro p hp
    rcases (im strip).subset hp with ho | hn
    · exact ⟨(L.inside _ ho).1,(L.inside _ ho).2.trans (xy.trans yb)⟩
    · exact ⟨L.lt.trans_le (bx hn).2.1,lt_of_le_of_lt (bx hn).2.2 yb⟩
  · intro p hp mark
    apply (im width).superset
    rcases le_or_gt p.1 x with h | h
    · exact Or.inl (L.proper _ ⟨hp.1,hp.2.1,h⟩ mark)
    · exact Or.inr (nw.mpr ⟨hp.1,h,lt_of_not_ge (fun n => disjoint_left.mp noProper ⟨n,hp.2.2⟩ mark)⟩)
  · intro p hp
    exact ((im strip).subset hp).elim (L.avoid p) (fun h => disjoint_left.mp free (bx h).2)

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
