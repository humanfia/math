-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/HandleIncidence.lean.
-- Adapted from o108/x0243, Incidence.lean and Domain.lean at 2eeab49.
import Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.SheetPaths
import Submission.Lib.BandedUnlink
import Submission.Lib.BraidBands

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Function Set LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface Submission.Lib.BraidBands

theorem domain_connected (d : ℕ) : IsConnected (domain d) := by
  simpa using (Piccirillo__bandWordOfBraidedBoundary.Sheets.pathConnected_avoiding
    (d := d) Set.countable_empty (Set.empty_disjoint _)).isConnected

/-- A locally consistent labeling of a finite closed cover takes just one value
wherever that cover meets a connected set. -/
theorem closed_cover_label {X ι α : Type*} [TopologicalSpace X] [Finite ι] {S : Set X}
    (conn : IsPreconnected S) (C : ι → Set X) (closed : ∀ i, IsClosed (C i))
    (cover : S ⊆ ⋃ i, C i) (label : ι → α)
    (agree : ∀ x ∈ S, ∀ i, x ∈ C i → ∀ j, x ∈ C j → label i = label j)
    {i j : ι} {x y : X} (hx : x ∈ S) (hxi : x ∈ C i) (hy : y ∈ S) (hyj : y ∈ C j) :
    label i = label j := by
  classical
  by_contra different
  let A := ⋃ k : {k // label k = label i}, C k.val
  let B := ⋃ k : {k // label k ≠ label i}, C k.val
  have split : S ⊆ A ∪ B := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (cover hz)
    by_cases e : label k = label i
    · exact Or.inl (mem_iUnion_of_mem (⟨k,e⟩ : {k // label k = label i}) hk)
    · exact Or.inr (mem_iUnion_of_mem (⟨k,e⟩ : {k // label k ≠ label i}) hk)
  obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp conn A B
    (isClosed_iUnion_of_finite fun k => closed k.val)
    (isClosed_iUnion_of_finite fun k => closed k.val) split
    ⟨x, hx, mem_iUnion_of_mem (⟨i,rfl⟩ : {k // label k = label i}) hxi⟩
    ⟨y, hy, mem_iUnion_of_mem (⟨j,Ne.symm different⟩ : {k // label k ≠ label i}) hyj⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp ha
  obtain ⟨b,hb⟩ := mem_iUnion.mp hb
  exact b.property ((agree z hz _ hb _ ha).trans a.property)

variable {d : ℕ} (B : Presentation d)

def diskSet (i : Fin B.disks) := range (B.disk i)

def bandSet (j : Fin B.bands) := B.band j '' strip

/-- The two planar attaching intervals of a band. -/
def foot (j : Fin B.bands) (s : Bool) : Set Plane :=
  (fun t : ℝ => B.band j (if s then 1 else 0,t)) '' Icc 0 1

theorem diskSet_closed (i : Fin B.disks) : IsClosed (diskSet B i) := by
  let : CompactSpace (↥disk2) := isCompact_iff_compactSpace.mp Submission.Lib.SliceHandle.disk2_compact
  exact (isCompact_range (B.disk i).continuous).isClosed

theorem bandSet_closed (j : Fin B.bands) : IsClosed (bandSet B j) :=
  ((isCompact_Icc.prod isCompact_Icc).image (B.bandSmooth j).continuous).isClosed

theorem diskSet_cover : (⋃ i, diskSet B i) = diskPart d B.band := by
  rw [← B.diskCover]
  ext p
  simp [diskSet, Prod.exists]

theorem disk_eq_of_meet {i i' : Fin B.disks} {p : Plane}
    (hi : p ∈ diskSet B i) (hi' : p ∈ diskSet B i') : i = i' := by
  obtain ⟨a,rfl⟩ := hi
  obtain ⟨b,hb⟩ := hi'
  exact congrArg Prod.fst (B.embeddedDisks (a₁ := (i,a)) (a₂ := (i',b))
    (congrArg B.spatial hb.symm))

theorem band_injective : Injective (fun u : Fin B.bands × ↥strip => B.band u.1 u.2) :=
  Injective.of_comp (f := B.spatial) B.embeddedBands

theorem band_eq_of_meet {j j' : Fin B.bands} {p : Plane}
    (hj : p ∈ bandSet B j) (hj' : p ∈ bandSet B j') : j = j' := by
  obtain ⟨a,ha,rfl⟩ := hj
  obtain ⟨b,hb,e⟩ := hj'
  exact congrArg Prod.fst (band_injective B (a₁ := (j,⟨a,ha⟩)) (a₂ := (j',⟨b,hb⟩)) e.symm)

theorem foot_in_diskPart (j : Fin B.bands) (s : Bool) : foot B j s ⊆ diskPart d B.band := by
  rintro _ ⟨t,ht,rfl⟩
  let a : Plane := (if s then 1 else 0,t)
  have ha : a ∈ strip := ⟨by cases s <;> simp [a], ht⟩
  refine ⟨(B.bandLocation j a ha).1, ?_⟩
  intro h
  obtain ⟨k,b,hb,e⟩ := mem_iUnion.mp h
  have full : b ∈ strip := ⟨Ioo_subset_Icc_self hb.1, hb.2⟩
  have eq := band_injective B (a₁ := (k,⟨b,full⟩)) (a₂ := (j,⟨a,ha⟩)) e
  have xeq : b.1 = a.1 := congrArg (fun u : Fin B.bands × ↥strip => u.2.val.1) eq
  have mid := hb.1
  rw [xeq] at mid
  cases s <;> simp [a] at mid

/-- Each entire foot is on one disk. The two feet can lie on the same disk. -/
theorem exists_foot_disk (j : Fin B.bands) (s : Bool) :
    ∃ i, foot B j s ⊆ diskSet B i := by
  let f := fun t : ℝ => B.band j (if s then 1 else 0,t)
  have continuous : Continuous f := (B.bandSmooth j).continuous.comp
    (continuous_const.prodMk continuous_id)
  have conn : IsPreconnected (foot B j s) := isPreconnected_Icc.image f continuous.continuousOn
  have covered : foot B j s ⊆ ⋃ i, diskSet B i := diskSet_cover B ▸ foot_in_diskPart B j s
  have start : f 0 ∈ foot B j s := ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (covered start)
  refine ⟨i,fun p hp => ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (covered hp)
  have eq : i = k := closed_cover_label conn (diskSet B) (diskSet_closed B) covered id
    (fun _ _ _ h _ h' => disk_eq_of_meet B h h') start hi hp hk
  exact eq ▸ hk

noncomputable def footDisk (j : Fin B.bands) (s : Bool) : Fin B.disks :=
  (exists_foot_disk B j s).choose

theorem foot_subset_disk (j : Fin B.bands) (s : Bool) : foot B j s ⊆ diskSet B (footDisk B j s) :=
  (exists_foot_disk B j s).choose_spec

theorem joint_at_foot {j : Fin B.bands} {i : Fin B.disks} {p : Plane}
    (hb : p ∈ bandSet B j) (hd : p ∈ diskSet B i) :
    ∃ s, p ∈ foot B j s ∧ i = footDisk B j s := by
  obtain ⟨⟨x,y⟩, h, rfl⟩ := hb
  have part : B.band j (x,y) ∈ diskPart d B.band := diskSet_cover B ▸ mem_iUnion_of_mem i hd
  have side : x = 0 ∨ x = 1 := by
    obtain ⟨⟨hx,hx'⟩,hy⟩ := h
    by_contra! hne
    have mid : (x,y) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨hx.lt_of_ne hne.1.symm,hx'.lt_of_ne hne.2⟩,hy⟩
    exact part.2 (mem_iUnion_of_mem j (mem_image_of_mem (B.band j) mid))
  have onFoot : ∃ s, B.band j (x,y) ∈ foot B j s := by
    rcases side with rfl | rfl
    · exact ⟨false,y,h.2,rfl⟩
    · exact ⟨true,y,h.2,rfl⟩
  obtain ⟨s,hs⟩ := onFoot
  exact ⟨s,hs,disk_eq_of_meet B hd (foot_subset_disk B j s hs)⟩

def piece (k : Fin B.disks ⊕ Fin B.bands) := Sum.elim (diskSet B) (bandSet B) k

theorem pieces_cover : (⋃ k, piece B k) = domain d := by
  ext p
  constructor
  · intro hp
    obtain ⟨i | j, h⟩ := mem_iUnion.mp hp
    · exact (show p ∈ diskPart d B.band from diskSet_cover B ▸ mem_iUnion_of_mem i h).1
    · obtain ⟨a,ha,rfl⟩ := h
      exact (B.bandLocation j a ha).1
  · intro hp
    by_cases h : p ∈ ⋃ j, B.band j '' (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    · obtain ⟨j,a,ha,rfl⟩ := mem_iUnion.mp h
      exact mem_iUnion_of_mem (Sum.inr j) ⟨a,⟨Ioo_subset_Icc_self ha.1,ha.2⟩,rfl⟩
    · have part : p ∈ diskPart d B.band := ⟨hp,h⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ((diskSet_cover B).symm ▸ part)
      exact mem_iUnion_of_mem (Sum.inl i) hi

/-- The incidence graph of a spatial presentation is connected already in
the parameter plane, before any choices about braiding its spatial image. -/
theorem foot_disks_connected :
    BandsConnected (1 : Equiv.Perm (Fin B.disks))
      (fun j => (footDisk B j false, footDisk B j true))
      (List.ofFn (id : Fin B.bands → Fin B.bands)) := by
  intro r _ edges a b
  have edge (j : Fin B.bands) : r (footDisk B j false) (footDisk B j true) := edges j (by simp)
  let label : Fin B.disks ⊕ Fin B.bands → Quotient r :=
    Sum.elim (Quotient.mk r) (fun j => Quotient.mk r (footDisk B j false))
  have mixed {p j i} (hj : p ∈ bandSet B j) (hi : p ∈ diskSet B i) :
      label (.inl i) = label (.inr j) := by
    obtain ⟨s, _, eq⟩ := joint_at_foot B hj hi
    subst i
    cases s
    · rfl
    · exact Quotient.sound (r.symm (edge j))
  have agree (p) (_ : p ∈ domain d) (i) (hi : p ∈ piece B i) (j) (hj : p ∈ piece B j) :
      label i = label j := by
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg (fun i => label (.inl i)) (disk_eq_of_meet B hi hj)
    · exact mixed hj hi
    · exact (mixed hi hj).symm
    · exact congrArg (fun j => label (.inr j)) (band_eq_of_meet B hi hj)
  let zero : ↥disk2 := ⟨(0,0), by change (0:ℝ)^2+0^2 ≤ 1; norm_num⟩
  have onDisk (i : Fin B.disks) : B.disk i zero ∈ piece B (.inl i) := ⟨zero,rfl⟩
  have inside (i : Fin B.disks) : B.disk i zero ∈ domain d :=
    pieces_cover B ▸ mem_iUnion_of_mem (.inl i) (onDisk i)
  apply Quotient.exact (s := r)
  exact closed_cover_label (domain_connected d).2 (piece B) (fun k => by
    cases k <;> first | apply diskSet_closed | apply bandSet_closed) (pieces_cover B).symm.le label agree (inside a) (onDisk a) (inside b) (onDisk b)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
