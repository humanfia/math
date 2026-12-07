-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TrimRetraction.lean.
-- Adapted from o150/x0392 at 715ed45, TrimRetraction.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CoverPullback

open Set Function Topology
open Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Retracting a disk to a smaller disk descends to its singular image when
all fibers touching the removed collar are singletons. -/
theorem retract_trimmed_image {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) {D : Set X} (r : C(X,D))
    (fix : ∀ d : D, r d.val = d)
    (clean : ∀ x ∉ D, ∀ y, f x = f y → x = y) :
    ∃ R : C(range f,f '' D), ∀ z : f '' D, R ⟨z.val,image_subset_range f D z.property⟩ = z := by
  let p : C(X,range f) := ⟨Set.rangeFactorization f,f.continuous.subtype_mk _⟩
  have onto : Surjective p := Set.rangeFactorization_surjective
  have quot : IsQuotientMap p := .of_surjective_continuous onto p.continuous
  let g : C(X,f '' D) :=
    ⟨fun x => ⟨f (r x).val,⟨(r x).val,(r x).property,rfl⟩⟩,
      (f.continuous.comp (continuous_subtype_val.comp r.continuous)).subtype_mk _⟩
  have law (x y : X) (eq : p x = p y) : g x = g y := by
    have fe : f x = f y := congrArg Subtype.val eq
    by_cases dx : x ∈ D
    · by_cases dy : y ∈ D
      · apply Subtype.ext
        change f (r x).val = f (r y).val
        rw [fix ⟨x,dx⟩,fix ⟨y,dy⟩]
        exact fe
      · exact congrArg g (clean y dy x fe.symm).symm
    · exact congrArg g (clean x dx y fe)
  let R := quot.lift g law
  refine ⟨R,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  apply Subtype.ext
  have atx := congrArg Subtype.val (ContinuousMap.congr_fun (quot.lift_comp g law) x)
  change (R (p x)).val = f x
  exact atx.trans (congrArg (fun d : D => f d.val) (fix ⟨x,hx⟩))

/-- The terminal splitting condition passes from the full singular disk to
its trimmed image. No extension of lifts outside a tower stage is needed. -/
theorem split_trimmed_image {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) (split : DoubleCoverSections (range f))
    {D : Set X} (r : C(X,D)) (fix : ∀ d : D, r d.val = d)
    (clean : ∀ x ∉ D, ∀ y, f x = f y → x = y) : DoubleCoverSections (f '' D) := by
  obtain ⟨R,hR⟩ := retract_trimmed_image f r fix clean
  let i := ContinuousMap.inclusion (image_subset_range f D)
  have left : R.comp i = ContinuousMap.id (f '' D) := ContinuousMap.ext hR
  exact double_covers_of_domination split R i (left ▸ ContinuousMap.Homotopic.refl _)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
