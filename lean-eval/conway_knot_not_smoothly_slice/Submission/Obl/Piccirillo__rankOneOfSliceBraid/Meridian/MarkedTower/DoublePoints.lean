-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/DoublePoints.lean.
-- Adapted from o150/x0392 at 715ed45, DoublePoints.lean.
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

open Set Function Topology

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

variable {X Y : Type*} (f : X → Y)

/-- The ordered pairs of distinct points with the same image. -/
def pairs : Set (X × X) := {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

/-- The subset of the source participating in self-intersections. -/
def locus : Set X := {x | ∃ y, x ≠ y ∧ f x = f y}

theorem image_fst_pairs : Prod.fst '' pairs f = locus f := by
  ext x
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(x,y),h,rfl⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Local injectivity keeps the nondiagonal coincidence pairs away from the diagonal. -/
theorem isClosed_pairs [T2Space Y] (hc : Continuous f) (hi : IsLocallyInjective f) :
    IsClosed (pairs f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x,y⟩ hxy
  by_cases he : f x = f y
  · have eq : x = y := by
      by_contra hn
      exact hxy ⟨hn,he⟩
    subst y
    obtain ⟨U,ho,hx,hu⟩ := hi x
    exact ⟨U ×ˢ U, fun _ h heq => heq.1 (hu h.1 h.2 heq.2), ho.prod ho, hx,hx⟩
  · exact ⟨{p : X × X | f p.1 ≠ f p.2},
      fun _ hn heq => hn heq.2, (isClosed_eq (hc.comp continuous_fst)
        (hc.comp continuous_snd)).isOpen_compl, he⟩

theorem compact_locus [CompactSpace X] [T2Space Y] (hc : Continuous f) (hi : IsLocallyInjective f) :
    IsCompact (locus f) := by
  rw [← image_fst_pairs]
  exact ((isClosed_pairs f hc hi).isCompact).image continuous_fst

/-- Recording both points is equivalent to recording the first if each fiber has at most two points. -/
noncomputable def first [CompactSpace X] [T2Space X] [T2Space Y]
    (hc : Continuous f) (hi : IsLocallyInjective f)
    (two : ∀ x y z, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    pairs f ≃ₜ locus f := by
  letI : CompactSpace (pairs f) := isCompact_iff_compactSpace.mp (isClosed_pairs f hc hi).isCompact
  let p (a : pairs f) : locus f := ⟨a.1.1,a.1.2,a.2⟩
  have inj : Injective p := by
    intro a b h
    have he : a.1.1 = b.1.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext he
    exact ((two a.1.1 a.1.2 b.1.2 a.2.2 (he ▸ b.2.2)).resolve_left a.2.1).resolve_left
      (fun eq => b.2.1 (he.symm.trans eq))
  have sur : Surjective p := by
    rintro ⟨x,y,hn,he⟩
    exact ⟨⟨(x,y),hn,he⟩,rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨inj,sur⟩)
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)

private def swap : pairs f ≃ₜ pairs f where
  toFun a := ⟨a.1.swap,Ne.symm a.2.1,a.2.2.symm⟩
  invFun a := ⟨a.1.swap,Ne.symm a.2.1,a.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

/-- On a compact immersed disk with only double points, the other preimage defines a
fixed-point-free involution on the compact singular set, including at polygon vertices. -/
theorem exists_partner [CompactSpace X] [T2Space X] [T2Space Y]
    (hc : Continuous f) (hi : IsLocallyInjective f)
    (two : ∀ x y z, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    ∃ m : locus f ≃ₜ locus f, Involutive m ∧ ∀ x, m x ≠ x ∧ f (m x) = f x := by
  let e := first f hc hi two
  refine ⟨(e.symm.trans (swap f)).trans e,?_,?_⟩
  · intro x
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact e.apply_symm_apply x
  · intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact ⟨fun h => a.2.1 (congrArg (fun p : pairs f => p.1.1) (e.injective h)).symm, a.2.2.symm⟩

/-- If a prescribed boundary has singleton fibers, an open neighborhood of it is disjoint
from all self-intersections. -/
theorem clean_neighborhood [CompactSpace X] [T2Space X] [T2Space Y]
    (hc : Continuous f) (hi : IsLocallyInjective f) {rim : Set X}
    (clean : ∀ x ∈ rim, ∀ y, f x = f y → x = y) :
    ∃ U : Set X, IsOpen U ∧ rim ⊆ U ∧ ∀ x ∈ U, ∀ y, f x = f y → x = y := by
  refine ⟨(locus f)ᶜ,(compact_locus f hc hi).isClosed.isOpen_compl,?_,?_⟩
  · rintro x hx ⟨y,hn,he⟩
    exact hn (clean x hx y he)
  · intro x hx y he
    by_contra hn
    exact hx ⟨y,hn,he⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
