-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/FiniteGluing.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.homeomorph_of_same_fibers, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/FiniteGluing.lean:7-35, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set
/-- Compact quotient presentations with identical fibers give a homeomorphism.
Adapted from same-tree o070/x0203, `ArcPair.lean`. -/
theorem homeomorph_of_same_fibers {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] [T2Space Z]
    (q : C(X, Y)) (q' : C(X, Z)) (hq : Function.Surjective q)
    (hq' : Function.Surjective q')
    (hrel : ∀ x y, q x = q y ↔ q' x = q' y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (q x) = q' x := by
  classical
  let F : Y → Z := fun y => q' (Classical.choose (hq y))
  have hFq (x : X) : F (q x) = q' x :=
    (hrel _ _).mp (Classical.choose_spec (hq (q x)))
  have hquot := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  have hFc : Continuous F := hquot.continuous_iff.mpr (by
    simpa only [show F ∘ q = q' from funext hFq] using q'.continuous)
  have hFi : Function.Injective F := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    exact (hrel a b).mpr (by simpa only [hFq] using hxy)
  have hFs : Function.Surjective F := by
    intro z
    obtain ⟨x, rfl⟩ := hq' z
    exact ⟨q x, hFq x⟩
  let : CompactSpace Y := ⟨by
    rw [← hq.range_eq]
    exact isCompact_range q.continuous⟩
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩), hFq⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.glue_finite_homeomorphs, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/FiniteGluing.lean:37-84, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set
/-- Glue finitely many compact homeomorphisms. Matching the forward and inverse
maps on overlaps supplies the exact quotient-fiber condition. -/
theorem glue_finite_homeomorphs {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [Finite ι]
    (S : ι → Set X) (T : ι → Set Y) (hS : ∀ i, IsCompact (S i))
    (e : ∀ i, S i ≃ₜ T i)
    (he : ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j),
      (e i ⟨x, hi⟩ : Y) = e j ⟨x, hj⟩)
    (hei : ∀ i j y (hi : y ∈ T i) (hj : y ∈ T j),
      ((e i).symm ⟨y, hi⟩ : X) = (e j).symm ⟨y, hj⟩) :
    ∃ E : (⋃ i, S i) ≃ₜ (⋃ i, T i),
      ∀ i (x : S i), (E ⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩ : Y) = e i x := by
  let (i : ι) : CompactSpace (S i) := isCompact_iff_compactSpace.mp (hS i)
  let q : C((i : ι) × S i, (⋃ i, S i)) :=
    ⟨fun p => ⟨p.2, mem_iUnion.mpr ⟨p.1, p.2.property⟩⟩,
      continuous_sigma fun i => continuous_subtype_val.subtype_mk _⟩
  let q' : C((i : ι) × S i, (⋃ i, T i)) :=
    ⟨fun p => ⟨e p.1 p.2, mem_iUnion.mpr ⟨p.1, (e p.1 p.2).property⟩⟩,
      continuous_sigma fun i =>
        (continuous_subtype_val.comp (e i).continuous).subtype_mk _⟩
  have hq : Function.Surjective q := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have hq' : Function.Surjective q' := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    refine ⟨⟨i, (e i).symm ⟨y, hi⟩⟩, Subtype.ext ?_⟩
    change (e i ((e i).symm ⟨y, hi⟩) : Y) = y
    simp
  have hfib : ∀ p r, q p = q r ↔ q' p = q' r := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩
    constructor
    · intro h
      have hxy : x = y := congrArg Subtype.val h
      subst y
      exact Subtype.ext (he i j x hx hy)
    · intro h
      have hxy : (e i ⟨x, hx⟩ : Y) = e j ⟨y, hy⟩ := congrArg Subtype.val h
      have hi := (e i ⟨x, hx⟩).property
      have hj : (e i ⟨x, hx⟩ : Y) ∈ T j := hxy ▸ (e j ⟨y, hy⟩).property
      have hpre := hei i j (e i ⟨x, hx⟩) hi hj
      have hs : (⟨(e i ⟨x, hx⟩ : Y), hj⟩ : T j) = e j ⟨y, hy⟩ := Subtype.ext hxy
      rw [show (⟨(e i ⟨x, hx⟩ : Y), hi⟩ : T i) = e i ⟨x, hx⟩ from rfl,
        (e i).symm_apply_apply, hs, (e j).symm_apply_apply] at hpre
      exact Subtype.ext hpre
  obtain ⟨E, hE⟩ := homeomorph_of_same_fibers q q' hq hq' hfib
  exact ⟨E, fun i x => congrArg Subtype.val (hE ⟨i, x⟩)⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

