
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Concatenate
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.homeomorph_of_same_fibers, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:21-47, lib 73afa41051ce.
/-- Two continuous surjections from a compact space with the same fibers
identify their Hausdorff targets homeomorphically. -/
theorem homeomorph_of_same_fibers [CompactSpace X] [T2Space Y] [T2Space Z]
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
  have : CompactSpace Y := ⟨by
    rw [← hq.range_eq]
    exact isCompact_range q.continuous⟩
  exact ⟨hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hFi, hFs⟩), hFq⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.arcPair_cross_eq_iff, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:49-64, lib 73afa41051ce.
/-- The only collisions between two embedded arcs sharing their ordered
endpoints are equal parameters at one of those endpoints. -/
theorem arcPair_cross_eq_iff (a b : C(unitInterval, X))
    (_ha : Function.Injective a) (hb : Function.Injective b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hcross : ∀ r s, a r = b s → r = 0 ∨ r = 1)
    (r s : unitInterval) :
    a r = b s ↔ (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 1) := by
  constructor
  · intro h
    rcases hcross r s h with rfl | rfl
    · exact Or.inl ⟨rfl, (hb (h0.symm.trans h)).symm⟩
    · exact Or.inr ⟨rfl, (hb (h1.symm.trans h)).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h0
    · exact h1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_homeomorph_arcPair, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:66-112, lib 73afa41051ce.
/-- Glue the ordered parametrizations of two arc pairs into a homeomorphism
of their unions. -/
theorem exists_homeomorph_arcPair [T2Space X] [T2Space Y]
    (a b : C(unitInterval, X)) (a' b' : C(unitInterval, Y))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ha' : Function.Injective a') (hb' : Function.Injective b')
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h0' : a' 0 = b' 0) (h1' : a' 1 = b' 1)
    (hcross : ∀ r s, a r = b s → r = 0 ∨ r = 1)
    (hcross' : ∀ r s, a' r = b' s → r = 0 ∨ r = 1) :
    ∃ e : ↥(range a ∪ range b) ≃ₜ ↥(range a' ∪ range b'),
      (∀ r, (e ⟨a r, Or.inl (mem_range_self r)⟩ : Y) = a' r) ∧
      (∀ r, (e ⟨b r, Or.inr (mem_range_self r)⟩ : Y) = b' r) := by
  let q : C(unitInterval ⊕ unitInterval, ↥(range a ∪ range b)) :=
    ⟨Sum.elim (fun r => ⟨a r, Or.inl (mem_range_self r)⟩)
      (fun r => ⟨b r, Or.inr (mem_range_self r)⟩),
      continuous_sum_dom.mpr ⟨a.continuous.subtype_mk _, b.continuous.subtype_mk _⟩⟩
  let q' : C(unitInterval ⊕ unitInterval, ↥(range a' ∪ range b')) :=
    ⟨Sum.elim (fun r => ⟨a' r, Or.inl (mem_range_self r)⟩)
      (fun r => ⟨b' r, Or.inr (mem_range_self r)⟩),
      continuous_sum_dom.mpr ⟨a'.continuous.subtype_mk _, b'.continuous.subtype_mk _⟩⟩
  have hqs : Function.Surjective q := by
    rintro ⟨x, (⟨r, rfl⟩ | ⟨r, rfl⟩)⟩
    · exact ⟨Sum.inl r, rfl⟩
    · exact ⟨Sum.inr r, rfl⟩
  have hq's : Function.Surjective q' := by
    rintro ⟨x, (⟨r, rfl⟩ | ⟨r, rfl⟩)⟩
    · exact ⟨Sum.inl r, rfl⟩
    · exact ⟨Sum.inr r, rfl⟩
  have hrel : ∀ r s, q r = q s ↔ q' r = q' s := by
    intro r s
    rw [Subtype.ext_iff, Subtype.ext_iff]
    rcases r with r | r <;> rcases s with s | s
    · change a r = a s ↔ a' r = a' s
      simp only [ha.eq_iff, ha'.eq_iff]
    · change a r = b s ↔ a' r = b' s
      simp only [arcPair_cross_eq_iff a b ha hb h0 h1 hcross,
        arcPair_cross_eq_iff a' b' ha' hb' h0' h1' hcross']
    · change b r = a s ↔ b' r = a' s
      rw [eq_comm (a := b r), eq_comm (a := b' r)]
      simp only [arcPair_cross_eq_iff a b ha hb h0 h1 hcross,
        arcPair_cross_eq_iff a' b' ha' hb' h0' h1' hcross']
    · change b r = b s ↔ b' r = b' s
      simp only [hb.eq_iff, hb'.eq_iff]
  obtain ⟨e, he⟩ := homeomorph_of_same_fibers q q' hqs hq's hrel
  exact ⟨e, fun r => congrArg Subtype.val (he (Sum.inl r)),
    fun r => congrArg Subtype.val (he (Sum.inr r))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.arcReal, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:114-116, lib 73afa41051ce.
/-- Extend an interval map constantly beyond its endpoints. -/
noncomputable def arcReal (a : C(unitInterval, Schoenflies.Plane)) (r : ℝ) : Schoenflies.Plane :=
  a (projIcc 0 1 zero_le_one r)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.arcReal_coe, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:118-119, lib 73afa41051ce.
@[simp] theorem arcReal_coe (a : C(unitInterval, Schoenflies.Plane)) (r : unitInterval) :
    arcReal a r = a r := by simp [arcReal, projIcc_val]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isArcBetween_range, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:121-136, lib 73afa41051ce.
theorem isArcBetween_range (a : C(unitInterval, Schoenflies.Plane))
    (ha : Function.Injective a) : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsArcBetween (range a) (a 0) (a 1) := by
  refine ⟨arcReal a, ?_, ?_, ?_, ?_, ?_⟩
  · exact (a.continuous.comp continuous_projIcc).continuousOn
  · intro r hr s hs hrs
    simpa only [arcReal, projIcc_of_mem zero_le_one hr,
      projIcc_of_mem zero_le_one hs, Subtype.mk.injEq] using ha hrs
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mem_range_self _
    · rintro ⟨r, rfl⟩
      exact ⟨r, r.property, arcReal_coe a r⟩
  · simpa using arcReal_coe a 0
  · simpa using arcReal_coe a 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isJordanCurve_arcPair, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPair.lean:138-150, lib 73afa41051ce.
/-- Two arcs with common endpoints and otherwise disjoint images form a
Jordan curve. -/
theorem isJordanCurve_arcPair (a b : C(unitInterval, Schoenflies.Plane))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hcross : ∀ r s, a r = b s → r = 0 ∨ r = 1) :
    _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsJordanCurve (range a ∪ range b) := by
  apply _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsJordanCurve.of_two_arcs (isArcBetween_range a ha)
    (by simpa only [← h0, ← h1] using (isArcBetween_range b hb).reverse)
  rintro x ⟨r, rfl⟩ ⟨s, hs⟩
  rcases hcross r s hs.symm with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
