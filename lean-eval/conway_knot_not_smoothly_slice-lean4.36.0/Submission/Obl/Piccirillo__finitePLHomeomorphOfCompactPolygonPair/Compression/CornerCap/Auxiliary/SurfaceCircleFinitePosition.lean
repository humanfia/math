-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfaceCircleFinitePosition.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition.ArcBridge
section

open Set
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.ArcBridge.subarc, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcBridge.lean:17-19, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Set | variable {X : Type*} [TopologicalSpace X]
/-- A subarc with its exact affine interval parametrization. -/
def subarc (a : C(unitInterval, X)) (u v : unitInterval) : C(unitInterval, X) :=
  a.comp ⟨Icc.convexComb u v, Icc.continuous_convexComb _ _⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.ArcBridge.subarc_zero, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcBridge.lean:24-25, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Set | variable {X : Type*} [TopologicalSpace X]
theorem subarc_zero (a : C(unitInterval, X)) (u v : unitInterval) :
    subarc a u v 0 = a u := by simp [subarc]

attribute [local simp] subarc_zero

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.ArcBridge.subarc_one, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcBridge.lean:27-28, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Set | variable {X : Type*} [TopologicalSpace X]
theorem subarc_one (a : C(unitInterval, X)) (u v : unitInterval) :
    subarc a u v 1 = a v := by simp [subarc]

attribute [local simp] subarc_one

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.ArcBridge.strictMono_convexComb, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcBridge.lean:30-37, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Set | variable {X : Type*} [TopologicalSpace X]
theorem strictMono_convexComb {u v : unitInterval} (huv : u < v) :
    StrictMono (Icc.convexComb u v) := by
  intro t s hts
  have huv' : (u : ℝ) < v := huv
  have hts' : (t : ℝ) < s := hts
  change (1 - (t : ℝ)) * u + (t : ℝ) * v <
    (1 - (s : ℝ)) * u + (s : ℝ) * v
  nlinarith [mul_pos (sub_pos.mpr huv') (sub_pos.mpr hts')]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.ArcBridge.subarc_injective, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcBridge.lean:39-41, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position.ArcBridge | open Set | variable {X : Type*} [TopologicalSpace X]
theorem subarc_injective (a : C(unitInterval, X)) (ha : Function.Injective a)
    {u v : unitInterval} (huv : u < v) : Function.Injective (subarc a u v) :=
  ha.comp (strictMono_convexComb huv).injective

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition.ArcBridge

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition
section

open Set
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.homeomorph_of_same_fibers, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcPair.lean:19-45, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Set | variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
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
--   Submission.Obl.hs_surface_circle_finite_position.arcPair_cross_eq_iff, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcPair.lean:47-62, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Set | variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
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
--   Submission.Obl.hs_surface_circle_finite_position.exists_homeomorph_arcPair, obligation o106, Submission/Obl/hs_surface_circle_finite_position/ArcPair.lean:64-110, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Set | variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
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

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition
