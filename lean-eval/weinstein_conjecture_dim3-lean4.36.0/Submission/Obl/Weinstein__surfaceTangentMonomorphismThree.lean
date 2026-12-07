import Mathlib
import ChallengeDeps
import Submission.Obl.Weinstein__surfaceTangentMonomorphismThree.Secants
import Submission.Obl.Weinstein__translatedSecantFiberCount
import Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare
import Submission.Obl.Weinstein__repairRegularPlaneProjection

/-! # Projecting the tangent planes of a compact surface to three-space -/

open Set Function
open scoped Manifold ContDiff

namespace Submission.Obl.Weinstein__surfaceTangentMonomorphismThree

/-- Swapping the two points exchanges the two orderings of each unordered double point. -/
theorem even_ordered_double_points {X F : Type*} (C : Set X) (f : X → F) :
    Even (Set.ncard {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}) := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let S := {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}
  let A := {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 < p.2 ∧ f p.1 = f p.2}
  change Even S.ncard
  obtain hfin | hinf := S.finite_or_infinite
  · have hpart : S = A ∪ Prod.swap '' A := by
      ext p
      constructor
      · rintro ⟨hx, hy, hne, he⟩
        obtain hlt | hgt := lt_or_gt_of_ne hne
        · exact Or.inl ⟨hx, hy, hlt, he⟩
        · exact Or.inr ⟨p.swap, ⟨hy, hx, hgt, he.symm⟩, Prod.swap_swap p⟩
      · rintro (hp | ⟨q, hq, rfl⟩)
        · exact ⟨hp.1, hp.2.1, hp.2.2.1.ne, hp.2.2.2⟩
        · exact ⟨hq.2.1, hq.1, hq.2.2.1.ne', hq.2.2.2.symm⟩
    have hd : Disjoint A (Prod.swap '' A) := by
      rw [Set.disjoint_left]
      rintro _ hp ⟨q, hq, rfl⟩
      exact lt_asymm hq.2.2.1 hp.2.2.1
    rw [hpart] at hfin ⊢
    rw [ncard_union_eq hd (hfin.subset subset_union_left) (hfin.subset subset_union_right),
      ncard_image_of_injective A Prod.swap_injective]
    exact ⟨_, rfl⟩
  · simp [hinf.ncard]

end Submission.Obl.Weinstein__surfaceTangentMonomorphismThree

open Submission.Obl.Weinstein__surfaceTangentMonomorphismThree

local notation "I₂" => 𝓘(ℝ, Fin 2 → ℝ)
local notation "I₄" => 𝓘(ℝ, Fin 4 → ℝ)

theorem Submission.Weinstein.surfaceTangentMonomorphismThree : ∀ (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin 2 → ℝ) X] [IsManifold (modelWithCornersSelf ℝ (Fin 2 → ℝ)) ((⊤ : ENat) : WithTop ENat) X] [T2Space X] [CompactSpace X], ∃ a : (x : X) → TangentSpace (modelWithCornersSelf ℝ (Fin 2 → ℝ)) x →ₗ[ℝ] (Fin 3 → ℝ), Continuous (fun p : TangentBundle (modelWithCornersSelf ℝ (Fin 2 → ℝ)) X => a p.1 p.2) ∧ ∀ x : X, Function.Injective (a x) := by
  intro X _ _ _ _ _
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (Fin 2 → ℝ) X
  obtain ⟨f, hf, hi, hdouble⟩ := exists_self_transverse_immersion_four X
  obtain ⟨v, hv, hreg⟩ := exists_regular_velocity_four X hf
  obtain ⟨hfin, t, _, ht, hcount⟩ :=
    Submission.Weinstein.translatedSecantFiberCount X f hf hi hdouble v hv hreg
  let G (p : X × X) := f p.1 - f p.2
  let D := {x : X | ∃ u : TangentSpace I₂ x, mfderiv I₂ I₄ f x u = v}
  have hG : ContMDiff ((I₂).prod I₂) I₄ ∞ G :=
    (hf.comp contMDiff_fst).sub (hf.comp contMDiff_snd)
  have heven (x : X) : Even ((connectedComponent x ∩ D).ncard) := by
    have h := Submission.Weinstein.evenRegularFiberOnSurfaceSquare X G hG (t • v) ht
      (connectedComponent x) isClopen_connectedComponent
    rw [hcount x] at h
    exact (Nat.even_add.mp h).mpr (even_ordered_double_points (connectedComponent x) f)
  obtain ⟨L, _, hL⟩ := exists_projection_along (n := 3) (Module.finrank_fin_fun ℝ) hv
  let B (x : X) := (mfderiv I₂ I₄ f x).toLinearMap
  have hU (x : X) (_ : x ∈ (univ : Set X)) :
      Even ((connectedComponentIn univ x ∩ D).ncard) := by
    simpa only [connectedComponentIn_univ] using heven x
  obtain ⟨a, ha, hai, _⟩ := Submission.Weinstein.repairRegularPlaneProjection X B hi
    (contMDiff_velocity hf) v hv hreg hfin univ isOpen_univ (subset_univ _) hU L hL
  exact ⟨a, ha, hai⟩
