-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/RelativeLocalVanishing.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.CompactChainSupport
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Relative classes vanishing at a point vanish near it

The proof uses finite singular-chain representatives. A boundary relation
modulo the complement of one point has compact error support away from that
point, so the same relation holds on a whole neighborhood.
-/

public section

open CategoryTheory Mathoverflow1973 SingularMayerVietoris
open Set Function

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X : Type} [TopologicalSpace X]

theorem projection_boundary_apply (U : Set X) (n : ℕ) (b : (chains X).X (n + 1)) :
    ((projection U).f n).hom (((chains X).d (n + 1) n).hom b) =
      ((complex U).d (n + 1) n).hom (((projection U).f (n + 1)).hom b) := by
  exact (congrArg (fun F : (chains X).X (n + 1) ⟶ (complex U).X n => F.hom b)
    ((projection U).comm (n + 1) n)).symm

theorem map_projection_id_apply (U T : Set X) (hUT : U ⊆ T) (n : ℕ)
    (c : (chains X).X n) :
    ((map (ContinuousMap.id X) U T hUT).f n).hom (((projection U).f n).hom c) =
      ((projection T).f n).hom c := by
  have h := projection_map (ContinuousMap.id X) U T hUT
  rw [chainMap_id, Category.id_comp] at h
  exact congrArg (fun F : chains X ⟶ complex T => (F.f n).hom c) h

/-- Vanishing at a point is witnessed on some open neighborhood. -/
theorem homologyMap_eq_zero_near_point [T2Space X] (U : Set X) (x : X)
    (hx : x ∉ U) (n : ℕ) (a : homology U n)
    (ha : homologyMap (ContinuousMap.id X) U ({x}ᶜ)
      (fun y hy hyx => hx (hyx ▸ hy)) n a = 0) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      homologyMap (ContinuousMap.id X) U (U ∪ Vᶜ) (fun _ h => Or.inl h) n a = 0 := by
  obtain ⟨c, rfl⟩ := ModuleHomology.cycleClass_surjective (complex U) n a
  obtain ⟨c₀, hc₀⟩ := projection_surjective U n c.val
  have hUx : U ⊆ ({x}ᶜ : Set X) := fun y hy hyx => hx (hyx ▸ hy)
  let Fx := map (ContinuousMap.id X) U ({x}ᶜ) hUx
  change (HomologicalComplex.homologyMap Fx n).hom (ModuleHomology.cycleClass (complex U) n c) = 0 at ha
  rw [ModuleHomology.homologyMap_cycleClass] at ha
  obtain ⟨b, hb⟩ := (ModuleHomology.cycleClass_eq_zero_iff (complex ({x}ᶜ)) n _).mp ha
  simp only [ModuleHomology.mapCycles_val] at hb
  obtain ⟨b₀, hb₀⟩ := projection_surjective ({x}ᶜ) (n + 1) b
  have hcpoint : (Fx.f n).hom c.val = ((projection ({x}ᶜ)).f n).hom c₀ := by
    rw [← hc₀]
    exact map_projection_id_apply U ({x}ᶜ) hUx n c₀
  have herror : ((chains X).d (n + 1) n).hom b₀ - c₀ ∈ chainSupport ({x}ᶜ) n := by
    apply (projection_eq_zero_iff ({x}ᶜ) n _).mp
    rw [map_sub, projection_boundary_apply, hb₀, hb, hcpoint, sub_self]
  obtain ⟨V, hV, hxV, herrorV⟩ := chainSupport_avoids_neighborhood x n _ herror
  refine ⟨V, hV, hxV, ?_⟩
  let T : Set X := U ∪ Vᶜ
  have hUT : U ⊆ T := subset_union_left
  let FT := map (ContinuousMap.id X) U T hUT
  change (HomologicalComplex.homologyMap FT n).hom (ModuleHomology.cycleClass (complex U) n c) = 0
  rw [ModuleHomology.homologyMap_cycleClass]
  apply (ModuleHomology.cycleClass_eq_zero_iff (complex T) n _).mpr
  refine ⟨((projection T).f (n + 1)).hom b₀, ?_⟩
  have herrT : ((projection T).f n).hom (((chains X).d (n + 1) n).hom b₀ - c₀) = 0 :=
    (projection_eq_zero_iff T n _).mpr (chainSupport_mono subset_union_right n herrorV)
  have hbound : ((projection T).f n).hom (((chains X).d (n + 1) n).hom b₀) =
      ((projection T).f n).hom c₀ := by
    simpa only [map_sub, sub_eq_zero] using herrT
  rw [← projection_boundary_apply, hbound, ModuleHomology.mapCycles_val, ← hc₀]
  exact (map_projection_id_apply U T hUT n c₀).symm

end Submission.Seed.HSPort.hs_newman.Relative
