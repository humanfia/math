import Submission.Obl.hs304_regular_ball_global_form_normalization.PairingVanishing
import Submission.Obl.hs304_regular_ball_global_form_normalization.ChartTopology

/-! Local vanishing on every smaller chart, including literal Euclidean balls. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

local instance ballVanishDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance ballVanishLocalTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Zero after one actual open restriction remains zero in every chart
whose image is contained in that open neighbourhood. -/
theorem restriction_map_zero_of_range_subset
    {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X : TestSpace) {A B : LocalCategory (L X)} (f : A ⟶ B)
    (N : Opens X.top)
    (h : (M.restrict X (openSpace X N) (neighbourhoodInclusion X N)
      (neighbourhoodInclusion_open X N)).functor.map f = 0)
    (V : TestSpace) (i : C(V.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (hN : Set.range i ⊆ N) : (M.restrict X V i hi).functor.map f = 0 := by
  let n := neighbourhoodInclusion X N
  let hn := neighbourhoodInclusion_open X N
  let g := neighbourhoodFactor N i hN
  let hg := neighbourhoodFactor_open N i hN hi
  let R := M.restrict X (openSpace X N) n hn
  let S := M.restrict (openSpace X N) V g hg
  letI := S.additive
  let c : R.functor ⋙ S.functor ≅ (M.restrict X V i hi).functor :=
    (Classical.choice (M.restrictionComposition X (openSpace X N) V
    n g hn hg (show Topology.IsOpenEmbedding (n.comp g) from hi))).iso
  apply (cancel_epi (c.hom.app A)).mp
  rw [comp_zero, ← c.hom.naturality]
  change S.functor.map (R.functor.map f) ≫ c.hom.app B = 0
  rw [h, S.functor.map_zero, zero_comp]

/-- Finitely many pure-degree morphisms vanish in every actual smaller chart
inside a single common neighbourhood. -/
theorem finite_local_pure_homs_vanish_on_charts
    {ι : Type} [Fintype ι] {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X : TestSpace)
    (A B : ι → LocalCategory (L X)) (V W : ι → FGModuleCat.{0} ℝ)
    (r s : ι → ℤ) (hrs : ∀ i, r i ≠ s i)
    (eA : ∀ i, (A i).obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (r i)).obj
      (constSheaf (V i).obj))
    (eB : ∀ i, (B i).obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (s i)).obj
      (constSheaf (W i).obj))
    (f : ∀ i, A i ⟶ B i) (x : X.top) :
    ∃ (N : Opens X.top), x ∈ N ∧ ∀ (Y : TestSpace) (i : C(Y.top, X.top))
      (hi : Topology.IsOpenEmbedding i), Set.range i ⊆ N → ∀ a,
      (M.restrict X Y i hi).functor.map (f a) = 0 := by
  obtain ⟨N, hxN, hN⟩ := finite_local_pure_homs_vanish_on_subopens M X A B V W r s
    hrs eA eB f x
  refine ⟨N, hxN, ?_⟩
  intro Y i hi hiN a
  exact restriction_map_zero_of_range_subset M X (f a) N (hN N le_rfl a) Y i hi hiN

/-- Every noncomplementary pairing block vanishes on every chart inside one
common neighbourhood. This accepts literal smaller Euclidean chart balls. -/
theorem finite_pure_pairing_blocks_vanish_on_charts
    {ι : Type} [Fintype ι] {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (X : TestSpace) (A : (M.duality X).Form)
    (P : ι → LocalCategory (L X)) (V W : ι → FGModuleCat.{0} ℝ) (r : ι → ℤ)
    (eP : ∀ i, (P i).obj ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (r i)).obj
      (constSheaf (V i).obj))
    (eDP : ∀ i, ((M.duality X).obj (P i)).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (-r i)).obj
        (constSheaf (W i).obj))
    (u : ∀ i, P i ⟶ A.obj) (x : X.top) :
    ∃ (N : Opens X.top), x ∈ N ∧ ∀ (Y : TestSpace) (i : C(Y.top, X.top))
      (hi : Topology.IsOpenEmbedding i), Set.range i ⊆ N →
      ∀ a b, r a + r b ≠ 0 →
        let R := M.restrict X Y i hi
        R.functor.map (u a) ≫ (R.toDualityFunctor.mapForm A).pairing.hom ≫
          (M.duality Y).map (R.functor.map (u b)) = 0 := by
  classical
  let J := {p : ι × ι // r p.1 + r p.2 ≠ 0}
  have hdeg (p : J) : r p.val.1 ≠ -r p.val.2 := by
    have hp := p.property
    omega
  obtain ⟨N, hxN, hN⟩ := finite_local_pure_homs_vanish_on_charts M X
    (fun p : J => P p.val.1) (fun p : J => (M.duality X).obj (P p.val.2))
    (fun p : J => V p.val.1) (fun p : J => W p.val.2)
    (fun p : J => r p.val.1) (fun p : J => -r p.val.2) hdeg
    (fun p : J => eP p.val.1) (fun p : J => eDP p.val.2)
    (fun p : J => u p.val.1 ≫ A.pairing.hom ≫ (M.duality X).map (u p.val.2)) x
  refine ⟨N, hxN, ?_⟩
  intro Y i hi hiN a b hab
  exact map_pairing_block_eq_zero (M.restrict X Y i hi).toDualityFunctor A (u a) (u b)
    (hN Y i hi hiN ⟨(a, b), hab⟩)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
