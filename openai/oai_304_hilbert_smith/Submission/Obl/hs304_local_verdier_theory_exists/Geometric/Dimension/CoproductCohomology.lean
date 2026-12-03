-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/CoproductCohomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Coproducts

/-!
# On a compact Hausdorff space, cohomology commutes with countable coproducts

`copMap_bijective`: for every sequence of sheaves, the comparison map from the direct
sum of the cohomologies to the cohomology of the coproduct is bijective. Proved by
dimension shifting along injective hulls, starting from compact-extending sheaves.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters DirectSum

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

/-- The injective hull sequence of a sheaf. -/
def hullSC (F : RealSheaf X) : ShortComplex (RealSheaf X) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

theorem hullSC_shortExact (F : RealSheaf X) : (hullSC F).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (by dsimp [hullSC]; infer_instance) (by dsimp [hullSC]; infer_instance)

theorem hull_compactExtension (F : RealSheaf X) :
    HasCompactSectionExtension (hullSC F).X₂ :=
  @injective_hasCompactSectionExtension ℝ _ X _ (by dsimp [hullSC]; infer_instance)

/-- `H^0` is left exact: the first map of a short exact sequence stays injective. -/
theorem H0_injective {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact) :
    Function.Injective ((H 0 X).map S.f) := by
  rw [← LinearMap.ker_eq_bot (f := ((H 0 X).map S.f).hom)]
  rw [LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, rfl⟩ := H_exact₁ hS (-1) 0 (by norm_num) y hy
  have : x = 0 := (ModuleCat.isZero_iff_subsingleton.1 (isZero_H_neg (-1) (by norm_num) _)).elim _ _
  rw [this, map_zero]

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

/-- Naturality of the comparison map for a family of sheaf maps. -/
theorem copMap_square (q : ℤ) {P Q : ℕ → RealSheaf X} (f : ∀ k, P k ⟶ Q k) :
    copMap q Q ∘ₗ DirectSum.lmap (fun k => ((H q X).map (f k)).hom) =
      ((H q X).map (Limits.Sigma.map f)).hom ∘ₗ copMap q P := by
  apply DirectSum.linearMap_ext
  intro k
  ext x
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
  change copMap q Q (DirectSum.of _ k _) = _
  rw [copMap_of]
  change _ = ((H q X).map (Limits.Sigma.map f)).hom (copMap q P (DirectSum.of _ k x))
  rw [copMap_of, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 3
  simp

/-- The family of injective hull sequences. -/
abbrev famSC (F : ℕ → RealSheaf X) : ℕ → ShortComplex (RealSheaf X) := fun k => hullSC (F k)

/-- The inclusion of one hull sequence into the coproduct sequence. -/
def famIn (F : ℕ → RealSheaf X) (k : ℕ) : famSC F k ⟶ coprodSC (famSC F) where
  τ₁ := Limits.Sigma.ι (fun k => (famSC F k).X₁) k
  τ₂ := Limits.Sigma.ι (fun k => (famSC F k).X₂) k
  τ₃ := Limits.Sigma.ι (fun k => (famSC F k).X₃) k
  comm₁₂ := by simp [coprodSC]
  comm₂₃ := by simp [coprodSC]

/-- Naturality of the comparison map with respect to connecting maps. -/
theorem copMap_δ_square (q : ℤ) (F : ℕ → RealSheaf X) :
    copMap (q + 1) (fun k => (famSC F k).X₁) ∘ₗ
      DirectSum.lmap (fun k => (Hδ (hullSC_shortExact (F k)) q (q + 1) rfl).hom) =
      (Hδ (coprodSC_shortExact (famSC F) (fun k => hullSC_shortExact (F k))) q (q + 1) rfl).hom ∘ₗ
        copMap q (fun k => (famSC F k).X₃) := by
  apply DirectSum.linearMap_ext
  intro k
  ext x
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
  change copMap (q + 1) _ (DirectSum.of _ k _) =
    (Hδ (coprodSC_shortExact (famSC F) (fun k => hullSC_shortExact (F k))) q (q + 1) rfl).hom
      (copMap q _ (DirectSum.of _ k x))
  rw [copMap_of, copMap_of]
  exact (Hδ_naturality (hullSC_shortExact (F k))
    (coprodSC_shortExact (famSC F) (fun k => hullSC_shortExact (F k))) (famIn F k) q (q + 1) rfl
    x).symm

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

theorem copMap_bijective_hull (F : ℕ → RealSheaf X) (q : ℤ) :
    Function.Bijective (copMap q (fun k => (famSC F k).X₂)) := by
  have := H_preserves_compactExtension (fun k => (famSC F k).X₂)
    (fun k => hull_compactExtension (F k)) q
  exact copMap_bijective_of_preserves q _

theorem copMap0_injective (D : ℕ → RealSheaf X) : Function.Injective (copMap 0 D) :=
  DimAlg.inj_of_inj (fun k => ((H 0 X).map (famSC D k).f).hom)
    ((H 0 X).map (coprodSC (famSC D)).f).hom (copMap 0 D) (copMap 0 (fun k => (famSC D k).X₂))
    (fun k => H0_injective (hullSC_shortExact (D k))) (copMap_bijective_hull D 0).1
    (copMap_square 0 (fun k => (famSC D k).f))

omit [CompactSpace X] [T2Space X] in
theorem H_comp_zero {S : ShortComplex (RealSheaf X)} (q : ℤ) (x : (H q X).obj S.X₁) :
    (H q X).map S.g ((H q X).map S.f x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, S.zero, Functor.map_zero]
  rfl

/-- The connecting map into the cohomology of the first term is onto when the
middle term is compact-extending, in positive degree. -/
theorem Hδ_surjective {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (hJ : HasCompactSectionExtension S.X₂) (q q' : ℤ) (h : q + 1 = q') (hq' : q' ≠ 0) :
    Function.Surjective (Hδ hS q q' h) := by
  intro y
  have hz := isZero_H_of_compactExtension S.X₂ hJ q' hq'
  exact H_exact₁ hS q q' h y ((ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _)

theorem copMap0_bijective (F : ℕ → RealSheaf X) : Function.Bijective (copMap 0 F) :=
  DimAlg.ker_bijective (fun k => ((H 0 X).map (famSC F k).f).hom)
    (fun k => ((H 0 X).map (famSC F k).g).hom)
    ((H 0 X).map (coprodSC (famSC F)).f).hom ((H 0 X).map (coprodSC (famSC F)).g).hom
    (copMap 0 F) (copMap 0 (fun k => (famSC F k).X₂)) (copMap 0 (fun k => (famSC F k).X₃))
    (fun k => H0_injective (hullSC_shortExact (F k)))
    (fun k y hy => H_exact₂ (hullSC_shortExact (F k)) 0 y hy)
    (H0_injective (coprodSC_shortExact (famSC F) (fun k => hullSC_shortExact (F k))))
    (fun x => H_comp_zero 0 x)
    (copMap_bijective_hull F 0) (copMap0_injective _)
    (copMap_square 0 (fun k => (famSC F k).f)) (copMap_square 0 (fun k => (famSC F k).g))

theorem copMap_bijective_succ (q : ℤ) (hq : 0 ≤ q)
    (ih : ∀ D : ℕ → RealSheaf X, Function.Bijective (copMap q D)) (F : ℕ → RealSheaf X) :
    Function.Bijective (copMap (q + 1) F) := by
  have hcop := coprodSC_shortExact (famSC F) (fun k => hullSC_shortExact (F k))
  have hJcop : HasCompactSectionExtension (coprodSC (famSC F)).X₂ :=
    hasCompactSectionExtension_coproduct _ (fun k => hull_compactExtension (F k))
  exact DimAlg.coker_bijective (fun k => ((H q X).map (famSC F k).g).hom)
    (fun k => (Hδ (hullSC_shortExact (F k)) q (q + 1) rfl).hom)
    ((H q X).map (coprodSC (famSC F)).g).hom (Hδ hcop q (q + 1) rfl).hom
    (copMap q (fun k => (famSC F k).X₂)) (copMap q (fun k => (famSC F k).X₃)) (copMap (q + 1) F)
    (fun k => Hδ_surjective (hullSC_shortExact (F k)) (hull_compactExtension (F k)) q (q + 1)
      rfl (by omega))
    (fun k x => H_comp_δ (hullSC_shortExact (F k)) q (q + 1) rfl x)
    (Hδ_surjective hcop hJcop q (q + 1) rfl (by omega))
    (fun y hy => H_exact₃ hcop q (q + 1) rfl y hy)
    (copMap_bijective_hull F q).2 (ih _)
    (copMap_square q (fun k => (famSC F k).g)) (copMap_δ_square q F)

/-- On a compact Hausdorff space, cohomology commutes with countable coproducts. -/
theorem copMap_bijective (q : ℤ) (F : ℕ → RealSheaf X) : Function.Bijective (copMap q F) := by
  rcases lt_or_ge q 0 with hq | hq
  · have h₁ : ∀ k, Subsingleton ((H q X).obj (F k)) := fun k =>
      ModuleCat.isZero_iff_subsingleton.1 (isZero_H_neg q hq (F k))
    have h₂ : Subsingleton ((H q X).obj (∐ F)) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_H_neg q hq _)
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · induction q, hq using Int.leInduction generalizing F with
    | base => exact copMap0_bijective F
    | succ n hn ih => exact copMap_bijective_succ n hn (fun D => ih D) F

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
