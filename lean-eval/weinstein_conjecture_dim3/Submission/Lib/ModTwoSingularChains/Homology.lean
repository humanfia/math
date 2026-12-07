/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Lib.ModTwoSingularChains.SingularComplex

-- Adapted from: lean-pool:HopfProblem

/-! Homology classes of finite mod-two cycles in Mathlib's singular complex.

The short-complex quotient and its naturality argument are adapted from private
declarations in LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
(LeanPool/HopfProblem/HomologyTheory/SingularMayerVietoris.lean).
-/

noncomputable section

namespace Submission.Lib.ModTwoSingularChains

open CategoryTheory
open Submission.Lib.ModTwoCech

universe u

section ShortComplex

variable (S : ShortComplex (ModuleCat.{u} F))

def shortClass : S.g.hom.ker →ₗ[F] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp S.moduleCatToCycles.range.mkQ

theorem shortClass_surjective : Function.Surjective (shortClass S) :=
  ((ModuleCat.epi_iff_surjective S.moduleCatHomologyIso.inv).mp inferInstance).comp
    S.moduleCatToCycles.range.mkQ_surjective

theorem shortClass_zero (c : S.g.hom.ker) :
    shortClass S c = 0 ↔ ∃ b : S.X₁, S.f b = c.val := by
  have hinj := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.inv).mp inferInstance
  change S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk c) = 0 ↔ _
  rw [map_eq_zero_iff _ hinj, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

variable {S} {T : ShortComplex (ModuleCat.{u} F)}

def shortMapCycles (f : S ⟶ T) : S.g.hom.ker →ₗ[F] T.g.hom.ker :=
  (S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap f ≫ T.moduleCatCyclesIso.hom).hom

theorem shortMapCycles_val (f : S ⟶ T) (c : S.g.hom.ker) :
    (shortMapCycles f c).val = f.τ₂ c.val := by
  have h : S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap f ≫ T.moduleCatCyclesIso.hom ≫
      T.moduleCatLeftHomologyData.i = S.moduleCatLeftHomologyData.i ≫ f.τ₂ := by
    rw [T.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i, S.moduleCatCyclesIso_inv_iCycles_assoc]
  exact congrArg (fun g => g.hom c) h

theorem shortClass_map (f : S ⟶ T) (c : S.g.hom.ker) :
    ShortComplex.homologyMap f (shortClass S c) = shortClass T (shortMapCycles f c) := by
  have h : S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap f =
      (S.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap f ≫ T.moduleCatCyclesIso.hom) ≫
        T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv := by
    simp only [Category.assoc, ← S.moduleCatCyclesIso_inv_π_assoc, ← T.moduleCatCyclesIso_inv_π,
      Iso.hom_inv_id_assoc]
    rw [ShortComplex.homologyπ_naturality]
  exact congrArg (fun g => g.hom c) h

end ShortComplex

variable (X : Type u) [TopologicalSpace X]

abbrev Cycles := (bd X 1).ker

theorem catCycle_iff (z : Chains X 2) :
    chainEquiv X 2 z ∈ ((singularComplex X).sc 2).g.hom.ker ↔ z ∈ Cycles X := by
  change (singularComplex X).d 2 ((ComplexShape.down ℕ).next 2) (chainEquiv X 2 z) = 0 ↔
    bd X 1 z = 0
  rw [ChainComplex.next_nat_succ 1, ← chainEquiv_bd X 1, map_eq_zero_iff _ (chainEquiv X 1).injective]

def cycleEquiv : Cycles X ≃ₗ[F] ((singularComplex X).sc 2).g.hom.ker where
  toFun c := ⟨chainEquiv X 2 c.val, (catCycle_iff X c.val).2 c.property⟩
  invFun c := ⟨(chainEquiv X 2).symm c.val, (catCycle_iff X _).1 (by simp)⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply ..)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply ..)
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)

/-- The actual class in mod-two singular homology of a finite singular two-cycle. -/
def cycleClass : Cycles X →ₗ[F] H2 X :=
  (shortClass ((singularComplex X).sc 2)).comp (cycleEquiv X).toLinearMap

theorem cycleClass_surjective : Function.Surjective (cycleClass X) :=
  (shortClass_surjective _).comp (cycleEquiv X).surjective

theorem cycleClass_zero (c : Cycles X) : cycleClass X c = 0 ↔ ∃ b : Chains X 3, bd X 2 b = c.val := by
  change shortClass _ (cycleEquiv X c) = 0 ↔ _
  rw [shortClass_zero]
  change (∃ b : (singularComplex X).X ((ComplexShape.down ℕ).prev 2),
    (singularComplex X).d ((ComplexShape.down ℕ).prev 2) 2 b = chainEquiv X 2 c.val) ↔ _
  rw [ChainComplex.prev]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(chainEquiv X 3).symm b, (chainEquiv X 2).injective ?_⟩
    rwa [chainEquiv_bd, LinearEquiv.apply_symm_apply]
  · rintro ⟨b, hb⟩
    exact ⟨chainEquiv X 3 b, (chainEquiv_bd X 2 b).symm.trans (congrArg _ hb)⟩

variable {X} {Y : Type u} [TopologicalSpace Y]

def mapCycle (f : C(X,Y)) (c : Cycles X) : Cycles Y :=
  ⟨inducedChain f 2 c.val, (inducedChain_boundary f 1 c.val).symm.trans (by
    rw [show bd X 1 c.val = 0 from c.property, map_zero])⟩

theorem cycleClass_map (f : C(X,Y)) (c : Cycles X) :
    (homologyFunctor.map (TopCat.ofHom f)) (cycleClass X c) = cycleClass Y (mapCycle f c) := by
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} F) (ComplexShape.down ℕ) 2).map (catMap f)
  change ShortComplex.homologyMap φ (shortClass _ (cycleEquiv X c)) =
    shortClass _ (cycleEquiv Y (mapCycle f c))
  rw [shortClass_map]
  congr 1
  apply Subtype.ext
  rw [shortMapCycles_val]
  exact (chainEquiv_map f 2 c.val).symm

end Submission.Lib.ModTwoSingularChains
