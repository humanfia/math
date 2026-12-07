-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/SheafKernels.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- Sections of the sheaf biproduct, with their actual two projections. -/
def sheafBiprodSectionsEquiv (R : Type) [Ring R] (X : TopCat.{0})
    (F G : X.Sheaf (ModuleCat.{0} R)) (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    ((F ⊞ G).obj.obj U) ≃ₗ[R] (F.obj.obj U × G.obj.obj U) where
  toFun t := ((biprod.fst : F ⊞ G ⟶ F).hom.app U t,
    (biprod.snd : F ⊞ G ⟶ G).hom.app U t)
  invFun t := (biprod.inl : F ⟶ F ⊞ G).hom.app U t.1 +
    (biprod.inr : G ⟶ F ⊞ G).hom.app U t.2
  map_add' _ _ := by ext <;> apply map_add
  map_smul' _ _ := by ext <;> apply map_smul
  left_inv t := by
    have h := congrArg (fun m : F ⊞ G ⟶ F ⊞ G => (m.hom.app U).hom t)
      (biprod.total (X := F) (Y := G))
    exact h
  right_inv t := by
    have h11 := congrArg (fun m : F ⟶ F => (m.hom.app U).hom t.1)
      (biprod.inl_fst (X := F) (Y := G))
    have h12 := congrArg (fun m : G ⟶ F => (m.hom.app U).hom t.2)
      (biprod.inr_fst (X := F) (Y := G))
    have h21 := congrArg (fun m : F ⟶ G => (m.hom.app U).hom t.1)
      (biprod.inl_snd (X := F) (Y := G))
    have h22 := congrArg (fun m : G ⟶ G => (m.hom.app U).hom t.2)
      (biprod.inr_snd (X := F) (Y := G))
    change ((biprod.fst : F ⊞ G ⟶ F).hom.app U).hom
      (((biprod.inl : F ⟶ F ⊞ G).hom.app U).hom t.1) = t.1 at h11
    change ((biprod.fst : F ⊞ G ⟶ F).hom.app U).hom
      (((biprod.inr : G ⟶ F ⊞ G).hom.app U).hom t.2) = 0 at h12
    change ((biprod.snd : F ⊞ G ⟶ G).hom.app U).hom
      (((biprod.inl : F ⟶ F ⊞ G).hom.app U).hom t.1) = 0 at h21
    change ((biprod.snd : F ⊞ G ⟶ G).hom.app U).hom
      (((biprod.inr : G ⟶ F ⊞ G).hom.app U).hom t.2) = t.2 at h22
    apply Prod.ext
    · change ((biprod.fst : F ⊞ G ⟶ F).hom.app U).hom _ = _
      rw [map_add, h11, h12]
      exact add_zero _
    · change ((biprod.snd : F ⊞ G ⟶ G).hom.app U).hom _ = _
      rw [map_add, h21, h22]
      exact zero_add _

/-- Exactness with an injective first map on every section module gives the
actual kernel in the category of sheaves. Surjectivity on sections is not
required. -/
theorem sheaf_exact_and_mono_of_sections (R : Type) [Ring R] (X : TopCat.{0})
    (S : ShortComplex (X.Sheaf (ModuleCat.{0} R)))
    (h : ∀ U, Function.Exact (S.f.hom.app U).hom (S.g.hom.app U).hom)
    (hinj : ∀ U, Function.Injective (S.f.hom.app U).hom) : S.Exact ∧ Mono S.f := by
  apply S.exact_and_mono_f_iff_f_is_kernel.mpr
  refine ⟨?_⟩
  apply isLimitOfReflects (TopCat.Sheaf.forget (ModuleCat.{0} R) X)
  apply (KernelFork.isLimitMapConeEquiv _ _).2
  apply evaluationJointlyReflectsLimits _
  intro U
  apply (KernelFork.isLimitMapConeEquiv _ _).2
  exact ModuleCat.isLimitKernelFork _ _ (h U) (hinj U)

theorem sheaf_exact_of_sections (R : Type) [Ring R] (X : TopCat.{0})
    (S : ShortComplex (X.Sheaf (ModuleCat.{0} R)))
    (h : ∀ U, Function.Exact (S.f.hom.app U).hom (S.g.hom.app U).hom)
    (hinj : ∀ U, Function.Injective (S.f.hom.app U).hom) : S.Exact :=
  (sheaf_exact_and_mono_of_sections R X S h hinj).1

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
