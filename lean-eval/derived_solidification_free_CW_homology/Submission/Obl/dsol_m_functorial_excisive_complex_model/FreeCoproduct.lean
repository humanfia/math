import Submission.Obl.dsol_gen_free_resolution.FreeCover
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.Embedding.CochainComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Submission.Obl.dsol_gen_free_resolution

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

lemma freeCoproduct_biprod {M N : LightCondAb} (hM : FreeCoproduct M) (hN : FreeCoproduct N) :
    FreeCoproduct (M ⊞ N) := by
  obtain ⟨J, S, i, ⟨hi⟩⟩ := hM
  obtain ⟨K, T, j, ⟨hj⟩⟩ := hN
  let U : J ⊕ K → LightProfinite.{0} := Sum.elim S T
  let ι : ∀ a : J ⊕ K, (LightCondensed.free ℤ).obj (U a).toCondensed ⟶ M ⊞ N :=
    Sum.rec (fun a ↦ i a ≫ biprod.inl) (fun a ↦ j a ≫ biprod.inr)
  refine ⟨J ⊕ K, U, ι, ⟨?_⟩⟩
  refine Cofan.IsColimit.mk _
    (fun c ↦ biprod.desc
      (hi.desc (Cofan.mk c.pt (fun a ↦ c.inj (Sum.inl a))))
      (hj.desc (Cofan.mk c.pt (fun a ↦ c.inj (Sum.inr a))))) ?_ ?_
  · intro c a
    cases a with
    | inl a =>
      dsimp [ι]
      rw [Category.assoc, biprod.inl_desc]
      exact hi.fac _ ⟨a⟩
    | inr a =>
      dsimp [ι]
      rw [Category.assoc, biprod.inr_desc]
      exact hj.fac _ ⟨a⟩
  · intro c f hf
    apply biprod.hom_ext'
    · apply hi.hom_ext
      intro a
      rw [biprod.inl_desc, hi.fac]
      simpa [ι, Category.assoc] using hf (Sum.inl a.as)
    · apply hj.hom_ext
      intro a
      rw [biprod.inr_desc, hj.fac]
      simpa [ι, Category.assoc] using hf (Sum.inr a.as)

lemma freeCoproduct_complex_biprod {K L : CochainComplex LightCondAb ℤ}
    (hK : ∀ n, FreeCoproduct (K.X n)) (hL : ∀ n, FreeCoproduct (L.X n)) (n : ℤ) :
    FreeCoproduct ((K ⊞ L).X n) :=
  (freeCoproduct_biprod (hK n) (hL n)).of_iso
    ((HomologicalComplex.eval LightCondAb (.up ℤ) n).mapBiprod K L).symm

lemma complex_biprod_strictlyLE (K L : CochainComplex LightCondAb ℤ)
    (b : ℤ) [K.IsStrictlyLE b] [L.IsStrictlyLE b] : (K ⊞ L).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  exact ((biprod_isZero_iff _ _).2
    ⟨K.isZero_of_isStrictlyLE b n hn, L.isZero_of_isStrictlyLE b n hn⟩).of_iso
      ((HomologicalComplex.eval LightCondAb (.up ℤ) n).mapBiprod K L)

lemma freeCoproduct_mappingCone {K L : CochainComplex LightCondAb ℤ} (f : K ⟶ L)
    (hK : ∀ n, FreeCoproduct (K.X n)) (hL : ∀ n, FreeCoproduct (L.X n)) (n : ℤ) :
    FreeCoproduct ((CochainComplex.mappingCone f).X n) :=
  (freeCoproduct_biprod (hK (n + 1)) (hL n)).of_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm

lemma mappingCone_strictlyLE {K L : CochainComplex LightCondAb ℤ} (f : K ⟶ L)
    (b : ℤ) [K.IsStrictlyLE b] [L.IsStrictlyLE b] :
    (CochainComplex.mappingCone f).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyLE b (n + 1) (by omega), L.isZero_of_isStrictlyLE b n hn⟩

end Submission.Obl.dsol_m_functorial_excisive_complex_model
