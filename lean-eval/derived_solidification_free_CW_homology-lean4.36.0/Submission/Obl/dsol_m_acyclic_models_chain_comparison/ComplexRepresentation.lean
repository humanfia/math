import Mathlib
import ChallengeDeps

/-! Representatives of maps from projective complexes. -/

noncomputable section

open CategoryTheory

namespace Submission.Obl.dsol_m_acyclic_models_chain_comparison

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

theorem Q_map_surjective_of_isKProjective (K L : CochainComplex C ℤ) [K.IsKProjective] :
    Function.Surjective (DerivedCategory.Q.map : (K ⟶ L) → _) := by
  let eK := (DerivedCategory.quotientCompQhIso C).app K
  let eL := (DerivedCategory.quotientCompQhIso C).app L
  intro f
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).surjective (eK.hom ≫ f ≫ eL.inv)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  apply (cancel_epi eK.hom).mp
  calc
    eK.hom ≫ DerivedCategory.Q.map g =
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map g) ≫ eL.hom :=
      (DerivedCategory.quotientCompQhIso_hom_naturality g).symm
    _ = eK.hom ≫ f := by rw [hg]; simp

/-- A derived identification with a projective single object admits a strict
quasi-isomorphism from that single complex. -/
theorem exists_quasiIso_from_projective_single
    (R : C) [Projective R] (K : CochainComplex C ℤ) (n : ℤ)
    (e : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor C n).obj R) :
    ∃ a : (CochainComplex.singleFunctor C n).obj R ⟶ K, QuasiIso a := by
  let P := (CochainComplex.singleFunctor C n).obj R
  have : ∀ k, Projective (P.X k) := by intro k; infer_instance
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P n
  obtain ⟨a, ha⟩ := Q_map_surjective_of_isKProjective P K e.inv
  refine ⟨a, (DerivedCategory.isIso_Q_map_iff_quasiIso C a).mp ?_⟩
  rw [ha]
  infer_instance

end Submission.Obl.dsol_m_acyclic_models_chain_comparison
