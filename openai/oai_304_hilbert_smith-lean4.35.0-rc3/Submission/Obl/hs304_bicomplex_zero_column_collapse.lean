import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_bicomplex_column_zero_homology_surjective
import Submission.Obl.hs304_bicomplex_column_zero_homology_kernel

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_bicomplex_zero_column_collapse

noncomputable section

/-- The zero column includes into the signed total complex as a chain complex. -/
def columnZeroInclusion
    (D : HomologicalComplex₂ (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    D.X 0 ⟶ D.total (ComplexShape.down ℕ) :=
  ChainComplex.ofHom (fun q => D.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q))
    (fun q => by
      rw [HomologicalComplex₂.total_d, Preadditive.comp_add, D.ι_D₁, D.ι_D₂]
      rw [D.d₁_eq_zero _ _ _ _ (by simp)]
      rw [D.d₂_eq (ComplexShape.down ℕ) 0
        (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) q (Nat.zero_add q)]
      simp)

end

end Submission.Obl.hs304_bicomplex_zero_column_collapse

/-- Two finite staircase arguments identify total homology with the zero-column E2 term. -/
theorem Submission.hs304_bicomplex_zero_column_collapse :
    ∀ D : HomologicalComplex₂ (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ),
      (∀ p q : ℕ, 0 < p → Subsingleton
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
          (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology p)) →
      ∀ n : ℕ, Nonempty
        (((HomologicalComplex₂.total D (ComplexShape.down ℕ)).homology n) ≅
          ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
            (ComplexShape.down ℕ) n).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology 0)) := by
  intro D hD n
  let j := Submission.Obl.hs304_bicomplex_zero_column_collapse.columnZeroInclusion D
  have hj (q : ℕ) : j.f q = D.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q) := rfl
  have hsurj := Submission.hs304_bicomplex_column_zero_homology_surjective D hD j hj n
  have hker := Submission.hs304_bicomplex_column_zero_homology_kernel D hD j hj n
  let K := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) n).mapHomologicalComplex (ComplexShape.down ℕ)).obj D
  have hexact : Function.Exact (K.d 1 0).hom (HomologicalComplex.homologyMap j n).hom :=
    LinearMap.exact_iff.mpr hker
  let hcok := ModuleCat.isColimitCokernelCofork (K.d 1 0)
    (HomologicalComplex.homologyMap j n) hexact hsurj
  let e : K.opcycles 0 ≅ (D.total (ComplexShape.down ℕ)).homology n :=
    IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp)) hcok
  exact ⟨(ChainComplex.isoHomologyι₀ K ≪≫ e).symm⟩
