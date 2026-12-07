import Submission.Obl.hs304_bicomplex_column_zero_homology_surjective
import Submission.Obl.hs304_bicomplex_column_zero_homology_kernel.Kernel

/-!
# Bicomplex collapse with rational coefficients

The accepted finite-filtration and staircase lemmas are polymorphic in
the coefficient ring. Here they are assembled for rational modules.
-/

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits
open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence
open Submission.Obl.hs304_bicomplex_column_zero_homology_surjective

noncomputable section

abbrev RationalBicomplex := Bicomplex (R := ℚ)

variable {R : Type} [CommRing R]

local instance downNatTotalSymmetry :
    TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    intro p p' h q
    change p' + 1 = p at h
    subst p
    change (-1 : ℤˣ) ^ ((p' + 1) * q) * 1 =
      (-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ (p' * q)
    rw [mul_one, Nat.add_mul, one_mul, pow_add, mul_comm]
  σ_ε₂ := by
    intro p q q' h
    change q' + 1 = q at h
    subst q
    change (-1 : ℤˣ) ^ (p * (q' + 1)) * (-1 : ℤˣ) ^ p =
      1 * (-1 : ℤˣ) ^ (p * q')
    rw [Nat.mul_add, mul_one, pow_add, one_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- Inclusion of the zeroth column into the signed total complex. -/
def columnZeroInclusion (D : Bicomplex (R := R)) : D.X 0 ⟶ total D :=
  ChainComplex.ofHom (fun q => D.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q))
    (fun q => by
      rw [HomologicalComplex₂.total_d, Preadditive.comp_add, D.ι_D₁, D.ι_D₂]
      rw [D.d₁_eq_zero _ _ _ _ (by simp)]
      rw [D.d₂_eq (ComplexShape.down ℕ) 0
        (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) q (Nat.zero_add q)]
      simp)

theorem columnZero_homology_surjective (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage D p q)) (n : ℕ) :
    Function.Surjective (HomologicalComplex.homologyMap (columnZeroInclusion D) n) := by
  intro a
  have ha : a ∈ homologyFiltration D n (n + 1) := by
    rw [homologyFiltration_top]
    trivial
  obtain ⟨z, hz⟩ := filtration_le_one D hD n (n + 1) le_rfl ha
  obtain ⟨y, hy⟩ := filtered_one_in_image D (columnZeroInclusion D) (fun _ => rfl) n z
  exact ⟨y, hy.trans hz⟩

theorem columnZero_homology_kernel (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage D p q)) (n : ℕ) :
    LinearMap.ker (HomologicalComplex.homologyMap (columnZeroInclusion D) n).hom =
      LinearMap.range (HomologicalComplex.homologyMap (D.d 1 0) n).hom := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ :=
      Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.toHomology_surjective
        (D.X 0) n z
    have hzero :
        Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.toHomology
          (total D) n
          (Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.map
            (columnZeroInclusion D) n x) = 0 := by
      rw [← Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.naturality]
      exact hz
    obtain ⟨w, hw⟩ :=
      (Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.toHomology_eq_zero_iff
        _ _ _).mp hzero
    rw [Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.map_val] at hw
    obtain ⟨a, ha⟩ :=
      Submission.Obl.hs304_bicomplex_column_zero_homology_kernel.column_zero_boundary_lift
        D hD (columnZeroInclusion D) (fun _ => rfl) n x w hw
    exact ⟨_, ha⟩
  · rintro z ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ :=
      Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles.toHomology_surjective
        (D.X 1) n a
    exact Submission.Obl.hs304_bicomplex_column_zero_homology_kernel.column_one_image_zero
      D (columnZeroInclusion D) (fun _ => rfl) n x

/-- If the second page is concentrated in column zero, total homology
identifies with that column's second-page term. -/
def zeroColumnCollapse (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage D p q)) (n : ℕ) :
    (total D).homology n ≅ secondPage D 0 n := by
  let j := columnZeroInclusion D
  let K := columnHomology D n
  have hexact : Function.Exact (K.d 1 0).hom (HomologicalComplex.homologyMap j n).hom :=
    LinearMap.exact_iff.mpr (columnZero_homology_kernel D hD n)
  let hcok := ModuleCat.isColimitCokernelCofork (K.d 1 0)
    (HomologicalComplex.homologyMap j n) hexact (columnZero_homology_surjective D hD n)
  let e : K.opcycles 0 ≅ (total D).homology n :=
    IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp)) hcok
  exact (ChainComplex.isoHomologyι₀ K ≪≫ e).symm

/-- If both second pages are concentrated at their zeroth column, their
surviving terms agree, via the symmetry of totalization. -/
def twoPageComparison (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage D p q))
    (hflip : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage D.flip p q))
    (n : ℕ) : secondPage D 0 n ≅ secondPage D.flip 0 n :=
  (zeroColumnCollapse D hD n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (D.totalFlipIso (ComplexShape.down ℕ)).symm ≪≫
    zeroColumnCollapse D.flip hflip n

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
