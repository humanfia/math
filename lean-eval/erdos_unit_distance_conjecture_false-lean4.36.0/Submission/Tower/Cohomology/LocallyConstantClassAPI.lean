import Submission.Tower.Cohomology.LocallyConstantCochains
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Concrete classes for locally constant cohomology

This file presents the homology of the locally constant inhomogeneous
cochain complex as cocycles modulo coboundaries.  The concrete quotient is
useful when a torsion cohomology class must be represented together with a
cochain witnessing its torsion.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace Submission.Tower.LocallyConstantClassAPI

open CategoryTheory
open LocallyConstantCochains

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type) [AddCommGroup A]

/-- Locally constant cocycles in degree `n`. -/
def Cocycles (n : ℕ) : Submodule ℤ (Cochain G A n) :=
  LinearMap.ker (d G A n)

/-- Locally constant coboundaries in degree `n`. -/
def Coboundaries : (n : ℕ) → Submodule ℤ (Cochain G A n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (d G A n)

theorem coboundaries_le_cocycles (n : ℕ) :
    Coboundaries G A n ≤ Cocycles G A n := by
  cases n with
  | zero => exact bot_le
  | succ k =>
      simpa [Coboundaries, Cocycles] using
        (LinearMap.range_le_ker_iff.mpr (d_comp_d G A k))

/-- Coboundaries regarded as a submodule of the cocycle module. -/
def coboundariesInCocycles (n : ℕ) :
    Submodule ℤ (Cocycles G A n) :=
  (Coboundaries G A n).comap (Cocycles G A n).subtype

/-- Concrete locally constant cohomology: cocycles modulo coboundaries. -/
def Cohomology (n : ℕ) : Type :=
  Cocycles G A n ⧸ coboundariesInCocycles G A n

namespace Cohomology

noncomputable instance (n : ℕ) : AddCommGroup (Cohomology G A n) :=
  inferInstanceAs
    (AddCommGroup (Cocycles G A n ⧸ coboundariesInCocycles G A n))

noncomputable instance (n : ℕ) : Module ℤ (Cohomology G A n) :=
  inferInstanceAs
    (Module ℤ (Cocycles G A n ⧸ coboundariesInCocycles G A n))

end Cohomology

/-- The quotient map from cocycles to concrete cohomology. -/
def classMap (n : ℕ) :
    Cocycles G A n →ₗ[ℤ] Cohomology G A n :=
  (coboundariesInCocycles G A n).mkQ

theorem classMap_eq_zero_iff (n : ℕ) (c : Cocycles G A n) :
    classMap G A n c = 0 ↔
      (c : Cochain G A n) ∈ Coboundaries G A n := by
  change
    (Submodule.Quotient.mk c :
      Cocycles G A n ⧸ coboundariesInCocycles G A n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- The concrete cocycle quotient agrees with categorical homology. -/
noncomputable def cohomologyLinearEquiv (n : ℕ) :
    Cohomology G A n ≃ₗ[ℤ] ((complex G A).homology n : Type) := by
  classical
  let B : Submodule ℤ (Cochain G A n) :=
    LinearMap.ker (((complex G A).sc n).g.hom)
  have hker : B = Cocycles G A n := by
    change
      (ModuleCat.Hom.hom
        ((complex G A).d n ((ComplexShape.up ℕ).next n))).ker =
          (d G A n).ker
    rw [CochainComplex.next]
    simp [complex]
    rfl
  have hf_range :
      LinearMap.range (((complex G A).sc n).f.hom) =
        Coboundaries G A n := by
    cases n with
    | zero =>
        change
          LinearMap.range
              (ModuleCat.Hom.hom
                ((complex G A).d ((ComplexShape.up ℕ).prev 0) 0)) = ⊥
        rw [CochainComplex.prev_nat_zero]
        simp [complex]
        change LinearMap.range (0 : Cochain G A 0 →ₗ[ℤ] Cochain G A 0) = ⊥
        exact LinearMap.range_zero
    | succ m =>
        change
          LinearMap.range
              (ModuleCat.Hom.hom
                ((complex G A).d ((ComplexShape.up ℕ).prev (m + 1))
                  (m + 1))) =
            LinearMap.range (d G A m)
        rw [CochainComplex.prev_nat_succ]
        simp [complex]
        rfl
  have hbnd :
      LinearMap.range (((complex G A).sc n).moduleCatToCycles) =
        (Coboundaries G A n).comap B.subtype := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change ((((complex G A).sc n).f.hom y : (complex G A).X n) ∈
        Coboundaries G A n)
      rw [← hf_range]
      exact ⟨y, rfl⟩
    · intro hx
      change ((x.1 : (complex G A).X n) ∈ Coboundaries G A n) at hx
      rw [← hf_range] at hx
      rcases hx with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      exact hy
  let e : B ≃ₗ[ℤ] Cocycles G A n := LinearEquiv.ofEq _ _ hker
  have hmap :
      ((Coboundaries G A n).comap B.subtype).map
          (e : B →ₗ[ℤ] Cocycles G A n) =
        coboundariesInCocycles G A n := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [e, coboundariesInCocycles] using hy
    · intro hx
      refine ⟨e.symm x, ?_, ?_⟩
      · simpa [e, coboundariesInCocycles] using hx
      · exact e.apply_symm_apply x
  have hrange :
      (LinearMap.range (((complex G A).sc n).moduleCatToCycles)).map
          (e : B →ₗ[ℤ] Cocycles G A n) =
        coboundariesInCocycles G A n := by
    rw [hbnd]
    exact hmap
  let eQ :
      (B ⧸ LinearMap.range (((complex G A).sc n).moduleCatToCycles)) ≃ₗ[ℤ]
        Cohomology G A n :=
    Submodule.Quotient.equiv
      (LinearMap.range (((complex G A).sc n).moduleCatToCycles))
      (coboundariesInCocycles G A n) e hrange
  let eH :
      (B ⧸ LinearMap.range (((complex G A).sc n).moduleCatToCycles)) ≃ₗ[ℤ]
        (((complex G A).sc n).homology : Type) :=
    (((complex G A).sc n).moduleCatHomologyIso.symm.toLinearEquiv)
  exact eQ.symm.trans eH

/-- A torsion class has a cocycle representative together with a cochain
witnessing the torsion equality before passing to the quotient. -/
theorem exists_cocycle_primitive_of_nsmul_eq_zero
    (n m : ℕ) (x : Cohomology G A (n + 1)) (hx : m • x = 0) :
    ∃ (c : Cocycles G A (n + 1)) (b : Cochain G A n),
      classMap G A (n + 1) c = x ∧
        m • (c : Cochain G A (n + 1)) = d G A n b := by
  obtain ⟨c, hc⟩ :=
    Submodule.mkQ_surjective (coboundariesInCocycles G A (n + 1)) x
  have hclass : classMap G A (n + 1) (m • c) = 0 := by
    change m • classMap G A (n + 1) c = 0
    change classMap G A (n + 1) c = x at hc
    rw [hc, hx]
  have hmem :=
    (classMap_eq_zero_iff G A (n + 1) (m • c)).mp hclass
  change m • (c : Cochain G A (n + 1)) ∈
    LinearMap.range (d G A n) at hmem
  rcases hmem with ⟨b, hb⟩
  exact ⟨c, b, hc, hb.symm⟩

/-- Categorical form of
`exists_cocycle_primitive_of_nsmul_eq_zero`. -/
theorem exists_cocycle_primitive_of_homology_nsmul_eq_zero
    (n m : ℕ) (x : ((complex G A).homology (n + 1) : Type))
    (hx : m • x = 0) :
    ∃ (c : Cocycles G A (n + 1)) (b : Cochain G A n),
      cohomologyLinearEquiv G A (n + 1) (classMap G A (n + 1) c) = x ∧
        m • (c : Cochain G A (n + 1)) = d G A n b := by
  let e := cohomologyLinearEquiv G A (n + 1)
  have he : m • e.symm x = 0 := by
    apply e.injective
    simpa only [map_nsmul, e.apply_symm_apply, map_zero] using hx
  obtain ⟨c, b, hc, hb⟩ :=
    exists_cocycle_primitive_of_nsmul_eq_zero G A n m (e.symm x) he
  refine ⟨c, b, ?_, hb⟩
  rw [hc]
  exact e.apply_symm_apply x

end Submission.Tower.LocallyConstantClassAPI
