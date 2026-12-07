import Mathlib.LinearAlgebra.FreeModule.PID
import Submission.Escalator.Path

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Module

noncomputable def IntegralSublattice.finiteBasis {n : ℕ} (L : IntegralSublattice n) :
    Σ r : ℕ, Basis (Fin r) ℤ L :=
  Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L

noncomputable def IntegralSublattice.rank {n : ℕ} (L : IntegralSublattice n) : ℕ :=
  L.finiteBasis.1

noncomputable def IntegralSublattice.basis {n : ℕ} (L : IntegralSublattice n) :
    Basis (Fin L.rank) ℤ L :=
  L.finiteBasis.2

noncomputable def IntegralSublattice.basisMatrix {n : ℕ} (L : IntegralSublattice n) :
    Matrix (Fin n) (Fin L.rank) ℤ :=
  LinearMap.toMatrix L.basis (Pi.basisFun ℤ (Fin n)) L.subtype

theorem IntegralSublattice.basisMatrix_mulVec {n : ℕ} (L : IntegralSublattice n)
    (v : L) : L.basisMatrix *ᵥ L.basis.repr v = (v : Fin n → ℤ) := by
  have h := LinearMap.toMatrix_mulVec_repr
    L.basis (Pi.basisFun ℤ (Fin n)) L.subtype v
  ext i
  simpa [IntegralSublattice.basisMatrix, Pi.basisFun_repr] using congrFun h i

theorem IntegralSublattice.basisMatrix_injective {n : ℕ} (L : IntegralSublattice n) :
    Function.Injective L.basisMatrix.mulVec := by
  intro x y hxy
  let vx : L := L.basis.equivFun.symm x
  let vy : L := L.basis.equivFun.symm y
  have hx : L.basisMatrix *ᵥ x = (vx : Fin n → ℤ) := by
    rw [← L.basis.equivFun.apply_symm_apply x]
    exact L.basisMatrix_mulVec vx
  have hy : L.basisMatrix *ᵥ y = (vy : Fin n → ℤ) := by
    rw [← L.basis.equivFun.apply_symm_apply y]
    exact L.basisMatrix_mulVec vy
  have hv : vx = vy := Subtype.ext (hx.symm.trans (hxy.trans hy))
  exact L.basis.equivFun.symm.injective hv

noncomputable def IntegralSublattice.embeddedNode {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℤ) (L : IntegralSublattice n) : EmbeddedNode Q L.rank :=
  ⟨L.basisMatrix, L.basisMatrix_injective⟩

theorem IntegralSublattice.represents_form_iff {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (L : IntegralSublattice n) {m : ℤ} :
    Represents (L.embeddedNode Q).form m ↔ RepresentsIn Q L m := by
  change Represents (gram Q L.basisMatrix) m ↔ RepresentsIn Q L m
  constructor
  · rintro ⟨coeff, hcoeff⟩
    let v : L := L.basis.equivFun.symm coeff
    refine ⟨v, v.property, ?_⟩
    calc
      evalQ Q (v : Fin n → ℤ) = evalQ Q (L.basisMatrix *ᵥ coeff) := by
        congr 1
        rw [← L.basis.equivFun.apply_symm_apply coeff]
        exact (L.basisMatrix_mulVec v).symm
      _ = evalQ (gram Q L.basisMatrix) coeff := (evalQ_gram Q L.basisMatrix coeff).symm
      _ = m := hcoeff
  · rintro ⟨x, hxL, hx⟩
    let v : L := ⟨x, hxL⟩
    refine ⟨L.basis.repr v, ?_⟩
    rw [evalQ_gram, L.basisMatrix_mulVec]
    exact hx

theorem IntegralSublattice.universal_form_iff {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (L : IntegralSublattice n) :
    IsUniversal (L.embeddedNode Q).form ↔ IsUniversalIn Q L := by
  simp only [IsUniversal, IsUniversalIn, L.represents_form_iff]

end Submission.Escalator
