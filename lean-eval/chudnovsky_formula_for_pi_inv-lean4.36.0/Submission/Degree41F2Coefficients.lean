import Submission.Degree41F2Cusp

set_option warningAsError false

noncomputable section

open Asymptotics Complex Filter Function UpperHalfPlane
open scoped BigOperators Topology

namespace Degree41Analytic

open Degree41Certificate WeberSystemCertificate

theorem recordPolynomialCoefficient_tendsto
    {X : Type*} {l : Filter X} (rs : List WeberRecord) (j : Nat)
    (f : X → ℂ) (hf : Tendsto f l (nhds 0)) :
    Tendsto (fun x ↦ (recordPolynomialOfRecords rs (f x)).coeff j) l
      (nhds ((recordPolynomialOfRecords rs 0).coeff j)) := by
  induction rs with
  | nil =>
      simpa [recordPolynomialOfRecords] using
        (tendsto_const_nhds : Tendsto (fun _x : X ↦ (0 : ℂ)) l (nhds 0))
  | cons r rs ih =>
      have hterm : Tendsto
          (fun x ↦ (recordPolynomialTerm (f x) r).coeff j) l
          (nhds ((recordPolynomialTerm 0 r).coeff j)) := by
        simp only [recordPolynomialTerm_coeff]
        by_cases h : r.2.1 = j
        · simp only [h, ite_eq_left]
          exact tendsto_const_nhds.mul (hf.pow r.1)
        · simp only [h]
          exact tendsto_const_nhds
      simpa only [recordPolynomialOfRecords, Polynomial.coeff_add] using
        hterm.add ih

theorem candidateCoefficient_f2_tendsto (j : Nat) (m : Fin 24) :
    Tendsto (fun z ↦ (candidatePolynomial (.f2, m) z).coeff j)
      atImInfty
      (nhds ((recordPolynomialOfRecords phi41ExpandedRecords 0).coeff j)) := by
  rw [show (fun z ↦ (candidatePolynomial (.f2, m) z).coeff j) =
      (fun z ↦
        (recordPolynomialOfRecords phi41ExpandedRecords
          (stateValue (.f2, m) z)).coeff j) by
    funext z
    rw [candidatePolynomial_eq_records]]
  exact recordPolynomialCoefficient_tendsto phi41ExpandedRecords j
    (stateValue (.f2, m)) (stateValue_f2_tendsto_zero m)

theorem rootFinsetCoefficient_f2_tendsto
    (u : Finset RootRep) (j : Nat) (m : Fin 24) :
    Tendsto (fun z : ℍ ↦
      AddMonoidAlgebra.coeff
        (u.prod (fun r ↦ (Polynomial.X : Polynomial ℂ) -
          Polynomial.C (rootValue (.f2, m) r z))) j) atImInfty
      (nhds (AddMonoidAlgebra.coeff
        (u.prod (fun _r ↦ (Polynomial.X : Polynomial ℂ))) j)) := by
  induction u using Finset.induction_on generalizing j with
  | empty =>
      simp only [Finset.prod_empty]
      exact (tendsto_const_nhds : Tendsto
        (fun _z : ℍ ↦ AddMonoidAlgebra.coeff (1 : Polynomial ℂ) j)
        atImInfty (nhds (AddMonoidAlgebra.coeff (1 : Polynomial ℂ) j)))
  | @insert a u ha ih =>
      cases j with
      | zero =>
          have heq :
              (fun z : ℍ ↦
                AddMonoidAlgebra.coeff ((insert a u).prod (fun r ↦
                  (Polynomial.X : Polynomial ℂ) -
                    Polynomial.C (rootValue (.f2, m) r z))) 0) =
              (fun z : ℍ ↦ -rootValue (.f2, m) a z *
                AddMonoidAlgebra.coeff (u.prod (fun r ↦
                  (Polynomial.X : Polynomial ℂ) -
                    Polynomial.C (rootValue (.f2, m) r z))) 0) := by
            funext z
            rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero]
            simp
          rw [heq]
          have hlim := (rootValue_f2_tendsto_zero m a).neg.mul (ih 0)
          simpa [Finset.prod_insert ha, Polynomial.mul_coeff_zero] using hlim
      | succ j =>
          have heq :
              (fun z : ℍ ↦
                AddMonoidAlgebra.coeff ((insert a u).prod (fun r ↦
                  (Polynomial.X : Polynomial ℂ) -
                    Polynomial.C (rootValue (.f2, m) r z))) (j + 1)) =
              (fun z : ℍ ↦
                AddMonoidAlgebra.coeff (u.prod (fun r ↦
                  (Polynomial.X : Polynomial ℂ) -
                    Polynomial.C (rootValue (.f2, m) r z))) j -
                rootValue (.f2, m) a z *
                  AddMonoidAlgebra.coeff (u.prod (fun r ↦
                    (Polynomial.X : Polynomial ℂ) -
                      Polynomial.C (rootValue (.f2, m) r z))) (j + 1)) := by
            funext z
            rw [Finset.prod_insert ha, Polynomial.coeff_X_sub_C_mul]
          rw [heq]
          have hlim := (ih j).sub
            ((rootValue_f2_tendsto_zero m a).mul (ih (j + 1)))
          simpa [Finset.prod_insert ha, Polynomial.coeff_X_sub_C_mul] using hlim

theorem rootCoefficient_f2_tendsto (j : Nat) (m : Fin 24) :
    Tendsto (fun z ↦ (rootPolynomial (.f2, m) z).coeff j)
      atImInfty
      (nhds (AddMonoidAlgebra.coeff
        ((Finset.univ : Finset RootRep).prod
          (fun _r ↦ (Polynomial.X : Polynomial ℂ))) j)) := by
  simpa only [rootPolynomial] using
    rootFinsetCoefficient_f2_tendsto Finset.univ j m

theorem differenceCoefficient_f2_tendsto (j : Nat) (m : Fin 24) :
    Tendsto (differenceCoefficient j (.f2, m)) atImInfty
      (nhds ((recordPolynomialOfRecords phi41ExpandedRecords 0).coeff j -
        AddMonoidAlgebra.coeff
          ((Finset.univ : Finset RootRep).prod
            (fun _r ↦ (Polynomial.X : Polynomial ℂ))) j)) := by
  change Tendsto (fun z ↦
    (candidatePolynomial (.f2, m) z).coeff j -
      (rootPolynomial (.f2, m) z).coeff j) atImInfty _
  exact (candidateCoefficient_f2_tendsto j m).sub
    (rootCoefficient_f2_tendsto j m)

theorem differenceCoefficient_f2_isBigO_one (j : Nat) (m : Fin 24) :
    differenceCoefficient j (.f2, m) =O[atImInfty]
      (fun _z : ℍ ↦ (1 : ℂ)) :=
  (differenceCoefficient_f2_tendsto j m).isBigO_one ℂ

end Degree41Analytic
