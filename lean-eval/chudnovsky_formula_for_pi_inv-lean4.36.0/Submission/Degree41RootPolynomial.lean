import Submission.Degree41Roots
import Submission.Round8

set_option warningAsError false

noncomputable section

open Complex Function MatrixGroups UpperHalfPlane

namespace Degree41Analytic

open Degree41Certificate

theorem repT_bijective : Function.Bijective repT := by
  decide +kernel

def rootPolynomial (s : WeberState) (z : ℍ) : Polynomial ℂ :=
  ∏ r : RootRep, (Polynomial.X - Polynomial.C (rootValue s r z))

theorem rootPolynomial_monic (s : WeberState) (z : ℍ) :
    (rootPolynomial s z).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro r _
  exact Polynomial.monic_X_sub_C (rootValue s r z)

theorem rootPolynomial_T (s : WeberState) (z : ℍ) :
    rootPolynomial s (ModularGroup.T • z) = rootPolynomial (tNext s) z := by
  unfold rootPolynomial
  simp_rw [rootValue_T]
  exact Fintype.prod_bijective repT repT_bijective
    (fun r => Polynomial.X - Polynomial.C (rootValue (tNext s) (repT r) z))
    (fun r => Polynomial.X - Polynomial.C (rootValue (tNext s) r z))
    (fun _ => rfl)

theorem rootPolynomial_S (s : WeberState) (z : ℍ) :
    rootPolynomial s (ModularGroup.S • z) = rootPolynomial (sNext s) z := by
  unfold rootPolynomial
  simp_rw [rootValue_S]
  exact Fintype.prod_bijective repS repS_bijective
    (fun r => Polynomial.X - Polynomial.C (rootValue (sNext s) (repS r) z))
    (fun r => Polynomial.X - Polynomial.C (rootValue (sNext s) r z))
    (fun _ => rfl)

theorem rootPolynomial_degree (s : WeberState) (z : ℍ) :
    (rootPolynomial s z).natDegree = 42 := by
  calc
    (rootPolynomial s z).natDegree = Fintype.card RootRep := by
      simpa [rootPolynomial] using
        (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
          (Finset.univ : Finset RootRep) (fun r => rootValue s r z))
    _ = 42 := rootRep_card

def polynomialVariable (x : ℂ) : Fin 2 → Polynomial ℂ :=
  fun i => if i = 0 then Polynomial.C x else Polynomial.X

def complexVariable (x y : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then x else y

def phi41Value (x y : ℂ) : ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom ℂ) (complexVariable x y) Phi41

def candidatePolynomial (s : WeberState) (z : ℍ) : Polynomial ℂ :=
  MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ))
    (polynomialVariable (stateValue s z)) Phi41

def recordPolynomialTerm (x : ℂ) (r : WeberRecord) : Polynomial ℂ :=
  Polynomial.C ((r.2.2 : ℂ) * x ^ r.1) * Polynomial.X ^ r.2.1

def recordPolynomialOfRecords : List WeberRecord → ℂ → Polynomial ℂ
  | [], _ => 0
  | r :: rs, x => recordPolynomialTerm x r + recordPolynomialOfRecords rs x

theorem eval₂_recordMonomial (x : ℂ) (r : WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ)) (polynomialVariable x)
      (recordMonomial r) = recordPolynomialTerm x r := by
  simp only [recordMonomial, exponentPair, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_add_index' (by intros; simp) (by intros; simp [pow_add])]
  simp [polynomialVariable, recordPolynomialTerm, Finsupp.prod_single_index, mul_assoc]

theorem eval₂_polynomialOfRecords (x : ℂ) (rs : List WeberRecord) :
    MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ)) (polynomialVariable x)
      (polynomialOfRecords rs) = recordPolynomialOfRecords rs x := by
  induction rs with
  | nil => simp [polynomialOfRecords, recordPolynomialOfRecords]
  | cons r rs ih =>
      simp only [polynomialOfRecords, MvPolynomial.eval₂_add,
        recordPolynomialOfRecords, eval₂_recordMonomial, ih]

theorem candidatePolynomial_eq_records (s : WeberState) (z : ℍ) :
    candidatePolynomial s z =
      recordPolynomialOfRecords phi41ExpandedRecords (stateValue s z) := by
  rw [candidatePolynomial, Phi41_eq_expanded, eval₂_polynomialOfRecords]

theorem phi41ExpandedRecords_y_le_42 :
    phi41ExpandedRecords.Forall (fun r => r.2.1 ≤ 42) := by
  decide +kernel

theorem recordPolynomialOfRecords_natDegree_le_42
    (rs : List WeberRecord) (hrs : rs.Forall (fun r => r.2.1 ≤ 42)) (x : ℂ) :
    (recordPolynomialOfRecords rs x).natDegree ≤ 42 := by
  induction rs with
  | nil => simp [recordPolynomialOfRecords]
  | cons r rs ih =>
      rw [List.forall_cons] at hrs
      simp only [recordPolynomialOfRecords]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simpa only [recordPolynomialTerm] using
          (Polynomial.natDegree_C_mul_X_pow_le ((r.2.2 : ℂ) * x ^ r.1) r.2.1).trans
            hrs.1
      · exact ih hrs.2

theorem candidatePolynomial_natDegree_le_42 (s : WeberState) (z : ℍ) :
    (candidatePolynomial s z).natDegree ≤ 42 := by
  rw [candidatePolynomial_eq_records]
  exact recordPolynomialOfRecords_natDegree_le_42 phi41ExpandedRecords
    phi41ExpandedRecords_y_le_42 (stateValue s z)

theorem candidatePolynomial_eval (s : WeberState) (z : ℍ) (y : ℂ) :
    Polynomial.eval y (candidatePolynomial s z) =
      phi41Value (stateValue s z) y := by
  unfold candidatePolynomial phi41Value
  change (Polynomial.evalRingHom y)
      ((MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℂ))
        (polynomialVariable (stateValue s z))) Phi41) =
    (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
      (complexVariable (stateValue s z) y)) Phi41
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext n
    simp
  · funext i
    fin_cases i <;> norm_num [polynomialVariable, complexVariable]
  · rfl

theorem candidatePolynomial_T (s : WeberState) (z : ℍ) :
    candidatePolynomial s (ModularGroup.T • z) =
      candidatePolynomial (tNext s) z := by
  unfold candidatePolynomial
  rw [stateValue_T]

theorem candidatePolynomial_S (s : WeberState) (z : ℍ) :
    candidatePolynomial s (ModularGroup.S • z) =
      candidatePolynomial (sNext s) z := by
  unfold candidatePolynomial
  rw [stateValue_S]

def differencePolynomial (s : WeberState) (z : ℍ) : Polynomial ℂ :=
  candidatePolynomial s z - rootPolynomial s z

def differenceCoefficient (j : Nat) (s : WeberState) (z : ℍ) : ℂ :=
  (differencePolynomial s z).coeff j

theorem differenceCoefficient_eq_zero_of_42_lt
    (j : Nat) (hj : 42 < j) (s : WeberState) (z : ℍ) :
    differenceCoefficient j s z = 0 := by
  rw [differenceCoefficient, differencePolynomial, Polynomial.coeff_sub,
    Polynomial.coeff_eq_zero_of_natDegree_lt
      ((candidatePolynomial_natDegree_le_42 s z).trans_lt hj),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rootPolynomial_degree]; exact hj)]
  exact sub_self 0

theorem differencePolynomial_T (s : WeberState) (z : ℍ) :
    differencePolynomial s (ModularGroup.T • z) =
      differencePolynomial (tNext s) z := by
  rw [differencePolynomial, candidatePolynomial_T, rootPolynomial_T]
  rfl

theorem differencePolynomial_S (s : WeberState) (z : ℍ) :
    differencePolynomial s (ModularGroup.S • z) =
      differencePolynomial (sNext s) z := by
  rw [differencePolynomial, candidatePolynomial_S, rootPolynomial_S]
  rfl

theorem differenceCoefficient_T (j : Nat) (s : WeberState) (z : ℍ) :
    differenceCoefficient j s (ModularGroup.T • z) =
      differenceCoefficient j (tNext s) z := by
  exact congrArg (fun p : Polynomial ℂ => p.coeff j) (differencePolynomial_T s z)

theorem differenceCoefficient_S (j : Nat) (s : WeberState) (z : ℍ) :
    differenceCoefficient j s (ModularGroup.S • z) =
      differenceCoefficient j (sNext s) z := by
  exact congrArg (fun p : Polynomial ℂ => p.coeff j) (differencePolynomial_S s z)

theorem rootPolynomial_eval_root (s : WeberState) (r : RootRep) (z : ℍ) :
    Polynomial.eval (rootValue s r z) (rootPolynomial s z) = 0 := by
  change Polynomial.evalRingHom (rootValue s r z) (rootPolynomial s z) = 0
  rw [rootPolynomial, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

theorem phi41Value_root_of_polynomial_eq
    (s : WeberState) (r : RootRep) (z : ℍ)
    (h : candidatePolynomial s z = rootPolynomial s z) :
    phi41Value (stateValue s z) (rootValue s r z) = 0 := by
  rw [← candidatePolynomial_eval, h, rootPolynomial_eval_root]

end Degree41Analytic
