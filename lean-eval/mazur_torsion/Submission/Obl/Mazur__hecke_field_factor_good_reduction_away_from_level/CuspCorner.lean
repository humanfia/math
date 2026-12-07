import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CuspOrder
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CuspPair
open Polynomial IsLocalRing
open Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
noncomputable section
variable (p : ℕ) [Fact p.Prime]
private def corner {R : Type*} [CommRing R] (t : R) : R[X] :=
  ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
    C ((phiCoeff p i j : R) * t^(p-i)) * X^(p-j)
private theorem corner_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : R) :
    (corner p t).map f = corner p (f t) := by simp [corner, Polynomial.map_sum]
private theorem eval_corner_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    f ((corner p a).eval b) = (corner p (f a)).eval (f b) := by
  rw [← eval₂_at_apply, ← eval_map, corner_map]
private theorem corner_degree {R : Type*} [CommRing R] (t : R) : (corner p t).natDegree ≤ p :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ ↦ natDegree_sum_le_of_forall_le _ _ fun _ _ ↦
    (natDegree_C_mul_X_pow_le ..).trans (Nat.sub_le ..)
private theorem corner_origin {R : Type*} [CommRing R] : (corner p (0:R)).eval 0 = -1 := by
  simp only [corner,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr p.lt_succ_self)]
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr p.lt_succ_self)]
    · simp [phi_corner]
    · intro j hj hne
      simp [zero_pow (show p-j ≠ 0 by have := Finset.mem_range.mp hj; omega)]
  · intro i hi hne
    simp [zero_pow (show p-i ≠ 0 by have := Finset.mem_range.mp hi; omega)]
private def oppositeEquation {R : Type*} [CommRing R] (t z : R) : R[X] :=
  X^p + C t * (C ((phiCoeff p 0 (p+1) : R)*z) + corner p t)
private theorem oppositeEquation_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t z : R) :
    (oppositeEquation p t z).map f = oppositeEquation p (f t) (f z) := by simp [oppositeEquation,corner_map]
private theorem oppositeEquation_degree {R : Type*} [CommRing R] (t z : R) :
    (oppositeEquation p t z).natDegree ≤ p := by
  apply natDegree_add_le_of_degree_le (natDegree_X_pow_le _)
  exact (natDegree_C_mul_le ..).trans (natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _) (corner_degree ..))
variable {p} {F : Type} [Field F] (D : CuspPair p F)
private theorem corner_identity :
    D.flip.z.val + (phiCoeff p 0 (p+1) : F) * D.z.val + (corner p D.x).eval D.y = 0 := by
  have cancel (a : F) (ha : a ≠ 0) {i : ℕ} (hi : i ≤ p) : a^p * a⁻¹^i = a^(p-i) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hi, pow_add]
    rw [mul_assoc,← mul_pow,mul_inv_cancel₀ ha,one_pow,mul_one]
  have extra (a : F) (ha : a ≠ 0) : a^p * a⁻¹^(p+1) = a⁻¹ := by
    rw [pow_succ,← mul_assoc,cancel a ha le_rfl,Nat.sub_self,pow_zero,one_mul]
  have h := D.other_equation
  rw [eval_phi_box] at h
  let m := D.x^p * D.y^p
  have hterm (i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) :
      m * ((phiCoeff p i j : F)*D.y⁻¹^j*D.x⁻¹^i) =
        (phiCoeff p i j : F)*D.x^(p-i)*D.y^(p-j) := by
    rw [← cancel D.x D.trans.ne_zero hi,← cancel D.y D.other_trans.ne_zero hj]
    dsimp only [m]
    ring
  have hlead : m * (D.x⁻¹^(p+1) + (phiCoeff p 0 (p+1) : F)*D.y⁻¹^(p+1)) =
      D.flip.z.val + (phiCoeff p 0 (p+1) : F)*D.z.val := by
    change (D.x^p*D.y^p) * _ = D.y^p * D.x⁻¹ + _ * (D.x^p * D.y⁻¹)
    linear_combination D.y^p * extra D.x D.trans.ne_zero + (phiCoeff p 0 (p+1) : F)*D.x^p * extra D.y D.other_trans.ne_zero
  have H := congrArg (m * ·) h
  simp only [mul_add m _ _, Finset.mul_sum, mul_zero] at H
  rw [← mul_add,hlead] at H
  convert H using 2
  simp only [corner,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact (hterm i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
private theorem oppositeEquation_root : (oppositeEquation p D.x D.z.val).eval D.y = 0 := by
  have h : D.x * D.flip.z.val = D.y^p := by
    change D.x * (D.y^p * D.x⁻¹) = D.y^p
    field_simp [D.trans.ne_zero]
  simp only [oppositeEquation,eval_add,eval_pow,eval_X,eval_mul,eval_C]
  rw [← h, ← mul_add, ← add_assoc, D.corner_identity, mul_zero]
abbrev stalk (P : Ideal D.A) [P.IsPrime] :=
  letI := D.fractions
  Localization.subalgebra.ofField F P.primeCompl P.primeCompl_le_nonZeroDivisors
scoped instance stalk_local (P : Ideal D.A) [P.IsPrime] : IsLocalRing (D.stalk P) := by
  have := D.fractions
  exact IsLocalization.AtPrime.isLocalRing (D.stalk P) P
theorem stalk_normal (P : Ideal D.A) [P.IsPrime] : IsIntegrallyClosed (D.stalk P) := by
  have := D.fractions
  have := D.normal
  exact isIntegrallyClosed_of_isLocalization (D.stalk P) P.primeCompl P.primeCompl_le_nonZeroDivisors
/-- The reciprocal of the opposite j-invariant is integral in the stalk and
vanishes in its residue field. -/
theorem opposite_parameter (P : Ideal D.A) [P.IsPrime] (ht : D.t ∈ P) :
    ∃ u : D.stalk P, u.val = D.y ∧ residue (D.stalk P) u = 0 := by
  have := D.fractions
  let S := ↥(D.stalk P)
  let f := algebraMap D.A S
  let e := residue S
  have := D.stalk_normal P
  let t := f D.t
  let z := f D.z
  have et : e t = 0 := (residue_eq_zero_iff t).mpr <|
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P D.t).mpr ht
  let g := oppositeEquation p t z
  have hg : g.map e = X^p := by rw [oppositeEquation_map,et,oppositeEquation]; simp
  have hc : e (g.coeff p) = 1 := (coeff_map e _).symm.trans (by rw [hg,coeff_X_pow_self])
  have hd : g.natDegree = p := natDegree_eq_of_le_of_coeff_ne_zero (oppositeEquation_degree ..)
    fun h ↦ one_ne_zero (hc.symm.trans ((congrArg e h).trans (map_zero _)))
  have hunit : IsUnit g.leadingCoeff := by
    rw [← coeff_natDegree,hd]
    exact (residue_ne_zero_iff_isUnit _).mp (hc.trans_ne one_ne_zero)
  have hroot : aeval D.y g = 0 := by
    rw [aeval_def,eval₂_eq_eval_map, show g = oppositeEquation p t z from rfl,oppositeEquation_map p (algebraMap S F) t z]
    change (oppositeEquation p ((lineMap D.x) X) D.z.val).eval D.y = 0
    rw [show lineMap D.x X = D.x from eval₂_X ..,D.oppositeEquation_root]
  have hInt := isIntegral_leadingCoeff_smul g D.y hroot
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hInt
  let c := hunit.unit⁻¹.val
  have hcy : (c * a).val = D.y := by
    change (algebraMap S F c) * (algebraMap S F a) = D.y
    rw [ha,Algebra.smul_def,← mul_assoc,← map_mul]
    simp [c]
  refine ⟨c*a,hcy,?_⟩
  have h₀ : g.eval (c*a) = 0 := by
    apply Subtype.val_injective (p := (· ∈ D.stalk P))
    change (D.stalk P).val.toRingHom (g.eval (c*a)) = 0
    rw [← eval₂_at_apply]
    change eval₂ (algebraMap S F) (c*a).val g = 0
    rw [hcy]
    exact hroot
  have hr := congrArg e h₀
  change e (g.eval _) = e 0 at hr
  rw [← eval₂_at_apply, ← eval_map,hg,eval_pow,eval_X,map_zero] at hr
  exact eq_zero_of_pow_eq_zero hr
private def dualCoordinate {B : Type*} [CommRing B] (p : ℕ) [Fact p.Prime] (t u z : B) : B :=
  -((phiCoeff p 0 (p+1) : B)*z + (corner p t).eval u)
private theorem dualCoordinate_map {B C : Type*} [CommRing B] [CommRing C] (p : ℕ) [Fact p.Prime]
    (f : B →+* C) (t u z : B) :
    f (dualCoordinate p t u z) = dualCoordinate p (f t) (f u) (f z) := by
  simp only [dualCoordinate,map_neg,map_add,map_mul,map_intCast,eval_corner_map]
/-- At the branch where the first primitive coordinate vanishes, the opposite
primitive coordinate is a unit. -/
theorem opposite_unit (P : Ideal D.A) [P.IsPrime] (ht : D.t ∈ P) (hz : D.z ∈ P)
    (u : D.stalk P) (hu : u.val = D.y) (hu₀ : residue (D.stalk P) u = 0) :
    ∃ v : D.stalk P, v.val = D.flip.z.val ∧ IsUnit v := by
  have := D.fractions
  let S := ↥(D.stalk P)
  let f := algebraMap D.A S
  let e := residue S
  let v := dualCoordinate p (f D.t) u (f D.z)
  refine ⟨v, ?_,
    (residue_ne_zero_iff_isUnit v).mp ?_⟩
  · change (algebraMap S F) (dualCoordinate p (f D.t) u (f D.z)) = _
    rw [dualCoordinate_map (B := S) (C := F) p (algebraMap S F)]
    change dualCoordinate p ((lineMap D.x) X) u.val D.z.val = _
    rw [hu,show lineMap D.x X = D.x from eval₂_X ..,dualCoordinate]
    linear_combination - D.corner_identity
  · have em (a : D.A) (ha : a ∈ P) : e (f a) = 0 := (residue_eq_zero_iff (f a)).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff S P a).mpr ha)
    change e (dualCoordinate p _ _ _) ≠ 0
    rw [dualCoordinate_map,em _ hz,em _ ht,hu₀,dualCoordinate,corner_origin]
    simp
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CuspPair
