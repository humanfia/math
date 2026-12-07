import Submission.Escalator.DeterminantThreeClassification
import Submission.Escalator.OneTwoFiveArithmetic

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

private def reducedDeterminantTenMatrix
    (a b c : ℕ) (t s r : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, t, s; t, b, r; s, r, c]

private inductive DeterminantTenKind
  | oneTwoFive
  | j
  | k
  | l
  deriving DecidableEq

private def DeterminantTenKind.form :
    DeterminantTenKind → Matrix (Fin 3) (Fin 3) ℤ
  | .oneTwoFive => oneTwoFiveTernaryForm
  | .j => determinantTenFormJ
  | .k => determinantTenFormK
  | .l => determinantTenFormL

private structure ReducedDeterminantTenCertificate where
  a : ℕ
  b : ℕ
  c : ℕ
  t : ℤ
  s : ℤ
  r : ℤ
  kind : DeterminantTenKind
  change : Matrix (Fin 3) (Fin 3) ℤ
  deriving DecidableEq

private def ReducedDeterminantTenCertificate.source
    (certificate : ReducedDeterminantTenCertificate) : Matrix (Fin 3) (Fin 3) ℤ :=
  reducedDeterminantTenMatrix certificate.a certificate.b certificate.c
    certificate.t certificate.s certificate.r

private def ReducedDeterminantTenCertificate.IsValid
    (certificate : ReducedDeterminantTenCertificate) : Prop :=
  (certificate.change.det = 1 ∨ certificate.change.det = -1) ∧
    gram certificate.source certificate.change = certificate.kind.form

private def reducedDeterminantTenCertificates : List ReducedDeterminantTenCertificate := [
  ⟨1, 1, 10, 0, 0, 0, .j, 1⟩,
  ⟨1, 2, 5, 0, 0, 0, .oneTwoFive, 1⟩,
  ⟨2, 2, 4, -1, -1, 0, .l, !![-1, -1, 0; -1, 0, 0; 0, 0, 1]⟩,
  ⟨2, 2, 4, -1, -1, 1, .l, !![-1, -1, -1; -1, 0, 0; 0, 0, -1]⟩,
  ⟨2, 2, 4, -1, 0, -1, .l, !![-1, -1, -1; -1, 0, -1; 0, 0, -1]⟩,
  ⟨2, 2, 4, -1, 0, 1, .l, !![-1, -1, -1; -1, 0, -1; 0, 0, 1]⟩,
  ⟨2, 2, 4, -1, 1, -1, .l, !![-1, -1, -1; -1, 0, 0; 0, 0, 1]⟩,
  ⟨2, 2, 4, -1, 1, 0, .l, !![-1, -1, 0; -1, 0, 0; 0, 0, -1]⟩,
  ⟨2, 2, 3, 0, -1, 0, .k, !![-1, 0, -1; 0, -1, 0; 0, 0, -1]⟩,
  ⟨2, 2, 3, 0, 0, -1, .k, !![0, -1, 0; -1, 0, -1; 0, 0, -1]⟩,
  ⟨2, 2, 3, 0, 0, 1, .k, !![0, -1, 0; -1, 0, -1; 0, 0, 1]⟩,
  ⟨2, 2, 3, 0, 1, 0, .k, !![-1, 0, -1; 0, -1, 0; 0, 0, 1]⟩,
  ⟨2, 2, 4, 1, -1, -1, .l, !![-1, -1, -1; 0, 1, 0; 0, 0, -1]⟩,
  ⟨2, 2, 4, 1, -1, 0, .l, !![-1, -1, 0; 0, 1, 0; 0, 0, 1]⟩,
  ⟨2, 2, 4, 1, 0, -1, .l, !![-1, -1, -1; 0, 1, 1; 0, 0, 1]⟩,
  ⟨2, 2, 4, 1, 0, 1, .l, !![-1, -1, -1; 0, 1, 1; 0, 0, -1]⟩,
  ⟨2, 2, 4, 1, 1, 0, .l, !![-1, -1, 0; 0, 1, 0; 0, 0, -1]⟩,
  ⟨2, 2, 4, 1, 1, 1, .l, !![-1, -1, -1; 0, 1, 0; 0, 0, 1]⟩]

private theorem reducedDeterminantTenCertificates_valid :
    ∀ certificate ∈ reducedDeterminantTenCertificates, certificate.IsValid := by
  simp only [reducedDeterminantTenCertificates,
    ReducedDeterminantTenCertificate.IsValid,
    ReducedDeterminantTenCertificate.source, reducedDeterminantTenMatrix,
    DeterminantTenKind.form, gram, Matrix.det_fin_three]
  decide

private def IsReducedDeterminantTenTuple
    (a b c t s r : ℤ) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧
    |2 * t| ≤ a ∧ |2 * s| ≤ a ∧ |2 * r| ≤ b ∧
    a ≤ a + b + c + 2 * t + 2 * s + 2 * r ∧
    a ≤ a + b + c + 2 * t - 2 * s - 2 * r ∧
    a ≤ a + b + c - 2 * t + 2 * s - 2 * r ∧
    a ≤ a + b + c - 2 * t - 2 * s + 2 * r ∧
    a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 10

private def boundedDiag (x : Fin 11) : ℤ := x.val + 1

private def boundedSmallDiag (x : Fin 3) : ℤ := x.val + 1

private def boundedFirstDiag (x : Fin 2) : ℤ := x.val + 1

private def boundedCross (x : Fin 3) : ℤ := (x.val : ℤ) - 1

private def ReducedDeterminantTenCertificate.matches
    (certificate : ReducedDeterminantTenCertificate) (a b c t s r : ℤ) : Bool :=
  decide ((certificate.a : ℤ) = a ∧ (certificate.b : ℤ) = b ∧
    (certificate.c : ℤ) = c ∧ certificate.t = t ∧ certificate.s = s ∧
    certificate.r = r)

private theorem finite_reducedDeterminantTenCertificates_cover :
    ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 11,
      ∀ t s r : Fin 3,
        IsReducedDeterminantTenTuple (boundedFirstDiag a) (boundedSmallDiag b)
          (boundedDiag c) (boundedCross t) (boundedCross s) (boundedCross r) →
        reducedDeterminantTenCertificates.any (fun certificate => certificate.matches
          (boundedFirstDiag a) (boundedSmallDiag b) (boundedDiag c)
          (boundedCross t) (boundedCross s) (boundedCross r)) = true := by
  simp only [IsReducedDeterminantTenTuple, boundedFirstDiag, boundedSmallDiag,
    boundedDiag, boundedCross, reducedDeterminantTenCertificates,
    ReducedDeterminantTenCertificate.matches]
  decide

private def conormTreePolynomialTen (p q z u v w : ℤ) : ℤ :=
  p * q * z + p * q * v + p * q * w + p * z * u +
    p * z * w + p * u * v + p * u * w + p * v * w +
    q * z * u + q * z * v + q * u * v + q * u * w +
    q * v * w + z * u * v + z * u * w + z * v * w

private def conormTreePolynomialTenNat (p q z u v w : ℕ) : ℕ :=
  p * q * z + p * q * v + p * q * w + p * z * u +
    p * z * w + p * u * v + p * u * w + p * v * w +
    q * z * u + q * z * v + q * u * v + q * u * w +
    q * v * w + z * u * v + z * u * w + z * v * w

private theorem finite_negative_conorm_ten_impossible :
    ∀ p q z : Fin 4, ∀ u v w : Fin 3,
      conormTreePolynomialTenNat p q z u v w = 10 →
      1 ≤ u.val → 1 ≤ v.val → 1 ≤ w.val →
      2 * u.val ≤ p.val + u.val + v.val →
      2 * v.val ≤ p.val + u.val + v.val →
      2 * w.val ≤ q.val + u.val + w.val →
      p.val + u.val + v.val ≤ q.val + u.val + w.val →
      q.val + u.val + w.val ≤ z.val + v.val + w.val →
      p.val + u.val + v.val ≤ p.val + q.val + z.val → False := by
  decide

private theorem le_triple_product_of_one_le_ten (x y z : ℤ)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : x ≤ x * y * z := by
  have hy0 : 0 ≤ y - 1 := by omega
  have hz0 : 0 ≤ z - 1 := by omega
  have hyz : 1 ≤ y * z := by
    nlinarith [mul_nonneg hy0 hz0]
  have hyz0 : 0 ≤ y * z - 1 := by omega
  nlinarith [mul_nonneg hx hyz0]

private theorem conorm_fourth_degree_bound_of_negative
    {a b c t s r : ℤ} (hproduct : t * s * r < 0)
    (hpp : a ≤ a + b + c + 2 * t + 2 * s + 2 * r)
    (hpn : a ≤ a + b + c + 2 * t - 2 * s - 2 * r)
    (hnp : a ≤ a + b + c - 2 * t + 2 * s - 2 * r)
    (hnn : a ≤ a + b + c - 2 * t - 2 * s + 2 * r) :
    a ≤ (a - |t| - |s|) + (b - |t| - |r|) + (c - |s| - |r|) := by
  by_cases ht : 0 ≤ t <;> by_cases hs : 0 ≤ s <;> by_cases hr : 0 ≤ r
  all_goals first
    | rw [abs_of_nonneg (by omega : 0 ≤ t)]
    | rw [abs_of_neg (by omega : t < 0)]
  all_goals first
    | rw [abs_of_nonneg (by omega : 0 ≤ s)]
    | rw [abs_of_neg (by omega : s < 0)]
  all_goals first
    | rw [abs_of_nonneg (by omega : 0 ≤ r)]
    | rw [abs_of_neg (by omega : r < 0)]
  all_goals try
    exfalso
    apply (not_le_of_gt hproduct)
    first
      | exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      | have hpair := mul_nonneg_of_nonpos_of_nonpos
          (by omega : s ≤ 0) (by omega : r ≤ 0)
        simpa [mul_assoc] using mul_nonneg (by omega : 0 ≤ t) hpair
      | have hpair := mul_nonneg_of_nonpos_of_nonpos
          (by omega : t ≤ 0) (by omega : r ≤ 0)
        have hnonneg := mul_nonneg (by omega : 0 ≤ s) hpair
        nlinarith only [hnonneg]
      | exact mul_nonneg
          (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) (by omega)
  all_goals omega

private theorem conorm_tree_identity_of_negative
    {a b c t s r : ℤ}
    (hdet : a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 10)
    (hproduct : t * s * r < 0) :
    conormTreePolynomialTen (a - |t| - |s|) (b - |t| - |r|)
      (c - |s| - |r|) |t| |s| |r| = 10 := by
  have hproductAbs : t * s * r = -(|t| * |s| * |r|) := by
    have habs : |t * s * r| = |t| * |s| * |r| := by simp [abs_mul]
    rw [abs_of_neg hproduct] at habs
    nlinarith
  rw [← hdet]
  simp only [conormTreePolynomialTen]
  rw [show 2 * t * s * r = -2 * (|t| * |s| * |r|) by
    nlinarith only [hproductAbs]]
  ring_nf
  rw [sq_abs t, sq_abs s, sq_abs r]
  ring

set_option maxHeartbeats 1000000 in
private theorem reduced_det_ten_product_nonnegative
    {a b c t s r : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (htAbs : |2 * t| ≤ a) (hsAbs : |2 * s| ≤ a) (hrAbs : |2 * r| ≤ b)
    (hpp : a ≤ a + b + c + 2 * t + 2 * s + 2 * r)
    (hpn : a ≤ a + b + c + 2 * t - 2 * s - 2 * r)
    (hnp : a ≤ a + b + c - 2 * t + 2 * s - 2 * r)
    (hnn : a ≤ a + b + c - 2 * t - 2 * s + 2 * r)
    (hdet : a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 10) :
    0 ≤ t * s * r := by
  by_contra hproduct
  have hproductNeg : t * s * r < 0 := by omega
  let u := |t|
  let v := |s|
  let w := |r|
  let p := a - u - v
  let q := b - u - w
  let z := c - v - w
  have htSize : 2 * u ≤ a := by simpa [u, abs_mul] using htAbs
  have hsSize : 2 * v ≤ a := by simpa [v, abs_mul] using hsAbs
  have hrSize : 2 * w ≤ b := by simpa [w, abs_mul] using hrAbs
  have hu : 0 ≤ u := abs_nonneg t
  have hv : 0 ≤ v := abs_nonneg s
  have hw : 0 ≤ w := abs_nonneg r
  have hp : 0 ≤ p := by dsimp [p]; nlinarith
  have hq : 0 ≤ q := by dsimp [q]; nlinarith
  have hz : 0 ≤ z := by dsimp [z]; nlinarith
  have htu : 1 ≤ u := by
    have htNe : t ≠ 0 := by intro ht; simp [ht] at hproductNeg
    dsimp [u]
    have := abs_pos.mpr htNe
    omega
  have hsv : 1 ≤ v := by
    have hsNe : s ≠ 0 := by intro hs; simp [hs] at hproductNeg
    dsimp [v]
    have := abs_pos.mpr hsNe
    omega
  have hrw : 1 ≤ w := by
    have hrNe : r ≠ 0 := by intro hr; simp [hr] at hproductNeg
    dsimp [w]
    have := abs_pos.mpr hrNe
    omega
  have hfourth : a ≤ p + q + z := by
    simpa [p, q, z, u, v, w] using
      conorm_fourth_degree_bound_of_negative hproductNeg hpp hpn hnp hnn
  have htree : conormTreePolynomialTen p q z u v w = 10 := by
    simpa [p, q, z, u, v, w] using
      conorm_tree_identity_of_negative hdet hproductNeg
  have hpTerms : 3 * (p + q + z) ≤ conormTreePolynomialTen p q z u v w := by
    have hpuv := le_triple_product_of_one_le_ten p u v hp htu hsv
    have hpuw := le_triple_product_of_one_le_ten p u w hp htu hrw
    have hpvw := le_triple_product_of_one_le_ten p v w hp hsv hrw
    have hquv := le_triple_product_of_one_le_ten q u v hq htu hsv
    have hquw := le_triple_product_of_one_le_ten q u w hq htu hrw
    have hqvw := le_triple_product_of_one_le_ten q v w hq hsv hrw
    have hzuv := le_triple_product_of_one_le_ten z u v hz htu hsv
    have hzuw := le_triple_product_of_one_le_ten z u w hz htu hrw
    have hzvw := le_triple_product_of_one_le_ten z v w hz hsv hrw
    have hnonneg : 0 ≤ conormTreePolynomialTen p q z u v w -
        (p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
          q * v * w + z * u * v + z * u * w + z * v * w) := by
      simp only [conormTreePolynomialTen]
      ring_nf
      positivity
    have hselected : 3 * (p + q + z) ≤
        p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
          q * v * w + z * u * v + z * u * w + z * v * w := by
      linarith only [hpuv, hpuw, hpvw, hquv, hquw, hqvw, hzuv, hzuw, hzvw]
    have hselectedLe :
        p * u * v + p * u * w + p * v * w + q * u * v + q * u * w +
            q * v * w + z * u * v + z * u * w + z * v * w ≤
          conormTreePolynomialTen p q z u v w := by
      linarith only [hnonneg]
    exact hselected.trans hselectedLe
  have hpqzLe : p + q + z ≤ 3 := by rw [htree] at hpTerms; omega
  have hdegreeA : p + u + v = a := by dsimp [p]; ring
  have haLeThree : a ≤ 3 := by omega
  have huLeTwo : u ≤ 2 := by omega
  have hvLeTwo : v ≤ 2 := by omega
  have hpqzTwo : 2 ≤ p + q + z := by omega
  have huvTwo : 2 ≤ u + v := by omega
  have hproductFour : 4 ≤ (p + q + z) * (u + v) := by
    exact mul_le_mul hpqzTwo huvTwo (by norm_num : 0 ≤ (2 : ℤ)) (by omega)
  have hscaledFour : 4 * w ≤ (p + q + z) * (u + v) * w :=
    mul_le_mul_of_nonneg_right hproductFour hw
  have hwTerms : (p + q + z) * (u + v) * w ≤
      conormTreePolynomialTen p q z u v w := by
    have hnonneg : 0 ≤ conormTreePolynomialTen p q z u v w -
        (p * u * w + p * v * w + q * u * w + q * v * w +
          z * u * w + z * v * w) := by
      simp only [conormTreePolynomialTen]
      ring_nf
      positivity
    have hselected : (p + q + z) * (u + v) * w =
        p * u * w + p * v * w + q * u * w + q * v * w +
          z * u * w + z * v * w := by ring
    rw [hselected]
    linarith only [hnonneg]
  have hwLeTwo : w ≤ 2 := by rw [htree] at hwTerms; nlinarith
  have hpLeThree : p ≤ 3 := by omega
  have hqLeThree : q ≤ 3 := by omega
  have hzLeThree : z ≤ 3 := by omega
  let p4 : Fin 4 := ⟨p.toNat, by omega⟩
  let q4 : Fin 4 := ⟨q.toNat, by omega⟩
  let z4 : Fin 4 := ⟨z.toNat, by omega⟩
  let u3 : Fin 3 := ⟨u.toNat, by omega⟩
  let v3 : Fin 3 := ⟨v.toNat, by omega⟩
  let w3 : Fin 3 := ⟨w.toNat, by omega⟩
  have hpcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
  have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  have hzcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  have hucast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  have hvcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
  have hwcast : (w.toNat : ℤ) = w := Int.toNat_of_nonneg hw
  have htreeNat : conormTreePolynomialTenNat p4 q4 z4 u3 v3 w3 = 10 := by
    change conormTreePolynomialTenNat p.toNat q.toNat z.toNat u.toNat v.toNat
      w.toNat = 10
    apply Int.ofNat_injective
    push_cast
    simpa [conormTreePolynomialTenNat, conormTreePolynomialTen, hpcast, hqcast,
      hzcast, hucast, hvcast, hwcast] using htree
  apply finite_negative_conorm_ten_impossible p4 q4 z4 u3 v3 w3 htreeNat
  all_goals simp only [p4, q4, z4, u3, v3, w3]
  all_goals omega

set_option maxHeartbeats 1000000 in
private theorem minkowski_reduced_det_ten_bounds
    {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.PosDef)
    (hreduced : IsMinkowskiReducedTernary A) (hdet : A.det = 10) :
    A 0 0 ≤ 2 ∧ A 1 1 ≤ 3 ∧ A 2 2 ≤ 11 ∧
      -1 ≤ A 0 1 ∧ A 0 1 ≤ 1 ∧
      -1 ≤ A 0 2 ∧ A 0 2 ≤ 1 ∧
      -1 ≤ A 1 2 ∧ A 1 2 ≤ 1 := by
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    hpp, hpn, hnp, hnn⟩
  let a := A 0 0
  let b := A 1 1
  let c := A 2 2
  let t := A 0 1
  let s := A 0 2
  let r := A 1 2
  have ha : 0 < a := hA.diag_pos
  have hb : 0 < b := hA.diag_pos
  have hc : 0 < c := hA.diag_pos
  have h10 : A 1 0 = t := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa [t] using hentry.symm
  have h20 : A 2 0 = s := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa [s] using hentry.symm
  have h21 : A 2 1 = r := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa [r] using hentry.symm
  have hdetFormula :
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 10 := by
    rw [← hdet]
    simp [Matrix.det_fin_three, a, b, c, t, s, r, h10, h20, h21]
    ring
  have hab' : a ≤ b := hab
  have hbc' : b ≤ c := hbc
  have htAbs : |2 * t| ≤ a := htBound
  have hsAbs : |2 * s| ≤ a := hsBound
  have hrAbs : |2 * r| ≤ b := hrBound
  have htLinear := abs_le.mp htAbs
  have hsLinear := abs_le.mp hsAbs
  have hrLinear := abs_le.mp hrAbs
  by_cases hproduct : 0 ≤ t * s * r
  · have htSq : 4 * t ^ 2 ≤ a ^ 2 := by
      have hminus : 0 ≤ a - 2 * t := by omega
      have hplus : 0 ≤ a + 2 * t := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hsSq : 4 * s ^ 2 ≤ a ^ 2 := by
      have hminus : 0 ≤ a - 2 * s := by omega
      have hplus : 0 ≤ a + 2 * s := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have hrSq : 4 * r ^ 2 ≤ b ^ 2 := by
      have hminus : 0 ≤ b - 2 * r := by omega
      have hplus : 0 ≤ b + 2 * r := by omega
      nlinarith only [mul_nonneg hminus hplus]
    have htScaled : 4 * c * t ^ 2 ≤ c * a ^ 2 := by
      have hdiff : 0 ≤ a ^ 2 - 4 * t ^ 2 := by nlinarith only [htSq]
      nlinarith only [mul_nonneg hc.le hdiff]
    have hsScaled : 4 * b * s ^ 2 ≤ b * a ^ 2 := by
      have hdiff : 0 ≤ a ^ 2 - 4 * s ^ 2 := by nlinarith only [hsSq]
      nlinarith only [mul_nonneg hb.le hdiff]
    have hrScaled : 4 * a * r ^ 2 ≤ a * b ^ 2 := by
      have hdiff : 0 ≤ b ^ 2 - 4 * r ^ 2 := by nlinarith only [hrSq]
      nlinarith only [mul_nonneg ha.le hdiff]
    have hfirstNonneg : 0 ≤ a * (b - a) * (3 * b + a) := by positivity
    have hfactor : 0 ≤ 4 * b - a := by nlinarith only [ha, hab']
    have hsecondNonneg : 0 ≤ a * (c - b) * (4 * b - a) :=
      mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hbc')) hfactor
    have hdetSos :
        a ^ 3 + a * (b - a) * (3 * b + a) +
            a * (c - b) * (4 * b - a) ≤ 40 := by
      nlinarith only [hdetFormula, hproduct, htScaled, hsScaled, hrScaled]
    have haLeThree : a ≤ 3 := by
      by_contra haNot
      have haFour : 4 ≤ a := by omega
      have haSquare : 16 ≤ a * a :=
        mul_le_mul haFour haFour (by norm_num) (by omega)
      have hcubic : 64 ≤ a ^ 3 := by
        have := mul_le_mul haFour haSquare (by norm_num : 0 ≤ (16 : ℤ)) (by omega)
        simpa [pow_succ, mul_assoc, mul_comm] using this
      nlinarith
    have haLeTwo : a ≤ 2 := by
      by_contra haNot
      have haThree : a = 3 := by omega
      have hbLeThree : b ≤ 3 := by
        by_contra hbNot
        have hbFour : 4 ≤ b := by omega
        have hproductLower : 15 ≤ (b - 3) * (3 * b + 3) := by
          have := mul_le_mul (by omega : 1 ≤ b - 3) (by omega : 15 ≤ 3 * b + 3)
            (by norm_num : 0 ≤ (15 : ℤ)) (by omega : 0 ≤ b - 3)
          norm_num at this ⊢
          exact this
        rw [haThree] at hdetSos hsecondNonneg
        nlinarith
      have hbThree : b = 3 := by omega
      have hcLeThree : c ≤ 3 := by
        by_contra hcNot
        have hcFour : 4 ≤ c := by omega
        rw [haThree, hbThree] at hdetSos hfirstNonneg
        nlinarith
      have hcThree : c = 3 := by omega
      rw [haThree, hbThree, hcThree] at hdetFormula
      rw [haThree] at htLinear hsLinear
      rw [hbThree] at hrLinear
      have htRangeThree : -1 ≤ t ∧ t ≤ 1 := by omega
      have hsRangeThree : -1 ≤ s ∧ s ≤ 1 := by omega
      have hrRangeThree : -1 ≤ r ∧ r ≤ 1 := by omega
      rcases htRangeThree with ⟨htLower, htUpper⟩
      rcases hsRangeThree with ⟨hsLower, hsUpper⟩
      rcases hrRangeThree with ⟨hrLower, hrUpper⟩
      interval_cases t <;> interval_cases s <;> interval_cases r
      all_goals norm_num at hdetFormula
    have htRange : -1 ≤ t ∧ t ≤ 1 := by omega
    have hsRange : -1 ≤ s ∧ s ≤ 1 := by omega
    have haCases : a = 1 ∨ a = 2 := by omega
    rcases haCases with haOne | haTwo
    · have htZero : t = 0 := by omega
      have hsZero : s = 0 := by omega
      have hbinaryDet : b * c - r ^ 2 = 10 := by
        rw [haOne, htZero, hsZero] at hdetFormula
        norm_num at hdetFormula ⊢
        exact hdetFormula
      have hbcMul : b ^ 2 ≤ b * c := by
        have hdiff : 0 ≤ c - b := by omega
        nlinarith only [mul_nonneg hb.le hdiff]
      have hbSquareBound : 3 * b ^ 2 ≤ 40 := by
        nlinarith only [hbinaryDet, hrSq, hbcMul]
      have hbLeThree : b ≤ 3 := by
        by_contra hbNot
        have hbFour : 4 ≤ b := by omega
        have hbSquare : 16 ≤ b ^ 2 := by
          have := mul_le_mul hbFour hbFour (by norm_num : 0 ≤ (4 : ℤ)) (by omega)
          simpa [pow_two] using this
        nlinarith
      have hrRange : -1 ≤ r ∧ r ≤ 1 := by omega
      have hrSquare : r ^ 2 ≤ 1 := by
        rcases hrRange with ⟨hrLower, hrUpper⟩
        interval_cases r <;> norm_num
      have hbcLe : b * c ≤ 11 := by nlinarith only [hbinaryDet, hrSquare]
      have hcLe : c ≤ 11 := by
        have hfactorC : 0 ≤ (b - 1) * c :=
          mul_nonneg (by omega) hc.le
        nlinarith
      exact ⟨by simpa [a] using haLeTwo, by simpa [b] using hbLeThree,
        by simpa [c] using hcLe, by simpa [t] using htRange.1,
        by simpa [t] using htRange.2, by simpa [s] using hsRange.1,
        by simpa [s] using hsRange.2, by simpa [r] using hrRange.1,
        by simpa [r] using hrRange.2⟩
    · have hbLeThree : b ≤ 3 := by
        by_contra hbNot
        have hbFour : 4 ≤ b := by omega
        have hproductLower : 28 ≤ (b - 2) * (3 * b + 2) := by
          have := mul_le_mul (by omega : 2 ≤ b - 2) (by omega : 14 ≤ 3 * b + 2)
            (by norm_num : 0 ≤ (14 : ℤ)) (by omega : 0 ≤ b - 2)
          norm_num at this ⊢
          exact this
        rw [haTwo] at hdetSos hsecondNonneg
        nlinarith
      have hbCases : b = 2 ∨ b = 3 := by omega
      have hcLeFour : c ≤ 4 := by
        rcases hbCases with hbTwo | hbThree
        · rw [haTwo, hbTwo] at hdetSos
          nlinarith
        · rw [haTwo, hbThree] at hdetSos
          nlinarith
      have hrRange : -1 ≤ r ∧ r ≤ 1 := by omega
      exact ⟨by simpa [a] using haLeTwo, by simpa [b] using hbLeThree,
        by simpa [c] using (show c ≤ 11 by omega), by simpa [t] using htRange.1,
        by simpa [t] using htRange.2, by simpa [s] using hsRange.1,
        by simpa [s] using hsRange.2, by simpa [r] using hrRange.1,
        by simpa [r] using hrRange.2⟩
  · exact (hproduct (reduced_det_ten_product_nonnegative ha hab' hbc' htAbs hsAbs
      hrAbs hpp hpn hnp hnn hdetFormula)).elim

private theorem exists_reducedDeterminantTenCertificate
    {a b c t s r : ℤ} (htuple : IsReducedDeterminantTenTuple a b c t s r)
    (haUpper : a ≤ 2) (hbUpper : b ≤ 3) (hcUpper : c ≤ 11)
    (htLower : -1 ≤ t) (htUpper : t ≤ 1)
    (hsLower : -1 ≤ s) (hsUpper : s ≤ 1)
    (hrLower : -1 ≤ r) (hrUpper : r ≤ 1) :
    ∃ certificate ∈ reducedDeterminantTenCertificates,
      (certificate.a : ℤ) = a ∧ (certificate.b : ℤ) = b ∧
        (certificate.c : ℤ) = c ∧ certificate.t = t ∧ certificate.s = s ∧
        certificate.r = r := by
  have haPos : 0 < a := htuple.1
  have hbPos : 0 < b := lt_of_lt_of_le haPos htuple.2.1
  have hcPos : 0 < c := lt_of_lt_of_le hbPos htuple.2.2.1
  let af : Fin 2 := ⟨(a - 1).toNat, by omega⟩
  let bf : Fin 3 := ⟨(b - 1).toNat, by omega⟩
  let cf : Fin 11 := ⟨(c - 1).toNat, by omega⟩
  let tf : Fin 3 := ⟨(t + 1).toNat, by omega⟩
  let sf : Fin 3 := ⟨(s + 1).toNat, by omega⟩
  let rf : Fin 3 := ⟨(r + 1).toNat, by omega⟩
  have haDecode : boundedFirstDiag af = a := by
    dsimp [boundedFirstDiag, af]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hbDecode : boundedSmallDiag bf = b := by
    dsimp [boundedSmallDiag, bf]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hcDecode : boundedDiag cf = c := by
    dsimp [boundedDiag, cf]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have htDecode : boundedCross tf = t := by
    dsimp [boundedCross, tf]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hsDecode : boundedCross sf = s := by
    dsimp [boundedCross, sf]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hrDecode : boundedCross rf = r := by
    dsimp [boundedCross, rf]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hfiniteTuple : IsReducedDeterminantTenTuple (boundedFirstDiag af)
      (boundedSmallDiag bf) (boundedDiag cf) (boundedCross tf) (boundedCross sf)
      (boundedCross rf) := by
    simpa [haDecode, hbDecode, hcDecode, htDecode, hsDecode, hrDecode] using htuple
  have hany := finite_reducedDeterminantTenCertificates_cover af bf cf tf sf rf hfiniteTuple
  obtain ⟨certificate, hmember, hmatch⟩ := List.any_eq_true.mp hany
  have hfields : (certificate.a : ℤ) = boundedFirstDiag af ∧
      (certificate.b : ℤ) = boundedSmallDiag bf ∧
      (certificate.c : ℤ) = boundedDiag cf ∧
      certificate.t = boundedCross tf ∧ certificate.s = boundedCross sf ∧
      certificate.r = boundedCross rf := by
    change decide ((certificate.a : ℤ) = boundedFirstDiag af ∧
      (certificate.b : ℤ) = boundedSmallDiag bf ∧
      (certificate.c : ℤ) = boundedDiag cf ∧
      certificate.t = boundedCross tf ∧ certificate.s = boundedCross sf ∧
      certificate.r = boundedCross rf) = true at hmatch
    exact of_decide_eq_true hmatch
  refine ⟨certificate, hmember, ?_⟩
  simpa [haDecode, hbDecode, hcDecode, htDecode, hsDecode, hrDecode] using hfields

private theorem det_gram_of_isUnit_ten {Q change : Matrix (Fin 3) (Fin 3) ℤ}
    (hchange : IsUnit change) : (gram Q change).det = Q.det := by
  have hdetUnit : IsUnit change.det := (Matrix.isUnit_iff_isUnit_det change).mp hchange
  rcases Int.isUnit_iff.mp hdetUnit with hdet | hdet
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]
  · simp [gram, Matrix.det_mul, Matrix.det_transpose, hdet]

set_option maxHeartbeats 1000000 in
theorem determinantTen_classification : DeterminantTenClassification := by
  intro Q hQ hdetQ
  obtain ⟨change, hchange, hreduced⟩ := exists_minkowski_reduced_gram_basis hQ
  let A := gram Q change
  have hA : A.PosDef := gram_posDef hQ (Matrix.mulVec_injective_of_isUnit hchange)
  have hdetA : A.det = 10 := (det_gram_of_isUnit_ten hchange).trans hdetQ
  obtain ⟨haUpper, hbUpper, hcUpper, htLower, htUpper, hsLower, hsUpper,
      hrLower, hrUpper⟩ := minkowski_reduced_det_ten_bounds hA hreduced hdetA
  rcases hreduced with ⟨hab, hbc, htBound, hsBound, hrBound,
    hpp, hpn, hnp, hnn⟩
  let a := A 0 0
  let b := A 1 1
  let c := A 2 2
  let t := A 0 1
  let s := A 0 2
  let r := A 1 2
  have h10 : A 1 0 = t := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 1 0)
      hA.isHermitian
    simpa [t] using hentry.symm
  have h20 : A 2 0 = s := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 0)
      hA.isHermitian
    simpa [s] using hentry.symm
  have h21 : A 2 1 = r := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 2 1)
      hA.isHermitian
    simpa [r] using hentry.symm
  have hdetFormula :
      a * b * c + 2 * t * s * r - a * r ^ 2 - b * s ^ 2 - c * t ^ 2 = 10 := by
    rw [← hdetA]
    simp [Matrix.det_fin_three, a, b, c, t, s, r, h10, h20, h21]
    ring
  have htuple : IsReducedDeterminantTenTuple a b c t s r := by
    refine ⟨hA.diag_pos, hab, hbc, htBound, hsBound, hrBound,
      hpp, hpn, hnp, hnn, hdetFormula⟩
  obtain ⟨certificate, hmember, haCert, hbCert, hcCert, htCert, hsCert, hrCert⟩ :=
    exists_reducedDeterminantTenCertificate htuple haUpper hbUpper hcUpper
      htLower htUpper hsLower hsUpper hrLower hrUpper
  have hsource : A = certificate.source := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ReducedDeterminantTenCertificate.source, reducedDeterminantTenMatrix,
        a, b, c, t, s, r, h10, h20, h21, haCert, hbCert, hcCert,
        htCert, hsCert, hrCert]
  have hvalid := reducedDeterminantTenCertificates_valid certificate hmember
  have hcertificateUnit : IsUnit certificate.change := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rcases hvalid.1 with hdet | hdet <;> rw [hdet] <;> norm_num
  let finalChange := change * certificate.change
  have hfinalUnit : IsUnit finalChange := hchange.mul hcertificateUnit
  have hfinalGram : gram Q finalChange = certificate.kind.form := by
    change gram Q (change * certificate.change) = certificate.kind.form
    rw [← gram_mul]
    change gram A certificate.change = certificate.kind.form
    rw [hsource]
    exact hvalid.2
  refine ⟨finalChange, hfinalUnit, ?_⟩
  cases hkind : certificate.kind with
  | oneTwoFive =>
      left
      simpa [DeterminantTenKind.form, hkind] using hfinalGram
  | j =>
      right; left
      simpa [DeterminantTenKind.form, hkind] using hfinalGram
  | k =>
      right; right; left
      simpa [DeterminantTenKind.form, hkind] using hfinalGram
  | l =>
      right; right; right
      simpa [DeterminantTenKind.form, hkind] using hfinalGram

theorem oneTwoFive_primitive_coprime : OneTwoFivePrimitiveCoprimeCases :=
  oneTwoFive_primitive_coprime_of_determinantTenClassification
    determinantTen_classification

end Submission.Escalator
