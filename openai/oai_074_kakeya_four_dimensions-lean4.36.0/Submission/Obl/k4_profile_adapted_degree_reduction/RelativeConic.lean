import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Obl.k4_profile_adapted_degree_reduction.Multilinear
import Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.ConicHigherKernels

/-!
# Quadratics whose Hessian nearly vanishes along seven conic directions

* `quadratic_form_near_conic`: a symmetric `H` that is `η`-small at five exact zeros
  (in general position) of a normalized conic `M` is `C A^30 η`-close to a multiple `μ M`.
  The proof is explicit linear algebra in the frame of three of the points:
  Cramer coordinates, two cross-product identities, and the Gram reconstruction.
* `second_difference_hessian`: the second difference of a quadratic polynomial is its
  Hessian form, and `abs_qform_hessMat_le` combines this with a chord bound for an
  approximating function.
* `quadratic_conic_split`: a quadratic polynomial with small Hessian tests along the conic
  directions is its affine Taylor polynomial plus `(μ/2) qformPoly M zc`, up to a small
  quadratic remainder.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set Matrix
open Submission.Lib.K4CubicTests
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-! ## Elementary bounds -/

theorem abs_mul_sub_mul_le {A u v w t : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ A) (hw : |w| ≤ A)
    (ht : |t| ≤ A) : |u * v - w * t| ≤ 2 * A ^ 2 := by
  have hA : 0 ≤ A := (abs_nonneg u).trans hu
  calc |u * v - w * t| ≤ |u * v| + |w * t| := abs_sub _ _
    _ = |u| * |v| + |w| * |t| := by rw [abs_mul, abs_mul]
    _ ≤ A * A + A * A := add_le_add (mul_le_mul hu hv (abs_nonneg _) hA)
        (mul_le_mul hw ht (abs_nonneg _) hA)
    _ = 2 * A ^ 2 := by ring

theorem abs_neg_mul_add_mul_le {A u v w t : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ A) (hw : |w| ≤ A)
    (ht : |t| ≤ A) : |-(u * v) + w * t| ≤ 2 * A ^ 2 := by
  rw [show -(u * v) + w * t = w * t - u * v by ring]
  exact abs_mul_sub_mul_le hw ht hu hv

theorem abs_triple_le {A u v w : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ A) (hw : |w| ≤ A) :
    |u * v * w| ≤ A ^ 3 := by
  have hA : 0 ≤ A := (abs_nonneg u).trans hu
  rw [abs_mul, abs_mul]
  calc |u| * |v| * |w| ≤ A * A * A :=
        mul_le_mul (mul_le_mul hu hv (abs_nonneg _) hA) hw (abs_nonneg _) (by positivity)
    _ = A ^ 3 := by ring

theorem abs_det3_le {A : ℝ} {x y z : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ A) (hy : ∀ i, |y i| ≤ A)
    (hz : ∀ i, |z i| ≤ A) : |det3 x y z| ≤ 6 * A ^ 3 := by
  rw [det3_expand]
  have t1 := abs_triple_le (hx 0) (hy 1) (hz 2)
  have t2 := abs_triple_le (hx 0) (hy 2) (hz 1)
  have t3 := abs_triple_le (hx 1) (hy 0) (hz 2)
  have t4 := abs_triple_le (hx 1) (hy 2) (hz 0)
  have t5 := abs_triple_le (hx 2) (hy 0) (hz 1)
  have t6 := abs_triple_le (hx 2) (hy 1) (hz 0)
  rw [abs_le] at t1 t2 t3 t4 t5 t6 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2,
    t6.1, t6.2]

/-- `|bil Q p r| ≤ A² qmass Q` for coordinatewise bounded vectors. -/
theorem abs_bil_le_mass {A : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ) {p r : Fin 3 → ℝ}
    (hp : ∀ i, |p i| ≤ A) (hr : ∀ i, |r i| ≤ A) : |bil Q p r| ≤ A ^ 2 * qmass Q := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hp 0)
  have hterm (a b : Fin 3) : |p a * Q a b * r b| ≤ A ^ 2 * |Q a b| := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hp a) (le_refl |Q a b|) (abs_nonneg _) hA
    have h2 := mul_le_mul h1 (hr b) (abs_nonneg _) (by positivity)
    nlinarith
  calc |bil Q p r| ≤ ∑ a, ∑ b, |p a * Q a b * r b| := by
        unfold bil
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, A ^ 2 * |Q a b| :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = A ^ 2 * qmass Q := by
        unfold qmass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

/-! ## Cramer coordinates in a frame of three points -/

theorem det3_cramer (x y z w : Fin 3 → ℝ) (i : Fin 3) :
    det3 x y z * w i = det3 w y z * x i + det3 x w z * y i + det3 x y w * z i := by
  simp only [det3_expand]
  fin_cases i <;> simp <;> ring

theorem qform_comb (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsSymm) (a b c : ℝ)
    (x y z : Fin 3 → ℝ) :
    qform Q (fun i => a * x i + b * y i + c * z i) =
      a ^ 2 * qform Q x + b ^ 2 * qform Q y + c ^ 2 * qform Q z +
        2 * (a * b * bil Q x y + a * c * bil Q x z + b * c * bil Q y z) := by
  have h1 := bil_comm hQ y x
  have h2 := bil_comm hQ z x
  have h3 := bil_comm hQ z y
  have key : qform Q (fun i => a * x i + b * y i + c * z i) =
      a ^ 2 * qform Q x + b ^ 2 * qform Q y + c ^ 2 * qform Q z +
        a * b * (bil Q x y + bil Q y x) + a * c * (bil Q x z + bil Q z x) +
          b * c * (bil Q y z + bil Q z y) := by
    simp only [qform, bil, Fin.sum_univ_three]
    ring
  rw [key, h1, h2, h3]
  ring

/-- **The frame identity.** The quadratic form at `w`, scaled by the frame determinant squared,
in terms of the Gram values of the frame `x, y, z`. -/
theorem qform_frame (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsSymm) (x y z w : Fin 3 → ℝ) :
    det3 x y z ^ 2 * qform Q w =
      det3 w y z ^ 2 * qform Q x + det3 x w z ^ 2 * qform Q y + det3 x y w ^ 2 * qform Q z +
        2 * (det3 w y z * det3 x w z * bil Q x y + det3 w y z * det3 x y w * bil Q x z +
          det3 x w z * det3 x y w * bil Q y z) := by
  have hw : (fun i => det3 x y z * w i) =
      fun i => det3 w y z * x i + det3 x w z * y i + det3 x y w * z i :=
    funext (det3_cramer x y z w)
  have hs : qform Q (fun i => det3 x y z * w i) = det3 x y z ^ 2 * qform Q w := by
    simp only [qform, Fin.sum_univ_three]
    ring
  rw [← hs, hw, qform_comb Q hQ]

/-- The Plücker-type identity for two further points. -/
theorem det3_plucker (x y z w v : Fin 3 → ℝ) :
    det3 w y z * det3 x v z - det3 x w z * det3 v y z = det3 x y z * det3 w v z := by
  simp only [det3_expand]
  ring

/-! ## Two cross-product identities -/

theorem minor_identities (m₁ m₂ m₃ h₁ h₂ h₃ u₁ u₂ u₃ v₁ v₂ v₃ E₁ E₂ : ℝ)
    (hmu : m₁ * u₁ + m₂ * u₂ + m₃ * u₃ = 0) (hmv : m₁ * v₁ + m₂ * v₂ + m₃ * v₃ = 0)
    (hhu : h₁ * u₁ + h₂ * u₂ + h₃ * u₃ = E₁) (hhv : h₁ * v₁ + h₂ * v₂ + h₃ * v₃ = E₂) :
    (u₂ * v₃ - u₃ * v₂) * (h₁ * m₂ - h₂ * m₁) = m₁ * (u₃ * E₂ - v₃ * E₁) ∧
    (u₂ * v₃ - u₃ * v₂) * (h₃ * m₁ - h₁ * m₃) = m₁ * (u₂ * E₂ - v₂ * E₁) ∧
    (u₂ * v₃ - u₃ * v₂) * (h₂ * m₃ - h₃ * m₂) = m₁ * (u₁ * E₂ - v₁ * E₁) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-h₁ * u₃) * hmv + (h₁ * v₃) * hmu + (m₁ * u₃) * hhv - (m₁ * v₃) * hhu
  · linear_combination (-h₁ * u₂) * hmv + (h₁ * v₂) * hmu + (m₁ * u₂) * hhv - (m₁ * v₂) * hhu
  · linear_combination (h₂ * u₂ + h₃ * u₃) * hmv - (h₂ * v₂ + h₃ * v₃) * hmu +
      (m₁ * u₁) * hhv - (m₁ * v₁) * hhu

/-! ## Gram reconstruction in the frame -/

/-- The frame matrix with rows `x, y, z`. -/
def frameRows (x y z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![x, y, z]

theorem det_frameRows (x y z : Fin 3 → ℝ) : (frameRows x y z).det = det3 x y z := rfl

/-- Every entry of a matrix is a combination of its Gram values in a frame. -/
theorem entry_eq_frame_sum (Q : Matrix (Fin 3) (Fin 3) ℝ) (x y z : Fin 3 → ℝ)
    (hD : det3 x y z ≠ 0) (a b : Fin 3) :
    Q a b = ∑ i, ∑ j, (frameRows x y z)⁻¹ a i * (frameRows x y z)⁻¹ b j *
      bil Q (![x, y, z] i) (![x, y, z] j) := by
  set P := frameRows x y z with hPdef
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr hD
  have hG (i j : Fin 3) : (P * Q * P.transpose) i j = bil Q (![x, y, z] i) (![x, y, z] j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bil, Finset.sum_mul, hPdef, frameRows,
      Matrix.of_apply]
    rw [Finset.sum_comm]
  have hQ : P⁻¹ * (P * Q * P.transpose) * P⁻¹.transpose = Q := by
    have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    have h2 : P.transpose * P⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc P⁻¹ * (P * Q * P.transpose) * P⁻¹.transpose =
          (P⁻¹ * P) * Q * (P.transpose * P⁻¹.transpose) := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  calc Q a b = (P⁻¹ * (P * Q * P.transpose) * P⁻¹.transpose) a b := by rw [hQ]
    _ = ∑ j, (∑ i, P⁻¹ a i * (P * Q * P.transpose) i j) * P⁻¹ b j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ i, ∑ j, P⁻¹ a i * P⁻¹ b j * bil Q (![x, y, z] i) (![x, y, z] j) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hG]
        ring

set_option maxHeartbeats 800000 in
/-- Adjugate entries of a matrix with entries bounded by `A`. -/
theorem abs_adjugate_le {A : ℝ} (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : ∀ r c, |B r c| ≤ A)
    (a i : Fin 3) : |B.adjugate a i| ≤ 2 * A ^ 2 := by
  rw [Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_fin_const] <;>
    first
      | exact abs_mul_sub_mul_le (hB _ _) (hB _ _) (hB _ _) (hB _ _)
      | exact abs_neg_mul_add_mul_le (hB _ _) (hB _ _) (hB _ _) (hB _ _)

theorem frameRows_entry_le {A : ℝ} {x y z : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ A)
    (hy : ∀ i, |y i| ≤ A) (hz : ∀ i, |z i| ≤ A) (r c : Fin 3) : |frameRows x y z r c| ≤ A := by
  fin_cases r
  · exact hx c
  · exact hy c
  · exact hz c

theorem abs_frameRows_inv_le {A : ℝ} (hA : 0 < A) {x y z : Fin 3 → ℝ}
    (hx : ∀ i, |x i| ≤ A) (hy : ∀ i, |y i| ≤ A) (hz : ∀ i, |z i| ≤ A)
    (hD : A⁻¹ ≤ |det3 x y z|) (a i : Fin 3) : |(frameRows x y z)⁻¹ a i| ≤ 2 * A ^ 3 := by
  have hDpos : 0 < |det3 x y z| := (inv_pos.mpr hA).trans_le hD
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, det_frameRows]
  have hadj := abs_adjugate_le (frameRows x y z) (frameRows_entry_le hx hy hz) a i
  have hinv : |(det3 x y z)⁻¹| ≤ A := by
    rw [abs_inv]
    calc |det3 x y z|⁻¹ ≤ (A⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hA) hD
      _ = A := inv_inv A
  calc |(det3 x y z)⁻¹ * (frameRows x y z).adjugate a i| =
        |(det3 x y z)⁻¹| * |(frameRows x y z).adjugate a i| := abs_mul _ _
    _ ≤ A * (2 * A ^ 2) := mul_le_mul hinv hadj (abs_nonneg _) hA.le
    _ = 2 * A ^ 3 := by ring

/-- Entries are controlled by the Gram values in a well-conditioned frame. -/
theorem abs_entry_le_of_gram {A g : ℝ} (hA : 0 < A) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    {x y z : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ A) (hy : ∀ i, |y i| ≤ A) (hz : ∀ i, |z i| ≤ A)
    (hD : A⁻¹ ≤ |det3 x y z|) (hg : ∀ i j, |bil Q (![x, y, z] i) (![x, y, z] j)| ≤ g)
    (a b : Fin 3) : |Q a b| ≤ 36 * A ^ 6 * g := by
  have hD0 : det3 x y z ≠ 0 := by
    intro h
    rw [h, abs_zero] at hD
    exact absurd hD (not_le.mpr (inv_pos.mpr hA))
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg 0 0)
  have hinv := abs_frameRows_inv_le hA hx hy hz hD
  rw [entry_eq_frame_sum Q x y z hD0 a b]
  have hterm (i j : Fin 3) : |(frameRows x y z)⁻¹ a i * (frameRows x y z)⁻¹ b j *
      bil Q (![x, y, z] i) (![x, y, z] j)| ≤ 2 * A ^ 3 * (2 * A ^ 3) * g := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hinv a i) (hinv b j) (abs_nonneg _) (by positivity)) (hg i j)
      (abs_nonneg _) (by positivity)
  calc _ ≤ ∑ i, ∑ j, |(frameRows x y z)⁻¹ a i * (frameRows x y z)⁻¹ b j *
        bil Q (![x, y, z] i) (![x, y, z] j)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 2 * A ^ 3 * (2 * A ^ 3) * g :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 36 * A ^ 6 * g := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

theorem qmass_le_of_gram {A g : ℝ} (hA : 0 < A) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    {x y z : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ A) (hy : ∀ i, |y i| ≤ A) (hz : ∀ i, |z i| ≤ A)
    (hD : A⁻¹ ≤ |det3 x y z|) (hg : ∀ i j, |bil Q (![x, y, z] i) (![x, y, z] j)| ≤ g) :
    qmass Q ≤ 324 * A ^ 6 * g := by
  unfold qmass
  calc ∑ a, ∑ b, |Q a b| ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, 36 * A ^ 6 * g :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          abs_entry_le_of_gram hA Q hx hy hz hD hg a b
    _ = 324 * A ^ 6 * g := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-! ## Choosing the scalar from the minors -/

theorem exists_scalar_of_minors (hv mv : Fin 3 → ℝ) {τ θ : ℝ} (hθ : 0 < θ)
    (hminor : ∀ i j, |hv i * mv j - hv j * mv i| ≤ τ) (k : Fin 3) (hk : θ ≤ |mv k|) :
    ∃ μ : ℝ, |μ| ≤ |hv k| / θ ∧ ∀ l, |hv l - μ * mv l| ≤ τ / θ := by
  have hmk : 0 < |mv k| := hθ.trans_le hk
  have hmk0 : mv k ≠ 0 := abs_pos.mp hmk
  refine ⟨hv k / mv k, ?_, ?_⟩
  · rw [abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hθ hk
  · intro l
    have hτ : 0 ≤ τ := (abs_nonneg _).trans (hminor l k)
    have heq : hv l - hv k / mv k * mv l = (hv l * mv k - hv k * mv l) / mv k := by
      field_simp
    rw [heq, abs_div]
    calc |hv l * mv k - hv k * mv l| / |mv k| ≤ τ / |mv k| :=
          div_le_div_of_nonneg_right (hminor l k) hmk.le
      _ ≤ τ / θ := div_le_div_of_nonneg_left hτ hθ hk

theorem gram_bound_of_nine {Q : Matrix (Fin 3) (Fin 3) ℝ} {x y z : Fin 3 → ℝ} {g : ℝ}
    (h00 : |bil Q x x| ≤ g) (h01 : |bil Q x y| ≤ g) (h02 : |bil Q x z| ≤ g)
    (h10 : |bil Q y x| ≤ g) (h11 : |bil Q y y| ≤ g) (h12 : |bil Q y z| ≤ g)
    (h20 : |bil Q z x| ≤ g) (h21 : |bil Q z y| ≤ g) (h22 : |bil Q z z| ≤ g) :
    ∀ i j, |bil Q (![x, y, z] i) (![x, y, z] j)| ≤ g := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

theorem bil_sub_smul (H M : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) (p r : Fin 3 → ℝ) :
    bil (H - μ • M) p r = bil H p r - μ * bil M p r := by
  simp only [bil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-! ## Quadratic forms nearly vanishing along a conic -/

set_option maxHeartbeats 4000000 in
/-- **Quadratic forms near a conic.** Let `M` be a normalized symmetric conic with seven exact
zeros `p i` in general position. A symmetric `H` that is `η`-small at these points is
`10⁸ A³⁰ η`-close to a multiple `μ M`, with `|μ| ≤ 324 A⁸ qmass H`. Only the first five
points are used. -/
theorem quadratic_form_near_conic {A η : ℝ} (hA : 2 ≤ A) (hη : 0 ≤ η)
    (M H : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) (hH : H.IsSymm) (hMmass : qmass M = 1)
    (p : Fin 7 → Fin 3 → ℝ) (hp : ∀ i a, |p i a| ≤ A)
    (hdet : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → A⁻¹ ≤ |det3 (p i) (p j) (p k)|)
    (hzero : ∀ i, qform M (p i) = 0) (htest : ∀ i, |qform H (p i)| ≤ η) :
    ∃ μ : ℝ, |μ| ≤ 324 * A ^ 8 * qmass H ∧
      ∀ a b, |H a b - μ * M a b| ≤ 10 ^ 8 * A ^ 30 * η := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  -- determinants of the frame `p 0, p 1, p 2` and of the further points `p 3, p 4`
  have hD : A⁻¹ ≤ |det3 (p 0) (p 1) (p 2)| := hdet 0 1 2 (by decide) (by decide) (by decide)
  have hc : A⁻¹ ≤ |det3 (p 0) (p 1) (p 3)| := hdet 0 1 3 (by decide) (by decide) (by decide)
  have hc' : A⁻¹ ≤ |det3 (p 0) (p 1) (p 4)| := hdet 0 1 4 (by decide) (by decide) (by decide)
  have hwv : A⁻¹ ≤ |det3 (p 3) (p 4) (p 2)| := hdet 3 4 2 (by decide) (by decide) (by decide)
  have hDu : |det3 (p 0) (p 1) (p 2)| ≤ 6 * A ^ 3 := abs_det3_le (hp 0) (hp 1) (hp 2)
  have hau : |det3 (p 3) (p 1) (p 2)| ≤ 6 * A ^ 3 := abs_det3_le (hp 3) (hp 1) (hp 2)
  have hbu : |det3 (p 0) (p 3) (p 2)| ≤ 6 * A ^ 3 := abs_det3_le (hp 0) (hp 3) (hp 2)
  have hcu : |det3 (p 0) (p 1) (p 3)| ≤ 6 * A ^ 3 := abs_det3_le (hp 0) (hp 1) (hp 3)
  have hau' : |det3 (p 4) (p 1) (p 2)| ≤ 6 * A ^ 3 := abs_det3_le (hp 4) (hp 1) (hp 2)
  have hbu' : |det3 (p 0) (p 4) (p 2)| ≤ 6 * A ^ 3 := abs_det3_le (hp 0) (hp 4) (hp 2)
  have hcu' : |det3 (p 0) (p 1) (p 4)| ≤ 6 * A ^ 3 := abs_det3_le (hp 0) (hp 1) (hp 4)
  -- names
  obtain ⟨D, hDdef⟩ : ∃ D, D = det3 (p 0) (p 1) (p 2) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = det3 (p 3) (p 1) (p 2) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = det3 (p 0) (p 3) (p 2) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = det3 (p 0) (p 1) (p 3) := ⟨_, rfl⟩
  obtain ⟨a', ha'def⟩ : ∃ a', a' = det3 (p 4) (p 1) (p 2) := ⟨_, rfl⟩
  obtain ⟨b', hb'def⟩ : ∃ b', b' = det3 (p 0) (p 4) (p 2) := ⟨_, rfl⟩
  obtain ⟨c', hc'def⟩ : ∃ c', c' = det3 (p 0) (p 1) (p 4) := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m, m = bil M (p 0) (p 1) := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m, m = bil M (p 0) (p 2) := ⟨_, rfl⟩
  obtain ⟨m₃, hm₃⟩ : ∃ m, m = bil M (p 1) (p 2) := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁⟩ : ∃ h, h = bil H (p 0) (p 1) := ⟨_, rfl⟩
  obtain ⟨h₂, hh₂⟩ : ∃ h, h = bil H (p 0) (p 2) := ⟨_, rfl⟩
  obtain ⟨h₃, hh₃⟩ : ∃ h, h = bil H (p 1) (p 2) := ⟨_, rfl⟩
  -- the frame identities
  have hMw := qform_frame M hM (p 0) (p 1) (p 2) (p 3)
  have hMv := qform_frame M hM (p 0) (p 1) (p 2) (p 4)
  have hHw := qform_frame H hH (p 0) (p 1) (p 2) (p 3)
  have hHv := qform_frame H hH (p 0) (p 1) (p 2) (p 4)
  rw [← hDdef, ← hadef, ← hbdef, ← hcdef, ← hm₁, ← hm₂, ← hm₃, hzero 0, hzero 1, hzero 2,
    hzero 3] at hMw
  rw [← hDdef, ← ha'def, ← hb'def, ← hc'def, ← hm₁, ← hm₂, ← hm₃, hzero 0, hzero 1, hzero 2,
    hzero 4] at hMv
  rw [← hDdef, ← hadef, ← hbdef, ← hcdef, ← hh₁, ← hh₂, ← hh₃] at hHw
  rw [← hDdef, ← ha'def, ← hb'def, ← hc'def, ← hh₁, ← hh₂, ← hh₃] at hHv
  rw [← hDdef] at hD hDu
  rw [← hadef] at hau
  rw [← hbdef] at hbu
  rw [← hcdef] at hc hcu
  rw [← ha'def] at hau'
  rw [← hb'def] at hbu'
  rw [← hc'def] at hc' hcu'
  have hmu : m₁ * (a * b) + m₂ * (a * c) + m₃ * (b * c) = 0 := by
    linear_combination (-1/2 : ℝ) * hMw
  have hmv : m₁ * (a' * b') + m₂ * (a' * c') + m₃ * (b' * c') = 0 := by
    linear_combination (-1/2 : ℝ) * hMv
  -- the H residuals
  obtain ⟨E₁, hE₁def⟩ : ∃ E, E = h₁ * (a * b) + h₂ * (a * c) + h₃ * (b * c) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂def⟩ : ∃ E, E = h₁ * (a' * b') + h₂ * (a' * c') + h₃ * (b' * c') := ⟨_, rfl⟩
  have hsq (t : ℝ) (ht : |t| ≤ 6 * A ^ 3) : t ^ 2 ≤ 36 * A ^ 6 := by
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ (6 * A ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
      _ = 36 * A ^ 6 := by ring
  have hres (t q : ℝ) (ht : |t| ≤ 6 * A ^ 3) (hq : |q| ≤ η) : |t ^ 2 * q| ≤ 36 * A ^ 6 * η := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul (hsq t ht) hq (abs_nonneg _) (by positivity)
  have hE₁ : |E₁| ≤ 72 * A ^ 6 * η := by
    have heq : E₁ = (D ^ 2 * qform H (p 3) - a ^ 2 * qform H (p 0) - b ^ 2 * qform H (p 1) -
        c ^ 2 * qform H (p 2)) / 2 := by rw [hE₁def]; linear_combination (-1/2 : ℝ) * hHw
    rw [heq, abs_div, abs_two]
    have k1 := hres D _ hDu (htest 3)
    have k2 := hres a _ hau (htest 0)
    have k3 := hres b _ hbu (htest 1)
    have k4 := hres c _ hcu (htest 2)
    have hX : |D ^ 2 * qform H (p 3) - a ^ 2 * qform H (p 0) - b ^ 2 * qform H (p 1) -
        c ^ 2 * qform H (p 2)| ≤ 144 * A ^ 6 * η := by
      have t1 := abs_sub (D ^ 2 * qform H (p 3) - a ^ 2 * qform H (p 0) - b ^ 2 * qform H (p 1))
        (c ^ 2 * qform H (p 2))
      have t2 := abs_sub (D ^ 2 * qform H (p 3) - a ^ 2 * qform H (p 0)) (b ^ 2 * qform H (p 1))
      have t3 := abs_sub (D ^ 2 * qform H (p 3)) (a ^ 2 * qform H (p 0))
      linarith
    linarith
  have hE₂ : |E₂| ≤ 72 * A ^ 6 * η := by
    have heq : E₂ = (D ^ 2 * qform H (p 4) - a' ^ 2 * qform H (p 0) - b' ^ 2 * qform H (p 1) -
        c' ^ 2 * qform H (p 2)) / 2 := by rw [hE₂def]; linear_combination (-1/2 : ℝ) * hHv
    rw [heq, abs_div, abs_two]
    have k1 := hres D _ hDu (htest 4)
    have k2 := hres a' _ hau' (htest 0)
    have k3 := hres b' _ hbu' (htest 1)
    have k4 := hres c' _ hcu' (htest 2)
    have hX : |D ^ 2 * qform H (p 4) - a' ^ 2 * qform H (p 0) - b' ^ 2 * qform H (p 1) -
        c' ^ 2 * qform H (p 2)| ≤ 144 * A ^ 6 * η := by
      have t1 := abs_sub (D ^ 2 * qform H (p 4) - a' ^ 2 * qform H (p 0) - b' ^ 2 * qform H (p 1))
        (c' ^ 2 * qform H (p 2))
      have t2 := abs_sub (D ^ 2 * qform H (p 4) - a' ^ 2 * qform H (p 0)) (b' ^ 2 * qform H (p 1))
      have t3 := abs_sub (D ^ 2 * qform H (p 4)) (a' ^ 2 * qform H (p 0))
      linarith
    linarith
  -- the cross identities
  obtain ⟨hI1, hI2, hI3⟩ := minor_identities m₁ m₂ m₃ h₁ h₂ h₃ (a * b) (a * c) (b * c)
    (a' * b') (a' * c') (b' * c') E₁ E₂ hmu hmv hE₁def.symm hE₂def.symm
  -- the pivot
  have hpl := det3_plucker (p 0) (p 1) (p 2) (p 3) (p 4)
  rw [← hDdef, ← hadef, ← hb'def, ← hbdef, ← ha'def] at hpl
  have hn₁ : a * c * (b' * c') - b * c * (a' * c') = c * c' * (D * det3 (p 3) (p 4) (p 2)) := by
    rw [← hpl]; ring
  have hinvpow : 0 < A⁻¹ := inv_pos.mpr hA0
  have hn₁low : (A⁻¹) ^ 4 ≤ |a * c * (b' * c') - b * c * (a' * c')| := by
    rw [hn₁, abs_mul, abs_mul, abs_mul]
    have k1 := mul_le_mul hc hc' hinvpow.le (abs_nonneg _)
    have k2 := mul_le_mul hD hwv hinvpow.le (abs_nonneg _)
    have k3 := mul_le_mul k1 k2 (by positivity) (by positivity)
    calc (A⁻¹) ^ 4 = A⁻¹ * A⁻¹ * (A⁻¹ * A⁻¹) := by ring
      _ ≤ _ := k3
  -- size bounds
  have hm₁b : |m₁| ≤ A ^ 2 := by
    have := abs_bil_le_mass M (hp 0) (hp 1)
    rw [hMmass, mul_one, ← hm₁] at this
    exact this
  have hprod (s t : ℝ) (hs : |s| ≤ 6 * A ^ 3) (ht : |t| ≤ 6 * A ^ 3) : |s * t| ≤ 36 * A ^ 6 := by
    rw [abs_mul]
    calc |s| * |t| ≤ 6 * A ^ 3 * (6 * A ^ 3) := mul_le_mul hs ht (abs_nonneg _) (by positivity)
      _ = 36 * A ^ 6 := by ring
  have hcomb (s t : ℝ) (hs : |s| ≤ 36 * A ^ 6) (ht : |t| ≤ 36 * A ^ 6) :
      |s * E₂ - t * E₁| ≤ 5184 * A ^ 12 * η := by
    have k1 : |s * E₂| ≤ 36 * A ^ 6 * (72 * A ^ 6 * η) := by
      rw [abs_mul]; exact mul_le_mul hs hE₂ (abs_nonneg _) (by positivity)
    have k2 : |t * E₁| ≤ 36 * A ^ 6 * (72 * A ^ 6 * η) := by
      rw [abs_mul]; exact mul_le_mul ht hE₁ (abs_nonneg _) (by positivity)
    calc |s * E₂ - t * E₁| ≤ |s * E₂| + |t * E₁| := abs_sub _ _
      _ ≤ 36 * A ^ 6 * (72 * A ^ 6 * η) + 36 * A ^ 6 * (72 * A ^ 6 * η) := add_le_add k1 k2
      _ = 5184 * A ^ 12 * η := by ring
  -- each minor
  have hminor_of (X Y : ℝ) (hXY : (a * c * (b' * c') - b * c * (a' * c')) * X = m₁ * Y)
      (hY : |Y| ≤ 5184 * A ^ 12 * η) : |X| ≤ 5184 * A ^ 18 * η := by
    have h1 : (A⁻¹) ^ 4 * |X| ≤ A ^ 2 * (5184 * A ^ 12 * η) := by
      calc (A⁻¹) ^ 4 * |X| ≤ |a * c * (b' * c') - b * c * (a' * c')| * |X| :=
            mul_le_mul_of_nonneg_right hn₁low (abs_nonneg _)
        _ = |m₁| * |Y| := by rw [← abs_mul, hXY, abs_mul]
        _ ≤ A ^ 2 * (5184 * A ^ 12 * η) := mul_le_mul hm₁b hY (abs_nonneg _) (by positivity)
    have hA4 : A ^ 4 * (A⁻¹) ^ 4 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hA0.ne', one_pow]
    calc |X| = A ^ 4 * ((A⁻¹) ^ 4 * |X|) := by rw [← mul_assoc, hA4, one_mul]
      _ ≤ A ^ 4 * (A ^ 2 * (5184 * A ^ 12 * η)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 5184 * A ^ 18 * η := by ring
  have hab := hprod a b hau hbu
  have hac := hprod a c hau hcu
  have hbc := hprod b c hbu hcu
  have hab' := hprod a' b' hau' hbu'
  have hac' := hprod a' c' hau' hcu'
  have hbc' := hprod b' c' hbu' hcu'
  have hM12 := hminor_of _ _ hI1 (hcomb _ _ hbc hbc')
  have hM31 := hminor_of _ _ hI2 (hcomb _ _ hac hac')
  have hM23 := hminor_of _ _ hI3 (hcomb _ _ hab hab')
  -- the scalar
  set τ : ℝ := 5184 * A ^ 18 * η with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hminor : ∀ i j, |![h₁, h₂, h₃] i * ![m₁, m₂, m₃] j - ![h₁, h₂, h₃] j * ![m₁, m₂, m₃] i| ≤ τ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_self, abs_zero]
    all_goals first
      | exact hτ0
      | exact hM12
      | (rw [show h₂ * m₁ - h₁ * m₂ = -(h₁ * m₂ - h₂ * m₁) by ring, abs_neg]; exact hM12)
      | exact hM31
      | (rw [show h₁ * m₃ - h₃ * m₁ = -(h₃ * m₁ - h₁ * m₃) by ring, abs_neg]; exact hM31)
      | exact hM23
      | (rw [show h₃ * m₂ - h₂ * m₃ = -(h₂ * m₃ - h₃ * m₂) by ring, abs_neg]; exact hM23)
  -- a large Gram value of `M`
  set θ : ℝ := (324 * A ^ 6)⁻¹ with hθdef
  have hθ : 0 < θ := by positivity
  have hmax : ∃ k : Fin 3, θ ≤ |![m₁, m₂, m₃] k| := by
    by_contra hcon
    push_neg at hcon
    have h1 : |m₁| < θ := by simpa using hcon 0
    have h2 : |m₂| < θ := by simpa using hcon 1
    have h3 : |m₃| < θ := by simpa using hcon 2
    set g := max (max |m₁| |m₂|) |m₃| with hg
    have hg1 : |m₁| ≤ g := le_max_of_le_left (le_max_left _ _)
    have hg2 : |m₂| ≤ g := le_max_of_le_left (le_max_right _ _)
    have hg3 : |m₃| ≤ g := le_max_right _ _
    have hglt : g < θ := max_lt (max_lt h1 h2) h3
    have hg0 : 0 ≤ g := (abs_nonneg _).trans hg1
    have hzz (i : Fin 7) : |bil M (p i) (p i)| ≤ g := by
      rw [← qform_eq_bil, hzero i, abs_zero]; exact hg0
    have hgram := gram_bound_of_nine (Q := M) (x := p 0) (y := p 1) (z := p 2) (g := g)
      (hzz 0) (by rw [← hm₁]; exact hg1) (by rw [← hm₂]; exact hg2)
      (by rw [bil_comm hM, ← hm₁]; exact hg1) (hzz 1) (by rw [← hm₃]; exact hg3)
      (by rw [bil_comm hM, ← hm₂]; exact hg2) (by rw [bil_comm hM, ← hm₃]; exact hg3) (hzz 2)
    have hDf : A⁻¹ ≤ |det3 (p 0) (p 1) (p 2)| := by rw [← hDdef]; exact hD
    have hq := qmass_le_of_gram hA0 M (hp 0) (hp 1) (hp 2) hDf hgram
    rw [hMmass] at hq
    have : 324 * A ^ 6 * g < 324 * A ^ 6 * θ := mul_lt_mul_of_pos_left hglt (by positivity)
    rw [hθdef, mul_inv_cancel₀ (by positivity)] at this
    linarith
  obtain ⟨k, hk⟩ := hmax
  obtain ⟨μ, hμ, hμl⟩ := exists_scalar_of_minors ![h₁, h₂, h₃] ![m₁, m₂, m₃] hθ hminor k hk
  -- bounds
  have hτθ : τ / θ = 1679616 * A ^ 24 * η := by
    rw [hτ, hθdef, div_inv_eq_mul]
    ring
  have hητθ : η ≤ τ / θ := by
    rw [hτθ]
    have h24 : (1 : ℝ) ≤ 1679616 * A ^ 24 := by
      have : (1 : ℝ) ≤ A ^ 24 := one_le_pow₀ hA1
      linarith
    calc η = 1 * η := by ring
      _ ≤ (1679616 * A ^ 24) * η := mul_le_mul_of_nonneg_right h24 hη
      _ = 1679616 * A ^ 24 * η := by ring
  refine ⟨μ, ?_, ?_⟩
  · -- the scalar size
    have hhk : |![h₁, h₂, h₃] k| ≤ A ^ 2 * qmass H := by
      fin_cases k
      · simpa [hh₁] using abs_bil_le_mass H (hp 0) (hp 1)
      · simpa [hh₂] using abs_bil_le_mass H (hp 0) (hp 2)
      · simpa [hh₃] using abs_bil_le_mass H (hp 1) (hp 2)
    calc |μ| ≤ |![h₁, h₂, h₃] k| / θ := hμ
      _ ≤ A ^ 2 * qmass H / θ := div_le_div_of_nonneg_right hhk hθ.le
      _ = 324 * A ^ 8 * qmass H := by rw [hθdef, div_inv_eq_mul]; ring
  · -- the entries of `H - μ M`
    have hl1 : |h₁ - μ * m₁| ≤ τ / θ := by simpa using hμl 0
    have hl2 : |h₂ - μ * m₂| ≤ τ / θ := by simpa using hμl 1
    have hl3 : |h₃ - μ * m₃| ≤ τ / θ := by simpa using hμl 2
    have hdiag (i : Fin 7) : |bil (H - μ • M) (p i) (p i)| ≤ τ / θ := by
      rw [bil_sub_smul, ← qform_eq_bil, ← qform_eq_bil, hzero i, mul_zero, sub_zero]
      exact (htest i).trans hητθ
    have hgram := gram_bound_of_nine (Q := H - μ • M) (x := p 0) (y := p 1) (z := p 2)
      (g := τ / θ) (hdiag 0)
      (by rw [bil_sub_smul, ← hh₁, ← hm₁]; exact hl1)
      (by rw [bil_sub_smul, ← hh₂, ← hm₂]; exact hl2)
      (by rw [bil_sub_smul, bil_comm hH, bil_comm hM, ← hh₁, ← hm₁]; exact hl1)
      (hdiag 1)
      (by rw [bil_sub_smul, ← hh₃, ← hm₃]; exact hl3)
      (by rw [bil_sub_smul, bil_comm hH, bil_comm hM, ← hh₂, ← hm₂]; exact hl2)
      (by rw [bil_sub_smul, bil_comm hH, bil_comm hM, ← hh₃, ← hm₃]; exact hl3)
      (hdiag 2)
    have hDf : A⁻¹ ≤ |det3 (p 0) (p 1) (p 2)| := by rw [← hDdef]; exact hD
    intro i j
    have he := abs_entry_le_of_gram hA0 (H - μ • M) (hp 0) (hp 1) (hp 2) hDf hgram i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hτθ] at he
    calc |H i j - μ * M i j| ≤ 36 * A ^ 6 * (1679616 * A ^ 24 * η) := he
      _ = 60466176 * (A ^ 30 * η) := by ring
      _ ≤ 10 ^ 8 * (A ^ 30 * η) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ 8 * A ^ 30 * η := by ring

/-! ## The Hessian of a quadratic polynomial -/

/-- The Hessian matrix of a polynomial, read at the origin. For total degree at most two the
second partial derivatives are constants (`eval_second_pderiv_const`). -/
def hessMat (φ : MvPolynomial (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => eval 0 (pderiv a (pderiv b φ))

theorem hessMat_isSymm (φ : MvPolynomial (Fin 3) ℝ) : (hessMat φ).IsSymm :=
  Matrix.IsSymm.ext fun a b => by
    simp only [hessMat,
      Submission.Obl.k4_approximate_conic_taylor_decomposition.Kit.polynomial_pderiv_comm φ a b]

theorem totalDegree_dirDeriv_le (v : Fin 3 → ℝ) (G : MvPolynomial (Fin 3) ℝ) :
    (Dd v G).totalDegree ≤ G.totalDegree - 1 := by
  unfold polynomialDirectionalDerivative
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le G i

theorem dirDeriv_three_eq_zero (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (v : Fin 3 → ℝ) : Dd v (Dd v (Dd v φ)) = 0 := by
  have h1 := totalDegree_dirDeriv_le v φ
  have h2 := totalDegree_dirDeriv_le v (Dd v φ)
  have h0 : (Dd v (Dd v φ)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h0]
  simp [polynomialDirectionalDerivative]

theorem eval_second_pderiv_const (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (a b : Fin 3) (z : Fin 3 → ℝ) : eval z (pderiv a (pderiv b φ)) = hessMat φ a b := by
  have h1 := Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le φ b
  have h2 := Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le (pderiv b φ) a
  have hd : (pderiv a (pderiv b φ)).totalDegree = 0 := by omega
  unfold hessMat
  rw [totalDegree_eq_zero_iff_eq_C.mp hd]
  simp

theorem eval_dirDeriv (v z : Fin 3 → ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    eval z (Dd v F) = ∑ a, v a * eval z (pderiv a F) := by
  simp [polynomialDirectionalDerivative, map_sum]

theorem eval_dirDeriv_dirDeriv (v z : Fin 3 → ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    eval z (Dd v (Dd v F)) = ∑ a, ∑ b, v a * v b * eval z (pderiv a (pderiv b F)) := by
  simp only [polynomialDirectionalDerivative, map_sum, pderiv_C_mul, eval_mul, eval_C,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- For a quadratic polynomial the second directional derivative is the Hessian form. -/
theorem eval_dirDeriv_dirDeriv_quadratic (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (v z : Fin 3 → ℝ) : eval z (Dd v (Dd v φ)) = qform (hessMat φ) v := by
  rw [eval_dirDeriv_dirDeriv]
  unfold qform
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [eval_second_pderiv_const φ hφ a b z]
  ring

/-- The exact quadratic Taylor expansion of a quadratic polynomial along a line. -/
theorem quadratic_line_taylor (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (c v : Fin 3 → ℝ) :
    eval (fun i => c i + v i) φ =
      eval c φ + ∑ a, v a * eval c (pderiv a φ) + qform (hessMat φ) v / 2 := by
  have h := polynomial_line_quadratic_taylor_abs_le φ c v 0 le_rfl (fun t _ => by
    rw [dirDeriv_three_eq_zero φ hφ v, map_zero, abs_zero])
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, eval_dirDeriv, eval_dirDeriv_dirDeriv_quadratic φ hφ]

/-- **Second differences of a quadratic polynomial** are its Hessian form. -/
theorem second_difference_hessian (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (z v : Fin 3 → ℝ) (h : ℝ) :
    eval (fun i => z i + h * v i) φ - 2 * eval z φ + eval (fun i => z i - h * v i) φ =
      h ^ 2 * qform (hessMat φ) v := by
  have hp := quadratic_line_taylor φ hφ z (fun i => h * v i)
  have hm := quadratic_line_taylor φ hφ z (fun i => -(h * v i))
  have hm' : (fun i => z i + -(h * v i)) = fun i => z i - h * v i := by
    funext i; ring
  rw [hm'] at hm
  rw [hp, hm]
  have hq1 : qform (hessMat φ) (fun i => h * v i) = h ^ 2 * qform (hessMat φ) v := by
    simp only [qform, Fin.sum_univ_three]; ring
  have hq2 : qform (hessMat φ) (fun i => -(h * v i)) = h ^ 2 * qform (hessMat φ) v := by
    simp only [qform, Fin.sum_univ_three]; ring
  rw [hq1, hq2]
  simp only [Fin.sum_univ_three]
  ring

/-- **A Hessian test from an approximating function with a chord bound.** If `f` is within
`δ` of the quadratic `φ` at `z` and `z ± h v`, and `f` satisfies the midpoint chord bound along
`v`, then the Hessian form of `φ` at `v` is at most `(4δ + K h²)/h²`. -/
theorem abs_qform_hessMat_le (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (f : (Fin 3 → ℝ) → ℝ) (z v : Fin 3 → ℝ) {h δ K : ℝ} (hh : 0 < h)
    (hfz : |f z - eval z φ| ≤ δ)
    (hfp : |f (fun i => z i + h * v i) - eval (fun i => z i + h * v i) φ| ≤ δ)
    (hfm : |f (fun i => z i - h * v i) - eval (fun i => z i - h * v i) φ| ≤ δ)
    (hchord : |f z - (f (fun i => z i + h * v i) + f (fun i => z i - h * v i)) / 2| ≤
      K * h ^ 2 / 2) :
    |qform (hessMat φ) v| ≤ (4 * δ + K * h ^ 2) / h ^ 2 := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hsd := second_difference_hessian φ hφ z v h
  have key : |h ^ 2 * qform (hessMat φ) v| ≤ 4 * δ + K * h ^ 2 := by
    rw [← hsd]
    rw [abs_le] at hfz hfp hfm hchord ⊢
    constructor <;> linarith [hfz.1, hfz.2, hfp.1, hfp.2, hfm.1, hfm.2, hchord.1, hchord.2]
  rw [abs_mul, abs_of_pos hh2] at key
  rw [le_div_iff₀ hh2]
  linarith

/-! ## The conic split of a quadratic polynomial -/

/-- The affine Taylor polynomial of `φ` at `zc`. -/
def affTaylor (φ : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (eval zc φ) + ∑ i, C (eval zc (pderiv i φ)) * (X i - C (zc i))

theorem eval_affTaylor (φ : MvPolynomial (Fin 3) ℝ) (zc z : Fin 3 → ℝ) :
    eval z (affTaylor φ zc) = eval zc φ + ∑ i, (z i - zc i) * eval zc (pderiv i φ) := by
  simp only [affTaylor, eval_add, eval_C, map_sum, eval_mul, eval_sub, eval_X]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem totalDegree_affTaylor_le (φ : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) :
    (affTaylor φ zc).totalDegree ≤ 1 := by
  unfold affTaylor
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  rw [totalDegree_X]

/-- The exact quadratic Taylor formula of a quadratic polynomial at `zc`. -/
theorem quadratic_taylor_at (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (zc z : Fin 3 → ℝ) :
    eval z φ = eval z (affTaylor φ zc) + qform (hessMat φ) (fun i => z i - zc i) / 2 := by
  have h := quadratic_line_taylor φ hφ zc (fun i => z i - zc i)
  have hz : (fun i => zc i + (z i - zc i)) = z := by funext i; ring
  rw [hz] at h
  rw [h, eval_affTaylor]

theorem eval_qformPoly_eq_qform (M : Matrix (Fin 3) (Fin 3) ℝ) (zc z : Fin 3 → ℝ) :
    eval z (qformPoly M zc) = qform M (fun i => z i - zc i) := by
  rw [eval_qformPoly]
  unfold qform
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The conic split.** A quadratic polynomial whose Hessian is `η`-small at seven exact
zeros (in general position) of a normalized conic `M` equals its affine Taylor polynomial at
`zc` plus `(μ/2) qformPoly M zc`, up to a remainder at most
`10⁸ A³⁰ η / 2 · (∑ |z i - zc i|)²`. -/
theorem quadratic_conic_split {A η : ℝ} (hA : 2 ≤ A) (hη : 0 ≤ η)
    (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) (hMmass : qmass M = 1)
    (p : Fin 7 → Fin 3 → ℝ) (hp : ∀ i a, |p i a| ≤ A)
    (hdet : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → A⁻¹ ≤ |det3 (p i) (p j) (p k)|)
    (hzero : ∀ i, qform M (p i) = 0) (htest : ∀ i, |qform (hessMat φ) (p i)| ≤ η)
    (zc : Fin 3 → ℝ) :
    ∃ μ : ℝ, |μ| ≤ 324 * A ^ 8 * qmass (hessMat φ) ∧
      ∀ z : Fin 3 → ℝ,
        |eval z φ - eval z (affTaylor φ zc) - μ / 2 * eval z (qformPoly M zc)| ≤
          10 ^ 8 * A ^ 30 * η / 2 * (∑ i, |z i - zc i|) ^ 2 := by
  obtain ⟨μ, hμ, hentry⟩ := quadratic_form_near_conic hA hη M (hessMat φ) hM
    (hessMat_isSymm φ) hMmass p hp hdet hzero htest
  refine ⟨μ, hμ, fun z => ?_⟩
  set d : Fin 3 → ℝ := fun i => z i - zc i with hd
  have hsplit : eval z φ - eval z (affTaylor φ zc) - μ / 2 * eval z (qformPoly M zc) =
      (∑ a, ∑ b, d a * (hessMat φ a b - μ * M a b) * d b) / 2 := by
    rw [quadratic_taylor_at φ hφ zc z, eval_qformPoly_eq_qform]
    simp only [qform, Fin.sum_univ_three, hd]
    ring
  rw [hsplit, abs_div, abs_two]
  have hC : 0 ≤ 10 ^ 8 * A ^ 30 * η := by positivity
  have hterm (a b : Fin 3) : |d a * (hessMat φ a b - μ * M a b) * d b| ≤
      10 ^ 8 * A ^ 30 * η * (|d a| * |d b|) := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hentry a b) (abs_nonneg (d a))
    have := mul_le_mul_of_nonneg_right this (abs_nonneg (d b))
    nlinarith [abs_nonneg (d a), abs_nonneg (d b)]
  have hsum : |∑ a, ∑ b, d a * (hessMat φ a b - μ * M a b) * d b| ≤
      10 ^ 8 * A ^ 30 * η * (∑ i, |d i|) ^ 2 := by
    calc _ ≤ ∑ a, ∑ b, |d a * (hessMat φ a b - μ * M a b) * d b| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, 10 ^ 8 * A ^ 30 * η * (|d a| * |d b|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = 10 ^ 8 * A ^ 30 * η * (∑ i, |d i|) ^ 2 := by
          simp only [Fin.sum_univ_three]
          ring
  have hfin : (∑ i, |d i|) = ∑ i, |z i - zc i| := rfl
  rw [hfin] at hsum
  linarith

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
