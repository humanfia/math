import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Leibniz

/-!
# Second-order identities, in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space) and `dt` (time);
`g` is a symmetric matrix over `R` with two-sided symmetric inverse `P`.

* The Bochner formula `Δ |Ric|² = 2 ⟪Ric, Δ Ric⟫ + 2 |∇ Ric|²`.
* The Laplacian of `T(V, V)` for a symmetric `(0,2)`-tensor `T` and a vector field `V`.
* Given the evolution of `Ric`, the evolution
  `dt |Ric|² = Δ |Ric|² - 2 |∇ Ric|² + 4 ⟪Ric, Rm * Ric⟫`.

## Proof outline

* For `(0,2)`-tensors `T, S` let `⟪T, S⟫ = Σ T^{ij} S_{ij}` (`BochnerAux.ip`). In matrix form
  `⟪T, S⟫ = tr (P T P Sᵀ)`, and `∇ₐ T = ∂ₐ T - Aₐᵀ T - T Aₐ` with `Aₐ = (Γ^q_{a m})_{q m}`.
  Since `P` is parallel (`∂ₐ P = -(Aₐ P + P Aₐᵀ)`, `BianchiAux.nablaP`), the Leibniz rule
  `∂ₐ ⟪T, S⟫ = ⟪∇ₐ T, S⟫ + ⟪T, ∇ₐ S⟫` holds (`BochnerAux.d_ip`), the commutator terms
  having zero trace. Applying it twice and tracing with `P` gives the Bochner formula for any
  `(0,2)`-tensor (`BochnerAux.lap_sqOf`).
* The Leibniz rule for `T(V, W)` does not involve `P` (`BochnerAux.d_quadF`); applied twice and
  traced it gives `Δ (T(V,V))` (`BochnerAux.lap_quad_gen`).
* Under the flow `∂ₜ P = 2 P Ric P`, so `∂ₜ |Ric|² = 2 ⟪Ric, ∂ₜ Ric⟫ + 4 tr ((P Ric)³)`
  (`BochnerAux.dt_sqOf`); the cubic terms cancel against `-2 Ric²` in the evolution of `Ric`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

namespace BochnerAux

open scoped Matrix

/-! ### Reordering finite sums -/

theorem rot3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem rev3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := rot3 f
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem rot3' {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem swap22 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun a _ => rot3' _
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := rot3' _

/-! ### The pairing of `(0,2)`-tensors -/

/-- The pairing `⟪T, S⟫ = Σ T^{ij} S_{ij}` of two `(0,2)`-tensors. -/
def ip (P T S : Fin n → Fin n → R) : R := ∑ i, ∑ j, upOf P T i j * S i j

omit [Algebra ℝ R] in
theorem ip_symm (P T S : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i) :
    ip P T S = ip P S T := by
  simp only [ip, upOf, Finset.sum_mul]
  conv_lhs => rw [swap22]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hP i a, hP b j]; ring

omit [Algebra ℝ R] in
theorem sqOf_eq_ip (P T : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i) :
    sqOf P T = ip P T T := by
  simp only [sqOf, ip, upOf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hP b j]; ring

omit [Algebra ℝ R] in
theorem ip_add_sum (P T X : Fin n → Fin n → R) (c : Fin n → R)
    (Y : Fin n → Fin n → Fin n → R) :
    ip P T (fun i j => X i j + ∑ m, c m * Y m i j) = ip P T X + ∑ m, c m * ip P T (Y m) := by
  simp only [ip, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [rot3]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem ip_sum2 (P T : Fin n → Fin n → R) (X : Fin n → Fin n → Fin n → Fin n → R) :
    ip P T (fun i j => ∑ a, ∑ b, P a b * X a b i j) = ∑ a, ∑ b, P a b * ip P T (X a b) := by
  simp only [ip, Finset.mul_sum]
  rw [swap22]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem sum_ip_sq3 (P : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i)
    (U : Fin n → Fin n → Fin n → R) :
    ∑ a, ∑ b, P a b * ip P (U a) (U b) = sq3Of P U := by
  simp only [sq3Of, ip, upOf, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [swap22]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hP k i]; ring

omit [Algebra ℝ R] in
theorem upOf_symm (P A : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i)
    (hA : ∀ i j, A i j = A j i) (a b : Fin n) : upOf P A a b = upOf P A b a := by
  simp only [upOf]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hP a j, hA j i, hP i b]; ring

/-- The covariant derivative of `∇T`, seen as a `(0,2)`-tensor for a fixed first index. -/
theorem cov2_cov3 (D : Fin n → R → R) (g P : Fin n → Fin n → R)
    (U : Fin n → Fin n → Fin n → R) (a b i j : Fin n) :
    cov2 D g P (U b) a i j = cov3 D g P U a b i j + ∑ m, christ D g P m a b * U m i j := by
  simp only [cov2, cov3, Finset.sum_add_distrib]; ring

/-! ### The Leibniz rule for the pairing, in matrix form -/

theorem trace_bdM (δ : Derivation ℝ R R) (M : Matrix (Fin n) (Fin n) R) :
    δ (Matrix.trace M) = Matrix.trace (BianchiAux.bdM δ M) := by
  simp [Matrix.trace, Matrix.diag, BianchiAux.bdM_apply, map_sum]

/-- If `∂P = -(A P + P Aᵀ)`, then `∂ tr (P T P Sᵀ) = tr (P (∇T) P Sᵀ) + tr (P T P (∇S)ᵀ)`
with `∇T = ∂T - Aᵀ T - T A`. -/
theorem trace_leibniz (δ : Derivation ℝ R R) (Pm T S A : Matrix (Fin n) (Fin n) R)
    (hPd : BianchiAux.bdM δ Pm = -(A * Pm + Pm * Aᵀ)) :
    δ (Matrix.trace (Pm * T * Pm * Sᵀ)) =
      Matrix.trace (Pm * (BianchiAux.bdM δ T - Aᵀ * T - T * A) * Pm * Sᵀ)
        + Matrix.trace (Pm * T * Pm * (BianchiAux.bdM δ S - Aᵀ * S - S * A)ᵀ) := by
  rw [trace_bdM, ← Matrix.trace_add]
  have key : BianchiAux.bdM δ (Pm * T * Pm * Sᵀ)
      = Pm * (BianchiAux.bdM δ T - Aᵀ * T - T * A) * Pm * Sᵀ
      + Pm * T * Pm * (BianchiAux.bdM δ S - Aᵀ * S - S * A)ᵀ
      + ((Pm * T * Pm * Sᵀ) * A - A * (Pm * T * Pm * Sᵀ)) := by
    simp only [BianchiAux.bdM_mul, BianchiAux.bdM_transpose, hPd, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  rw [key, Matrix.trace_add _ (_ - _), Matrix.trace_sub, Matrix.trace_mul_comm _ A, sub_self,
    add_zero]

omit [Algebra ℝ R] in
theorem ip_eq_trace (P T S : Fin n → Fin n → R) :
    ip P T S = Matrix.trace (Matrix.of P * Matrix.of T * Matrix.of P * (Matrix.of S)ᵀ) := by
  simp only [ip, upOf, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

theorem cov2_mat (d : Fin n → Derivation ℝ R R) (g P T : Fin n → Fin n → R) (a : Fin n) :
    Matrix.of (fun i j => cov2 (fun k => ⇑(d k)) g P T a i j) =
      BianchiAux.bdM (d a) (Matrix.of T) - (BianchiAux.bAM d g P a)ᵀ * Matrix.of T
        - Matrix.of T * BianchiAux.bAM d g P a := by
  ext i j
  simp only [cov2, Matrix.of_apply, Matrix.sub_apply, BianchiAux.bdM_apply, Matrix.mul_apply,
    Matrix.transpose_apply, BianchiAux.bAM, Finset.sum_add_distrib]
  rw [sub_sub]
  congr 2
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The Leibniz rule `∂ₐ ⟪T, S⟫ = ⟪∇ₐ T, S⟫ + ⟪T, ∇ₐ S⟫`. -/
theorem d_ip (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (T S : Fin n → Fin n → R) (a : Fin n) :
    d a (ip P T S) = ip P (fun i j => cov2 (fun k => ⇑(d k)) g P T a i j) S
      + ip P T (fun i j => cov2 (fun k => ⇑(d k)) g P S a i j) := by
  rw [ip_eq_trace, ip_eq_trace, ip_eq_trace, cov2_mat, cov2_mat]
  exact trace_leibniz (d a) _ _ _ _ (BianchiAux.nablaP d g P hg hP hgP hPg a)

/-! ### The Bochner formula for an arbitrary `(0,2)`-tensor -/

/-- `Δ |T|² = 2 ⟪T, Δ T⟫ + 2 |∇ T|²`. -/
theorem lap_sqOf (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (T : Fin n → Fin n → R) :
    lap (fun k => ⇑(d k)) g P (sqOf P T) =
      2 * ip P T (lap2 (fun k => ⇑(d k)) g P T)
        + 2 * sq3Of P (cov2 (fun k => ⇑(d k)) g P T) := by
  have hdip := d_ip d g P hg hP hgP hPg
  have h1 : ∀ b, d b (sqOf P T) = 2 * ip P T (cov2 (fun k => ⇑(d k)) g P T b) := by
    intro b
    rw [sqOf_eq_ip P T hP, hdip, ip_symm P _ T hP]
    ring
  have h2 : ∀ a b, d a (d b (sqOf P T))
      - ∑ k, christ (fun k => ⇑(d k)) g P k a b * d k (sqOf P T)
      = 2 * ip P (cov2 (fun k => ⇑(d k)) g P T a) (cov2 (fun k => ⇑(d k)) g P T b)
        + 2 * ip P T (cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b) := by
    intro a b
    have e : (fun i j => cov2 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T b) a i j)
        = fun i j => cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b i j
          + ∑ m, christ (fun k => ⇑(d k)) g P m a b * cov2 (fun k => ⇑(d k)) g P T m i j := by
      funext i j; exact cov2_cov3 _ g P _ a b i j
    have e2 : ∑ k, christ (fun k => ⇑(d k)) g P k a b * d k (sqOf P T)
        = 2 * ∑ k, christ (fun k => ⇑(d k)) g P k a b
          * ip P T (cov2 (fun k => ⇑(d k)) g P T k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h1 k]; ring
    rw [e2, h1 b, two_mul, map_add, hdip, e, ip_add_sum]
    ring
  have e3 : ip P T (lap2 (fun k => ⇑(d k)) g P T) = ∑ a, ∑ b, P a b *
      ip P T (cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b) :=
    ip_sum2 P T _
  rw [e3, ← sum_ip_sq3 P hP]
  simp only [lap, h2, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### The Laplacian of `T(V, V)` -/

/-- The Leibniz rule `∂ₐ (T(V, W)) = (∇ₐ T)(V, W) + T(∇ₐ V, W) + T(V, ∇ₐ W)`. -/
theorem d_quadF (d : Fin n → Derivation ℝ R R) (g P T : Fin n → Fin n → R) (V W : Fin n → R)
    (a : Fin n) :
    d a (quadF T V W) = quadF (cov2 (fun k => ⇑(d k)) g P T a) V W
      + quadF T (covV (fun k => ⇑(d k)) g P V a) W
      + quadF T V (covV (fun k => ⇑(d k)) g P W a) := by
  have e1 : ∑ j, ∑ k, ∑ m, christ (fun k => ⇑(d k)) g P m a j * T m k * V j * W k =
      ∑ j, ∑ k, ∑ m, T j k * (christ (fun k => ⇑(d k)) g P j a m * V m) * W k := by
    rw [rev3]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    ring
  have e2 : ∑ j, ∑ k, ∑ m, christ (fun k => ⇑(d k)) g P m a k * T j m * V j * W k =
      ∑ j, ∑ k, ∑ m, T j k * V j * (christ (fun k => ⇑(d k)) g P k a m * W m) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have key : ∀ j k, d a (T j k * V j * W k) =
      cov2 (fun k => ⇑(d k)) g P T a j k * V j * W k
      + T j k * covV (fun k => ⇑(d k)) g P V a j * W k
      + T j k * V j * covV (fun k => ⇑(d k)) g P W a k
      + (∑ m, christ (fun k => ⇑(d k)) g P m a j * T m k * V j * W k
        - ∑ m, T j k * (christ (fun k => ⇑(d k)) g P j a m * V m) * W k)
      + (∑ m, christ (fun k => ⇑(d k)) g P m a k * T j m * V j * W k
        - ∑ m, T j k * V j * (christ (fun k => ⇑(d k)) g P k a m * W m)) := by
    intro j k
    simp only [cov2, covV, Derivation.leibniz, smul_eq_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, add_mul, mul_add, sub_mul]
    ring
  simp only [quadF, map_sum, key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination e1 + e2

omit [Algebra ℝ R] in
theorem quadF_add_sum1 (X : Fin n → Fin n → R) (c : Fin n → R) (Y : Fin n → Fin n → Fin n → R)
    (V W : Fin n → R) :
    quadF (fun i j => X i j + ∑ m, c m * Y m i j) V W
      = quadF X V W + ∑ m, c m * quadF (Y m) V W := by
  simp only [quadF, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [rot3]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem quadF_add_sum2 (T : Fin n → Fin n → R) (X : Fin n → R) (c : Fin n → R)
    (Y : Fin n → Fin n → R) (W : Fin n → R) :
    quadF T (fun i => X i + ∑ m, c m * Y m i) W = quadF T X W + ∑ m, c m * quadF T (Y m) W := by
  simp only [quadF, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [rot3]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem quadF_add_sum3 (T : Fin n → Fin n → R) (V : Fin n → R) (X : Fin n → R) (c : Fin n → R)
    (Y : Fin n → Fin n → R) :
    quadF T V (fun i => X i + ∑ m, c m * Y m i) = quadF T V X + ∑ m, c m * quadF T V (Y m) := by
  simp only [quadF, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [rot3]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem quadF_sum2_1 (P : Fin n → Fin n → R) (X : Fin n → Fin n → Fin n → Fin n → R)
    (V W : Fin n → R) :
    quadF (fun i j => ∑ a, ∑ b, P a b * X a b i j) V W
      = ∑ a, ∑ b, P a b * quadF (X a b) V W := by
  simp only [quadF, Finset.mul_sum, Finset.sum_mul]
  rw [swap22]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem quadF_sum2_2 (P T : Fin n → Fin n → R) (X : Fin n → Fin n → Fin n → R)
    (W : Fin n → R) :
    quadF T (fun i => ∑ a, ∑ b, P a b * X a b i) W = ∑ a, ∑ b, P a b * quadF T (X a b) W := by
  simp only [quadF, Finset.mul_sum, Finset.sum_mul]
  rw [swap22]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Algebra ℝ R] in
theorem quadF_swap (A : Fin n → Fin n → R) (hA : ∀ i j, A i j = A j i) (V W : Fin n → R) :
    quadF A V W = quadF A W V := by
  simp only [quadF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA j i]; ring

theorem cov2_symm (D : Fin n → R → R) (g P T : Fin n → Fin n → R) (hT : ∀ i j, T i j = T j i)
    (a i j : Fin n) : cov2 D g P T a i j = cov2 D g P T a j i := by
  simp only [cov2]
  rw [hT i j]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hT m j, hT i m]; ring

theorem covV_covV (D : Fin n → R → R) (g P : Fin n → Fin n → R) (W : Fin n → Fin n → R)
    (a b i : Fin n) :
    covV D g P (W b) a i = (D a (W b i) - ∑ m, christ D g P m a b * W m i
      + ∑ m, christ D g P i a m * W b m) + ∑ m, christ D g P m a b * W m i := by
  simp only [covV]; ring

/-- `Δ (T(V,V)) = (ΔT)(V,V) + 4 ⟪∇T, ∇V ⊗ V⟫ + 2 T(ΔV, V) + 2 ⟪T, ∇V ⊗ ∇V⟫` for a symmetric
`T`. -/
theorem lap_quad_gen (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hP : ∀ i j, P i j = P j i) (T : Fin n → Fin n → R) (hT : ∀ i j, T i j = T j i)
    (V : Fin n → R) :
    lap (fun k => ⇑(d k)) g P (quadF T V V) =
      quadF (lap2 (fun k => ⇑(d k)) g P T) V V
        + 4 * ∑ a, ∑ b, ∑ j, ∑ k, P a b * cov2 (fun k => ⇑(d k)) g P T a j k *
            covV (fun k => ⇑(d k)) g P V b j * V k
        + 2 * ∑ j, ∑ k, T j k * lapV (fun k => ⇑(d k)) g P V j * V k
        + 2 * ∑ a, ∑ b, ∑ j, ∑ k, P a b * T j k * covV (fun k => ⇑(d k)) g P V a j *
            covV (fun k => ⇑(d k)) g P V b k := by
  have hb : ∀ b, d b (quadF T V V) = quadF (cov2 (fun k => ⇑(d k)) g P T b) V V
      + quadF T (covV (fun k => ⇑(d k)) g P V b) V
      + quadF T V (covV (fun k => ⇑(d k)) g P V b) :=
    fun b => d_quadF d g P T V V b
  -- the second covariant derivative of `T(V, V)`
  have hab : ∀ a b, d a (d b (quadF T V V))
      - ∑ k, christ (fun k => ⇑(d k)) g P k a b * d k (quadF T V V) =
      quadF (cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b) V V
      + quadF T (fun i => d a (covV (fun k => ⇑(d k)) g P V b i)
          - ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i
          + ∑ m, christ (fun k => ⇑(d k)) g P i a m * covV (fun k => ⇑(d k)) g P V b m) V
      + quadF T V (fun i => d a (covV (fun k => ⇑(d k)) g P V b i)
          - ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i
          + ∑ m, christ (fun k => ⇑(d k)) g P i a m * covV (fun k => ⇑(d k)) g P V b m)
      + quadF (cov2 (fun k => ⇑(d k)) g P T b) (covV (fun k => ⇑(d k)) g P V a) V
      + quadF (cov2 (fun k => ⇑(d k)) g P T b) V (covV (fun k => ⇑(d k)) g P V a)
      + quadF (cov2 (fun k => ⇑(d k)) g P T a) (covV (fun k => ⇑(d k)) g P V b) V
      + quadF (cov2 (fun k => ⇑(d k)) g P T a) V (covV (fun k => ⇑(d k)) g P V b)
      + quadF T (covV (fun k => ⇑(d k)) g P V b) (covV (fun k => ⇑(d k)) g P V a)
      + quadF T (covV (fun k => ⇑(d k)) g P V a) (covV (fun k => ⇑(d k)) g P V b) := by
    intro a b
    have eT : cov2 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T b) a = fun i j =>
        cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b i j
          + ∑ m, christ (fun k => ⇑(d k)) g P m a b * cov2 (fun k => ⇑(d k)) g P T m i j := by
      funext i j; exact cov2_cov3 _ g P _ a b i j
    have eV : covV (fun k => ⇑(d k)) g P (covV (fun k => ⇑(d k)) g P V b) a = fun i =>
        (d a (covV (fun k => ⇑(d k)) g P V b i)
          - ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i
          + ∑ m, christ (fun k => ⇑(d k)) g P i a m * covV (fun k => ⇑(d k)) g P V b m)
          + ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i := by
      funext i; exact covV_covV _ g P _ a b i
    rw [hb b, map_add, map_add, d_quadF, d_quadF, d_quadF, eT, eV, quadF_add_sum1,
      quadF_add_sum2, quadF_add_sum3]
    simp only [hb, mul_add, Finset.sum_add_distrib]
    ring
  -- tracing with `P`
  have S1 : ∑ a, ∑ b, P a b *
      quadF (cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b) V V
      = quadF (lap2 (fun k => ⇑(d k)) g P T) V V := (quadF_sum2_1 P _ V V).symm
  have S2 : ∑ a, ∑ b, P a b * quadF T (fun i => d a (covV (fun k => ⇑(d k)) g P V b i)
          - ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i
          + ∑ m, christ (fun k => ⇑(d k)) g P i a m * covV (fun k => ⇑(d k)) g P V b m) V
      = ∑ j, ∑ k, T j k * lapV (fun k => ⇑(d k)) g P V j * V k := by
    rw [← quadF_sum2_2]; rfl
  have S3 : ∑ a, ∑ b, P a b * quadF T V (fun i => d a (covV (fun k => ⇑(d k)) g P V b i)
          - ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i
          + ∑ m, christ (fun k => ⇑(d k)) g P i a m * covV (fun k => ⇑(d k)) g P V b m)
      = ∑ a, ∑ b, P a b * quadF T (fun i => d a (covV (fun k => ⇑(d k)) g P V b i)
          - ∑ m, christ (fun k => ⇑(d k)) g P m a b * covV (fun k => ⇑(d k)) g P V m i
          + ∑ m, christ (fun k => ⇑(d k)) g P i a m * covV (fun k => ⇑(d k)) g P V b m) V := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [quadF_swap T hT]
  have S4 : ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T b) (covV (fun k => ⇑(d k)) g P V a) V
      = ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T a) (covV (fun k => ⇑(d k)) g P V b) V := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP b a]
  have S5 : ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T b) V (covV (fun k => ⇑(d k)) g P V a)
      = ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T b) (covV (fun k => ⇑(d k)) g P V a) V := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [quadF_swap _ (cov2_symm _ g P T hT b)]
  have S7 : ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T a) V (covV (fun k => ⇑(d k)) g P V b)
      = ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T a) (covV (fun k => ⇑(d k)) g P V b) V := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [quadF_swap _ (cov2_symm _ g P T hT a)]
  have S8 : ∑ a, ∑ b, P a b *
        quadF T (covV (fun k => ⇑(d k)) g P V b) (covV (fun k => ⇑(d k)) g P V a)
      = ∑ a, ∑ b, P a b *
        quadF T (covV (fun k => ⇑(d k)) g P V a) (covV (fun k => ⇑(d k)) g P V b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [quadF_swap T hT]
  have M1 : ∑ a, ∑ b, P a b *
        quadF (cov2 (fun k => ⇑(d k)) g P T a) (covV (fun k => ⇑(d k)) g P V b) V
      = ∑ a, ∑ b, ∑ j, ∑ k, P a b * cov2 (fun k => ⇑(d k)) g P T a j k *
            covV (fun k => ⇑(d k)) g P V b j * V k := by
    simp only [quadF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have N1 : ∑ a, ∑ b, P a b *
        quadF T (covV (fun k => ⇑(d k)) g P V a) (covV (fun k => ⇑(d k)) g P V b)
      = ∑ a, ∑ b, ∑ j, ∑ k, P a b * T j k * covV (fun k => ⇑(d k)) g P V a j *
            covV (fun k => ⇑(d k)) g P V b k := by
    simp only [quadF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [lap, hab, mul_add, Finset.sum_add_distrib]
  rw [S3, S5, S4, S7, S8, S1, S2, M1, N1]
  ring

/-! ### The evolution of `|Ric|²` -/

/-- The derivative of the inverse matrix, for any derivation. -/
theorem dP_eq' (δ : Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) :
    BianchiAux.bdM δ (Matrix.of P)
      = -(Matrix.of P * BianchiAux.bdM δ (Matrix.of g) * Matrix.of P) := by
  have h1 := congrArg (BianchiAux.bdM δ) (BianchiAux.PG_eq g P hPg)
  rw [BianchiAux.bdM_mul, BianchiAux.bdM_one] at h1
  calc BianchiAux.bdM δ (Matrix.of P)
        = BianchiAux.bdM δ (Matrix.of P) * (Matrix.of g * Matrix.of P) := by
          rw [BianchiAux.GP_eq g P hgP, mul_one]
    _ = (BianchiAux.bdM δ (Matrix.of P) * Matrix.of g
          + Matrix.of P * BianchiAux.bdM δ (Matrix.of g)) * Matrix.of P
          - Matrix.of P * BianchiAux.bdM δ (Matrix.of g) * Matrix.of P := by noncomm_ring
    _ = _ := by rw [h1, zero_mul, zero_sub]

/-- Under `∂ g = -(Q + Qᵀ)` with `Q` symmetric, `∂ P = P (Q + Q) P`. -/
theorem dtP_flow (δ : Derivation ℝ R R) (g P Q : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (hQ : ∀ i j, Q i j = Q j i)
    (hflow : ∀ i j, δ (g i j) = -(Q i j + Q j i)) :
    BianchiAux.bdM δ (Matrix.of P) = Matrix.of P * (Matrix.of Q + Matrix.of Q) * Matrix.of P := by
  have hg' : BianchiAux.bdM δ (Matrix.of g) = -(Matrix.of Q + Matrix.of Q) := by
    ext i j
    simp only [BianchiAux.bdM_apply, Matrix.of_apply, hflow, Matrix.neg_apply, Matrix.add_apply,
      hQ j i]
  rw [dP_eq' δ g P hgP hPg, hg']
  noncomm_ring

omit [Algebra ℝ R] in
theorem mulOf_mat (P A B : Fin n → Fin n → R) :
    Matrix.of (fun j k => mulOf P A B j k) = Matrix.of A * Matrix.of P * Matrix.of B := by
  ext j k
  simp only [mulOf, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- If `∂ P = 2 P Q P` then `∂ |Q|² = 2 ⟪Q, ∂ Q⟫ + 4 ⟪Q, Q²⟫`. -/
theorem dt_sqOf (δ : Derivation ℝ R R) (P Q : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i)
    (hQ : ∀ i j, Q i j = Q j i)
    (hdP : BianchiAux.bdM δ (Matrix.of P)
      = Matrix.of P * (Matrix.of Q + Matrix.of Q) * Matrix.of P) :
    δ (sqOf P Q) =
      2 * ip P Q (fun j k => δ (Q j k)) + 4 * ip P Q (fun j k => mulOf P Q Q j k) := by
  have hPT : (Matrix.of P)ᵀ = Matrix.of P := BianchiAux.PT_eq P hP
  have hQT : (Matrix.of Q)ᵀ = Matrix.of Q := BianchiAux.PT_eq Q hQ
  have hDT : (BianchiAux.bdM δ (Matrix.of Q))ᵀ = BianchiAux.bdM δ (Matrix.of Q) := by
    rw [← BianchiAux.bdM_transpose, hQT]
  have hD : Matrix.of (fun j k => δ (Q j k)) = BianchiAux.bdM δ (Matrix.of Q) := rfl
  rw [sqOf_eq_ip P Q hP, ip_eq_trace, ip_eq_trace, ip_eq_trace, trace_bdM, hD, mulOf_mat]
  simp only [Matrix.transpose_mul, hPT, hQT, hDT]
  have key : BianchiAux.bdM δ (Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q)
      = Matrix.of P * BianchiAux.bdM δ (Matrix.of Q) * Matrix.of P * Matrix.of Q
        + Matrix.of P * Matrix.of Q * Matrix.of P * BianchiAux.bdM δ (Matrix.of Q)
        + (Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q
          + Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q
          + Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q
          + Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q * Matrix.of P * Matrix.of Q) := by
    simp only [BianchiAux.bdM_mul, hdP]
    noncomm_ring
  have tc : Matrix.trace (Matrix.of P * BianchiAux.bdM δ (Matrix.of Q) * Matrix.of P * Matrix.of Q)
      = Matrix.trace
          (Matrix.of P * Matrix.of Q * Matrix.of P * BianchiAux.bdM δ (Matrix.of Q)) := by
    have e1 : Matrix.of P * BianchiAux.bdM δ (Matrix.of Q) * Matrix.of P * Matrix.of Q
        = (Matrix.of P * BianchiAux.bdM δ (Matrix.of Q)) * (Matrix.of P * Matrix.of Q) := by
      noncomm_ring
    have e2 : Matrix.of P * Matrix.of Q * Matrix.of P * BianchiAux.bdM δ (Matrix.of Q)
        = (Matrix.of P * Matrix.of Q) * (Matrix.of P * BianchiAux.bdM δ (Matrix.of Q)) := by
      noncomm_ring
    rw [e1, e2, Matrix.trace_mul_comm]
  rw [key]
  simp only [Matrix.trace_add, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at tc
  rw [tc]
  ring

theorem ricSq_evolution_gen (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (hflow : ∀ i j, dt (g i j) =
      -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i))
    (hRic : ∀ j k, dt (ricci (fun k => ⇑(d k)) g P j k) =
      lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) j k
        + rmRic (fun k => ⇑(d k)) g P j k + rmRic (fun k => ⇑(d k)) g P k j
        - 2 * ric2 (fun k => ⇑(d k)) g P j k) :
    dt (ricSq (fun k => ⇑(d k)) g P) =
      lap (fun k => ⇑(d k)) g P (ricSq (fun k => ⇑(d k)) g P)
        - 2 * covRicSq (fun k => ⇑(d k)) g P + 4 * rmRicRic (fun k => ⇑(d k)) g P := by
  have hRs : ∀ i j, ricci (fun k => ⇑(d k)) g P i j = ricci (fun k => ⇑(d k)) g P j i :=
    ricci_symm_abstract d hd g P hg hP hgP hPg
  have E1 : dt (sqOf P (ricci (fun k => ⇑(d k)) g P)) =
      2 * ip P (ricci (fun k => ⇑(d k)) g P) (fun j k => dt (ricci (fun k => ⇑(d k)) g P j k))
        + 4 * ip P (ricci (fun k => ⇑(d k)) g P) (fun j k => ric2 (fun k => ⇑(d k)) g P j k) :=
    dt_sqOf dt P _ hP hRs (dtP_flow dt g P _ hgP hPg hRs hflow)
  have hL := lap_sqOf d g P hg hP hgP hPg (ricci (fun k => ⇑(d k)) g P)
  have hu := upOf_symm P (ricci (fun k => ⇑(d k)) g P) hP hRs
  have E3 : ∑ j, ∑ k, upOf P (ricci (fun k => ⇑(d k)) g P) j k
        * rmRic (fun k => ⇑(d k)) g P k j
      = ∑ j, ∑ k, upOf P (ricci (fun k => ⇑(d k)) g P) j k
        * rmRic (fun k => ⇑(d k)) g P j k := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hu]
  have E4 : ∑ j, ∑ k, upOf P (ricci (fun k => ⇑(d k)) g P) j k *
        (2 * ric2 (fun k => ⇑(d k)) g P j k)
      = 2 * ∑ j, ∑ k, upOf P (ricci (fun k => ⇑(d k)) g P) j k
        * ric2 (fun k => ⇑(d k)) g P j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have E2 : ip P (ricci (fun k => ⇑(d k)) g P) (fun j k => dt (ricci (fun k => ⇑(d k)) g P j k))
      = ip P (ricci (fun k => ⇑(d k)) g P)
          (lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P))
        + 2 * ∑ j, ∑ k, upOf P (ricci (fun k => ⇑(d k)) g P) j k
          * rmRic (fun k => ⇑(d k)) g P j k
        - 2 * ip P (ricci (fun k => ⇑(d k)) g P) (fun j k => ric2 (fun k => ⇑(d k)) g P j k) := by
    simp only [ip, hRic, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [E3, E4]
    ring
  show dt (sqOf P (ricci (fun k => ⇑(d k)) g P)) =
      lap (fun k => ⇑(d k)) g P (sqOf P (ricci (fun k => ⇑(d k)) g P))
        - 2 * sq3Of P (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P))
        + 4 * ∑ j, ∑ k, upOf P (ricci (fun k => ⇑(d k)) g P) j k
          * rmRic (fun k => ⇑(d k)) g P j k
  rw [E1, hL, E2]
  ring

end BochnerAux

section Bochner

variable (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
  (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)

include hd hg hP hgP hPg in
/-- The Bochner formula `Δ |Ric|² = 2 ⟪Ric, Δ Ric⟫ + 2 |∇ Ric|²`. -/
theorem lap_ricSq :
    lap (fun k => ⇑(d k)) g P (ricSq (fun k => ⇑(d k)) g P) =
      2 * ∑ i, ∑ j, upOf P (ricci (fun k => ⇑(d k)) g P) i j *
          lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i j
        + 2 * covRicSq (fun k => ⇑(d k)) g P := by
  have _ := hd
  exact BochnerAux.lap_sqOf d g P hg hP hgP hPg _

include hd hg hP hgP hPg in
/-- The Laplacian of `T(V, V)` for a symmetric `(0,2)`-tensor `T` and a vector field `V`. -/
theorem lap_quad (T : Fin n → Fin n → R) (hT : ∀ i j, T i j = T j i) (V : Fin n → R) :
    lap (fun k => ⇑(d k)) g P (quadF T V V) =
      quadF (lap2 (fun k => ⇑(d k)) g P T) V V
        + 4 * ∑ a, ∑ b, ∑ j, ∑ k, P a b * cov2 (fun k => ⇑(d k)) g P T a j k *
            covV (fun k => ⇑(d k)) g P V b j * V k
        + 2 * ∑ j, ∑ k, T j k * lapV (fun k => ⇑(d k)) g P V j * V k
        + 2 * ∑ a, ∑ b, ∑ j, ∑ k, P a b * T j k * covV (fun k => ⇑(d k)) g P V a j *
            covV (fun k => ⇑(d k)) g P V b k := by
  have _ := hd
  have _ := hg
  have _ := hgP
  have _ := hPg
  exact BochnerAux.lap_quad_gen d g P hP T hT V

end Bochner

section Evolution

variable (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
  (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
  (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
  (hflow : ∀ i j, dt (g i j) =
    -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i))

include hd hdt hg hP hgP hPg hflow in
/-- The evolution of `|Ric|²`, given the evolution of `Ric`. -/
theorem ricSq_evolution_abstract
    (hRic : ∀ j k, dt (ricci (fun k => ⇑(d k)) g P j k) =
      lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) j k
        + rmRic (fun k => ⇑(d k)) g P j k + rmRic (fun k => ⇑(d k)) g P k j
        - 2 * ric2 (fun k => ⇑(d k)) g P j k) :
    dt (ricSq (fun k => ⇑(d k)) g P) =
      lap (fun k => ⇑(d k)) g P (ricSq (fun k => ⇑(d k)) g P)
        - 2 * covRicSq (fun k => ⇑(d k)) g P + 4 * rmRicRic (fun k => ⇑(d k)) g P := by
  have _ := hdt
  exact BochnerAux.ricSq_evolution_gen d dt hd g P hg hP hgP hPg hflow hRic

end Evolution

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
