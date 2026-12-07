import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

/-!
# Symmetry of Ricci and the contracted Bianchi identity, in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i`; `g` is a symmetric matrix over
`R` with two-sided inverse `P`. For the curvature formulas of `Defs.lean`:
* the Ricci tensor is symmetric;
* the contracted second Bianchi identity `div Ric = ½ d scal` holds.

## Proof outline

* Ricci symmetry: split `ricci j k` into a part symmetric term by term, the term
  `Pⁱˡ ∂ⱼ Kᵢₖₗ = ½ Pⁱˡ ∂ⱼ ∂ₖ gᵢₗ` (symmetric since the derivations commute) and a quadratic term
  which is symmetric after relabelling.
* Contracted Bianchi: we work with matrices over `R`. With `Aₐ = (Γ^q_{a m})_{q m}`,
  `Fᵦⱼ = ∂ᵦ Aⱼ - ∂ⱼ Aᵦ + [Aᵦ, Aⱼ]` is the curvature; it equals `P (riemLow b j)ᵀ`, so
  `Ric j k = Σᵢ (Fᵢⱼ)ᵢₖ`. The (gauge) second Bianchi identity `Σ_cyc (∂ₐ Fᵦⱼ + [Aₐ, Fᵦⱼ]) = 0`
  is a noncommutative ring identity. With `∂ₐ P = -(Aₐ P + P Aₐᵀ)` it becomes a Bianchi identity
  for `Wᵦⱼ = Fᵦⱼ P`, which is skew in `b, j` and (since `riemLow` is skew in its last two indices)
  a skew matrix. Contracting twice gives `2 div Ric = d scal`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

open Finset
open scoped Matrix

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

namespace BianchiAux

/-! ### Elementary facts -/

theorem eq_zero_of_eq_neg (x : R) (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
  calc x = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

theorem half_smul_two_mul (x : R) : (1 / 2 : ℝ) • (2 * x) = x := by
  rw [show (2 : R) * x = (2 : ℝ) • x by rw [two_smul, two_mul], smul_smul]
  norm_num

/-- A double sum of a skew-symmetric times a symmetric expression vanishes. -/
theorem sum_sym_skew (s t : Fin n → Fin n → R) (hs : ∀ x y, s x y = s y x)
    (ht : ∀ x y, t y x = -t x y) : ∑ x, ∑ y, t x y * s x y = 0 := by
  apply eq_zero_of_eq_neg
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [ht x y, hs y x]; ring

omit [Algebra ℝ R] in
theorem sum_mul_sum_eq (u v : Fin n → R) (P : Fin n → Fin n → R) :
    ∑ c, (∑ a, u a * P a c) * v c = ∑ a, ∑ c, P a c * u a * v c := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Christoffel symbols -/

theorem chrisK_symm (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (i j k : Fin n) :
    chrisK (fun i => ⇑(d i)) g i j k = chrisK (fun i => ⇑(d i)) g j i k := by
  simp only [chrisK]
  rw [hg i j]
  congr 1
  abel

theorem christ_symm (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (q i j : Fin n) :
    christ (fun i => ⇑(d i)) g P q i j = christ (fun i => ⇑(d i)) g P q j i := by
  simp only [christ, chrisK_symm d g hg i j]

/-! ### Ricci symmetry -/

theorem sum_P_dK (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i) (j k : Fin n) :
    ∑ i, ∑ l, P i l * d j (chrisK (fun i => ⇑(d i)) g i k l)
      = (1 / 2 : ℝ) • ∑ i, ∑ l, P i l * d j (d k (g i l)) := by
  have hsw : ∑ i, ∑ l, P i l * d j (d i (g k l)) = ∑ i, ∑ l, P i l * d j (d l (g i k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hP l i, hg k i]
  simp only [chrisK, Derivation.map_smul, map_add, map_sub, mul_smul_comm, mul_add, mul_sub,
    ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsw]
  congr 1
  abel

theorem ricci_split (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (j k : Fin n) :
    ricci (fun i => ⇑(d i)) g P j k =
      ∑ i, ∑ l, P i l * (d i (chrisK (fun i => ⇑(d i)) g j k l)
        - ∑ a, ∑ b, P a b * chrisK (fun i => ⇑(d i)) g j k a * chrisK (fun i => ⇑(d i)) g i l b)
      - ∑ i, ∑ l, P i l * d j (chrisK (fun i => ⇑(d i)) g i k l)
      + ∑ i, ∑ l, P i l * ∑ a, ∑ b,
          P a b * chrisK (fun i => ⇑(d i)) g i k a * chrisK (fun i => ⇑(d i)) g j l b := by
  simp only [ricci, riemLow, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem ricci_symm (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (j k : Fin n) :
    ricci (fun i => ⇑(d i)) g P j k = ricci (fun i => ⇑(d i)) g P k j := by
  rw [ricci_split, ricci_split, sum_P_dK d g P hg hP, sum_P_dK d g P hg hP]
  have hX : ∑ i, ∑ l, P i l * (d i (chrisK (fun i => ⇑(d i)) g j k l)
        - ∑ a, ∑ b, P a b * chrisK (fun i => ⇑(d i)) g j k a * chrisK (fun i => ⇑(d i)) g i l b)
      = ∑ i, ∑ l, P i l * (d i (chrisK (fun i => ⇑(d i)) g k j l)
        - ∑ a, ∑ b, P a b * chrisK (fun i => ⇑(d i)) g k j a
          * chrisK (fun i => ⇑(d i)) g i l b) := by
    simp only [chrisK_symm d g hg j k]
  have hY1 : ∑ i, ∑ l, P i l * d j (d k (g i l)) = ∑ i, ∑ l, P i l * d k (d j (g i l)) := by
    simp only [hd j k]
  have hY2 : ∑ i, ∑ l, P i l * ∑ a, ∑ b,
        P a b * chrisK (fun i => ⇑(d i)) g i k a * chrisK (fun i => ⇑(d i)) g j l b
      = ∑ i, ∑ l, P i l * ∑ a, ∑ b,
        P a b * chrisK (fun i => ⇑(d i)) g i j a * chrisK (fun i => ⇑(d i)) g k l b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hP i l]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hP a b, chrisK_symm d g hg l j, chrisK_symm d g hg k i]
    ring
  rw [hX, hY1, hY2]

/-! ### Matrices over `R` with entrywise derivations -/

/-- Entrywise derivative of a matrix. -/
def bdM (δ : Derivation ℝ R R) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => δ (M i j)

theorem bdM_apply (δ : Derivation ℝ R R) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    bdM δ M i j = δ (M i j) := rfl

theorem bdM_add (δ : Derivation ℝ R R) (M N : Matrix (Fin n) (Fin n) R) :
    bdM δ (M + N) = bdM δ M + bdM δ N := by
  ext i j; simp [bdM_apply]

theorem bdM_sub (δ : Derivation ℝ R R) (M N : Matrix (Fin n) (Fin n) R) :
    bdM δ (M - N) = bdM δ M - bdM δ N := by
  ext i j; simp [bdM_apply]

theorem bdM_mul (δ : Derivation ℝ R R) (M N : Matrix (Fin n) (Fin n) R) :
    bdM δ (M * N) = bdM δ M * N + M * bdM δ N := by
  ext i j
  simp only [bdM_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem bdM_transpose (δ : Derivation ℝ R R) (M : Matrix (Fin n) (Fin n) R) :
    bdM δ Mᵀ = (bdM δ M)ᵀ := by
  ext i j; simp [bdM_apply]

theorem bdM_one (δ : Derivation ℝ R R) : bdM δ (1 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext i j
  simp only [bdM_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp

theorem bdM_comm (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (a b : Fin n) (M : Matrix (Fin n) (Fin n) R) :
    bdM (d a) (bdM (d b) M) = bdM (d b) (bdM (d a) M) := by
  ext i j; simp [bdM_apply, hd]

/-- Curvature of a family of connection matrices. -/
def bFM (d : Fin n → Derivation ℝ R R) (A : Fin n → Matrix (Fin n) (Fin n) R) (b j : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  bdM (d b) (A j) - bdM (d j) (A b) + A b * A j - A j * A b

/-- The curvature with its last index raised. -/
def bW (d : Fin n → Derivation ℝ R R) (A : Fin n → Matrix (Fin n) (Fin n) R)
    (Pm : Matrix (Fin n) (Fin n) R) (b j : Fin n) : Matrix (Fin n) (Fin n) R :=
  bFM d A b j * Pm

theorem bFM_skew (d : Fin n → Derivation ℝ R R) (A : Fin n → Matrix (Fin n) (Fin n) R)
    (b j : Fin n) : bFM d A j b = -bFM d A b j := by
  simp only [bFM]; noncomm_ring

/-- The second Bianchi identity for the curvature of a connection, in gauge form. -/
theorem gauge_bianchi (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : Fin n → Matrix (Fin n) (Fin n) R) (a b j : Fin n) :
    (bdM (d a) (bFM d A b j) + A a * bFM d A b j - bFM d A b j * A a)
      + (bdM (d b) (bFM d A j a) + A b * bFM d A j a - bFM d A j a * A b)
      + (bdM (d j) (bFM d A a b) + A j * bFM d A a b - bFM d A a b * A j) = 0 := by
  simp only [bFM, bdM_add, bdM_sub, bdM_mul]
  rw [bdM_comm d hd b a, bdM_comm d hd j a, bdM_comm d hd j b]
  noncomm_ring

/-- The second Bianchi identity for `W = F P`, when `P` is parallel. -/
theorem W_bianchi (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : Fin n → Matrix (Fin n) (Fin n) R) (Pm : Matrix (Fin n) (Fin n) R)
    (hPd : ∀ a, bdM (d a) Pm = -(A a * Pm + Pm * (A a)ᵀ)) (a b j : Fin n) :
    (bdM (d a) (bW d A Pm b j) + A a * bW d A Pm b j + bW d A Pm b j * (A a)ᵀ)
      + (bdM (d b) (bW d A Pm j a) + A b * bW d A Pm j a + bW d A Pm j a * (A b)ᵀ)
      + (bdM (d j) (bW d A Pm a b) + A j * bW d A Pm a b + bW d A Pm a b * (A j)ᵀ) = 0 := by
  have key : ∀ x y z, bdM (d x) (bW d A Pm y z) + A x * bW d A Pm y z
      + bW d A Pm y z * (A x)ᵀ
      = (bdM (d x) (bFM d A y z) + A x * bFM d A y z - bFM d A y z * A x) * Pm := by
    intro x y z
    simp only [bW]
    rw [bdM_mul, hPd]
    noncomm_ring
  rw [key, key, key, ← add_mul, ← add_mul, gauge_bianchi d hd, zero_mul]

/-! ### The Levi-Civita connection in matrix form -/

/-- The matrix `(K b k a)_{k a}`. -/
noncomputable def bNM (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R) (b : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k a => chrisK (fun i => ⇑(d i)) g b k a

/-- The matrix `(Γ q b m)_{q m}`. -/
noncomputable def bAM (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (b : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun q m => christ (fun i => ⇑(d i)) g P q b m

/-- The matrix `(riemLow b j k l)_{k l}`. -/
noncomputable def bLM (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (b j : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k l => riemLow (fun i => ⇑(d i)) g P b j k l

theorem dg_eq (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (b : Fin n) :
    bdM (d b) (Matrix.of g) = bNM d g b + (bNM d g b)ᵀ := by
  ext a c
  simp only [bdM_apply, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply, bNM, chrisK]
  rw [hg c a, hg b a]
  module

omit [Algebra ℝ R] in
theorem PG_eq (g P : Fin n → Fin n → R)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) :
    Matrix.of P * Matrix.of g = 1 := by
  ext i k
  simp [Matrix.mul_apply, Matrix.one_apply, hPg]

omit [Algebra ℝ R] in
theorem GP_eq (g P : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0) :
    Matrix.of g * Matrix.of P = 1 := by
  ext i k
  simp [Matrix.mul_apply, Matrix.one_apply, hgP]

theorem dP_eq (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (b : Fin n) :
    bdM (d b) (Matrix.of P) = -(Matrix.of P * bdM (d b) (Matrix.of g) * Matrix.of P) := by
  have h1 := congrArg (bdM (d b)) (PG_eq g P hPg)
  rw [bdM_mul, bdM_one] at h1
  calc bdM (d b) (Matrix.of P) = bdM (d b) (Matrix.of P) * (Matrix.of g * Matrix.of P) := by
        rw [GP_eq g P hgP, mul_one]
    _ = (bdM (d b) (Matrix.of P) * Matrix.of g + Matrix.of P * bdM (d b) (Matrix.of g))
          * Matrix.of P - Matrix.of P * bdM (d b) (Matrix.of g) * Matrix.of P := by noncomm_ring
    _ = _ := by rw [h1, zero_mul, zero_sub]

omit [CommRing R] [Algebra ℝ R] in
theorem PT_eq (P : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i) :
    (Matrix.of P)ᵀ = Matrix.of P := by
  ext i j; simp [hP i j]

theorem A_eq (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (b : Fin n) :
    bAM d g P b = Matrix.of P * (bNM d g b)ᵀ := by
  ext q m
  simp [bAM, bNM, christ, Matrix.mul_apply]

theorem L_eq (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (b j : Fin n) :
    bLM d g P b j = bdM (d b) (bNM d g j) - bdM (d j) (bNM d g b)
      - bNM d g j * Matrix.of P * (bNM d g b)ᵀ + bNM d g b * Matrix.of P * (bNM d g j)ᵀ := by
  ext k l
  simp only [bLM, riemLow, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, bdM_apply,
    Matrix.mul_apply, Matrix.transpose_apply, bNM, sum_mul_sum_eq]

/-- The curvature of the Levi-Civita connection is `P (riemLow b j)ᵀ`. -/
theorem F_eq (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (b j : Fin n) :
    bFM d (bAM d g P) b j = Matrix.of P * (bLM d g P b j)ᵀ := by
  simp only [bFM, A_eq, bdM_mul, bdM_transpose, dP_eq d g P hgP hPg, dg_eq d g hg, L_eq,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    PT_eq P hP]
  noncomm_ring

/-- `riemLow` is skew in its last two indices. -/
theorem L_skew (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (b j : Fin n) :
    (bLM d g P b j)ᵀ = -bLM d g P b j := by
  have h := bdM_comm d hd b j (Matrix.of g)
  rw [dg_eq d g hg, dg_eq d g hg, bdM_add, bdM_add, bdM_transpose, bdM_transpose] at h
  apply eq_neg_of_add_eq_zero_left
  rw [L_eq]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, PT_eq P hP]
  calc _ = (bdM (d b) (bNM d g j) + (bdM (d b) (bNM d g j))ᵀ)
        - (bdM (d j) (bNM d g b) + (bdM (d j) (bNM d g b))ᵀ) := by noncomm_ring
    _ = 0 := by rw [h, sub_self]

/-- `P` is parallel: `∂ᵦ P = -(Aᵦ P + P Aᵦᵀ)`. -/
theorem nablaP (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (b : Fin n) :
    bdM (d b) (Matrix.of P) = -(bAM d g P b * Matrix.of P + Matrix.of P * (bAM d g P b)ᵀ) := by
  rw [dP_eq d g P hgP hPg, dg_eq d g hg, A_eq]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, PT_eq P hP]
  noncomm_ring

theorem W_skew (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (b j : Fin n) :
    (bW d (bAM d g P) (Matrix.of P) b j)ᵀ = -bW d (bAM d g P) (Matrix.of P) b j := by
  rw [bW, F_eq d g P hg hP hgP hPg, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, PT_eq P hP, L_skew d hd g P hg hP]
  noncomm_ring

theorem ricci_eq_F (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ricci (fun i => ⇑(d i)) g P j k = ∑ i, bFM d (bAM d g P) i j i k := by
  simp only [F_eq d g P hg hP hgP hPg, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    bLM, ricci]

/-! ### Contractions -/

/-- The twice contracted second Bianchi identity, for an abstract `W` (skew in both pairs of
indices) satisfying the second Bianchi identity with respect to a symmetric connection. -/
theorem W2_abstract (d : Fin n → Derivation ℝ R R) (Γ : Fin n → Fin n → Fin n → R)
    (hΓ : ∀ q i j, Γ q i j = Γ q j i) (w : Fin n → Fin n → Fin n → Fin n → R)
    (hw1 : ∀ b j x y, w j b x y = -w b j x y) (hw2 : ∀ b j x y, w b j y x = -w b j x y)
    (hB : ∀ a b j x y,
      (d a (w b j x y) + ∑ m, Γ x a m * w b j m y + ∑ m, w b j x m * Γ y a m)
      + (d b (w j a x y) + ∑ m, Γ x b m * w j a m y + ∑ m, w j a x m * Γ y b m)
      + (d j (w a b x y) + ∑ m, Γ x j m * w a b m y + ∑ m, w a b x m * Γ y j m) = 0)
    (b : Fin n) :
    2 * (∑ a, d a (∑ i, w i b i a) + ∑ a, ∑ m, Γ a a m * (∑ i, w i b i m)
      - ∑ a, ∑ m, Γ a b m * (∑ i, w i a i m)) = d b (∑ c, ∑ i, w i c i c) := by
  have hQ : ∀ b a, ∑ j, w b j a j = ∑ i, w i b i a := fun b a =>
    Finset.sum_congr rfl fun j _ => by rw [hw1 j b a j, hw2 j b j a, neg_neg]
  have hsum : ∑ a, ∑ j,
      ((d a (w b j a j) + ∑ m, Γ a a m * w b j m j + ∑ m, w b j a m * Γ j a m)
      + (d b (w j a a j) + ∑ m, Γ a b m * w j a m j + ∑ m, w j a a m * Γ j b m)
      + (d j (w a b a j) + ∑ m, Γ a j m * w a b m j + ∑ m, w a b a m * Γ j j m)) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => hB a b j a j
  simp only [Finset.sum_add_distrib] at hsum
  have h1 : ∑ a, ∑ j, d a (w b j a j) = ∑ a, d a (∑ i, w i b i a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_sum, hQ]
  have h2 : ∑ a, ∑ j, ∑ m, Γ a a m * w b j m j = ∑ a, ∑ m, Γ a a m * (∑ i, w i b i m) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hQ b m, Finset.mul_sum]
  have h3 : ∑ a, ∑ j, ∑ m, w b j a m * Γ j a m = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ =>
      sum_sym_skew (Γ j) (w b j) (fun x y => hΓ j x y) (fun x y => hw2 b j x y)
  have h4 : ∑ a, ∑ j, d b (w j a a j) = -d b (∑ c, ∑ i, w i c i c) := by
    have : ∑ a, ∑ j, w j a a j = -(∑ c, ∑ i, w i c i c) := by
      calc ∑ a, ∑ j, w j a a j = ∑ a, ∑ j, -w a j a j :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => hw1 a j a j
        _ = -(∑ c, ∑ i, w i c i c) := by
            simp only [Finset.sum_neg_distrib]
            rw [Finset.sum_comm]
    rw [← map_neg, ← this]
    simp only [map_sum]
  have h5 : ∑ a, ∑ j, ∑ m, Γ a b m * w j a m j = -∑ a, ∑ m, Γ a b m * (∑ i, w i a i m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hw2 j a j m
  have h6 : ∑ a, ∑ j, ∑ m, w j a a m * Γ j b m = -∑ a, ∑ m, Γ a b m * (∑ i, w i a i m) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, mul_comm (Γ j b m), ← neg_mul, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => hw1 a j a m
  have h7 : ∑ a, ∑ j, d j (w a b a j) = ∑ a, d a (∑ i, w i b i a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
  have h8 : ∑ a, ∑ j, ∑ m, Γ a j m * w a b m j = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have := sum_sym_skew (Γ a) (fun j m => w a b m j) (fun x y => hΓ a x y)
      (fun x y => hw2 a b y x)
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
  have h9 : ∑ a, ∑ j, ∑ m, w a b a m * Γ j j m = ∑ a, ∑ m, Γ a a m * (∑ i, w i b i m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, mul_comm]
  linear_combination hsum - h1 - h2 - h3 - h4 - h5 - h6 - h7 - h8 - h9

/-- The divergence of the `(1,1)`-tensor `Ric P` is the contraction of `∇ Ric` with `P`. -/
theorem W3_abstract (d : Fin n → Derivation ℝ R R) (Γ : Fin n → Fin n → Fin n → R)
    (hΓ : ∀ q i j, Γ q i j = Γ q j i) (P : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i)
    (hPd : ∀ m i j, d m (P i j) = -(∑ a, Γ i m a * P a j + ∑ a, P i a * Γ j m a))
    (Ric : Fin n → Fin n → R) (b : Fin n) :
    ∑ a, d a (∑ k, Ric b k * P k a) + ∑ a, ∑ m, Γ a a m * (∑ k, Ric b k * P k m)
      - ∑ a, ∑ m, Γ a b m * (∑ k, Ric a k * P k m)
    = ∑ a, ∑ k, P a k * (d a (Ric b k) - ∑ m, (Γ m a b * Ric m k + Γ m a k * Ric b m)) := by
  have hfirst : ∑ a, d a (∑ k, Ric b k * P k a) = ∑ a, ∑ k, P a k * d a (Ric b k)
      - ∑ a, ∑ k, ∑ c, Ric b k * (Γ k a c * P c a)
      - ∑ a, ∑ k, ∑ c, Ric b k * (P k c * Γ a a c) := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, hPd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg, mul_add, Finset.mul_sum, Finset.mul_sum, hP a k]
    ring
  have hU3 : ∑ a, ∑ k, ∑ c, Ric b k * (P k c * Γ a a c)
      = ∑ a, ∑ m, Γ a a m * (∑ k, Ric b k * P k m) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hU2 : ∑ a, ∑ k, ∑ c, Ric b k * (Γ k a c * P c a)
      = ∑ a, ∑ k, P a k * ∑ m, Γ m a k * Ric b m := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hP c a]; ring
  have hU5 : ∑ a, ∑ m, Γ a b m * (∑ k, Ric a k * P k m)
      = ∑ a, ∑ k, P a k * ∑ m, Γ m a b * Ric m k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hΓ a b m, hP k m]; ring
  have hRHS : ∑ a, ∑ k, P a k * (d a (Ric b k) - ∑ m, (Γ m a b * Ric m k + Γ m a k * Ric b m))
      = ∑ a, ∑ k, P a k * d a (Ric b k) - ∑ a, ∑ k, P a k * ∑ m, Γ m a b * Ric m k
        - ∑ a, ∑ k, P a k * ∑ m, Γ m a k * Ric b m := by
    simp only [Finset.sum_add_distrib, mul_sub, mul_add, Finset.sum_sub_distrib]
    ring
  linear_combination hfirst - hU3 - hU2 - hU5 - hRHS

end BianchiAux

open BianchiAux in
theorem ricci_symm_abstract (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ricci (fun i => ⇑(d i)) g P j k = ricci (fun i => ⇑(d i)) g P k j := by
  -- the inverse relations are not needed for the symmetry of Ricci
  have _ := hgP
  have _ := hPg
  exact ricci_symm d hd g P hg hP j k

open BianchiAux in
/-- The contracted second Bianchi identity `Pⁱʲ (∇ᵢ Ric)ⱼₖ = ½ ∂ₖ S`, where
`(∇ᵢ Ric)ⱼₖ = ∂ᵢ Ricⱼₖ - Γᵐᵢⱼ Ricₘₖ - Γᵐᵢₖ Ricⱼₘ`. -/
theorem contracted_bianchi_abstract (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (k : Fin n) :
    ∑ i, ∑ j, P i j * (d i (ricci (fun i => ⇑(d i)) g P j k)
        - ∑ m, (christ (fun i => ⇑(d i)) g P m i j * ricci (fun i => ⇑(d i)) g P m k
          + christ (fun i => ⇑(d i)) g P m i k * ricci (fun i => ⇑(d i)) g P j m)) =
      (1 / 2 : ℝ) • d k (scal (fun i => ⇑(d i)) g P) := by
  -- `P` is parallel, entrywise
  have hPd : ∀ m i j, d m (P i j) = -(∑ a, christ (fun i => ⇑(d i)) g P i m a * P a j
      + ∑ a, P i a * christ (fun i => ⇑(d i)) g P j m a) := by
    intro m i j
    have := congrFun (congrFun (nablaP d g P hg hP hgP hPg m) i) j
    simp only [bdM_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, bAM] at this
    exact this
  -- the entries of `W = F P`
  have hw1 : ∀ b j x y, bW d (bAM d g P) (Matrix.of P) j b x y
      = -bW d (bAM d g P) (Matrix.of P) b j x y := by
    intro b j x y
    simp only [bW, bFM_skew d (bAM d g P) b j, neg_mul, Matrix.neg_apply]
  have hw2 : ∀ b j x y, bW d (bAM d g P) (Matrix.of P) b j y x
      = -bW d (bAM d g P) (Matrix.of P) b j x y := by
    intro b j x y
    have := congrFun (congrFun (W_skew d hd g P hg hP hgP hPg b j) x) y
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    exact this
  have hB : ∀ a b j x y,
      (d a (bW d (bAM d g P) (Matrix.of P) b j x y)
        + ∑ m, christ (fun i => ⇑(d i)) g P x a m * bW d (bAM d g P) (Matrix.of P) b j m y
        + ∑ m, bW d (bAM d g P) (Matrix.of P) b j x m * christ (fun i => ⇑(d i)) g P y a m)
      + (d b (bW d (bAM d g P) (Matrix.of P) j a x y)
        + ∑ m, christ (fun i => ⇑(d i)) g P x b m * bW d (bAM d g P) (Matrix.of P) j a m y
        + ∑ m, bW d (bAM d g P) (Matrix.of P) j a x m * christ (fun i => ⇑(d i)) g P y b m)
      + (d j (bW d (bAM d g P) (Matrix.of P) a b x y)
        + ∑ m, christ (fun i => ⇑(d i)) g P x j m * bW d (bAM d g P) (Matrix.of P) a b m y
        + ∑ m, bW d (bAM d g P) (Matrix.of P) a b x m * christ (fun i => ⇑(d i)) g P y j m)
      = 0 := by
    intro a b j x y
    have := congrFun (congrFun (W_bianchi d hd (bAM d g P) (Matrix.of P)
      (nablaP d g P hg hP hgP hPg) a b j) x) y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, bdM_apply, bAM,
      Matrix.of_apply, Matrix.zero_apply] at this
    exact this
  -- identification of the contractions of `W`
  have hQ : ∀ b a, ∑ i, bW d (bAM d g P) (Matrix.of P) i b i a
      = ∑ k, ricci (fun i => ⇑(d i)) g P b k * P k a := by
    intro b a
    simp only [bW, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ricci_eq_F d g P hg hP hgP hPg, Finset.sum_mul]
  have hS : ∑ c, ∑ i, bW d (bAM d g P) (Matrix.of P) i c i c = scal (fun i => ⇑(d i)) g P := by
    simp only [hQ, scal]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hP k j, mul_comm]
  have h2 := W2_abstract d (christ (fun i => ⇑(d i)) g P) (christ_symm d g P hg)
    (bW d (bAM d g P) (Matrix.of P)) hw1 hw2 hB k
  rw [hS] at h2
  simp only [hQ] at h2
  have h3 := W3_abstract d (christ (fun i => ⇑(d i)) g P) (christ_symm d g P hg) P hP hPd
    (ricci (fun i => ⇑(d i)) g P) k
  have hsymm := ricci_symm d hd g P hg hP
  have hL : ∑ i, ∑ j, P i j * (d i (ricci (fun i => ⇑(d i)) g P j k)
        - ∑ m, (christ (fun i => ⇑(d i)) g P m i j * ricci (fun i => ⇑(d i)) g P m k
          + christ (fun i => ⇑(d i)) g P m i k * ricci (fun i => ⇑(d i)) g P j m))
      = ∑ a, ∑ k', P a k' * (d a (ricci (fun i => ⇑(d i)) g P k k')
        - ∑ m, (christ (fun i => ⇑(d i)) g P m a k * ricci (fun i => ⇑(d i)) g P m k'
          + christ (fun i => ⇑(d i)) g P m a k' * ricci (fun i => ⇑(d i)) g P k m)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j k]
    congr 2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hsymm m k, hsymm j m]
    ring
  rw [hL, ← h3, ← h2, half_smul_two_mul]

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
