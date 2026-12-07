import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Defs

/-!
# Leibniz rules and contracted evolution equations, in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space) and `dt` (time);
`g` is a symmetric matrix over `R` with two-sided symmetric inverse `P`.

* Algebraic symmetries of `riemLow` (first Bianchi identity, pair symmetry).
* `∇g = 0`, linearity of `lap2`, `lap2 (f g) = (lap f) g`.
* Product and chain rules for the Laplacian `lap` of functions.
* Derivatives of `S` and `|Ric|²` through `∇ Ric`.

The second-order identities (Bochner, `Δ (T(V,V))`, evolution of `|Ric|²`) are in `Bochner.lean`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

namespace LeibnizAux

theorem sum_rot3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem sum_rev3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := sum_rot3 f
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem sum_rot3' {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem sum_swap22 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun a _ => sum_rot3' _
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := sum_rot3' _

/-- `P` is parallel, entrywise: `∂ₘ Pⁱʲ = -(Γⁱₘₓ Pˣʲ + Pⁱˣ Γʲₘₓ)`. -/
theorem dP_christ (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (m i j : Fin n) :
    d m (P i j) = -(∑ x, christ (fun k => ⇑(d k)) g P i m x * P x j
      + ∑ x, P i x * christ (fun k => ⇑(d k)) g P j m x) := by
  have h := congrFun (congrFun (BianchiAux.nablaP d g P hg hP hgP hPg m) i) j
  simp only [BianchiAux.bdM_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, BianchiAux.bAM] at h
  exact h

/-- `Γᵐₐₓ gₘᵧ = Kₐₓᵧ`. -/
theorem sum_christ_g (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hP : ∀ i j, P i j = P j i)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (a x y : Fin n) :
    ∑ m, christ (fun k => ⇑(d k)) g P m a x * g m y = chrisK (fun k => ⇑(d k)) g a x y := by
  simp only [christ, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ l, ∑ m, P m l * chrisK (fun k => ⇑(d k)) g a x l * g m y
      = chrisK (fun k => ⇑(d k)) g a x l * ∑ m, P l m * g m y := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hP m l]; ring
  simp only [e, hPg]
  simp

theorem dg_chrisK (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (m a b : Fin n) :
    d m (g a b) = chrisK (fun i => ⇑(d i)) g m a b + chrisK (fun i => ⇑(d i)) g m b a := by
  simp only [chrisK]
  rw [hg b a]
  module

theorem cov2_add (d : Fin n → R → R) (hadd : ∀ a x y, d a (x + y) = d a x + d a y)
    (g P T T' : Fin n → Fin n → R) (a i j : Fin n) :
    cov2 d g P (fun a b => T a b + T' a b) a i j = cov2 d g P T a i j + cov2 d g P T' a i j := by
  simp only [cov2, hadd, mul_add, Finset.sum_add_distrib]
  ring

theorem cov2_sub (d : Fin n → R → R) (hsub : ∀ a x y, d a (x - y) = d a x - d a y)
    (g P T T' : Fin n → Fin n → R) (a i j : Fin n) :
    cov2 d g P (fun a b => T a b - T' a b) a i j = cov2 d g P T a i j - cov2 d g P T' a i j := by
  have e : ∑ m, (christ d g P m a i * (T m j - T' m j) + christ d g P m a j * (T i m - T' i m))
      = ∑ m, (christ d g P m a i * T m j + christ d g P m a j * T i m)
        - ∑ m, (christ d g P m a i * T' m j + christ d g P m a j * T' i m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [cov2, hsub]
  rw [e]
  ring

theorem cov3_add (d : Fin n → R → R) (hadd : ∀ a x y, d a (x + y) = d a x + d a y)
    (g P : Fin n → Fin n → R) (T T' : Fin n → Fin n → Fin n → R) (a b i j : Fin n) :
    cov3 d g P (fun a b c => T a b c + T' a b c) a b i j
      = cov3 d g P T a b i j + cov3 d g P T' a b i j := by
  simp only [cov3, hadd, mul_add, Finset.sum_add_distrib]
  ring

theorem cov3_sub (d : Fin n → R → R) (hsub : ∀ a x y, d a (x - y) = d a x - d a y)
    (g P : Fin n → Fin n → R) (T T' : Fin n → Fin n → Fin n → R) (a b i j : Fin n) :
    cov3 d g P (fun a b c => T a b c - T' a b c) a b i j
      = cov3 d g P T a b i j - cov3 d g P T' a b i j := by
  have e : ∑ m, (christ d g P m a b * (T m i j - T' m i j)
      + christ d g P m a i * (T b m j - T' b m j) + christ d g P m a j * (T b i m - T' b i m))
      = ∑ m, (christ d g P m a b * T m i j + christ d g P m a i * T b m j
          + christ d g P m a j * T b i m)
        - ∑ m, (christ d g P m a b * T' m i j + christ d g P m a i * T' b m j
          + christ d g P m a j * T' b i m) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [cov3, hsub]
  rw [e]
  ring

/-- Derivative of a full contraction `Pʲᵏ Qⱼₖ`, when `P` is parallel. -/
theorem d_trace_abs (d : Fin n → Derivation ℝ R R) (P Q : Fin n → Fin n → R)
    (Γ : Fin n → Fin n → Fin n → R)
    (hdP : ∀ m i j, d m (P i j) = -(∑ x, Γ i m x * P x j + ∑ x, P i x * Γ j m x)) (a : Fin n) :
    d a (∑ j, ∑ k, P j k * Q j k) =
      ∑ i, ∑ j, P i j * (d a (Q i j) - ∑ m, (Γ m a i * Q m j + Γ m a j * Q i m)) := by
  have T1 : ∑ j, ∑ k, Q j k * ∑ x, Γ j a x * P x k = ∑ i, ∑ j, P i j * ∑ m, Γ m a i * Q m j := by
    simp only [Finset.mul_sum]
    rw [sum_rev3]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  have T2 : ∑ j, ∑ k, Q j k * ∑ x, P j x * Γ k a x = ∑ i, ∑ j, P i j * ∑ m, Γ m a j * Q i m := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, hdP]
  simp only [mul_neg, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum] at T1 T2 ⊢
  linear_combination -T1 - T2


/-- Derivative of `|Q|² = Pⁱᵃ Pʲᵇ Qᵢⱼ Qₐᵦ` for a symmetric `Q`, when `P` is parallel. -/
theorem d_sq_abs (d : Fin n → Derivation ℝ R R) (P Q : Fin n → Fin n → R)
    (Γ : Fin n → Fin n → Fin n → R)
    (hP : ∀ i j, P i j = P j i) (hQ : ∀ i j, Q i j = Q j i)
    (hdP : ∀ m i j, d m (P i j) = -(∑ x, Γ i m x * P x j + ∑ x, P i x * Γ j m x)) (c : Fin n) :
    d c (∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * Q a b) =
      2 * ∑ i, ∑ j, upOf P Q i j * (d c (Q i j) - ∑ m, (Γ m c i * Q m j + Γ m c j * Q i m)) := by
  -- product rule
  have hterm : ∀ i j a b, d c (P i a * P j b * Q i j * Q a b)
      = P i a * P j b * Q i j * d c (Q a b) + P i a * P j b * d c (Q i j) * Q a b
        + P i a * d c (P j b) * Q i j * Q a b + d c (P i a) * P j b * Q i j * Q a b := by
    intro i j a b
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hsplit : d c (∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * Q a b)
      = ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * d c (Q a b)
        + ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * d c (Q i j) * Q a b
        + ∑ i, ∑ j, ∑ a, ∑ b, P i a * d c (P j b) * Q i j * Q a b
        + ∑ i, ∑ j, ∑ a, ∑ b, d c (P i a) * P j b * Q i j * Q a b := by
    simp only [map_sum, hterm, Finset.sum_add_distrib]
  -- the two terms with `∂ Q` agree
  have e1 : ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Q i j * d c (Q a b)
      = ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * d c (Q i j) * Q a b := by
    refine (sum_swap22 _).trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP a i, hP b j]; ring
  -- the two terms with `∂ P` agree
  have e2 : ∑ i, ∑ j, ∑ a, ∑ b, P i a * d c (P j b) * Q i j * Q a b
      = ∑ i, ∑ j, ∑ a, ∑ b, d c (P i a) * P j b * Q i j * Q a b := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hQ j i, hQ b a]; ring
  -- the `∂ Q` term
  have e3 : ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * d c (Q i j) * Q a b
      = ∑ i, ∑ j, upOf P Q i j * d c (Q i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [upOf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP j b]; ring
  -- the `∂ P` term
  have e4a : ∀ i j, ∑ a, ∑ b, (∑ x, Γ i c x * P x a) * P j b * Q i j * Q a b
      = Q i j * ∑ x, Γ i c x * upOf P Q x j := by
    intro i j
    simp only [upOf, Finset.mul_sum, Finset.sum_mul]
    refine (sum_rot3 _).trans ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [hP j b]; ring
  have e4b : ∀ a b, ∑ i, ∑ j, (∑ x, P i x * Γ a c x) * P j b * Q i j * Q a b
      = Q a b * ∑ x, Γ a c x * upOf P Q b x := by
    intro a b
    simp only [upOf, Finset.mul_sum, Finset.sum_mul]
    refine (sum_rot3 _).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hP j b, hQ i j]; ring
  have s1 : ∑ i, ∑ j, ∑ a, ∑ b, d c (P i a) * P j b * Q i j * Q a b
      = -(∑ i, ∑ j, ∑ a, ∑ b, (∑ x, Γ i c x * P x a) * P j b * Q i j * Q a b)
        - ∑ i, ∑ j, ∑ a, ∑ b, (∑ x, P i x * Γ a c x) * P j b * Q i j * Q a b := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hdP]; ring
  have s2 : ∑ i, ∑ j, ∑ a, ∑ b, (∑ x, Γ i c x * P x a) * P j b * Q i j * Q a b
      = ∑ i, ∑ j, upOf P Q i j * ∑ m, Γ m c i * Q m j := by
    simp only [e4a, Finset.mul_sum]
    refine (sum_rev3 _).trans ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  have s3 : ∑ i, ∑ j, ∑ a, ∑ b, (∑ x, P i x * Γ a c x) * P j b * Q i j * Q a b
      = ∑ i, ∑ j, upOf P Q i j * ∑ m, Γ m c j * Q i m := by
    refine (sum_swap22 _).trans ?_
    simp only [e4b, Finset.mul_sum]
    refine (sum_rot3' _).trans ?_
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [hQ a b]; ring
  have s4 : ∑ i, ∑ j, upOf P Q i j * ∑ m, (Γ m c i * Q m j + Γ m c j * Q i m)
      = ∑ i, ∑ j, upOf P Q i j * ∑ m, Γ m c i * Q m j
        + ∑ i, ∑ j, upOf P Q i j * ∑ m, Γ m c j * Q i m := by
    simp only [Finset.sum_add_distrib, mul_add]
  have hR : 2 * ∑ i, ∑ j, upOf P Q i j * (d c (Q i j) - ∑ m, (Γ m c i * Q m j + Γ m c j * Q i m))
      = 2 * ∑ i, ∑ j, upOf P Q i j * d c (Q i j)
        - 2 * ∑ i, ∑ j, upOf P Q i j * ∑ m, (Γ m c i * Q m j + Γ m c j * Q i m) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hR, e1, e2, e3, s1, s2, s3, s4]
  ring


end LeibnizAux

open LeibnizAux

section Symmetries

variable (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
  (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)

include hg in
theorem riemLow_skew12 (i j k l : Fin n) :
    riemLow (fun k => ⇑(d k)) g P j i k l = -riemLow (fun k => ⇑(d k)) g P i j k l := by
  -- the symmetry of `g` is not needed
  have _ := hg
  simp only [riemLow]
  ring

include hd hg hP in
theorem riemLow_skew34 (i j k l : Fin n) :
    riemLow (fun k => ⇑(d k)) g P i j l k = -riemLow (fun k => ⇑(d k)) g P i j k l := by
  have h := congrFun (congrFun (BianchiAux.L_skew d hd g P hg hP i j) k) l
  simp only [Matrix.transpose_apply, Matrix.neg_apply, BianchiAux.bLM, Matrix.of_apply] at h
  exact h

include hg hP in
theorem riemLow_bianchi1 (i j k l : Fin n) :
    riemLow (fun k => ⇑(d k)) g P i j k l + riemLow (fun k => ⇑(d k)) g P j k i l
      + riemLow (fun k => ⇑(d k)) g P k i j l = 0 := by
  -- the symmetry of `P` is not needed
  have _ := hP
  simp only [riemLow, BianchiAux.chrisK_symm d g hg k j, BianchiAux.chrisK_symm d g hg i k,
    BianchiAux.chrisK_symm d g hg j i]
  ring

include hd hg hP in
theorem riemLow_pair (i j k l : Fin n) :
    riemLow (fun k => ⇑(d k)) g P k l i j = riemLow (fun k => ⇑(d k)) g P i j k l := by
  have b1 := riemLow_bianchi1 d g P hg hP i k j l
  have b2 := riemLow_bianchi1 d g P hg hP k j l i
  have b3 := riemLow_bianchi1 d g P hg hP j l i k
  have b4 := riemLow_bianchi1 d g P hg hP l i k j
  have s1 := riemLow_skew12 d g P hg i j k l
  have s2 := riemLow_skew34 d hd g P hg hP k j i l
  have s3 := riemLow_skew34 d hd g P hg hP j l i k
  have s4 := riemLow_skew12 d g P hg k l j i
  have s5 := riemLow_skew34 d hd g P hg hP k l i j
  have s6 := riemLow_skew12 d g P hg i l j k
  have s7 := riemLow_skew34 d hd g P hg hP i j k l
  have s8 := riemLow_skew12 d g P hg i l k j
  have s9 := riemLow_skew34 d hd g P hg hP i l j k
  have s10 := riemLow_skew34 d hd g P hg hP i k j l
  have h2 : 2 * (riemLow (fun k => ⇑(d k)) g P k l i j - riemLow (fun k => ⇑(d k)) g P i j k l)
      = 0 := by
    linear_combination b1 + b2 + b3 + b4 - s1 - s2 - s3 - s4 + s5 - s6 - s7 - s8 + s9 - s10
  have h := BianchiAux.half_smul_two_mul
    (riemLow (fun k => ⇑(d k)) g P k l i j - riemLow (fun k => ⇑(d k)) g P i j k l)
  rw [h2, smul_zero] at h
  exact sub_eq_zero.mp h.symm

include hd hg hP in
theorem ricci_symm' (j k : Fin n) :
    ricci (fun k => ⇑(d k)) g P j k = ricci (fun k => ⇑(d k)) g P k j :=
  BianchiAux.ricci_symm d hd g P hg hP j k

end Symmetries

section Leibniz

variable (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
  (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)

include hg hP hgP hPg in
/-- The metric is parallel. -/
theorem cov2_g (a i j : Fin n) : cov2 (fun k => ⇑(d k)) g P g a i j = 0 := by
  have _ := hgP
  have h1 := sum_christ_g d g P hP hPg a i j
  have h2 : ∑ m, christ (fun k => ⇑(d k)) g P m a j * g i m = chrisK (fun k => ⇑(d k)) g a j i := by
    rw [← sum_christ_g d g P hP hPg a j i]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hg i m]
  simp only [cov2, Finset.sum_add_distrib, h1, h2]
  rw [dg_chrisK d g hg a i j]
  ring

theorem lap2_add (T T' : Fin n → Fin n → R) (i j : Fin n) :
    lap2 (fun k => ⇑(d k)) g P (fun a b => T a b + T' a b) i j =
      lap2 (fun k => ⇑(d k)) g P T i j + lap2 (fun k => ⇑(d k)) g P T' i j := by
  have hadd : ∀ (a : Fin n) (x y : R), (fun k => ⇑(d k)) a (x + y)
      = (fun k => ⇑(d k)) a x + (fun k => ⇑(d k)) a y := fun a x y => map_add (d a) x y
  have h : cov2 (fun k => ⇑(d k)) g P (fun a b => T a b + T' a b)
      = fun a x y => cov2 (fun k => ⇑(d k)) g P T a x y + cov2 (fun k => ⇑(d k)) g P T' a x y := by
    funext a x y
    exact cov2_add _ hadd g P T T' a x y
  simp only [lap2, h, cov3_add _ hadd, mul_add, Finset.sum_add_distrib]

theorem lap2_sub (T T' : Fin n → Fin n → R) (i j : Fin n) :
    lap2 (fun k => ⇑(d k)) g P (fun a b => T a b - T' a b) i j =
      lap2 (fun k => ⇑(d k)) g P T i j - lap2 (fun k => ⇑(d k)) g P T' i j := by
  have hsub : ∀ (a : Fin n) (x y : R), (fun k => ⇑(d k)) a (x - y)
      = (fun k => ⇑(d k)) a x - (fun k => ⇑(d k)) a y := fun a x y => map_sub (d a) x y
  have h : cov2 (fun k => ⇑(d k)) g P (fun a b => T a b - T' a b)
      = fun a x y => cov2 (fun k => ⇑(d k)) g P T a x y - cov2 (fun k => ⇑(d k)) g P T' a x y := by
    funext a x y
    exact cov2_sub _ hsub g P T T' a x y
  simp only [lap2, h, cov3_sub _ hsub, mul_sub, Finset.sum_sub_distrib]

include hg hP hgP hPg in
/-- `Δ (f g) = (Δ f) g`. -/
theorem lap2_mul_g (f : R) (i j : Fin n) :
    lap2 (fun k => ⇑(d k)) g P (fun a b => f * g a b) i j =
      lap (fun k => ⇑(d k)) g P f * g i j := by
  have h1 : cov2 (fun k => ⇑(d k)) g P (fun a b => f * g a b) = fun a x y => d a f * g x y := by
    funext a x y
    have h0 := cov2_g d g P hg hP hgP hPg a x y
    simp only [cov2] at h0 ⊢
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e : ∑ m, (christ (fun k => ⇑(d k)) g P m a x * (f * g m y)
        + christ (fun k => ⇑(d k)) g P m a y * (f * g x m))
        = f * ∑ m, (christ (fun k => ⇑(d k)) g P m a x * g m y
          + christ (fun k => ⇑(d k)) g P m a y * g x m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    linear_combination f * h0
  have h2 : ∀ a b, cov3 (fun k => ⇑(d k)) g P (fun a x y => d a f * g x y) a b i j
      = (d a (d b f) - ∑ m, christ (fun k => ⇑(d k)) g P m a b * d m f) * g i j := by
    intro a b
    have h0 := cov2_g d g P hg hP hgP hPg a i j
    simp only [cov3, cov2] at h0 ⊢
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e : ∑ m, (christ (fun k => ⇑(d k)) g P m a b * (d m f * g i j)
        + christ (fun k => ⇑(d k)) g P m a i * (d b f * g m j)
        + christ (fun k => ⇑(d k)) g P m a j * (d b f * g i m))
        = g i j * ∑ m, christ (fun k => ⇑(d k)) g P m a b * d m f
          + d b f * ∑ m, (christ (fun k => ⇑(d k)) g P m a i * g m j
            + christ (fun k => ⇑(d k)) g P m a j * g i m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e]
    linear_combination d b f * h0
  simp only [lap2, h1, h2, lap, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

include hP in
/-- Product rule for the Laplacian of functions. -/
theorem lap_mul (f h : R) :
    lap (fun k => ⇑(d k)) g P (f * h) =
      f * lap (fun k => ⇑(d k)) g P h + h * lap (fun k => ⇑(d k)) g P f
        + 2 * ∑ a, ∑ b, P a b * d a f * d b h := by
  have e : ∑ a, ∑ b, P a b * d a h * d b f = ∑ a, ∑ b, P a b * d a f * d b h := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP b a]; ring
  have key : ∀ i j, P i j * (d i (d j (f * h))
      - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k (f * h))
      = f * (P i j * (d i (d j h) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k h))
        + h * (P i j * (d i (d j f) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k f))
        + P i j * d i f * d j h + P i j * d i h * d j f := by
    intro i j
    have e1 : ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k (f * h)
        = f * ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k h
          + h * ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k f := by
      simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  calc lap (fun k => ⇑(d k)) g P (f * h)
      = ∑ i, ∑ j, (f * (P i j * (d i (d j h) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k h))
        + h * (P i j * (d i (d j f) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k f))
        + P i j * d i f * d j h + P i j * d i h * d j f) := by
        simp only [lap]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j
    _ = f * lap (fun k => ⇑(d k)) g P h + h * lap (fun k => ⇑(d k)) g P f
        + ∑ a, ∑ b, P a b * d a f * d b h + ∑ a, ∑ b, P a b * d a h * d b f := by
        simp only [lap, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [e]; ring

/-- The Laplacian is additive. -/
theorem lap_add (f h : R) :
    lap (fun k => ⇑(d k)) g P (f + h) =
      lap (fun k => ⇑(d k)) g P f + lap (fun k => ⇑(d k)) g P h := by
  simp only [lap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  ring

/-- The Laplacian commutes with real scalars. -/
theorem lap_smul (c : ℝ) (f : R) :
    lap (fun k => ⇑(d k)) g P (c • f) = c • lap (fun k => ⇑(d k)) g P f := by
  simp only [lap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k (c • f)
      = c • ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  rw [e, Derivation.map_smul, Derivation.map_smul, ← smul_sub, mul_smul_comm]

/-- Chain rule: if `∂ₐ w = c w s ∂ₐ S` and `∂ₐ s = -s² ∂ₐ S` (think `w = S^c`, `s = S⁻¹`), then
`Δ w = c w s Δ S + c (c - 1) w s² |∇ S|²`. -/
theorem lap_of_chain (S w s : R) (c : ℝ)
    (hw : ∀ a, d a w = c • (w * s * d a S)) (hs : ∀ a, d a s = -(s * s * d a S)) :
    lap (fun k => ⇑(d k)) g P w =
      c • (w * s * lap (fun k => ⇑(d k)) g P S)
        + (c * (c - 1)) • (w * s * s * ∑ a, ∑ b, P a b * d a S * d b S) := by
  have hw' : ∀ a, d a w = algebraMap ℝ R c * (w * s * d a S) := fun a => by
    rw [hw a, Algebra.smul_def]
  have key : ∀ i j, P i j * (d i (d j w) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k w)
      = algebraMap ℝ R c * (w * s) *
          (P i j * (d i (d j S) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k S))
        + algebraMap ℝ R c * (algebraMap ℝ R c - 1) * (w * s * s) * (P i j * d i S * d j S) := by
    intro i j
    have e1 : ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k w
        = algebraMap ℝ R c * (w * s) * ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k S := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw']; ring
    have e2 : d i (d j w) = algebraMap ℝ R c * (algebraMap ℝ R c * (w * s * d i S) * s * d j S
        + w * (-(s * s * d i S)) * d j S + w * s * d i (d j S)) := by
      rw [hw' j]
      simp only [Derivation.leibniz, smul_eq_mul, hw' i, hs i, Derivation.map_algebraMap]
      ring
    rw [e1, e2]; ring
  simp only [lap, key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_sub, map_one]
  ring

include hd hg hP hgP hPg in
/-- `∂ₐ S = Pⁱʲ (∇ₐ Ric)ᵢⱼ`. -/
theorem d_scal (a : Fin n) :
    d a (scal (fun k => ⇑(d k)) g P) =
      ∑ i, ∑ j, P i j * cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j := by
  have _ := hd
  exact d_trace_abs d P (ricci (fun k => ⇑(d k)) g P) (christ (fun k => ⇑(d k)) g P)
    (dP_christ d g P hg hP hgP hPg) a


include hd hg hP hgP hPg in
/-- `∂ₐ |Ric|² = 2 Ric^{ij} (∇ₐ Ric)ᵢⱼ`. -/
theorem d_ricSq (a : Fin n) :
    d a (ricSq (fun k => ⇑(d k)) g P) =
      2 * ∑ i, ∑ j, upOf P (ricci (fun k => ⇑(d k)) g P) i j *
        cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j :=
  d_sq_abs d P (ricci (fun k => ⇑(d k)) g P) (christ (fun k => ⇑(d k)) g P) hP
    (ricci_symm' d hd g P hg hP) (dP_christ d g P hg hP hgP hPg) a

end Leibniz

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
