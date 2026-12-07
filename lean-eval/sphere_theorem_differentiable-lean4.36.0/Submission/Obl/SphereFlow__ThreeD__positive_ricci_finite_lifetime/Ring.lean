import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bianchi

/-!
# The evolution of scalar curvature, as an identity in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space) and `dt` (time).
`g` is a symmetric matrix over `R` with two-sided inverse `P`. Under the Ricci flow
`dt g = -(Ric + Ricᵀ)` the scalar curvature satisfies `dt S = Δ S + 2 |Ric|²`. The proof uses
the symmetry of Ricci and the contracted Bianchi identity from `Bianchi.lean`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-! ### Reordering finite sums -/

private theorem se_rot3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem se_rev3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := se_rot3 f
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

private theorem se_rot3' {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem se_swap22 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun a _ => se_rot3' _
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := se_rot3' _

/-! ### Basic facts on the Christoffel symbols and the inverse metric -/

private theorem se_chrisK_symm (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (i j k : Fin n) :
    chrisK (fun i => ⇑(d i)) g i j k = chrisK (fun i => ⇑(d i)) g j i k := by
  simp only [chrisK]
  rw [hg j i, add_comm ((d i) (g j k))]

private theorem se_christ_symm (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (k i j : Fin n) :
    christ (fun i => ⇑(d i)) g P k i j = christ (fun i => ⇑(d i)) g P k j i := by
  simp only [christ]
  exact Finset.sum_congr rfl fun l _ => by rw [se_chrisK_symm d g hg]

private theorem se_dg (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (m a b : Fin n) :
    d m (g a b) = chrisK (fun i => ⇑(d i)) g m a b + chrisK (fun i => ⇑(d i)) g m b a := by
  simp only [chrisK]
  rw [hg b a]
  module

private theorem se_dP (δ : Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (i j : Fin n) :
    δ (P i j) = -∑ a, ∑ b, P i a * δ (g a b) * P b j := by
  have h1 : ∀ a, ∑ b, (δ (g a b) * P b j + g a b * δ (P b j)) = 0 := by
    intro a
    have h := congrArg δ (hgP a j)
    rw [map_sum] at h
    have h' : δ (if a = j then (1:R) else 0) = 0 := by
      split_ifs <;> simp
    rw [h'] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h3 : ∑ a, ∑ b, P i a * g a b * δ (P b j) = δ (P i j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hPg, ite_mul, one_mul, zero_mul]
    simp
  have h2 : ∑ a, ∑ b, P i a * δ (g a b) * P b j + ∑ a, ∑ b, P i a * g a b * δ (P b j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    calc ∑ b, (P i a * δ (g a b) * P b j + P i a * g a b * δ (P b j))
        = P i a * ∑ b, (δ (g a b) * P b j + g a b * δ (P b j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [h1 a, mul_zero]
  rw [h3] at h2
  linear_combination h2

private theorem se_dP_christ (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (m i j : Fin n) :
    d m (P i j) = -∑ a, (P i a * christ (fun i => ⇑(d i)) g P j m a
        + christ (fun i => ⇑(d i)) g P i m a * P a j) := by
  rw [se_dP (d m) g P hgP hPg i j, Finset.sum_add_distrib]
  congr 1
  simp only [se_dg d g hg m, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [christ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hP b j]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [christ, Finset.sum_mul]

/-! ### The Ricci tensor in terms of the Christoffel symbols of the second kind -/

private theorem se_dchrist_abs (d : Fin n → Derivation ℝ R R) (P : Fin n → Fin n → R)
    (K G : Fin n → Fin n → Fin n → R)
    (hGdef : ∀ k i j, G k i j = ∑ l, P k l * K i j l)
    (hdP : ∀ m i j, d m (P i j) = -∑ a, (P i a * G j m a + G i m a * P a j))
    (q i j k : Fin n) :
    d i (G q j k) + ∑ m, G q i m * G m j k =
      ∑ l, P q l * d i (K j k l) - ∑ l, P q l * ∑ a, ∑ b, P a b * K j k a * K i l b := by
  have e1 : ∑ m, G q i m * G m j k = ∑ l, K j k l * ∑ a, G q i a * P a l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hGdef a j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have e2 : ∑ l, P q l * ∑ a, ∑ b, P a b * K j k a * K i l b =
      ∑ l, K j k l * ∑ a, P q a * G l i a := by
    simp only [hGdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hGdef q j k, map_sum, e1, e2]
  simp only [Derivation.leibniz, smul_eq_mul, hdP i q]
  simp only [mul_neg, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
  ring

private theorem se_mixed_abs (d : Fin n → Derivation ℝ R R) (P : Fin n → Fin n → R)
    (K G : Fin n → Fin n → Fin n → R)
    (hGdef : ∀ k i j, G k i j = ∑ l, P k l * K i j l)
    (hdP : ∀ m i j, d m (P i j) = -∑ a, (P i a * G j m a + G i m a * P a j))
    (q i j k : Fin n) :
    ∑ l, P q l * (d i (K j k l) - d j (K i k l) - ∑ a, ∑ b, P a b * K j k a * K i l b
        + ∑ a, ∑ b, P a b * K i k a * K j l b) =
      d i (G q j k) - d j (G q i k) + ∑ m, (G q i m * G m j k - G q j m * G m i k) := by
  have h1 := se_dchrist_abs d P K G hGdef hdP q i j k
  have h2 := se_dchrist_abs d P K G hGdef hdP q j i k
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination h2 - h1

private theorem se_ricci_christ (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ricci (fun i => ⇑(d i)) g P j k = ∑ i, (d i (christ (fun i => ⇑(d i)) g P i j k)
      - d j (christ (fun i => ⇑(d i)) g P i i k)
      + ∑ m, (christ (fun i => ⇑(d i)) g P i i m * christ (fun i => ⇑(d i)) g P m j k
        - christ (fun i => ⇑(d i)) g P i j m * christ (fun i => ⇑(d i)) g P m i k)) := by
  simp only [ricci, riemLow]
  exact Finset.sum_congr rfl fun i _ =>
    se_mixed_abs d P (chrisK (fun i => ⇑(d i)) g) (christ (fun i => ⇑(d i)) g P)
      (fun _ _ _ => rfl) (se_dP_christ d g P hg hP hgP hPg) i i j k

/-! ### The first variation of the Ricci tensor (Palatini) -/

private theorem se_X1 (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (G : Fin n → Fin n → Fin n → R) (hG : ∀ k i j, G k i j = G k j i)
    (Rc : Fin n → Fin n → R)
    (hRc : ∀ j k, Rc j k = ∑ i, (d i (G i j k) - d j (G i i k)
        + ∑ m, (G i i m * G m j k - G i j m * G m i k))) (j k : Fin n) :
    dt (Rc j k) = ∑ i, (d i (dt (G i j k)) + ∑ m, (G i i m * dt (G m j k)
        - G m i j * dt (G i m k) - G m i k * dt (G i j m)))
      - (d j (∑ i, dt (G i i k)) - ∑ m, G m j k * ∑ i, dt (G i i m)) := by
  have ea : ∑ i, ∑ m, G m j k * dt (G i i m) = ∑ m, ∑ i, G m j k * dt (G i i m) :=
    Finset.sum_comm
  have eb : ∑ i, ∑ m, G m i j * dt (G i m k) = ∑ i, ∑ m, G i j m * dt (G m i k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hG i m j]
  rw [hRc j k]
  simp only [map_sum, map_add, map_sub, Derivation.leibniz, smul_eq_mul, hdt, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination ea + eb

private theorem se_X2 (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (P : Fin n → Fin n → R) (G : Fin n → Fin n → Fin n → R)
    (hdP : ∀ m i j, d m (P i j) = -∑ a, (P i a * G j m a + G i m a * P a j)) (i : Fin n) :
    ∑ j, ∑ k, P j k * (d i (dt (G i j k)) + ∑ m, (G i i m * dt (G m j k)
        - G m i j * dt (G i m k) - G m i k * dt (G i j m))) =
      d i (∑ j, ∑ k, P j k * dt (G i j k)) + ∑ m, G i i m * ∑ j, ∑ k, P j k * dt (G m j k) := by
  have c1 : ∑ j, ∑ k, ∑ m, P j k * (G i i m * dt (G m j k)) =
      ∑ m, ∑ j, ∑ k, G i i m * (P j k * dt (G m j k)) := by
    rw [se_rot3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  have c2 : ∑ j, ∑ k, ∑ a, dt (G i j k) * (P j a * G k i a) =
      ∑ j, ∑ k, ∑ m, P j k * (G m i k * dt (G i j m)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have c3 : ∑ j, ∑ k, ∑ a, dt (G i j k) * (G j i a * P a k) =
      ∑ j, ∑ k, ∑ m, P j k * (G m i j * dt (G i m k)) := by
    rw [se_rev3]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, hdP i, mul_add, mul_sub, mul_neg,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linear_combination c1 + c2 + c3

/-! ### Time derivatives under the Ricci flow -/

private theorem se_dtK (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f)) (g Rc : Fin n → Fin n → R)
    (hRc : ∀ i j, Rc i j = Rc j i)
    (hflow : ∀ i j, dt (g i j) = -(Rc i j + Rc j i)) (i j l : Fin n) :
    dt (chrisK (fun i => ⇑(d i)) g i j l) = -(d i (Rc j l) + d j (Rc i l) - d l (Rc i j)) := by
  simp only [chrisK, Derivation.map_smul, map_add, map_sub, hdt, hflow, map_neg]
  rw [hRc l j, hRc l i, hRc j i]
  module

private theorem se_dtP (dt : Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (Rc : Fin n → Fin n → R) (hRc : ∀ i j, Rc i j = Rc j i)
    (hflow : ∀ i j, dt (g i j) = -(Rc i j + Rc j i)) (k l : Fin n) :
    dt (P k l) = 2 * ∑ a, ∑ b, P k a * Rc a b * P b l := by
  rw [se_dP dt g P hgP hPg k l]
  simp only [hflow, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hRc b a]; ring

private theorem se_dtG_abs (dt : Derivation ℝ R R) (P Rc : Fin n → Fin n → R)
    (K G E : Fin n → Fin n → Fin n → R)
    (hGdef : ∀ k i j, G k i j = ∑ l, P k l * K i j l)
    (hdtK : ∀ i j l, dt (K i j l) = -E i j l)
    (hdtP : ∀ k l, dt (P k l) = 2 * ∑ a, ∑ b, P k a * Rc a b * P b l) (k i j : Fin n) :
    dt (G k i j) = -∑ l, P k l * E i j l + 2 * ∑ a, ∑ b, P k a * Rc a b * G b i j := by
  have e : ∑ l, K i j l * (2 * ∑ a, ∑ b, P k a * Rc a b * P b l) =
      2 * ∑ a, ∑ b, P k a * Rc a b * G b i j := by
    simp only [hGdef, Finset.mul_sum]
    conv_rhs => rw [se_rot3]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hGdef k i j, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, hdtK, hdtP, Finset.sum_add_distrib, e]
  simp only [mul_neg, Finset.sum_neg_distrib]

/-! ### Contractions -/

private theorem se_dS_abs (d : Fin n → Derivation ℝ R R) (P Rc : Fin n → Fin n → R)
    (hP : ∀ i j, P i j = P j i) (hRc : ∀ i j, Rc i j = Rc j i)
    (G : Fin n → Fin n → Fin n → R) (hG : ∀ k i j, G k i j = G k j i)
    (hdP : ∀ m i j, d m (P i j) = -∑ a, (P i a * G j m a + G i m a * P a j)) (l : Fin n) :
    d l (∑ i, ∑ j, P i j * Rc i j) =
      ∑ i, ∑ j, P i j * d l (Rc i j) - 2 * ∑ i, ∑ a, ∑ b, P i a * Rc a b * G b i l := by
  have ea : ∑ i, ∑ j, Rc i j * ∑ a, P i a * G j l a = ∑ i, ∑ a, ∑ b, P i a * Rc a b * G b i l := by
    simp only [Finset.mul_sum]
    conv_rhs => rw [← se_rot3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [hP a i, hG j a l]; ring
  have eb : ∑ i, ∑ j, Rc i j * ∑ a, G i l a * P a j =
      ∑ i, ∑ j, Rc i j * ∑ a, P i a * G j l a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hRc j i]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hP a i]; ring
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, hdP l]
  simp only [two_mul, mul_neg, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at ea eb ⊢
  linear_combination -eb - 2 * ea

private theorem se_B_abs (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (P Rc : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i) (hRc : ∀ i j, Rc i j = Rc j i)
    (G : Fin n → Fin n → Fin n → R) (S : R)
    (hS : ∀ l, d l S = ∑ i, ∑ j, P i j * d l (Rc i j)
      - 2 * ∑ i, ∑ a, ∑ b, P i a * Rc a b * G b i l)
    (hdtG : ∀ k i j, dt (G k i j) = -∑ l, P k l * (d i (Rc j l) + d j (Rc i l) - d l (Rc i j))
      + 2 * ∑ a, ∑ b, P k a * Rc a b * G b i j)
    (k : Fin n) :
    ∑ i, dt (G i i k) = -d k S := by
  have g1 : ∑ i, ∑ l, P i l * d i (Rc k l) = ∑ i, ∑ l, P i l * d l (Rc i k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hP l i, hRc k i]
  have hSk := hS k
  simp only [hdtG, two_mul, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hSk ⊢
  linear_combination hSk - g1

private theorem se_V_zero_abs (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (P Rc : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i) (hRc : ∀ i j, Rc i j = Rc j i)
    (G : Fin n → Fin n → Fin n → R) (S : R)
    (hS : ∀ l, d l S = ∑ i, ∑ j, P i j * d l (Rc i j)
      - 2 * ∑ i, ∑ a, ∑ b, P i a * Rc a b * G b i l)
    (hB : ∀ l, ∑ i, ∑ j, P i j * (d i (Rc j l)
        - ∑ m, (G m i j * Rc m l + G m i l * Rc j m)) = (1 / 2 : ℝ) • d l S)
    (hdtG : ∀ k i j, dt (G k i j) = -∑ l, P k l * (d i (Rc j l) + d j (Rc i l) - d l (Rc i j))
      + 2 * ∑ a, ∑ b, P k a * Rc a b * G b i j)
    (q : Fin n) :
    ∑ i, ∑ j, P i j * dt (G q i j) = 0 := by
  have hY : ∀ l, -∑ i, ∑ j, P i j * (d i (Rc j l) + d j (Rc i l) - d l (Rc i j))
      + 2 * ∑ b, Rc l b * ∑ i, ∑ j, P i j * G b i j = 0 := by
    intro l
    have f1 : ∑ i, ∑ j, P i j * d j (Rc i l) = ∑ i, ∑ j, P i j * d i (Rc j l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hP j i]
    have f4 : ∑ i, ∑ j, P i j * ∑ m, G m i l * Rc j m =
        ∑ i, ∑ a, ∑ b, P i a * Rc a b * G b i l := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => ?_
      ring
    have f5 : ∑ i, ∑ j, P i j * ∑ m, G m i j * Rc m l =
        ∑ b, Rc l b * ∑ i, ∑ j, P i j * G b i j := by
      simp only [Finset.mul_sum]
      rw [se_rot3]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      rw [hRc b l]; ring
    have hhalf : (1 / 2 : ℝ) • d l S + (1 / 2 : ℝ) • d l S = d l S := by
      rw [← add_smul]; norm_num
    have hBl := hB l
    have hSl := hS l
    simp only [two_mul, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] at hBl hSl f4 f5 ⊢
    linear_combination -f1 - 2 * hBl - 2 * f5 - 2 * f4 - hhalf - hSl
  have s1 : ∑ i, ∑ j, P i j * ∑ l, P q l * (d i (Rc j l) + d j (Rc i l) - d l (Rc i j)) =
      ∑ l, P q l * ∑ i, ∑ j, P i j * (d i (Rc j l) + d j (Rc i l) - d l (Rc i j)) := by
    simp only [Finset.mul_sum]
    rw [se_rot3]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  have s2 : ∑ i, ∑ j, P i j * ∑ a, ∑ b, P q a * Rc a b * G b i j =
      ∑ l, P q l * ∑ b, Rc l b * ∑ i, ∑ j, P i j * G b i j := by
    simp only [Finset.mul_sum]
    rw [se_swap22]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hY' : ∑ l, P q l * (-∑ i, ∑ j, P i j * (d i (Rc j l) + d j (Rc i l) - d l (Rc i j))
      + 2 * ∑ b, Rc l b * ∑ i, ∑ j, P i j * G b i j) = 0 := by
    simp only [hY, mul_zero, Finset.sum_const_zero]
  simp only [hdtG, two_mul, mul_add, mul_sub, mul_neg, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib] at s1 s2 hY' ⊢
  linear_combination -s1 + 2 * s2 + hY'

private theorem se_main_abs (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (P : Fin n → Fin n → R) (G N : Fin n → Fin n → Fin n → R) (Rc : Fin n → Fin n → R)
    (V B : Fin n → R) (S : R)
    (hX1 : ∀ j k, dt (Rc j k) = ∑ i, N i j k - (d j (B k) - ∑ m, G m j k * B m))
    (hX2 : ∀ i, ∑ j, ∑ k, P j k * N i j k = d i (V i) + ∑ m, G i i m * V m)
    (hV : ∀ q, V q = 0)
    (hBk : ∀ k, B k = -d k S) :
    ∑ j, ∑ k, P j k * dt (Rc j k) = ∑ i, ∑ j, P i j * (d i (d j S) - ∑ k, G k i j * d k S) := by
  have h1 : ∀ j k, P j k * dt (Rc j k) = P j k * ∑ i, N i j k
      + P j k * (d j (d k S) - ∑ m, G m j k * d m S) := by
    intro j k
    rw [hX1 j k]
    simp only [hBk, map_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  simp only [h1, Finset.sum_add_distrib, Finset.mul_sum]
  rw [se_rot3]
  simp only [hX2, hV, map_zero, mul_zero, Finset.sum_const_zero, zero_add]

private theorem se_ricSq_abs (dt : Derivation ℝ R R) (P Rc : Fin n → Fin n → R)
    (hP : ∀ i j, P i j = P j i)
    (hdtP : ∀ k l, dt (P k l) = 2 * ∑ a, ∑ b, P k a * Rc a b * P b l) :
    ∑ j, ∑ k, Rc j k * dt (P j k) =
      2 * ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * Rc i j * Rc a b := by
  simp only [hdtP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hP b k]; ring

theorem scal_evolution_abstract (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (hflow : ∀ i j, dt (g i j) =
      -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i)) :
    dt (scal (fun k => ⇑(d k)) g P) =
      lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P) + 2 * ricSq (fun k => ⇑(d k)) g P := by
  have hRcs : ∀ i j, ricci (fun k => ⇑(d k)) g P i j = ricci (fun k => ⇑(d k)) g P j i :=
    ricci_symm_abstract d hd g P hg hP hgP hPg
  have hG : ∀ k i j, christ (fun k => ⇑(d k)) g P k i j = christ (fun k => ⇑(d k)) g P k j i :=
    se_christ_symm d g P hg
  have hdP := se_dP_christ d g P hg hP hgP hPg
  have hdtK := se_dtK d dt hdt g (ricci (fun k => ⇑(d k)) g P) hRcs hflow
  have hdtP := se_dtP dt g P hgP hPg (ricci (fun k => ⇑(d k)) g P) hRcs hflow
  have hdtG : ∀ k i j, dt (christ (fun k => ⇑(d k)) g P k i j) =
      -∑ l, P k l * (d i (ricci (fun k => ⇑(d k)) g P j l) + d j (ricci (fun k => ⇑(d k)) g P i l)
        - d l (ricci (fun k => ⇑(d k)) g P i j))
      + 2 * ∑ a, ∑ b, P k a * ricci (fun k => ⇑(d k)) g P a b * christ (fun k => ⇑(d k)) g P b i j :=
    se_dtG_abs dt P (ricci (fun k => ⇑(d k)) g P) (chrisK (fun k => ⇑(d k)) g)
      (christ (fun k => ⇑(d k)) g P)
      (fun i j l => d i (ricci (fun k => ⇑(d k)) g P j l) + d j (ricci (fun k => ⇑(d k)) g P i l)
        - d l (ricci (fun k => ⇑(d k)) g P i j))
      (fun _ _ _ => rfl) hdtK hdtP
  have hS : ∀ l, d l (scal (fun k => ⇑(d k)) g P) =
      ∑ i, ∑ j, P i j * d l (ricci (fun k => ⇑(d k)) g P i j)
        - 2 * ∑ i, ∑ a, ∑ b, P i a * ricci (fun k => ⇑(d k)) g P a b
          * christ (fun k => ⇑(d k)) g P b i l :=
    fun l => se_dS_abs d P _ hP hRcs _ hG hdP l
  have hB := contracted_bianchi_abstract d hd g P hg hP hgP hPg
  have hV := se_V_zero_abs d dt P _ hP hRcs _ _ hS hB hdtG
  have hBk := se_B_abs d dt P _ hP hRcs _ _ hS hdtG
  have hX1 := se_X1 d dt hdt _ hG _ (se_ricci_christ d g P hg hP hgP hPg)
  have hX2 := se_X2 d dt P _ hdP
  have hmain := se_main_abs d dt P (christ (fun k => ⇑(d k)) g P)
    (fun i j k => d i (dt (christ (fun k => ⇑(d k)) g P i j k))
      + ∑ m, (christ (fun k => ⇑(d k)) g P i i m * dt (christ (fun k => ⇑(d k)) g P m j k)
        - christ (fun k => ⇑(d k)) g P m i j * dt (christ (fun k => ⇑(d k)) g P i m k)
        - christ (fun k => ⇑(d k)) g P m i k * dt (christ (fun k => ⇑(d k)) g P i j m)))
    (ricci (fun k => ⇑(d k)) g P)
    (fun q => ∑ i, ∑ j, P i j * dt (christ (fun k => ⇑(d k)) g P q i j))
    (fun k => ∑ i, dt (christ (fun k => ⇑(d k)) g P i i k)) (scal (fun k => ⇑(d k)) g P)
    hX1 hX2 hV hBk
  have hsq := se_ricSq_abs dt P _ hP hdtP
  have e : dt (scal (fun k => ⇑(d k)) g P) =
      ∑ j, ∑ k, P j k * dt (ricci (fun k => ⇑(d k)) g P j k)
        + ∑ j, ∑ k, ricci (fun k => ⇑(d k)) g P j k * dt (P j k) := by
    simp only [scal, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [e, hmain, hsq]
  rfl

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
