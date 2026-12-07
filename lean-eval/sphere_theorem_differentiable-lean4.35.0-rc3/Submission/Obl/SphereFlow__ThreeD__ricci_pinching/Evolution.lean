import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Leibniz

/-!
# The evolution of the Ricci tensor under the Ricci flow, in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space) and `dt` (time).
`g` is a symmetric matrix over `R` with two-sided symmetric inverse `P`. Under the Ricci flow
`dt g = -(Ric + Ricᵀ)` the Ricci tensor satisfies

`dt Ricⱼₖ = (Δ Ric)ⱼₖ + (Rm * Ric)ⱼₖ + (Rm * Ric)ₖⱼ - 2 (Ric²)ⱼₖ`.

## Proof outline

* Palatini: `dt Ricⱼₖ = Σᵢ ((∇ᵢ Γ̇)ⁱⱼₖ - (∇ⱼ Γ̇)ⁱᵢₖ)` where `Γ̇ = dt Γ` (a `(1,2)`-tensor); in the
  matrix language of `BianchiAux` (`bAM`, `bFM`), `dt F_{bj} = D_b Ȧ_j - D_j Ȧ_b`.
* Under the flow `Γ̇ᵏᵢⱼ = -Pᵏˡ (∇ᵢRicⱼₗ + ∇ⱼRicᵢₗ - ∇ₗRicᵢⱼ)`.
* Hence `dt Ricⱼₖ = Δ Ricⱼₖ - Pⁱˡ ∇ᵢ∇ⱼRicₖₗ - Pⁱˡ ∇ᵢ∇ₖRicⱼₗ + Hess(S)ⱼₖ`.
* Ricci identity `∇ᵢ∇ⱼT - ∇ⱼ∇ᵢT = -T(R(∂ᵢ,∂ⱼ)·, ·) - T(·, R(∂ᵢ,∂ⱼ)·)` and the contracted second Bianchi
  identity `Pⁱˡ ∇ᵢRicₖₗ = ½ ∂ₖ S` (`contracted_bianchi_abstract`) turn the middle terms into
  `-½ Hess(S) + Rm * Ric - Ric²`.

The private helpers: `rev_dtG` (variation of `Γ`), `rev_palatini` (Palatini, through the matrix
identity `rev_pal_mat`), `rev_ricci_id` (Ricci identity, through `rev_ricci_id_mat`), and the
contractions `rev_T1`, `rev_T4`, `rev_T5`, `rev_T6` of `∇²Ric` with `P`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.BianchiAux
open scoped Matrix

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-! ### Reordering finite sums -/

private theorem rev_rot3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

private theorem rev_rev3 {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := rev_rot3 f
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-! ### Time derivatives of the metric quantities -/

private theorem rev_dP (δ : Derivation ℝ R R) (g P : Fin n → Fin n → R)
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

private theorem rev_dtK (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f)) (g Rc : Fin n → Fin n → R)
    (hRc : ∀ i j, Rc i j = Rc j i)
    (hflow : ∀ i j, dt (g i j) = -(Rc i j + Rc j i)) (i j l : Fin n) :
    dt (chrisK (fun i => ⇑(d i)) g i j l) = -(d i (Rc j l) + d j (Rc i l) - d l (Rc i j)) := by
  simp only [chrisK, Derivation.map_smul, map_add, map_sub, hdt, hflow, map_neg]
  rw [hRc l j, hRc l i, hRc j i]
  module

private theorem rev_dtP (dt : Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (Rc : Fin n → Fin n → R) (hRc : ∀ i j, Rc i j = Rc j i)
    (hflow : ∀ i j, dt (g i j) = -(Rc i j + Rc j i)) (k l : Fin n) :
    dt (P k l) = 2 * ∑ a, ∑ b, P k a * Rc a b * P b l := by
  rw [rev_dP dt g P hgP hPg k l]
  simp only [hflow, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hRc b a]; ring

private theorem rev_dtG_abs (dt : Derivation ℝ R R) (P Rc : Fin n → Fin n → R)
    (K G E : Fin n → Fin n → Fin n → R)
    (hGdef : ∀ k i j, G k i j = ∑ l, P k l * K i j l)
    (hdtK : ∀ i j l, dt (K i j l) = -E i j l)
    (hdtP : ∀ k l, dt (P k l) = 2 * ∑ a, ∑ b, P k a * Rc a b * P b l) (k i j : Fin n) :
    dt (G k i j) = -∑ l, P k l * E i j l + 2 * ∑ a, ∑ b, P k a * Rc a b * G b i j := by
  have e : ∑ l, K i j l * (2 * ∑ a, ∑ b, P k a * Rc a b * P b l) =
      2 * ∑ a, ∑ b, P k a * Rc a b * G b i j := by
    simp only [hGdef, Finset.mul_sum]
    conv_rhs => rw [rev_rot3]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hGdef k i j, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, hdtK, hdtP, Finset.sum_add_distrib, e]
  simp only [mul_neg, Finset.sum_neg_distrib]

/-! ### `P` is parallel -/

private theorem rev_hdP (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (m i j : Fin n) :
    d m (P i j) = -(∑ a, christ (fun i => ⇑(d i)) g P i m a * P a j
      + ∑ a, P i a * christ (fun i => ⇑(d i)) g P j m a) := by
  have := congrFun (congrFun (nablaP d g P hg hP hgP hPg m) i) j
  simp only [bdM_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, bAM] at this
  exact this

/-! ### Contractions with the parallel `P` -/

private theorem rev_contr2 (d : Fin n → Derivation ℝ R R) (P : Fin n → Fin n → R)
    (G : Fin n → Fin n → Fin n → R)
    (hdP : ∀ m i j, d m (P i j) = -(∑ a, G i m a * P a j + ∑ a, P i a * G j m a))
    (T : Fin n → Fin n → R) (a : Fin n) :
    ∑ i, ∑ l, P i l * (d a (T i l) - ∑ m, (G m a i * T m l + G m a l * T i m)) =
      d a (∑ i, ∑ l, P i l * T i l) := by
  have e1 : ∑ i, ∑ l, T i l * ∑ m, G i a m * P m l =
      ∑ i, ∑ l, P i l * ∑ m, G m a i * T m l := by
    simp only [Finset.mul_sum]
    rw [rev_rev3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  have e2 : ∑ i, ∑ l, T i l * ∑ m, P i m * G l a m =
      ∑ i, ∑ l, P i l * ∑ m, G m a l * T i m := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, hdP]
  simp only [mul_sub, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum] at e1 e2 ⊢
  linear_combination e1 + e2

private theorem rev_contr3 (d : Fin n → Derivation ℝ R R) (P : Fin n → Fin n → R)
    (G : Fin n → Fin n → Fin n → R)
    (hdP : ∀ m i j, d m (P i j) = -(∑ a, G i m a * P a j + ∑ a, P i a * G j m a))
    (Z : Fin n → Fin n → Fin n → R) (a b : Fin n) :
    ∑ i, ∑ l, P i l * (d a (Z b i l)
        - ∑ m, (G m a b * Z m i l + G m a i * Z b m l + G m a l * Z b i m)) =
      d a (∑ i, ∑ l, P i l * Z b i l) - ∑ m, G m a b * ∑ i, ∑ l, P i l * Z m i l := by
  have e0 : ∑ i, ∑ l, P i l * ∑ m, G m a b * Z m i l =
      ∑ m, G m a b * ∑ i, ∑ l, P i l * Z m i l := by
    simp only [Finset.mul_sum]
    rw [rev_rot3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  have e1 : ∑ i, ∑ l, Z b i l * ∑ m, G i a m * P m l =
      ∑ i, ∑ l, P i l * ∑ m, G m a i * Z b m l := by
    simp only [Finset.mul_sum]
    rw [rev_rev3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  have e2 : ∑ i, ∑ l, Z b i l * ∑ m, P i m * G l a m =
      ∑ i, ∑ l, P i l * ∑ m, G m a l * Z b i m := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, hdP]
  simp only [mul_sub, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum] at e0 e1 e2 ⊢
  linear_combination -e0 + e1 + e2

/-! ### Matrix forms of the covariant derivatives -/

private theorem rev_cov2_mat (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (T : Fin n → Fin n → R) (c : Fin n) :
    Matrix.of (cov2 (fun k => ⇑(d k)) g P T c) =
      bdM (d c) (Matrix.of T) - (bAM d g P c)ᵀ * Matrix.of T - Matrix.of T * bAM d g P c := by
  ext i j
  simp only [Matrix.of_apply, cov2, Matrix.sub_apply, bdM_apply, Matrix.mul_apply,
    Matrix.transpose_apply, bAM, Finset.sum_add_distrib]
  have e : ∑ m, T i m * christ (fun k => ⇑(d k)) g P m c j =
      ∑ m, christ (fun k => ⇑(d k)) g P m c j * T i m :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [e]; ring

private theorem rev_cov3_entry (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (X : Fin n → Fin n → Fin n → R) (a b i j : Fin n) :
    (bdM (d a) (Matrix.of (X b)) - (bAM d g P a)ᵀ * Matrix.of (X b)
        - Matrix.of (X b) * bAM d g P a) i j =
      cov3 (fun k => ⇑(d k)) g P X a b i j + ∑ m, christ (fun k => ⇑(d k)) g P m a b * X m i j := by
  simp only [Matrix.sub_apply, bdM_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, bAM, cov3, Finset.sum_add_distrib]
  have e : ∑ m, X b i m * christ (fun k => ⇑(d k)) g P m a j =
      ∑ m, christ (fun k => ⇑(d k)) g P m a j * X b i m :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [e]; ring

private theorem rev_Z_entry (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (Y : Fin n → Fin n → Fin n → R) (i j k l : Fin n) :
    (bdM (d i) (Matrix.of fun l m => Y j m l) - (bAM d g P i)ᵀ * Matrix.of (fun l m => Y j m l)
        - Matrix.of (fun l m => Y j m l) * bAM d g P i) l k =
      cov3 (fun k => ⇑(d k)) g P Y i j k l + ∑ m, christ (fun k => ⇑(d k)) g P m i j * Y m k l := by
  simp only [Matrix.sub_apply, bdM_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, bAM, cov3, Finset.sum_add_distrib]
  have e : ∑ m, Y j m l * christ (fun k => ⇑(d k)) g P m i k =
      ∑ m, christ (fun k => ⇑(d k)) g P m i k * Y j m l :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [e]; ring

/-! ### The Ricci identity -/

private theorem rev_ricci_id_mat (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : Fin n → Matrix (Fin n) (Fin n) R) (T : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    (bdM (d a) (bdM (d b) T - (A b)ᵀ * T - T * A b) - (A a)ᵀ * (bdM (d b) T - (A b)ᵀ * T - T * A b)
        - (bdM (d b) T - (A b)ᵀ * T - T * A b) * A a)
      - (bdM (d b) (bdM (d a) T - (A a)ᵀ * T - T * A a)
        - (A b)ᵀ * (bdM (d a) T - (A a)ᵀ * T - T * A a)
        - (bdM (d a) T - (A a)ᵀ * T - T * A a) * A b)
      = -((bFM d A a b)ᵀ * T + T * bFM d A a b) := by
  simp only [bFM, bdM_sub, bdM_mul, bdM_transpose, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul]
  rw [bdM_comm d hd a b T]
  noncomm_ring

private theorem rev_ricci_id (d : Fin n → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (T : Fin n → Fin n → R) (a b i j : Fin n) :
    cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) a b i j
      - cov3 (fun k => ⇑(d k)) g P (cov2 (fun k => ⇑(d k)) g P T) b a i j =
    -(∑ m, (∑ p, P m p * riemLow (fun k => ⇑(d k)) g P a b i p) * T m j
      + ∑ m, T i m * ∑ p, P m p * riemLow (fun k => ⇑(d k)) g P a b j p) := by
  have hM := rev_ricci_id_mat d hd (bAM d g P) (Matrix.of T) a b
  rw [← rev_cov2_mat d g P T a, ← rev_cov2_mat d g P T b, F_eq d g P hg hP hgP hPg] at hM
  have h := congrFun (congrFun hM i) j
  rw [Matrix.sub_apply, rev_cov3_entry, rev_cov3_entry] at h
  have hs : ∑ m, christ (fun k => ⇑(d k)) g P m b a * cov2 (fun k => ⇑(d k)) g P T m i j =
      ∑ m, christ (fun k => ⇑(d k)) g P m a b * cov2 (fun k => ⇑(d k)) g P T m i j := by
    simp only [BianchiAux.christ_symm d g P hg _ b a]
  rw [hs] at h
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, bLM] at h
  linear_combination h

/-! ### Palatini -/

private theorem rev_pal_mat (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (A : Fin n → Matrix (Fin n) (Fin n) R) (Pm : Matrix (Fin n) (Fin n) R)
    (hPd : ∀ a, bdM (d a) Pm = -(A a * Pm + Pm * (A a)ᵀ))
    (Yt : Fin n → Matrix (Fin n) (Fin n) R) (hA : ∀ b, bdM dt (A b) = Pm * Yt b) (i j : Fin n) :
    bdM dt (bFM d A i j) = Pm * ((bdM (d i) (Yt j) - (A i)ᵀ * Yt j - Yt j * A i)
      - (bdM (d j) (Yt i) - (A j)ᵀ * Yt i - Yt i * A j)) := by
  have hc : ∀ b (M : Matrix (Fin n) (Fin n) R), bdM dt (bdM (d b) M) = bdM (d b) (bdM dt M) := by
    intro b M; ext p q; simp only [bdM_apply, hdt]
  simp only [bFM, bdM_add, bdM_sub, bdM_mul, hc, hA, hPd]
  noncomm_ring

private theorem rev_palatini (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (Y : Fin n → Fin n → Fin n → R)
    (hY : ∀ q b m, dt (christ (fun k => ⇑(d k)) g P q b m) = ∑ l, P q l * Y b m l)
    (j k : Fin n) :
    dt (ricci (fun k => ⇑(d k)) g P j k) =
      ∑ i, ∑ l, P i l * (cov3 (fun k => ⇑(d k)) g P Y i j k l
        - cov3 (fun k => ⇑(d k)) g P Y j i k l) := by
  have hA : ∀ b, bdM dt (bAM d g P b) = Matrix.of P * Matrix.of (fun l m => Y b m l) := by
    intro b; ext q m
    simp only [bdM_apply, bAM, Matrix.of_apply, Matrix.mul_apply, hY]
  have hM := rev_pal_mat d dt hdt (bAM d g P) (Matrix.of P) (nablaP d g P hg hP hgP hPg) _ hA
  rw [ricci_eq_F d g P hg hP hgP hPg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (hM i j) i) k
  rw [bdM_apply] at h
  rw [h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, Matrix.sub_apply, rev_Z_entry, rev_Z_entry]
  have hs : ∑ m, christ (fun k => ⇑(d k)) g P m j i * Y m k l =
      ∑ m, christ (fun k => ⇑(d k)) g P m i j * Y m k l := by
    simp only [BianchiAux.christ_symm d g P hg _ j i]
  rw [hs]; ring

/-! ### Symmetries and index permutations of covariant derivatives -/

private theorem rev_swap22 {M : Type*} [AddCommMonoid M]
    (f : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ a, ∑ c, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun a _ => by
          calc ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ b, ∑ e, f a b c e := Finset.sum_comm
            _ = ∑ c, ∑ e, ∑ b, f a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

private theorem rev_cov2_symm (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (T : Fin n → Fin n → R) (hT : ∀ i j, T i j = T j i) (a i j : Fin n) :
    cov2 (fun k => ⇑(d k)) g P T a i j = cov2 (fun k => ⇑(d k)) g P T a j i := by
  simp only [cov2]
  rw [hT i j]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hT m j, hT i m]; ring

private theorem rev_cov3_symm (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (X : Fin n → Fin n → Fin n → R) (hX : ∀ b i j, X b i j = X b j i) (a b i j : Fin n) :
    cov3 (fun k => ⇑(d k)) g P X a b i j = cov3 (fun k => ⇑(d k)) g P X a b j i := by
  simp only [cov3]
  rw [hX b i j]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hX m i j, hX b m j, hX b i m]; ring

private theorem rev_cov3_swap12 (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (X : Fin n → Fin n → Fin n → R) (a b i l : Fin n) :
    cov3 (fun k => ⇑(d k)) g P (fun b i l => X i b l) a b i l =
      cov3 (fun k => ⇑(d k)) g P X a i b l := by
  simp only [cov3]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private theorem rev_cov3_Y (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (X : Fin n → Fin n → Fin n → R) (a b m l : Fin n) :
    cov3 (fun k => ⇑(d k)) g P (fun b m l => -(X b m l + X m b l - X l b m)) a b m l =
      -(cov3 (fun k => ⇑(d k)) g P X a b m l + cov3 (fun k => ⇑(d k)) g P X a m b l
        - cov3 (fun k => ⇑(d k)) g P X a l b m) := by
  simp only [cov3, map_neg, map_add, map_sub, mul_neg, mul_add, mul_sub, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ### The variation of the Christoffel symbols -/

private theorem rev_Y_eq (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (Rc : Fin n → Fin n → R) (hRc : ∀ i j, Rc i j = Rc j i)
    (b m l : Fin n) :
    -(cov2 (fun k => ⇑(d k)) g P Rc b m l + cov2 (fun k => ⇑(d k)) g P Rc m b l
        - cov2 (fun k => ⇑(d k)) g P Rc l b m) =
      -(d b (Rc m l) + d m (Rc b l) - d l (Rc b m))
        + 2 * ∑ r, christ (fun k => ⇑(d k)) g P r b m * Rc r l := by
  have h1 : ∑ r, christ (fun k => ⇑(d k)) g P r m b * Rc r l =
      ∑ r, christ (fun k => ⇑(d k)) g P r b m * Rc r l := by
    simp only [BianchiAux.christ_symm d g P hg _ m b]
  have h2 : ∑ r, christ (fun k => ⇑(d k)) g P r b l * Rc m r =
      ∑ r, christ (fun k => ⇑(d k)) g P r l b * Rc r m := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [BianchiAux.christ_symm d g P hg _ b l, hRc m r]
  have h3 : ∑ r, christ (fun k => ⇑(d k)) g P r m l * Rc b r =
      ∑ r, christ (fun k => ⇑(d k)) g P r l m * Rc b r := by
    simp only [BianchiAux.christ_symm d g P hg _ m l]
  simp only [cov2, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

private theorem rev_dtG (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (hflow : ∀ i j, dt (g i j) =
      -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i)) (q b m : Fin n) :
    dt (christ (fun k => ⇑(d k)) g P q b m) = ∑ l, P q l *
      -(cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) b m l
        + cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) m b l
        - cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) l b m) := by
  have hRc := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hdtK := rev_dtK d dt hdt g _ hRc hflow
  have hdtP := rev_dtP dt g P hgP hPg _ hRc hflow
  rw [rev_dtG_abs dt P (ricci (fun k => ⇑(d k)) g P) (chrisK (fun k => ⇑(d k)) g)
    (christ (fun k => ⇑(d k)) g P)
    (fun i j l => d i (ricci (fun k => ⇑(d k)) g P j l) + d j (ricci (fun k => ⇑(d k)) g P i l)
        - d l (ricci (fun k => ⇑(d k)) g P i j)) (fun _ _ _ => rfl) hdtK hdtP]
  simp only [rev_Y_eq d g P hg _ hRc]
  have e : ∑ a, ∑ c, P q a * ricci (fun k => ⇑(d k)) g P a c * christ (fun k => ⇑(d k)) g P c b m
      = ∑ l, P q l * ∑ r, christ (fun k => ⇑(d k)) g P r b m * ricci (fun k => ⇑(d k)) g P r l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hRc l r]; ring
  rw [e, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ### Contractions -/

omit [Algebra ℝ R] in
private theorem rev_rm (P Rc : Fin n → Fin n → R) (hRc : ∀ i j, Rc i j = Rc j i)
    (Rm : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) :
    ∑ i, ∑ l, P i l * ∑ m, (∑ p, P m p * Rm i j k p) * Rc m l = rmOf P Rm Rc j k := by
  simp only [rmOf, upOf, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [rev_rot3]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [hRc m l]; ring

omit [Algebra ℝ R] in
private theorem rev_r2 (P Rc : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i)
    (hRc : ∀ i j, Rc i j = Rc j i) (Rm : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n)
    (hRm : ∀ p, ∑ i, ∑ l, P i l * Rm i j l p = -Rc j p) :
    ∑ i, ∑ l, P i l * ∑ m, Rc k m * ∑ p, P m p * Rm i j l p = -mulOf P Rc Rc j k := by
  have e : ∑ i, ∑ l, P i l * ∑ m, Rc k m * ∑ p, P m p * Rm i j l p =
      ∑ m, ∑ p, Rc k m * P m p * ∑ i, ∑ l, P i l * Rm i j l p := by
    simp only [Finset.mul_sum]
    rw [rev_swap22]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  simp only [hRm, mulOf]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hP m p, hRc k m]; ring

/-! ### The contracted second covariant derivatives of `Ric` -/

private theorem rev_contr2' (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hdP : ∀ m i j, d m (P i j) = -(∑ a, christ (fun k => ⇑(d k)) g P i m a * P a j
      + ∑ a, P i a * christ (fun k => ⇑(d k)) g P j m a))
    (T : Fin n → Fin n → R) (a : Fin n) :
    ∑ i, ∑ l, P i l * cov2 (fun k => ⇑(d k)) g P T a i l = d a (∑ i, ∑ l, P i l * T i l) :=
  rev_contr2 d P _ hdP T a

private theorem rev_contr3' (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hdP : ∀ m i j, d m (P i j) = -(∑ a, christ (fun k => ⇑(d k)) g P i m a * P a j
      + ∑ a, P i a * christ (fun k => ⇑(d k)) g P j m a))
    (Z : Fin n → Fin n → Fin n → R) (a b : Fin n) :
    ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P Z a b i l =
      d a (∑ i, ∑ l, P i l * Z b i l)
        - ∑ m, christ (fun k => ⇑(d k)) g P m a b * ∑ i, ∑ l, P i l * Z m i l :=
  rev_contr3 d P _ hdP Z a b

/-- `Pⁱˡ ∇ⱼ∇ₖ Ricᵢₗ = Hess(S)ⱼₖ`. -/
private theorem rev_T5 (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) j k i l =
      d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P) := by
  have hdP := rev_hdP d g P hg hP hgP hPg
  rw [rev_contr3' d g P hdP]
  simp only [rev_contr2' d g P hdP]
  rfl

/-- `Pⁱˡ ∇ⱼ∇ᵢ Ricₖₗ = ½ Hess(S)ⱼₖ` (contracted second Bianchi identity). -/
private theorem rev_T4 (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) j i k l =
      (1 / 2 : ℝ) • (d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P)) := by
  have hdP := rev_hdP d g P hg hP hgP hPg
  have hRc := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hB : ∀ c, ∑ i, ∑ l, P i l * cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i c l
      = (1 / 2 : ℝ) • d c (scal (fun k => ⇑(d k)) g P) := by
    intro c
    rw [← contracted_bianchi_abstract d hd g P hg hP hgP hPg c]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [rev_cov2_symm d g P _ hRc i c l]
    rfl
  have e : ∀ i l, cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) j i k l =
      cov3 (fun k => ⇑(d k)) g P
        (fun b i l => cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i b l) j k i l :=
    fun i l => (rev_cov3_swap12 d g P _ j k i l).symm
  simp only [e]
  rw [rev_contr3' d g P hdP]
  simp only [hB, Derivation.map_smul, mul_smul_comm, ← Finset.smul_sum, smul_sub]

/-- The same contraction, with the last two indices exchanged. -/
private theorem rev_T6 (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) j l i k =
      ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) j i k l := by
  have hRc := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hX := rev_cov2_symm d g P _ hRc
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hP y x, rev_cov3_symm d g P _ hX j x y k]

/-- `Pⁱˡ ∇ᵢ∇ⱼ Ricₖₗ = ½ Hess(S)ⱼₖ - (Rm * Ric)ⱼₖ + (Ric²)ⱼₖ` (Ricci identity). -/
private theorem rev_T1 (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (j k : Fin n) :
    ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) i j k l =
      (1 / 2 : ℝ) • (d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P))
      - rmRic (fun k => ⇑(d k)) g P j k + ric2 (fun k => ⇑(d k)) g P j k := by
  have hRc := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hRm : ∀ p, ∑ i, ∑ l, P i l * riemLow (fun k => ⇑(d k)) g P i j l p
      = -ricci (fun k => ⇑(d k)) g P j p := by
    intro p
    simp only [ricci, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have := congrFun (congrFun (L_skew d hd g P hg hP i j) p) l
    simp only [Matrix.transpose_apply, Matrix.neg_apply, bLM, Matrix.of_apply] at this
    rw [this]; ring
  have e : ∀ i l, cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) i j k l =
      cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) j i k l
      - (∑ m, (∑ p, P m p * riemLow (fun k => ⇑(d k)) g P i j k p)
            * ricci (fun k => ⇑(d k)) g P m l
        + ∑ m, ricci (fun k => ⇑(d k)) g P k m
            * ∑ p, P m p * riemLow (fun k => ⇑(d k)) g P i j l p) := by
    intro i l
    linear_combination rev_ricci_id d hd g P hg hP hgP hPg (ricci (fun k => ⇑(d k)) g P) i j k l
  simp only [e, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [rev_T4 d hd g P hg hP hgP hPg j k,
    rev_rm P (ricci (fun k => ⇑(d k)) g P) hRc (riemLow (fun k => ⇑(d k)) g P) j k,
    rev_r2 P (ricci (fun k => ⇑(d k)) g P) hP hRc (riemLow (fun k => ⇑(d k)) g P) j k hRm]
  simp only [rmRic, ric2]
  ring

/-- The evolution of the Ricci tensor under the Ricci flow. -/
theorem ricci_evolution_abstract (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (hflow : ∀ i j, dt (g i j) =
      -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i))
    (j k : Fin n) :
    dt (ricci (fun k => ⇑(d k)) g P j k) =
      lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) j k
        + rmRic (fun k => ⇑(d k)) g P j k + rmRic (fun k => ⇑(d k)) g P k j
        - 2 * ric2 (fun k => ⇑(d k)) g P j k := by
  have hRc := ricci_symm_abstract d hd g P hg hP hgP hPg
  rw [rev_palatini d dt hdt g P hg hP hgP hPg _ (rev_dtG d dt hd hdt g P hg hP hgP hPg hflow) j k]
  simp only [rev_cov3_Y, mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have F1 := rev_T1 d hd g P hg hP hgP hPg j k
  have F2 := rev_T1 d hd g P hg hP hgP hPg k j
  have F5 := rev_T5 d g P hg hP hgP hPg j k
  have F6 := rev_T6 d hd g P hg hP hgP hPg j k
  have F3 : ∑ i, ∑ l, P i l * cov3 (fun k => ⇑(d k)) g P
        (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P)) i l j k =
      lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) j k := rfl
  have FH : d k (d j (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r k j * d r (scal (fun k => ⇑(d k)) g P) =
      d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P) := by
    rw [hd k j]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [BianchiAux.christ_symm d g P hg r k j]
  rw [FH] at F2
  have Fr : ric2 (fun k => ⇑(d k)) g P k j = ric2 (fun k => ⇑(d k)) g P j k := by
    simp only [ric2, mulOf]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hRc k y, hP y x, hRc x j]; ring
  have Fhalf : (1 / 2 : ℝ) • (d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P))
      + (1 / 2 : ℝ) • (d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P)) =
      d j (d k (scal (fun k => ⇑(d k)) g P))
        - ∑ r, christ (fun k => ⇑(d k)) g P r j k * d r (scal (fun k => ⇑(d k)) g P) := by
    rw [← add_smul]; norm_num
  linear_combination -F1 - F2 + F3 + F5 - F6 - Fr - Fhalf

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
