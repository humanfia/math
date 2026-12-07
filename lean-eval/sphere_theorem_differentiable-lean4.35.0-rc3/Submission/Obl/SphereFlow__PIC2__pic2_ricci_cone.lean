import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.pic2_ricci_cone`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__pic2_ricci_cone`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__pic2_ricci_cone/`
belong to this obligation.

The definitions below unfold (by `δ`/`β` only) to the objects of the frozen statement, so the
final theorem is closed by `exact`.

* `coneD n p` is `D_p`: PIC2 tensors `S` with `p · scal S / n · |v|² ≤ Ric(S)(v, v)`.
* Closed: an intersection of sets `{S | f S = g S}` and `{S | f S ≤ g S}` with `f`, `g`
  continuous (finite sums of coordinates).
* Convex cone: the algebraic identities, the PIC2 test, `scal` and `Ric(·)(v, v)` are linear in
  `S`, and all constraints are of the form `0 ≤ linear` or `linear ≤ linear`.
* `round`: algebraic; on an orthonormal frame its test is `1 + a² + b² + a²b² ≥ 0`;
  `Ric(round) = (n - 1) id`, `scal(round) = n (n - 1)`, and `p ≤ 1`.
-/

namespace Submission.Obl.SphereFlow__PIC2__pic2_ricci_cone

open scoped BigOperators

/-- Four-index tensors on `ℝⁿ`. -/
abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- The quadrilinear form `R(u, v, w, z)` of a tensor. -/
noncomputable def fourForm {n : ℕ} (R : Tensor n) (u v w z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * w k * z l

/-- The algebraic curvature identities: antisymmetry, pair symmetry, first Bianchi. -/
def IsAlg {n : ℕ} (R : Tensor n) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧
    ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

/-- Orthonormality of a 4-frame. -/
def IsOrthoFrame {n : ℕ} (e : Fin 4 → Fin n → ℝ) : Prop :=
  ∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0

/-- The PIC2 test expression. -/
noncomputable def picTest {n : ℕ} (R : Tensor n) (e : Fin 4 → Fin n → ℝ) (a b : ℝ) : ℝ :=
  fourForm R (e 0) (e 2) (e 0) (e 2) + a ^ 2 * fourForm R (e 0) (e 3) (e 0) (e 3) +
    b ^ 2 * fourForm R (e 1) (e 2) (e 1) (e 2) +
    a ^ 2 * b ^ 2 * fourForm R (e 1) (e 3) (e 1) (e 3) -
    2 * a * b * fourForm R (e 0) (e 1) (e 2) (e 3)

/-- Scalar curvature. -/
noncomputable def scalT {n : ℕ} (R : Tensor n) : ℝ := ∑ i, ∑ j, R i j i j

/-- The Ricci quadratic form `Ric(R)(v, v)`. -/
noncomputable def ricQuad {n : ℕ} (R : Tensor n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (∑ k, R i k j k) * v i * v j

/-- The curvature tensor of the round sphere. -/
noncomputable def roundT (n : ℕ) : Tensor n := fun i j k l =>
  (if i = k then 1 else 0) * (if j = l then 1 else 0) -
    (if i = l then 1 else 0) * (if j = k then 1 else 0)

/-- The cone `D_p` of PIC2 tensors with `Ric ≥ p · scal / n`. -/
def coneD (n : ℕ) (p : ℝ) : Set (Tensor n) :=
  {S | (IsAlg S ∧ ∀ e : Fin 4 → Fin n → ℝ, IsOrthoFrame e → ∀ a b : ℝ,
      a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ picTest S e a b) ∧
    ∀ v : Fin n → ℝ, p * scalT S / (n : ℝ) * (∑ i, v i * v i) ≤ ricQuad S v}

/-! ### Closedness -/

lemma isClosed_coneD (n : ℕ) (p : ℝ) : IsClosed (coneD n p) := by
  simp only [coneD, IsAlg, IsOrthoFrame, picTest, fourForm, scalT, ricQuad, Set.ofPred_and,
    Set.ofPred_forall]
  repeat' first
    | refine IsClosed.inter ?_ ?_
    | refine isClosed_iInter fun _ => ?_
    | refine isClosed_eq ?_ ?_
    | refine isClosed_le ?_ ?_
  all_goals fun_prop

/-! ### Linearity -/

lemma isAlg_comb {n : ℕ} {S T : Tensor n} (hS : IsAlg S) (hT : IsAlg T) (x y : ℝ) :
    IsAlg (x • S + y • T) := by
  obtain ⟨hS1, hS2, hS3⟩ := hS
  obtain ⟨hT1, hT2, hT3⟩ := hT
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination x * hS1 i j k l + y * hT1 i j k l
  · linear_combination x * hS2 i j k l + y * hT2 i j k l
  · linear_combination x * hS3 i j k l + y * hT3 i j k l

lemma fourForm_comb {n : ℕ} (S T : Tensor n) (x y : ℝ) (u v w z : Fin n → ℝ) :
    fourForm (x • S + y • T) u v w z = x * fourForm S u v w z + y * fourForm T u v w z := by
  unfold fourForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma picTest_comb {n : ℕ} (S T : Tensor n) (x y : ℝ) (e : Fin 4 → Fin n → ℝ) (a b : ℝ) :
    picTest (x • S + y • T) e a b = x * picTest S e a b + y * picTest T e a b := by
  simp only [picTest, fourForm_comb]
  ring

lemma scalT_comb {n : ℕ} (S T : Tensor n) (x y : ℝ) :
    scalT (x • S + y • T) = x * scalT S + y * scalT T := by
  unfold scalT
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma ricQuad_comb {n : ℕ} (S T : Tensor n) (x y : ℝ) (v : Fin n → ℝ) :
    ricQuad (x • S + y • T) v = x * ricQuad S v + y * ricQuad T v := by
  unfold ricQuad
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∑ k, (x • S + y • T) i k j k = x * ∑ k, S i k j k + y * ∑ k, T i k j k := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [h]
  ring

/-- `D_p` is a convex cone. -/
lemma comb_mem_coneD {n : ℕ} {p : ℝ} {S T : Tensor n} (hS : S ∈ coneD n p)
    (hT : T ∈ coneD n p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x • S + y • T ∈ coneD n p := by
  simp only [coneD, Set.mem_ofPred_eq] at hS hT ⊢
  obtain ⟨⟨hSa, hSt⟩, hSr⟩ := hS
  obtain ⟨⟨hTa, hTt⟩, hTr⟩ := hT
  refine ⟨⟨isAlg_comb hSa hTa x y, fun e he a b ha hb => ?_⟩, fun v => ?_⟩
  · rw [picTest_comb]
    exact add_nonneg (mul_nonneg hx (hSt e he a b ha hb)) (mul_nonneg hy (hTt e he a b ha hb))
  · rw [ricQuad_comb, scalT_comb]
    have h : p * (x * scalT S + y * scalT T) / (n : ℝ) * (∑ i, v i * v i) =
        x * (p * scalT S / (n : ℝ) * (∑ i, v i * v i)) +
          y * (p * scalT T / (n : ℝ) * (∑ i, v i * v i)) := by ring
    rw [h]
    exact add_le_add (mul_le_mul_of_nonneg_left (hSr v) hx)
      (mul_le_mul_of_nonneg_left (hTr v) hy)

/-! ### The round tensor -/

lemma isAlg_roundT (n : ℕ) : IsAlg (roundT n) := by
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
  · simp only [roundT]
    ring
  · simp only [roundT, eq_comm]
    ring
  · simp only [roundT, eq_comm]
    ring

lemma fourForm_roundT {n : ℕ} (u v w z : Fin n → ℝ) :
    fourForm (roundT n) u v w z =
      (∑ i, u i * w i) * (∑ i, v i * z i) - (∑ i, u i * z i) * (∑ i, v i * w i) := by
  simp only [fourForm, roundT, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1 <;>
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma picTest_roundT {n : ℕ} {e : Fin 4 → Fin n → ℝ} (he : IsOrthoFrame e) (a b : ℝ) :
    picTest (roundT n) e a b = 1 + a ^ 2 + b ^ 2 + a ^ 2 * b ^ 2 := by
  have he' : ∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0 := he
  simp only [picTest, fourForm_roundT, he']
  norm_num

lemma ric_roundT {n : ℕ} (i j : Fin n) :
    ∑ k, roundT n i k j k = ((n : ℝ) - 1) * (if i = j then 1 else 0) := by
  simp only [roundT, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  ring

lemma scalT_roundT (n : ℕ) : scalT (roundT n) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h : ∀ i : Fin n, ∑ j, roundT n i j i j = (n : ℝ) - 1 := by
    intro i
    rw [ric_roundT i i]
    simp
  simp only [scalT, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma ricQuad_roundT {n : ℕ} (v : Fin n → ℝ) :
    ricQuad (roundT n) v = ((n : ℝ) - 1) * ∑ i, v i * v i := by
  simp only [ricQuad, ric_roundT, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The round tensor lies in `D_p` for `p ≤ 1`. -/
lemma roundT_mem_coneD {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : p ≤ 1) : roundT n ∈ coneD n p := by
  simp only [coneD, Set.mem_ofPred_eq]
  refine ⟨⟨isAlg_roundT n, fun e he a b _ _ => ?_⟩, fun v => ?_⟩
  · rw [picTest_roundT he]
    positivity
  · rw [scalT_roundT, ricQuad_roundT]
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by linarith
      exact ne_of_gt this
    have hv : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hpn : p * ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) = p * ((n : ℝ) - 1) := by
      rw [div_eq_iff hn0]
      ring
    rw [hpn]
    have h1 : 0 ≤ ((n : ℝ) - 1) * ∑ i, v i * v i := mul_nonneg (by linarith) hv
    calc p * ((n : ℝ) - 1) * ∑ i, v i * v i = p * (((n : ℝ) - 1) * ∑ i, v i * v i) := by ring
      _ ≤ 1 * (((n : ℝ) - 1) * ∑ i, v i * v i) := mul_le_mul_of_nonneg_right hp h1
      _ = ((n : ℝ) - 1) * ∑ i, v i * v i := one_mul _

end Submission.Obl.SphereFlow__PIC2__pic2_ricci_cone

open Submission.Obl.SphereFlow__PIC2__pic2_ricci_cone in
theorem Submission.SphereFlow.PIC2.pic2_ricci_cone : ∀ n : ℕ, 4 ≤ n → (fun (alg : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (round : (Fin n → Fin n → Fin n → Fin n → ℝ)) => (fun (ric : (Fin n → Fin n → Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) => (fun (scal : (Fin n → Fin n → Fin n → Fin n → ℝ) → ℝ) => (fun (pic : (Fin n → Fin n → Fin n → Fin n → ℝ) → Prop) => (fun (base : ℝ → Set (Fin n → Fin n → Fin n → Fin n → ℝ)) => ∀ p : ℝ, p ≤ 1 → IsClosed (base p) ∧ (∀ S ∈ base p, ∀ T ∈ base p, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x • S + y • T ∈ base p) ∧ round ∈ base p) (fun p => {S | pic S ∧ (∀ v : Fin n → ℝ, p * scal S / (n : ℝ) * (∑ i, v i * v i) ≤ ∑ i, ∑ j, ric S i j * v i * v j)})) (fun R => alg R ∧ ∀ e : Fin 4 → Fin n → ℝ, (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l))) (fun R => ∑ i, ∑ j, R i j i j)) (fun R i j => ∑ k, R i k j k)) (fun i j k l => (if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (fun R => (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = R k l i j) ∧ ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) := by
  intro n hn p hp
  exact ⟨isClosed_coneD n p, fun S hS T hT x y hx hy => comb_mem_coneD hS hT hx hy,
    roundT_mem_coneD hn hp⟩
