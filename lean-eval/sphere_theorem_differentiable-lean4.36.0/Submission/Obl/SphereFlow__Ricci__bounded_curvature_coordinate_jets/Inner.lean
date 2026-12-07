import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.CovBasic

/-!
# Evolution of the squared norm of a tensor

For a tensor `S`, `∂ₜ |S|² - Δ |S|² = 2 ⟪S, (∂ₜ - Δ) S⟫ - 2 |∇S|² + (∂ₜ P)-terms`.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

namespace RFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (D : RFData R n)

/-! ### Helper lemmas -/

private theorem in_leib (δ : Derivation ℝ R R) (x y : R) : δ (x * y) = δ x * y + x * δ y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private theorem in_cv_cons {k : ℕ} (S : Ten R n k) (v : Fin n) (J : Fin k → Fin n) :
    D.cv S (Fin.cons v J) =
      D.d v (S J) - ∑ l, ∑ p, D.Γ p v (J l) * S (Function.update J l p) := by
  simp only [RFData.cv, cov, RFData.D', Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]

private theorem in_rot3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

private theorem in_swap22 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => in_rot3 _
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := in_rot3 _

/-- Leibniz rule for finite products. -/
private theorem in_deriv_prod (δ : Derivation ℝ R R) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * δ (f i) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, in_leib, ih, Finset.sum_insert ha, Finset.erase_insert ha]
  have h : ∀ i ∈ s, (∏ j ∈ (insert a s).erase i, f j) * δ (f i) =
      f a * ((∏ j ∈ s.erase i, f j) * δ (f i)) := by
    intro i hi
    have hai : a ≠ i := fun h => ha (by rw [h]; exact hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  ring

private theorem in_prod_upd_left {k : ℕ} (I J : Fin k → Fin n) (l : Fin k) (x : Fin n) :
    ∏ l', D.P (Function.update I l x l') (J l') =
      D.P x (J l) * ∏ l' ∈ univ.erase l, D.P (I l') (J l') := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l' hl' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]

private theorem in_prod_upd_right {k : ℕ} (I J : Fin k → Fin n) (l : Fin k) (x : Fin n) :
    ∏ l', D.P (I l') (Function.update J l x l') =
      D.P (I l) x * ∏ l' ∈ univ.erase l, D.P (I l') (J l') := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l' hl' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]

/-- The derivative of the coefficient `∏ₗ P^{IₗJₗ}` of the inner product. -/
private theorem in_d_prodP {k : ℕ} (a : Fin n) (I J : Fin k → Fin n) :
    D.d a (∏ l, D.P (I l) (J l)) =
      -(∑ l, ∑ x, D.Γ (I l) a x * ∏ l', D.P (Function.update I l x l') (J l')
        + ∑ l, ∑ x, D.Γ (J l) a x * ∏ l', D.P (I l') (Function.update J l x l')) := by
  rw [in_deriv_prod]
  simp only [in_prod_upd_left, in_prod_upd_right]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [D.dP, mul_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Changing one slot of the summation index is an involution. -/
private theorem in_slot_swap {k : ℕ} {M : Type*} [AddCommMonoid M] (l : Fin k)
    (G : (Fin k → Fin n) → Fin n → M) :
    ∑ I : Fin k → Fin n, ∑ p, G (Function.update I l p) (I l) =
      ∑ I : Fin k → Fin n, ∑ p, G I p := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hinv : Function.Involutive
      (fun x : (Fin k → Fin n) × Fin n => (Function.update x.1 l x.2, x.1 l)) := by
    intro x
    simp
  exact Fintype.sum_bijective _ hinv.bijective _ _ (fun x => rfl)

/-- Moving the connection terms of `∇ₐ S` onto the other factor. -/
private theorem in_slot {k : ℕ} (a : Fin n) (W S : Ten R n k) :
    ∑ I, W I * ∑ l, ∑ p, D.Γ p a (I l) * S (Function.update I l p) =
      ∑ I, (∑ l, ∑ x, D.Γ (I l) a x * W (Function.update I l x)) * S I := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := in_slot_swap l (fun I' x => D.Γ (I' l) a x * W (Function.update I' l x) * S I')
  rw [← h]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  ring

/-- Step 1: `∂ₐ ⟪S, T⟫ = ⟪∇ₐ S, T⟫ + ⟪S, ∇ₐ T⟫`. -/
private theorem in_d_inner {k : ℕ} (S T : Ten R n k) (a : Fin n) :
    D.d a (inner D.P S T) = inner D.P (fun J => D.cv S (Fin.cons a J)) T +
      inner D.P S (fun J => D.cv T (Fin.cons a J)) := by
  have hG1 : ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) *
        (∑ l, ∑ p, D.Γ p a (I l) * S (Function.update I l p)) * T J =
      ∑ I, ∑ J, (∑ l, ∑ x, D.Γ (I l) a x * ∏ l', D.P (Function.update I l x l') (J l')) *
        S I * T J := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have h := D.in_slot a (fun I => (∏ l, D.P (I l) (J l)) * T J) S
    simp only at h
    calc ∑ I, (∏ l, D.P (I l) (J l)) *
          (∑ l, ∑ p, D.Γ p a (I l) * S (Function.update I l p)) * T J
        = ∑ I, (∏ l, D.P (I l) (J l)) * T J *
          (∑ l, ∑ p, D.Γ p a (I l) * S (Function.update I l p)) :=
          Finset.sum_congr rfl fun I _ => by ring
      _ = ∑ I, (∑ l, ∑ x, D.Γ (I l) a x *
          ((∏ l', D.P (Function.update I l x l') (J l')) * T J)) * S I := h
      _ = _ := by
          refine Finset.sum_congr rfl fun I _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
          ring
  have hG2 : ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) * S I *
        (∑ l, ∑ p, D.Γ p a (J l) * T (Function.update J l p)) =
      ∑ I, ∑ J, (∑ l, ∑ x, D.Γ (J l) a x * ∏ l', D.P (I l') (Function.update J l x l')) *
        S I * T J := by
    refine Finset.sum_congr rfl fun I _ => ?_
    have h := D.in_slot a (fun J => (∏ l, D.P (I l) (J l)) * S I) T
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hL : D.d a (inner D.P S T) =
      ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) * D.d a (S I) * T J
      + ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) * S I * D.d a (T J)
      - ∑ I, ∑ J, (∑ l, ∑ x, D.Γ (I l) a x * ∏ l', D.P (Function.update I l x l') (J l')) *
          S I * T J
      - ∑ I, ∑ J, (∑ l, ∑ x, D.Γ (J l) a x * ∏ l', D.P (I l') (Function.update J l x l')) *
          S I * T J := by
    simp only [inner, map_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [in_leib, in_leib, D.in_d_prodP]
    ring
  have hR1 : inner D.P (fun J => D.cv S (Fin.cons a J)) T =
      ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) * D.d a (S I) * T J
      - ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) *
          (∑ l, ∑ p, D.Γ p a (I l) * S (Function.update I l p)) * T J := by
    simp only [inner, D.in_cv_cons]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  have hR2 : inner D.P S (fun J => D.cv T (Fin.cons a J)) =
      ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) * S I * D.d a (T J)
      - ∑ I, ∑ J, (∏ l, D.P (I l) (J l)) * S I *
          (∑ l, ∑ p, D.Γ p a (J l) * T (Function.update J l p)) := by
    simp only [inner, D.in_cv_cons]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  rw [hL, hR1, hR2, hG1, hG2]
  ring

/-! ### Algebraic properties of the inner product -/

private theorem in_inner_symm {k : ℕ} (S T : Ten R n k) : inner D.P S T = inner D.P T S := by
  simp only [inner]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_congr rfl fun l _ => D.hP (J l) (I l)]
  ring

private theorem in_inner_add_left {k : ℕ} (A B T : Ten R n k) :
    inner D.P (fun J => A J + B J) T = inner D.P A T + inner D.P B T := by
  simp only [inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem in_inner_add_right {k : ℕ} (S A B : Ten R n k) :
    inner D.P S (fun J => A J + B J) = inner D.P S A + inner D.P S B := by
  simp only [inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem in_inner_sum_left {k : ℕ} (c : Fin n → R) (X : Fin n → Ten R n k)
    (T : Ten R n k) :
    inner D.P (fun J => ∑ p, c p * X p J) T = ∑ p, c p * inner D.P (X p) T := by
  simp only [inner, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [in_rot3]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun p _ => ?_
  ring

private theorem in_inner_sum_right {k : ℕ} (c : Fin n → R) (S : Ten R n k)
    (X : Fin n → Ten R n k) :
    inner D.P S (fun J => ∑ p, c p * X p J) = ∑ p, c p * inner D.P S (X p) := by
  simp only [inner, Finset.mul_sum]
  conv_rhs => rw [in_rot3]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun p _ => ?_
  ring

private theorem in_inner_sum2_right {k : ℕ} (S : Ten R n k) (c : Fin n → Fin n → R)
    (X : Fin n → Fin n → Ten R n k) :
    inner D.P S (fun J => ∑ a, ∑ b, c a b * X a b J) =
      ∑ a, ∑ b, c a b * inner D.P S (X a b) := by
  simp only [inner, Finset.mul_sum]
  conv_lhs => rw [in_swap22]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  ring

/-- Sums over `Fin (k+1) → Fin n` split along `Fin.cons`. -/
private theorem in_sum_cons {M : Type*} [AddCommMonoid M] {k : ℕ}
    (F : (Fin (k + 1) → Fin n) → M) :
    ∑ I, F I = ∑ i, ∑ I' : Fin k → Fin n, F (Fin.cons i I') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ (fun x => rfl)).symm

/-- The inner product of `(k+1)`-tensors, split along the first index. -/
private theorem in_inner_cons {k : ℕ} (X Y : Ten R n (k + 1)) :
    inner D.P X Y = ∑ i, ∑ j, D.P i j *
      inner D.P (fun J => X (Fin.cons i J)) (fun J => Y (Fin.cons j J)) := by
  simp only [inner, in_sum_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ =>
    Finset.sum_congr rfl fun J _ => ?_
  ring

/-- `∇ᵢ (∇ⱼ S) = ∇²ᵢⱼ S + Γᵖᵢⱼ ∇ₚ S`. -/
private theorem in_cv_nabla {k : ℕ} (S : Ten R n k) (i j : Fin n) (J : Fin k → Fin n) :
    D.cv (fun J' => D.cv S (Fin.cons j J')) (Fin.cons i J) =
      D.cv (D.cv S) (Fin.cons i (Fin.cons j J)) + ∑ p, D.Γ p i j * D.cv S (Fin.cons p J) := by
  rw [D.in_cv_cons (fun J' => D.cv S (Fin.cons j J')) i J,
    D.in_cv_cons (D.cv S) i (Fin.cons j J), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
  ring

/-! ### The Laplacian and the time derivative of `|S|²` -/

private theorem in_lap0_inner {k : ℕ} (S : Ten R n k) :
    D.lap0 (inner D.P S S) = 2 * inner D.P S (D.lp S) + 2 * inner D.P (D.cv S) (D.cv S) := by
  have hd2 : ∀ i j, D.d i (inner D.P (fun J => D.cv S (Fin.cons j J)) S) =
      inner D.P (fun J => D.cv (D.cv S) (Fin.cons i (Fin.cons j J))) S
      + ∑ p, D.Γ p i j * inner D.P (fun J => D.cv S (Fin.cons p J)) S
      + inner D.P (fun J => D.cv S (Fin.cons j J)) (fun J => D.cv S (Fin.cons i J)) := by
    intro i j
    rw [D.in_d_inner]
    simp only [D.in_cv_nabla]
    rw [D.in_inner_add_left, D.in_inner_sum_left]
  have hd3 : ∀ i j, D.d i (inner D.P S (fun J => D.cv S (Fin.cons j J))) =
      inner D.P (fun J => D.cv S (Fin.cons i J)) (fun J => D.cv S (Fin.cons j J))
      + inner D.P S (fun J => D.cv (D.cv S) (Fin.cons i (Fin.cons j J)))
      + ∑ p, D.Γ p i j * inner D.P S (fun J => D.cv S (Fin.cons p J)) := by
    intro i j
    rw [D.in_d_inner]
    simp only [D.in_cv_nabla]
    rw [D.in_inner_add_right, D.in_inner_sum_right]
    ring
  have hc : ∀ x y z, christ D.D' D.g D.P x y z = D.Γ x y z := fun _ _ _ => rfl
  have hlap : D.lap0 (inner D.P S S) = ∑ i, ∑ j, D.P i j *
      (inner D.P (fun J => D.cv (D.cv S) (Fin.cons i (Fin.cons j J))) S
        + inner D.P S (fun J => D.cv (D.cv S) (Fin.cons i (Fin.cons j J)))
        + inner D.P (fun J => D.cv S (Fin.cons j J)) (fun J => D.cv S (Fin.cons i J))
        + inner D.P (fun J => D.cv S (Fin.cons i J)) (fun J => D.cv S (Fin.cons j J))) := by
    simp only [RFData.lap0, lap, RFData.D', hc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [D.in_d_inner S S, map_add, hd2, hd3, mul_add, Finset.sum_add_distrib]
    ring
  have h1 : ∑ i, ∑ j, D.P i j *
      inner D.P S (fun J => D.cv (D.cv S) (Fin.cons i (Fin.cons j J))) =
      inner D.P S (D.lp S) :=
    (D.in_inner_sum2_right S D.P (fun a b J => D.cv (D.cv S) (Fin.cons a (Fin.cons b J)))).symm
  have h2 : ∑ i, ∑ j, D.P i j *
      inner D.P (fun J => D.cv (D.cv S) (Fin.cons i (Fin.cons j J))) S =
      inner D.P S (D.lp S) := by
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [D.in_inner_symm]
  have h3 : ∑ i, ∑ j, D.P i j *
      inner D.P (fun J => D.cv S (Fin.cons i J)) (fun J => D.cv S (Fin.cons j J)) =
      inner D.P (D.cv S) (D.cv S) :=
    (D.in_inner_cons (D.cv S) (D.cv S)).symm
  have h4 : ∑ i, ∑ j, D.P i j *
      inner D.P (fun J => D.cv S (Fin.cons j J)) (fun J => D.cv S (Fin.cons i J)) =
      ∑ i, ∑ j, D.P i j *
      inner D.P (fun J => D.cv S (Fin.cons i J)) (fun J => D.cv S (Fin.cons j J)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [D.in_inner_symm]
  rw [hlap]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h4, h1, h2, h3]
  ring

private theorem in_dt_inner {k : ℕ} (S : Ten R n k) :
    D.dt (inner D.P S S) = ∑ I, ∑ J, D.dt (∏ l, D.P (I l) (J l)) * S I * S J
      + 2 * inner D.P S (dtT D.dt S) := by
  have h1 : inner D.P (dtT D.dt S) S = inner D.P S (dtT D.dt S) := D.in_inner_symm _ _
  have e : D.dt (inner D.P S S) = ∑ I, ∑ J, D.dt (∏ l, D.P (I l) (J l)) * S I * S J
      + inner D.P (dtT D.dt S) S + inner D.P S (dtT D.dt S) := by
    simp only [inner, dtT, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    rw [in_leib, in_leib]
    ring
  rw [e, h1]
  ring

private theorem in_inner_heat {k : ℕ} (S : Ten R n k) :
    inner D.P S (D.heat S) = inner D.P S (dtT D.dt S) - inner D.P S (D.lp S) := by
  simp only [inner, RFData.heat, dtT, mul_sub, Finset.sum_sub_distrib]

/-- The squared norm `|S|²` evolves by `2 ⟪S, (∂ₜ - Δ) S⟫ - 2 |∇S|²` plus the terms coming from
the time derivative of the inverse metric. -/
theorem inner_evolution {k : ℕ} (S : Ten R n k) :
    D.dt (inner D.P S S) - D.lap0 (inner D.P S S) =
      2 * inner D.P S (D.heat S) - 2 * inner D.P (D.cv S) (D.cv S) +
        ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, D.dt (∏ l, D.P (I l) (J l)) * S I * S J := by
  rw [D.in_dt_inner S, D.in_lap0_inner S, D.in_inner_heat S]
  ring

end RFData

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
