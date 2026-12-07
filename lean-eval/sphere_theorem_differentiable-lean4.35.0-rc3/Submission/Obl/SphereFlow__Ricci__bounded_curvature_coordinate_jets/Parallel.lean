import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.CovBasic

/-!
# Parallel operations

Every `LOp` and `BOp` is linear (over `R`) in each argument and parallel, so that `∇` satisfies
the Leibniz rule `∇ (op X Y) = (passL op) (∇X) Y + (passR op) X (∇Y)`. Their values are bounded
in terms of the arguments.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-! ### Helpers (prefixed `pl_`): linearity -/

theorem LOp.pl_add (P : Fin n → Fin n → R) {a c : ℕ} (L : LOp a c) (T T' : Ten R n a) :
    L.eval P (T + T') = L.eval P T + L.eval P T' := by
  induction L with
  | id => rfl
  | re e L ih => funext I; exact congrFun (ih T T') (I ∘ e)
  | ct L ih => funext I; simp only [LOp.eval, ih, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | pass L ih =>
    funext I
    exact congrFun (ih (fun J => T (Fin.cons (I 0) J)) (fun J => T' (Fin.cons (I 0) J)))
      (Fin.tail I)
  | add L₁ L₂ ih₁ ih₂ => funext I; simp only [LOp.eval, ih₁, ih₂, Pi.add_apply]; ring
  | smul r L ih => funext I; simp only [LOp.eval, ih, Pi.add_apply, smul_add]
  | zero => funext I; simp only [LOp.eval, Pi.add_apply, add_zero]

theorem LOp.pl_smul (P : Fin n → Fin n → R) {a c : ℕ} (L : LOp a c) (r : R) (T : Ten R n a) :
    L.eval P (r • T) = r • L.eval P T := by
  induction L with
  | id => rfl
  | re e L ih => funext I; exact congrFun (ih T) (I ∘ e)
  | ct L ih =>
    funext I
    simp only [LOp.eval, ih, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  | pass L ih => funext I; exact congrFun (ih (fun J => T (Fin.cons (I 0) J))) (Fin.tail I)
  | add L₁ L₂ ih₁ ih₂ => funext I; simp only [LOp.eval, ih₁, ih₂, Pi.smul_apply, smul_add]
  | smul s L ih =>
    funext I; simp only [LOp.eval, ih, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
  | zero => funext I; simp only [LOp.eval, Pi.smul_apply, smul_zero]

/-- `L.eval P` as an `R`-linear map. -/
noncomputable def LOp.pl_lin (P : Fin n → Fin n → R) {a c : ℕ} (L : LOp a c) :
    Ten R n a →ₗ[R] Ten R n c where
  toFun := L.eval P
  map_add' T T' := L.pl_add P T T'
  map_smul' r T := L.pl_smul P r T

theorem LOp.pl_lin_apply (P : Fin n → Fin n → R) {a c : ℕ} (L : LOp a c) (T : Ten R n a) :
    L.pl_lin P T = L.eval P T := rfl

theorem LOp.pl_comb (P : Fin n → Fin n → R) {a c : ℕ} (L : LOp a c) (X : Ten R n a)
    (Z : Fin n → Ten R n a) (f : Fin n → R) (I : Fin c → Fin n) :
    L.eval P (fun J => X J - ∑ p, f p * Z p J) I =
      L.eval P X I - ∑ p, f p * L.eval P (Z p) I := by
  have h : (fun J => X J - ∑ p, f p * Z p J) = X - ∑ p, f p • Z p := by
    funext J; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, ← L.pl_lin_apply P, map_sub, map_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, L.pl_lin_apply, L.pl_smul, Pi.smul_apply,
    smul_eq_mul]

theorem BOp.pl_addL (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c)
    (X X' : Ten R n a) (Y : Ten R n b) :
    op.eval P (X + X') Y = op.eval P X Y + op.eval P X' Y := by
  induction op with
  | act1 l =>
    funext J
    simp only [BOp.eval, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  | passL op ih =>
    funext I
    exact congrFun (ih (fun J => X (Fin.cons (I 0) J)) (fun J => X' (Fin.cons (I 0) J)) Y)
      (Fin.tail I)
  | passR op ih =>
    funext I
    exact congrFun (ih X X' (fun J => Y (Fin.cons (I 0) J))) (Fin.tail I)
  | ct op ih =>
    funext I; simp only [BOp.eval, ih, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | re e op ih => funext I; exact congrFun (ih X X' Y) (I ∘ e)
  | lx L op ih =>
    show op.eval P (L.eval P (X + X')) Y = op.eval P (L.eval P X) Y + op.eval P (L.eval P X') Y
    rw [LOp.pl_add, ih]
  | ly L op ih => exact ih X X' (L.eval P Y)
  | add op₁ op₂ ih₁ ih₂ => funext I; simp only [BOp.eval, ih₁, ih₂, Pi.add_apply]; ring
  | smul r op ih => funext I; simp only [BOp.eval, ih, Pi.add_apply, smul_add]
  | zero => funext I; simp only [BOp.eval, Pi.add_apply, add_zero]

theorem BOp.pl_addR (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c)
    (X : Ten R n a) (Y Y' : Ten R n b) :
    op.eval P X (Y + Y') = op.eval P X Y + op.eval P X Y' := by
  induction op with
  | act1 l =>
    funext J
    simp only [BOp.eval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | passL op ih =>
    funext I
    exact congrFun (ih (fun J => X (Fin.cons (I 0) J)) Y Y') (Fin.tail I)
  | passR op ih =>
    funext I
    exact congrFun (ih X (fun J => Y (Fin.cons (I 0) J)) (fun J => Y' (Fin.cons (I 0) J)))
      (Fin.tail I)
  | ct op ih =>
    funext I; simp only [BOp.eval, ih, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | re e op ih => funext I; exact congrFun (ih X Y Y') (I ∘ e)
  | lx L op ih => exact ih (L.eval P X) Y Y'
  | ly L op ih =>
    show op.eval P X (L.eval P (Y + Y')) = op.eval P X (L.eval P Y) + op.eval P X (L.eval P Y')
    rw [LOp.pl_add, ih]
  | add op₁ op₂ ih₁ ih₂ => funext I; simp only [BOp.eval, ih₁, ih₂, Pi.add_apply]; ring
  | smul r op ih => funext I; simp only [BOp.eval, ih, Pi.add_apply, smul_add]
  | zero => funext I; simp only [BOp.eval, Pi.add_apply, add_zero]

theorem BOp.pl_smulL (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c) (r : R)
    (X : Ten R n a) (Y : Ten R n b) :
    op.eval P (r • X) Y = r • op.eval P X Y := by
  induction op with
  | act1 l =>
    funext J
    simp only [BOp.eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  | passL op ih => funext I; exact congrFun (ih (fun J => X (Fin.cons (I 0) J)) Y) (Fin.tail I)
  | passR op ih => funext I; exact congrFun (ih X (fun J => Y (Fin.cons (I 0) J))) (Fin.tail I)
  | ct op ih =>
    funext I
    simp only [BOp.eval, ih, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  | re e op ih => funext I; exact congrFun (ih X Y) (I ∘ e)
  | lx L op ih =>
    show op.eval P (L.eval P (r • X)) Y = r • op.eval P (L.eval P X) Y
    rw [LOp.pl_smul, ih]
  | ly L op ih => exact ih X (L.eval P Y)
  | add op₁ op₂ ih₁ ih₂ => funext I; simp only [BOp.eval, ih₁, ih₂, Pi.smul_apply, smul_add]
  | smul s op ih =>
    funext I; simp only [BOp.eval, ih, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
  | zero => funext I; simp only [BOp.eval, Pi.smul_apply, smul_zero]

theorem BOp.pl_smulR (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c) (r : R)
    (X : Ten R n a) (Y : Ten R n b) :
    op.eval P X (r • Y) = r • op.eval P X Y := by
  induction op with
  | act1 l =>
    funext J
    simp only [BOp.eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  | passL op ih => funext I; exact congrFun (ih (fun J => X (Fin.cons (I 0) J)) Y) (Fin.tail I)
  | passR op ih => funext I; exact congrFun (ih X (fun J => Y (Fin.cons (I 0) J))) (Fin.tail I)
  | ct op ih =>
    funext I
    simp only [BOp.eval, ih, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  | re e op ih => funext I; exact congrFun (ih X Y) (I ∘ e)
  | lx L op ih => exact ih (L.eval P X) Y
  | ly L op ih =>
    show op.eval P X (L.eval P (r • Y)) = r • op.eval P X (L.eval P Y)
    rw [LOp.pl_smul, ih]
  | add op₁ op₂ ih₁ ih₂ => funext I; simp only [BOp.eval, ih₁, ih₂, Pi.smul_apply, smul_add]
  | smul s op ih =>
    funext I; simp only [BOp.eval, ih, Pi.smul_apply, smul_eq_mul, mul_smul_comm]
  | zero => funext I; simp only [BOp.eval, Pi.smul_apply, smul_zero]

/-- `op.eval P · Y` as an `R`-linear map. -/
noncomputable def BOp.pl_linL (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c)
    (Y : Ten R n b) : Ten R n a →ₗ[R] Ten R n c where
  toFun X := op.eval P X Y
  map_add' X X' := op.pl_addL P X X' Y
  map_smul' r X := op.pl_smulL P r X Y

/-- `op.eval P X ·` as an `R`-linear map. -/
noncomputable def BOp.pl_linR (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c)
    (X : Ten R n a) : Ten R n b →ₗ[R] Ten R n c where
  toFun Y := op.eval P X Y
  map_add' Y Y' := op.pl_addR P X Y Y'
  map_smul' r Y := op.pl_smulR P r X Y

theorem BOp.pl_combL (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c) (X : Ten R n a)
    (Z : Fin n → Ten R n a) (f : Fin n → R) (Y : Ten R n b) (I : Fin c → Fin n) :
    op.eval P (fun J => X J - ∑ p, f p * Z p J) Y I =
      op.eval P X Y I - ∑ p, f p * op.eval P (Z p) Y I := by
  have h : (fun J => X J - ∑ p, f p * Z p J) = X - ∑ p, f p • Z p := by
    funext J; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e : ∀ X', op.eval P X' Y = op.pl_linL P Y X' := fun _ => rfl
  rw [h, e, map_sub, map_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, ← e, op.pl_smulL, Pi.smul_apply, smul_eq_mul]

theorem BOp.pl_combR (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c) (X : Ten R n a)
    (Y : Ten R n b) (Z : Fin n → Ten R n b) (f : Fin n → R) (I : Fin c → Fin n) :
    op.eval P X (fun J => Y J - ∑ p, f p * Z p J) I =
      op.eval P X Y I - ∑ p, f p * op.eval P X (Z p) I := by
  have h : (fun J => Y J - ∑ p, f p * Z p J) = Y - ∑ p, f p • Z p := by
    funext J; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have e : ∀ Y', op.eval P X Y' = op.pl_linR P X Y' := fun _ => rfl
  rw [h, e, map_sub, map_sum]
  simp only [Pi.sub_apply, Finset.sum_apply, ← e, op.pl_smulR, Pi.smul_apply, smul_eq_mul]

/-! ### Helpers: parallelism -/

/-- `∇` at a tuple `v :: w :: I`, splitting off the slot `w`. -/
theorem pl_cv_cons_cons (D : RFData R n) {c : ℕ} (G : Ten R n (c + 1)) (v w : Fin n)
    (I : Fin c → Fin n) :
    D.cv G (Fin.cons v (Fin.cons w I)) =
      D.cv (fun J => G (Fin.cons w J)) (Fin.cons v I) - ∑ p, D.Γ p v w * G (Fin.cons p I) := by
  rw [D.cb_cv_cons, D.cb_cv_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
  ring

theorem LOp.pl_cv (D : RFData R n) {a c : ℕ} (L : LOp a c) :
    ∀ (T : Ten R n a) (v : Fin n) (I : Fin c → Fin n),
      D.cv (L.eval D.P T) (Fin.cons v I) = L.eval D.P (fun J => D.cv T (Fin.cons v J)) I := by
  induction L with
  | id => intro T v I; rfl
  | re e L ih =>
    intro T v I
    show D.cv (fun J => L.eval D.P T (J ∘ e)) (Fin.cons v I) = L.eval D.P _ (I ∘ e)
    rw [D.cv_reindex, ih]
  | ct L ih =>
    intro T v I
    show D.cv (contr D.P (L.eval D.P T)) (Fin.cons v I) = _
    rw [D.cv_contr]
    simp only [ih]
    rfl
  | pass L ih =>
    intro T v I
    obtain ⟨w, I', rfl⟩ : ∃ w I', I = Fin.cons w I' :=
      ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    rw [pl_cv_cons_cons]
    simp only [LOp.eval, Fin.cons_zero, Fin.tail_cons]
    rw [ih]
    simp only [pl_cv_cons_cons]
    rw [LOp.pl_comb]
  | add L₁ L₂ ih₁ ih₂ =>
    intro T v I
    show D.cv (L₁.eval D.P T + L₂.eval D.P T) (Fin.cons v I) = _
    rw [D.cv_add]
    simp only [Pi.add_apply, ih₁, ih₂]
    rfl
  | smul r L ih =>
    intro T v I
    show D.cv (r • L.eval D.P T) (Fin.cons v I) = _
    rw [D.cv_smul]
    simp only [Pi.smul_apply, ih]
    rfl
  | zero =>
    intro T v I
    show D.cv (0 : Ten R n _) (Fin.cons v I) = 0
    rw [D.cv_zero]
    rfl

/-- The tensor product of a `2`-tensor and a `k`-tensor. -/
def pl_tp {k : ℕ} (A : Ten R n 2) (S : Ten R n k) : Ten R n (k + 2) :=
  fun K => A ![K 0, K 1] * S (Fin.tail (Fin.tail K))

omit [Algebra ℝ R] in
theorem pl_tp_cons {k : ℕ} (A : Ten R n 2) (S : Ten R n k) (a b : Fin n) (J : Fin k → Fin n) :
    pl_tp A S (Fin.cons a (Fin.cons b J)) = A ![a, b] * S J := by
  simp only [pl_tp, Fin.cons_zero, Fin.cons_one, Fin.tail_cons]

theorem pl_upd0 (a b q : Fin n) : Function.update ![a, b] 0 q = ![q, b] := by
  funext i; fin_cases i <;> simp

theorem pl_upd1 (a b q : Fin n) : Function.update ![a, b] 1 q = ![a, q] := by
  funext i; fin_cases i <;> simp

/-- The Leibniz rule for the tensor product. -/
theorem pl_cv_tp (D : RFData R n) {k : ℕ} (A : Ten R n 2) (S : Ten R n k) (v a b : Fin n)
    (J : Fin k → Fin n) :
    D.cv (pl_tp A S) (Fin.cons v (Fin.cons a (Fin.cons b J))) =
      D.cv A (Fin.cons v ![a, b]) * S J + A ![a, b] * D.cv S (Fin.cons v J) := by
  rw [D.cb_cv_cons, D.cb_cv_cons, D.cb_cv_cons, Fin.sum_univ_two]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, pl_tp_cons, pl_upd0, pl_upd1, Matrix.cons_val_zero, Matrix.cons_val_one,
    RFData.cb_leib]
  have e1 : ∑ q, D.Γ q v a * (A ![q, b] * S J) = (∑ q, D.Γ q v a * A ![q, b]) * S J := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by ring
  have e2 : ∑ q, D.Γ q v b * (A ![a, q] * S J) = (∑ q, D.Γ q v b * A ![a, q]) * S J := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by ring
  have e3 : ∑ m, ∑ q, D.Γ q v (J m) * (A ![a, b] * S (Function.update J m q)) =
      A ![a, b] * ∑ m, ∑ q, D.Γ q v (J m) * S (Function.update J m q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e1, e2, e3]
  ring

theorem pl_swap_cons {k : ℕ} (l : Fin k) (a b : Fin n) (J : Fin k → Fin n) :
    (Fin.cons a (Fin.cons b J) : Fin (k + 2) → Fin n) ∘ Equiv.swap 0 l.succ.succ =
      Fin.cons (J l) (Fin.cons b (Function.update J l a)) := by
  funext i
  induction i using Fin.cases with
  | zero => simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      have h1 : (Fin.succ 0 : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h2 : (Fin.succ 0 : Fin (k + 2)) ≠ l.succ.succ := fun h =>
        Fin.succ_ne_zero l (Fin.succ_injective _ h).symm
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ,
        Fin.cons_zero]
    | succ m =>
      by_cases h : m = l
      · subst h
        simp only [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_zero, Fin.cons_succ,
          Function.update_self]
      · have h1 : (m.succ.succ : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h2 : (m.succ.succ : Fin (k + 2)) ≠ l.succ.succ := fun h' =>
          h (Fin.succ_injective _ (Fin.succ_injective _ h'))
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ,
          Function.update_of_ne h]

theorem pl_act1_eq {k : ℕ} (P : Fin n → Fin n → R) (l : Fin k) (A : Ten R n 2)
    (S : Ten R n k) :
    (BOp.act1 l).eval P A S = contr P (fun K => pl_tp A S (K ∘ Equiv.swap 0 l.succ.succ)) := by
  funext J
  simp only [BOp.eval, contr, pl_swap_cons, pl_tp_cons, mul_assoc]

/-- Bilinear operations are parallel. -/
theorem BOp.pl_par (D : RFData R n) {a b c : ℕ} (op : BOp a b c) :
    ∀ (X : Ten R n a) (Y : Ten R n b) (v : Fin n) (I : Fin c → Fin n),
      D.cv (op.eval D.P X Y) (Fin.cons v I) =
        op.eval D.P (fun J => D.cv X (Fin.cons v J)) Y I +
          op.eval D.P X (fun J => D.cv Y (Fin.cons v J)) I := by
  induction op with
  | act1 l =>
    intro X Y v I
    rw [pl_act1_eq D.P l X Y, D.cv_contr]
    simp only [D.cv_reindex, pl_swap_cons, pl_cv_tp, BOp.eval, mul_add, Finset.sum_add_distrib]
    congr 1 <;>
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => by ring
  | passL op ih =>
    intro X Y v I
    obtain ⟨w, I', rfl⟩ : ∃ w I', I = Fin.cons w I' :=
      ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    rw [pl_cv_cons_cons]
    simp only [BOp.eval, Fin.cons_zero, Fin.tail_cons]
    rw [ih]
    simp only [pl_cv_cons_cons]
    rw [BOp.pl_combL]
    ring
  | passR op ih =>
    intro X Y v I
    obtain ⟨w, I', rfl⟩ : ∃ w I', I = Fin.cons w I' :=
      ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    rw [pl_cv_cons_cons]
    simp only [BOp.eval, Fin.cons_zero, Fin.tail_cons]
    rw [ih]
    simp only [pl_cv_cons_cons]
    rw [BOp.pl_combR]
    ring
  | ct op ih =>
    intro X Y v I
    show D.cv (contr D.P (op.eval D.P X Y)) (Fin.cons v I) = _
    rw [D.cv_contr]
    simp only [ih, mul_add, Finset.sum_add_distrib]
    rfl
  | re e op ih =>
    intro X Y v I
    show D.cv (fun J => op.eval D.P X Y (J ∘ e)) (Fin.cons v I) = _
    rw [D.cv_reindex, ih]
    rfl
  | lx L op ih =>
    intro X Y v I
    show D.cv (op.eval D.P (L.eval D.P X) Y) (Fin.cons v I) =
      op.eval D.P (L.eval D.P (fun J => D.cv X (Fin.cons v J))) Y I +
        op.eval D.P (L.eval D.P X) (fun J => D.cv Y (Fin.cons v J)) I
    rw [ih]
    have h : (fun J => D.cv (L.eval D.P X) (Fin.cons v J)) =
        L.eval D.P (fun J => D.cv X (Fin.cons v J)) := by
      funext J; exact L.pl_cv D X v J
    rw [h]
  | ly L op ih =>
    intro X Y v I
    show D.cv (op.eval D.P X (L.eval D.P Y)) (Fin.cons v I) =
      op.eval D.P (fun J => D.cv X (Fin.cons v J)) (L.eval D.P Y) I +
        op.eval D.P X (L.eval D.P (fun J => D.cv Y (Fin.cons v J))) I
    rw [ih]
    have h : (fun J => D.cv (L.eval D.P Y) (Fin.cons v J)) =
        L.eval D.P (fun J => D.cv Y (Fin.cons v J)) := by
      funext J; exact L.pl_cv D Y v J
    rw [h]
  | add op₁ op₂ ih₁ ih₂ =>
    intro X Y v I
    show D.cv (op₁.eval D.P X Y + op₂.eval D.P X Y) (Fin.cons v I) = _
    rw [D.cv_add]
    simp only [Pi.add_apply, ih₁, ih₂, BOp.eval]
    ring
  | smul r op ih =>
    intro X Y v I
    show D.cv (r • op.eval D.P X Y) (Fin.cons v I) = _
    rw [D.cv_smul]
    simp only [Pi.smul_apply, ih, BOp.eval, smul_add]
  | zero =>
    intro X Y v I
    show D.cv (0 : Ten R n _) (Fin.cons v I) = _
    rw [D.cv_zero]
    simp only [BOp.eval, Pi.zero_apply, add_zero]

/-! ### Helpers: bounds -/

theorem pl_abs_sum2_le (f : Fin n → Fin n → ℝ) (K : ℝ) (h : ∀ a b, |f a b| ≤ K) :
    |∑ a, ∑ b, f a b| ≤ (n : ℝ) ^ 2 * K := by
  calc |∑ a, ∑ b, f a b| ≤ ∑ a, |∑ b, f a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ∑ b, |f a b| := Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, K :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = (n : ℝ) ^ 2 * K := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem LOp.pl_bnd_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) {a c : ℕ} (L : LOp a c) :
    0 ≤ L.bnd n B := by
  induction L with
  | id => simp only [LOp.bnd]; exact zero_le_one
  | re e L ih => simpa only [LOp.bnd] using ih
  | ct L ih => simp only [LOp.bnd]; exact mul_nonneg (mul_nonneg (sq_nonneg _) hB) ih
  | pass L ih => simpa only [LOp.bnd] using ih
  | add L₁ L₂ ih₁ ih₂ => simp only [LOp.bnd]; exact add_nonneg ih₁ ih₂
  | smul r L ih => simp only [LOp.bnd]; exact mul_nonneg (abs_nonneg r) ih
  | zero => simp only [LOp.bnd, le_refl]

theorem BOp.pl_bnd_nonneg (n : ℕ) {B : ℝ} (hB : 0 ≤ B) {a b c : ℕ} (op : BOp a b c) :
    0 ≤ op.bnd n B := by
  induction op with
  | act1 l => simp only [BOp.bnd]; exact mul_nonneg (sq_nonneg _) hB
  | passL op ih => simpa only [BOp.bnd] using ih
  | passR op ih => simpa only [BOp.bnd] using ih
  | ct op ih => simp only [BOp.bnd]; exact mul_nonneg (mul_nonneg (sq_nonneg _) hB) ih
  | re e op ih => simpa only [BOp.bnd] using ih
  | lx L op ih => simp only [BOp.bnd]; exact mul_nonneg (LOp.pl_bnd_nonneg n hB L) ih
  | ly L op ih => simp only [BOp.bnd]; exact mul_nonneg (LOp.pl_bnd_nonneg n hB L) ih
  | add op₁ op₂ ih₁ ih₂ => simp only [BOp.bnd]; exact add_nonneg ih₁ ih₂
  | smul r op ih => simp only [BOp.bnd]; exact mul_nonneg (abs_nonneg r) ih
  | zero => simp only [BOp.bnd, le_refl]

theorem LOp.pl_abs (P : Fin n → Fin n → R) (ev : R →ₐ[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ a b, |ev (P a b)| ≤ B) {a c : ℕ} (L : LOp a c) :
    ∀ (T : Ten R n a) (MT : ℝ), 0 ≤ MT → (∀ J, |ev (T J)| ≤ MT) →
      ∀ I : Fin c → Fin n, |ev (L.eval P T I)| ≤ L.bnd n B * MT := by
  induction L with
  | id =>
    intro T MT _ hT I
    simp only [LOp.eval, LOp.bnd, one_mul]
    exact hT I
  | re e L ih =>
    intro T MT hMT hT I
    exact ih T MT hMT hT (I ∘ e)
  | ct L ih =>
    intro T MT hMT hT I
    simp only [LOp.eval, LOp.bnd, map_sum, map_mul]
    have := pl_abs_sum2_le
      (fun a b => ev (P a b) * ev (L.eval P T (Fin.cons a (Fin.cons b I))))
      (B * (L.bnd n B * MT)) (fun a b => by
        rw [abs_mul]
        exact mul_le_mul (hP a b) (ih T MT hMT hT _) (abs_nonneg _) hB)
    calc _ ≤ _ := this
      _ = _ := by ring
  | pass L ih =>
    intro T MT hMT hT I
    exact ih (fun J => T (Fin.cons (I 0) J)) MT hMT (fun J => hT _) (Fin.tail I)
  | add L₁ L₂ ih₁ ih₂ =>
    intro T MT hMT hT I
    simp only [LOp.eval, LOp.bnd, map_add]
    calc _ ≤ |ev (L₁.eval P T I)| + |ev (L₂.eval P T I)| := abs_add_le _ _
      _ ≤ L₁.bnd n B * MT + L₂.bnd n B * MT :=
          add_le_add (ih₁ T MT hMT hT I) (ih₂ T MT hMT hT I)
      _ = _ := by ring
  | smul r L ih =>
    intro T MT hMT hT I
    simp only [LOp.eval, LOp.bnd, map_smul, smul_eq_mul, abs_mul]
    calc _ ≤ |r| * (L.bnd n B * MT) :=
          mul_le_mul_of_nonneg_left (ih T MT hMT hT I) (abs_nonneg r)
      _ = _ := by ring
  | zero =>
    intro T MT _ _ I
    simp [LOp.eval, LOp.bnd]

theorem BOp.pl_abs (P : Fin n → Fin n → R) (ev : R →ₐ[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ a b, |ev (P a b)| ≤ B) {a b c : ℕ} (op : BOp a b c) :
    ∀ (X : Ten R n a) (Y : Ten R n b) (MX MY : ℝ), 0 ≤ MX → 0 ≤ MY →
      (∀ J, |ev (X J)| ≤ MX) → (∀ K, |ev (Y K)| ≤ MY) →
      ∀ I : Fin c → Fin n, |ev (op.eval P X Y I)| ≤ op.bnd n B * MX * MY := by
  induction op with
  | act1 l =>
    intro X Y MX MY hMX hMY hX hY I
    simp only [BOp.eval, BOp.bnd, map_sum, map_mul]
    have := pl_abs_sum2_le
      (fun p x => ev (P p x) * ev (X ![I l, x]) * ev (Y (Function.update I l p)))
      (B * MX * MY) (fun p x => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hP p x) (hX _) (abs_nonneg _) hB) (hY _) (abs_nonneg _)
          (mul_nonneg hB hMX))
    calc _ ≤ _ := this
      _ = _ := by ring
  | passL op ih =>
    intro X Y MX MY hMX hMY hX hY I
    exact ih (fun J => X (Fin.cons (I 0) J)) Y MX MY hMX hMY (fun J => hX _) hY (Fin.tail I)
  | passR op ih =>
    intro X Y MX MY hMX hMY hX hY I
    exact ih X (fun J => Y (Fin.cons (I 0) J)) MX MY hMX hMY hX (fun J => hY _) (Fin.tail I)
  | ct op ih =>
    intro X Y MX MY hMX hMY hX hY I
    simp only [BOp.eval, BOp.bnd, map_sum, map_mul]
    have := pl_abs_sum2_le
      (fun a b => ev (P a b) * ev (op.eval P X Y (Fin.cons a (Fin.cons b I))))
      (B * (op.bnd n B * MX * MY)) (fun a b => by
        rw [abs_mul]
        exact mul_le_mul (hP a b) (ih X Y MX MY hMX hMY hX hY _) (abs_nonneg _) hB)
    calc _ ≤ _ := this
      _ = _ := by ring
  | re e op ih =>
    intro X Y MX MY hMX hMY hX hY I
    exact ih X Y MX MY hMX hMY hX hY (I ∘ e)
  | lx L op ih =>
    intro X Y MX MY hMX hMY hX hY I
    have h := ih (L.eval P X) Y (L.bnd n B * MX) MY
      (mul_nonneg (LOp.pl_bnd_nonneg n hB L) hMX) hMY
      (fun J => L.pl_abs P ev B hB hP X MX hMX hX J) hY I
    calc |ev ((BOp.lx L op).eval P X Y I)| ≤ op.bnd n B * (L.bnd n B * MX) * MY := h
      _ = _ := by simp only [BOp.bnd]; ring
  | ly L op ih =>
    intro X Y MX MY hMX hMY hX hY I
    have h := ih X (L.eval P Y) MX (L.bnd n B * MY) hMX
      (mul_nonneg (LOp.pl_bnd_nonneg n hB L) hMY) hX
      (fun K => L.pl_abs P ev B hB hP Y MY hMY hY K) I
    calc |ev ((BOp.ly L op).eval P X Y I)| ≤ op.bnd n B * MX * (L.bnd n B * MY) := h
      _ = _ := by simp only [BOp.bnd]; ring
  | add op₁ op₂ ih₁ ih₂ =>
    intro X Y MX MY hMX hMY hX hY I
    simp only [BOp.eval, BOp.bnd, map_add]
    calc _ ≤ |ev (op₁.eval P X Y I)| + |ev (op₂.eval P X Y I)| := abs_add_le _ _
      _ ≤ op₁.bnd n B * MX * MY + op₂.bnd n B * MX * MY :=
          add_le_add (ih₁ X Y MX MY hMX hMY hX hY I) (ih₂ X Y MX MY hMX hMY hX hY I)
      _ = _ := by ring
  | smul r op ih =>
    intro X Y MX MY hMX hMY hX hY I
    simp only [BOp.eval, BOp.bnd, map_smul, smul_eq_mul, abs_mul]
    calc _ ≤ |r| * (op.bnd n B * MX * MY) :=
          mul_le_mul_of_nonneg_left (ih X Y MX MY hMX hMY hX hY I) (abs_nonneg r)
      _ = _ := by ring
  | zero =>
    intro X Y MX MY _ _ _ _ I
    simp [BOp.eval, BOp.bnd]

/-! ### The main statements -/

/-- Linear operations are parallel. -/
theorem LOp.cv_eval (D : RFData R n) {a c : ℕ} (L : LOp a c) (T : Ten R n a) (v : Fin n)
    (I : Fin c → Fin n) :
    D.cv (L.eval D.P T) (Fin.cons v I) = L.eval D.P (fun J => D.cv T (Fin.cons v J)) I :=
  L.pl_cv D T v I

/-- The Leibniz rule for bilinear operations. -/
theorem BOp.cv_eval (D : RFData R n) {a b c : ℕ} (op : BOp a b c) (X : Ten R n a)
    (Y : Ten R n b) :
    D.cv (op.eval D.P X Y) =
      fun I => op.passL.eval D.P (D.cv X) Y I + op.passR.eval D.P X (D.cv Y) I := by
  funext I
  obtain ⟨v, I', rfl⟩ : ∃ v I', I = Fin.cons v I' :=
    ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
  rw [op.pl_par D X Y v I']
  simp only [BOp.eval, Fin.cons_zero, Fin.tail_cons]

/-- Linear operations are additive. -/
theorem LOp.eval_add (P : Fin n → Fin n → R) {a c : ℕ} (L : LOp a c) (T T' : Ten R n a) :
    L.eval P (T + T') = L.eval P T + L.eval P T' :=
  L.pl_add P T T'

theorem BOp.eval_add_left (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c)
    (X X' : Ten R n a) (Y : Ten R n b) :
    op.eval P (X + X') Y = op.eval P X Y + op.eval P X' Y :=
  op.pl_addL P X X' Y

theorem BOp.eval_add_right (P : Fin n → Fin n → R) {a b c : ℕ} (op : BOp a b c)
    (X : Ten R n a) (Y Y' : Ten R n b) :
    op.eval P X (Y + Y') = op.eval P X Y + op.eval P X Y' :=
  op.pl_addR P X Y Y'

/-- The bound for linear operations. -/
theorem LOp.abs_eval_le (P : Fin n → Fin n → R) (ev : R →ₐ[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ a b, |ev (P a b)| ≤ B) {a c : ℕ} (L : LOp a c) (T : Ten R n a) (MT : ℝ)
    (hMT : 0 ≤ MT) (hT : ∀ J, |ev (T J)| ≤ MT) (I : Fin c → Fin n) :
    |ev (L.eval P T I)| ≤ L.bnd n B * MT :=
  L.pl_abs P ev B hB hP T MT hMT hT I

/-- The bound for bilinear operations. -/
theorem BOp.abs_eval_le (P : Fin n → Fin n → R) (ev : R →ₐ[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ a b, |ev (P a b)| ≤ B) {a b c : ℕ} (op : BOp a b c) (X : Ten R n a)
    (Y : Ten R n b) (MX MY : ℝ) (hMX : 0 ≤ MX) (hMY : 0 ≤ MY) (hX : ∀ J, |ev (X J)| ≤ MX)
    (hY : ∀ K, |ev (Y K)| ≤ MY) (I : Fin c → Fin n) :
    |ev (op.eval P X Y I)| ≤ op.bnd n B * MX * MY :=
  op.pl_abs P ev B hB hP X Y MX MY hMX hMY hX hY I

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
