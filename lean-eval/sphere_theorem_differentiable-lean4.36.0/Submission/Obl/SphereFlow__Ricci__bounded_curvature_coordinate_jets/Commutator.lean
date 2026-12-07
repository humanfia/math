import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Parallel

/-!
# The commutator of `∂ₜ - Δ` with `∇`

For every tensor `S`, `(∂ₜ - Δ) ∇S = ∇ (∂ₜ - Δ) S + E₁(∇Rm, S) + E₂(Rm, ∇S)` where `E₁`, `E₂`
are parallel bilinear operations.

Derivation. Write `∇³S_{abcJ}` for `∇∇∇S` at `a :: b :: c :: J` and
`(R ⊙ T)_{xyK} = Σ_l Σ_p Rᵖ_{xy K_l} T_{K[l ↦ p]}` (this is `passL (passL (actAll k))` applied
to `Rm` and `T`). Then `(Δ∇S)_{cJ} = Σ Pᵃᵇ ∇³S_{abcJ}`, `(∇ΔS)_{cJ} = Σ Pᵃᵇ ∇³S_{cabJ}`, and by the
Ricci identity (applied to `S` and to `∇S`)
`∇³S_{acbJ} - ∇³S_{abcJ} = ∇(R ⊙ S)_{abcJ}` and `∇³S_{acbJ} - ∇³S_{cabJ} = -(R ⊙ ∇S)_{acbJ}`;
the Leibniz rule expands `∇(R ⊙ S)`. The time derivative of the Christoffel symbols gives the
term with `Ψ = ∇Ric_{cqx} + ∇Ric_{qcx} - ∇Ric_{xcq}`.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-- The cyclic permutation `σ = ![2, 0, 1]` of `Fin 3`, so that `I ∘ σ = ![I 2, I 0, I 1]`. -/
def cm_σ : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- `Ψ_{cqx} = ∇Ric_{cqx} + ∇Ric_{qcx} - ∇Ric_{xcq}` as a linear operation on `∇Rm`; under
Ricci flow `∂ₜ Γᵖ_{cq} = -Σₓ Pᵖˣ Ψ_{cqx}`. -/
def cm_ΨL : LOp 5 3 :=
  LOp.add (LOp.add (LOp.pass ricL) (LOp.re (Equiv.swap 0 1) (LOp.pass ricL)))
    (LOp.smul (-1) (LOp.re cm_σ (LOp.pass ricL)))

/-- The terms of the commutator involving `∇Rm` and `S`. -/
noncomputable def E1op (k : ℕ) : BOp 5 k (k + 1) :=
  BOp.add (BOp.lx cm_ΨL (BOp.passL (BOp.actAll k)))
    (BOp.ct (BOp.passL (BOp.passL (BOp.passL (BOp.actAll k)))))

/-- The terms of the commutator involving `Rm` and `∇S`. -/
noncomputable def E2op (k : ℕ) : BOp 4 (k + 1) (k + 1) :=
  BOp.add
    (BOp.ct (BOp.re (Equiv.swap (0 : Fin (k + 1 + 1)).succ (0 : Fin (k + 1)).succ.succ)
      (BOp.passL (BOp.passL (BOp.actAll (k + 1))))))
    (BOp.ct (BOp.passR (BOp.passL (BOp.passL (BOp.actAll k)))))

/-! ### Helpers (prefixed `cm_`) -/

section Helpers

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

theorem cm_actAll_list {m : ℕ} (P : Fin n → Fin n → R) (A : Ten R n 2) (T : Ten R n m)
    (K : Fin m → Fin n) (ls : List (Fin m)) :
    (ls.foldr (fun s op => BOp.add (BOp.act1 s) op) BOp.zero).eval P A T K =
      (ls.map fun s => (BOp.act1 s).eval P A T K).sum := by
  induction ls with
  | nil => simp only [List.foldr_nil, BOp.eval, List.map_nil, List.sum_nil]
  | cons s ls ih =>
    show (BOp.act1 s).eval P A T K +
        (ls.foldr (fun s op => BOp.add (BOp.act1 s) op) BOp.zero).eval P A T K = _
    rw [ih, List.map_cons, List.sum_cons]

/-- The action on all indices, written out. -/
theorem cm_actAll {m : ℕ} (P : Fin n → Fin n → R) (A : Ten R n 2) (T : Ten R n m)
    (K : Fin m → Fin n) :
    (BOp.actAll m).eval P A T K =
      ∑ l, ∑ p, ∑ x, P p x * A ![K l, x] * T (Function.update K l p) := by
  rw [BOp.actAll, cm_actAll_list, Fin.sum_univ_def]
  rfl

omit [CommRing R] [Algebra ℝ R] in
theorem cm_swap01 {k : ℕ} (b c : Fin n) (J : Fin k → Fin n) :
    (Fin.cons b (Fin.cons c J) : Fin (k + 1 + 1) → Fin n) ∘ Equiv.swap 0 (0 : Fin (k + 1)).succ =
      Fin.cons c (Fin.cons b J) := by
  funext i
  induction i using Fin.cases with
  | zero => simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_succ, Fin.cons_zero]
    | succ m =>
      have h1 : (m.succ.succ : Fin (k + 1 + 1)) ≠ 0 := Fin.succ_ne_zero _
      have h2 : (m.succ.succ : Fin (k + 1 + 1)) ≠ (0 : Fin (k + 1)).succ := fun h =>
        Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ]

omit [CommRing R] [Algebra ℝ R] in
theorem cm_swap12 {k : ℕ} (a b c : Fin n) (J : Fin k → Fin n) :
    (Fin.cons a (Fin.cons b (Fin.cons c J)) : Fin (k + 1 + 1 + 1) → Fin n) ∘
        Equiv.swap (0 : Fin (k + 1 + 1)).succ (0 : Fin (k + 1)).succ.succ =
      Fin.cons a (Fin.cons c (Fin.cons b J)) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    have h1 : (0 : Fin (k + 1 + 1 + 1)) ≠ (0 : Fin (k + 1 + 1)).succ := (Fin.succ_ne_zero _).symm
    have h2 : (0 : Fin (k + 1 + 1 + 1)) ≠ (0 : Fin (k + 1)).succ.succ :=
      (Fin.succ_ne_zero _).symm
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_zero]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_succ, Fin.cons_zero]
      | succ m =>
        have h1 : (m.succ.succ.succ : Fin (k + 1 + 1 + 1)) ≠ (0 : Fin (k + 1 + 1)).succ :=
          fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
        have h2 : (m.succ.succ.succ : Fin (k + 1 + 1 + 1)) ≠ (0 : Fin (k + 1)).succ.succ :=
          fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ]

/-- `R ⊙ T` evaluated: the curvature acting on every index of `T`. -/
theorem cm_RS (D : RFData R n) {m : ℕ} (T : Ten R n m) (x y : Fin n) (K : Fin m → Fin n) :
    (BOp.passL (BOp.passL (BOp.actAll m))).eval D.P (D.N 0) T (Fin.cons x (Fin.cons y K)) =
      ∑ l, ∑ p, rup D.D' D.Γ p x y (K l) * T (Function.update K l p) := by
  show (BOp.actAll m).eval D.P (fun J => D.N 0 (Fin.cons x (Fin.cons y J))) T K = _
  rw [cm_actAll]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  rw [D.rup_eq, Finset.sum_mul]
  rfl

/-- The Ricci tensor is the contraction `ricL` of `Rm`. -/
theorem cm_ric_eq (D : RFData R n) : D.ric = ricL.eval D.P (D.N 0) := by
  funext I
  rfl

/-- `∇ Ric = (pass ricL) (∇Rm)`. -/
theorem cm_cvric (D : RFData R n) (I : Fin 3 → Fin n) :
    D.cv D.ric I = (LOp.pass ricL).eval D.P (D.N 1) I := by
  obtain ⟨v, I', rfl⟩ : ∃ v I', I = Fin.cons v I' :=
    ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
  rw [cm_ric_eq, LOp.cv_eval]
  simp only [LOp.eval, Fin.cons_zero, Fin.tail_cons]
  rfl

theorem cm_Ψ (D : RFData R n) (c q x : Fin n) :
    cm_ΨL.eval D.P (D.N 1) (Fin.cons c ![q, x]) =
      D.cv D.ric ![c, q, x] + D.cv D.ric ![q, c, x] - D.cv D.ric ![x, c, q] := by
  have h1 : (Fin.cons c ![q, x] : Fin 3 → Fin n) ∘ Equiv.swap 0 1 = ![q, c, x] := by
    funext i; fin_cases i <;> rfl
  have h2 : (Fin.cons c ![q, x] : Fin 3 → Fin n) ∘ cm_σ = ![x, c, q] := by
    funext i; fin_cases i <;> rfl
  have h0 : (Fin.cons c ![q, x] : Fin 3 → Fin n) = ![c, q, x] := rfl
  show (LOp.pass ricL).eval D.P (D.N 1) (Fin.cons c ![q, x]) +
      (LOp.pass ricL).eval D.P (D.N 1) ((Fin.cons c ![q, x] : Fin 3 → Fin n) ∘ Equiv.swap 0 1) +
      (-1 : ℝ) • (LOp.pass ricL).eval D.P (D.N 1) ((Fin.cons c ![q, x] : Fin 3 → Fin n) ∘ cm_σ)
      = _
  rw [h1, h2, h0, ← cm_cvric, ← cm_cvric, ← cm_cvric, neg_one_smul]
  ring

theorem cm_Ψdt (D : RFData R n) (p c q : Fin n) :
    ∑ x, D.P p x * cm_ΨL.eval D.P (D.N 1) (Fin.cons c ![q, x]) = -D.dt (D.Γ p c q) := by
  rw [D.dt_Γ, neg_neg]
  exact Finset.sum_congr rfl fun x _ => by rw [cm_Ψ]

theorem cm_E1a (D : RFData R n) {k : ℕ} (S : Ten R n k) (c : Fin n) (J : Fin k → Fin n) :
    (BOp.actAll k).eval D.P (fun K => cm_ΨL.eval D.P (D.N 1) (Fin.cons c K)) S J =
      -∑ l, ∑ p, D.dt (D.Γ p c (J l)) * S (Function.update J l p) := by
  rw [cm_actAll, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← neg_mul, ← cm_Ψdt, Finset.sum_mul]

theorem cm_E1 (D : RFData R n) {k : ℕ} (S : Ten R n k) (c : Fin n) (J : Fin k → Fin n) :
    (E1op k).eval D.P (D.N 1) S (Fin.cons c J) =
      -∑ l, ∑ p, D.dt (D.Γ p c (J l)) * S (Function.update J l p) +
        ∑ a, ∑ b, D.P a b * (BOp.passL (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 1) S
          (Fin.cons a (Fin.cons b (Fin.cons c J))) := by
  rw [← cm_E1a D S c J]
  rfl

theorem cm_E2 (D : RFData R n) {k : ℕ} (S : Ten R n k) (c : Fin n) (J : Fin k → Fin n) :
    (E2op k).eval D.P (D.N 0) (D.cv S) (Fin.cons c J) =
      ∑ a, ∑ b, D.P a b * (BOp.passL (BOp.passL (BOp.actAll (k + 1)))).eval D.P (D.N 0) (D.cv S)
          (Fin.cons a (Fin.cons c (Fin.cons b J))) +
        ∑ a, ∑ b, D.P a b * (BOp.passR (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 0)
          (D.cv S) (Fin.cons a (Fin.cons b (Fin.cons c J))) := by
  show ∑ a, ∑ b, D.P a b * (BOp.passL (BOp.passL (BOp.actAll (k + 1)))).eval D.P (D.N 0) (D.cv S)
          ((Fin.cons a (Fin.cons b (Fin.cons c J)) : Fin (k + 1 + 1 + 1) → Fin n) ∘
            Equiv.swap (0 : Fin (k + 1 + 1)).succ (0 : Fin (k + 1)).succ.succ) +
        ∑ a, ∑ b, D.P a b * (BOp.passR (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 0)
          (D.cv S) (Fin.cons a (Fin.cons b (Fin.cons c J))) = _
  simp only [cm_swap12]

/-- The Ricci identity for `S`, differentiated once, with the Leibniz rule. -/
theorem cm_K2 (D : RFData R n) {k : ℕ} (S : Ten R n k) (a b c : Fin n) (J : Fin k → Fin n) :
    D.cv (D.cv (D.cv S)) (Fin.cons a (Fin.cons c (Fin.cons b J))) -
        D.cv (D.cv (D.cv S)) (Fin.cons a (Fin.cons b (Fin.cons c J))) =
      (BOp.passL (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 1) S
          (Fin.cons a (Fin.cons b (Fin.cons c J))) +
        (BOp.passR (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 0) (D.cv S)
          (Fin.cons a (Fin.cons b (Fin.cons c J))) := by
  have hW : ((fun K : Fin (k + 1 + 1) → Fin n =>
        D.cv (D.cv S) (K ∘ Equiv.swap 0 (0 : Fin (k + 1)).succ)) : Ten R n (k + 1 + 1)) -
      D.cv (D.cv S) = (BOp.passL (BOp.passL (BOp.actAll k))).eval D.P (D.N 0) S := by
    funext K
    obtain ⟨x, K', rfl⟩ : ∃ x K', K = Fin.cons x K' :=
      ⟨K 0, Fin.tail K, (Fin.cons_self_tail K).symm⟩
    obtain ⟨y, K'', rfl⟩ : ∃ y K'', K' = Fin.cons y K'' :=
      ⟨K' 0, Fin.tail K', (Fin.cons_self_tail K').symm⟩
    simp only [Pi.sub_apply, cm_swap01, cm_RS]
    linear_combination -(D.ricci_id S x y K'')
  have h := congrFun (BOp.cv_eval D (BOp.passL (BOp.passL (BOp.actAll k))) (D.N 0) S)
    (Fin.cons a (Fin.cons b (Fin.cons c J)))
  rw [← hW, D.cv_sub, Pi.sub_apply, D.cv_reindex, cm_swap01] at h
  exact h

/-- The commutator of the two orders of differentiation, per pair `(a, b)`. -/
theorem cm_K (D : RFData R n) {k : ℕ} (S : Ten R n k) (a b c : Fin n) (J : Fin k → Fin n) :
    D.cv (D.cv (D.cv S)) (Fin.cons a (Fin.cons b (Fin.cons c J))) -
        D.cv (D.cv (D.cv S)) (Fin.cons c (Fin.cons a (Fin.cons b J))) =
      -((BOp.passL (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 1) S
          (Fin.cons a (Fin.cons b (Fin.cons c J))) +
        (BOp.passR (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 0) (D.cv S)
          (Fin.cons a (Fin.cons b (Fin.cons c J)))) -
      (BOp.passL (BOp.passL (BOp.actAll (k + 1)))).eval D.P (D.N 0) (D.cv S)
          (Fin.cons a (Fin.cons c (Fin.cons b J))) := by
  have h1 := D.ricci_id (D.cv S) a c (Fin.cons b J)
  rw [← cm_RS D (D.cv S) a c (Fin.cons b J)] at h1
  have h2 := cm_K2 D S a b c J
  linear_combination h1 - h2

/-- The left side `(∂ₜ - Δ) ∇S`, expanded. -/
theorem cm_heat_lhs (D : RFData R n) {k : ℕ} (S : Ten R n k) (c : Fin n) (J : Fin k → Fin n) :
    D.heat (D.cv S) (Fin.cons c J) =
      D.cv (dtT D.dt S) (Fin.cons c J) -
        ∑ l, ∑ p, D.dt (D.Γ p c (J l)) * S (Function.update J l p) -
        ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.cv S)) (Fin.cons a (Fin.cons b (Fin.cons c J))) := by
  show D.dt (D.cv S (Fin.cons c J)) -
      ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.cv S)) (Fin.cons a (Fin.cons b (Fin.cons c J))) = _
  rw [D.dt_cv]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]

/-- `∇ (∂ₜ - Δ) S`, expanded. -/
theorem cm_cv_heat (D : RFData R n) {k : ℕ} (S : Ten R n k) (c : Fin n) (J : Fin k → Fin n) :
    D.cv (D.heat S) (Fin.cons c J) =
      D.cv (dtT D.dt S) (Fin.cons c J) -
        ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.cv S)) (Fin.cons c (Fin.cons a (Fin.cons b J))) := by
  have h : D.heat S = dtT D.dt S - contr D.P (D.cv (D.cv S)) := rfl
  rw [h, D.cv_sub, Pi.sub_apply, D.cv_contr]

end Helpers

namespace RFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (D : RFData R n)

theorem heat_cv {k : ℕ} (S : Ten R n k) :
    D.heat (D.cv S) = fun I => D.cv (D.heat S) I + (E1op k).eval D.P (D.N 1) S I +
      (E2op k).eval D.P (D.N 0) (D.cv S) I := by
  funext I
  obtain ⟨c, J, rfl⟩ : ∃ c J, I = Fin.cons c J :=
    ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
  show D.heat (D.cv S) (Fin.cons c J) = D.cv (D.heat S) (Fin.cons c J) +
      (E1op k).eval D.P (D.N 1) S (Fin.cons c J) +
      (E2op k).eval D.P (D.N 0) (D.cv S) (Fin.cons c J)
  rw [cm_heat_lhs D S c J, cm_cv_heat D S c J, cm_E1 D S c J, cm_E2 D S c J]
  have hsum :
      ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.cv S)) (Fin.cons a (Fin.cons b (Fin.cons c J))) =
        ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.cv S)) (Fin.cons c (Fin.cons a (Fin.cons b J))) -
        ∑ a, ∑ b, D.P a b * (BOp.passL (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 1)
          S (Fin.cons a (Fin.cons b (Fin.cons c J))) -
        ∑ a, ∑ b, D.P a b * (BOp.passL (BOp.passL (BOp.actAll (k + 1)))).eval D.P (D.N 0)
          (D.cv S) (Fin.cons a (Fin.cons c (Fin.cons b J))) -
        ∑ a, ∑ b, D.P a b * (BOp.passR (BOp.passL (BOp.passL (BOp.actAll k)))).eval D.P (D.N 0)
          (D.cv S) (Fin.cons a (Fin.cons b (Fin.cons c J))) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    linear_combination D.P a b * cm_K D S a b c J
  linear_combination -hsum

end RFData

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
