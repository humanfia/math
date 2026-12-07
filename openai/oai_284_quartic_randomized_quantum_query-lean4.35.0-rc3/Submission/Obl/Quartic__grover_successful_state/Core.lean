import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
import ChallengeDeps

/-! Original proof work by x0009 in this tree, offered from here:o003.
The four original helper modules are included here under this obligation's namespace.
-/

/-! Elementary finite-dimensional facts about the standard bit-query model. -/

namespace Submission.Obl.Quartic__grover_successful_state

open Matrix

/-- The permutation of computational basis states performed by a bit query. -/
def oracleEquiv {n : ℕ} {κ : Type*} (x : Fin n → Bool) :
    (Fin n × Bool × κ) ≃ (Fin n × Bool × κ) where
  toFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  invFun s := (s.1, xor s.2.1 (x s.1), s.2.2)
  left_inv s := by rcases s with ⟨i, b, z⟩; simp
  right_inv s := by rcases s with ⟨i, b, z⟩; simp

/-- A basis permutation, considered as a unitary matrix. -/
noncomputable def permutationUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨Equiv.Perm.permMatrix ℂ e.symm, by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
    rw [← Matrix.permMatrix_mul]
    simp⟩

@[simp] theorem permutationUnitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ ι) (v : ι → ℂ) :
    (permutationUnitary e : Matrix ι ι ℂ) *ᵥ v = v ∘ e.symm := by
  exact Matrix.permMatrix_mulVec (R := ℂ) e.symm

@[simp] theorem permutationUnitary_refl {ι : Type*} [Fintype ι] [DecidableEq ι] :
    permutationUnitary (Equiv.refl ι) = 1 := by
  apply Subtype.ext
  exact Matrix.permMatrix_refl

theorem permutationUnitary_trans {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e f : ι ≃ ι) :
    permutationUnitary (e.trans f) = permutationUnitary f * permutationUnitary e := by
  apply Subtype.ext
  simp only [permutationUnitary, Matrix.UnitaryGroup.mul_val, ← Matrix.permMatrix_mul]
  rfl

/-- A bit query with an arbitrary finite type as the workspace register. -/
noncomputable def queryUnitary {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Bool) : Matrix.unitaryGroup (Fin n × Bool × κ) ℂ :=
  permutationUnitary (oracleEquiv x)

@[simp] theorem queryUnitary_mulVec {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Bool) (v : (Fin n × Bool × κ) → ℂ) :
    (queryUnitary (κ := κ) x : Matrix (Fin n × Bool × κ) (Fin n × Bool × κ) ℂ) *ᵥ v = v ∘ oracleEquiv x := by
  exact permutationUnitary_mulVec _ _

@[simp] theorem queryUnitary_mul_self {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Bool) : queryUnitary (κ := κ) x * queryUnitary x = 1 := by
  rw [queryUnitary, ← permutationUnitary_trans]
  have he : (oracleEquiv (κ := κ) x).trans (oracleEquiv x) = Equiv.refl _ := by
    apply Equiv.ext
    rintro ⟨i, b, z⟩
    simp [oracleEquiv]
  rw [he, permutationUnitary_refl]

@[simp] theorem queryUnitary_inv {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Bool) : (queryUnitary (κ := κ) x)⁻¹ = queryUnitary x := by
  have h := queryUnitary_mul_self (κ := κ) x
  calc
    (queryUnitary x)⁻¹ = (queryUnitary x)⁻¹ * (queryUnitary x * queryUnitary x) := by rw [h, mul_one]
    _ = queryUnitary x := by rw [← mul_assoc, inv_mul_cancel, one_mul]


/-- Matrix entries of a query on a workspace of any finite type. -/
theorem queryUnitary_apply {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : Fin n → Bool) (s t : Fin n × Bool × κ) :
    queryUnitary x s t = if s = oracleEquiv x t then 1 else 0 := by
  simp only [queryUnitary, permutationUnitary, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  simp only [Equiv.symm_apply_eq]

/-- The generic query matrix agrees exactly with the oracle in `ChallengeDeps`. -/
theorem queryUnitary_eq_oracle {n w : ℕ} (x : Fin n → Bool) :
    (queryUnitary (κ := Fin w) x : Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) = QueryComplexity.oracle x := by
  ext s t
  exact queryUnitary_apply x s t


theorem unitary_preserves_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (v z : ι → ℂ) :
    star ((U : Matrix ι ι ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ z) =
      star v ⬝ᵥ z := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, U.property.1, Matrix.vecMul_one]

theorem unitary_preserves_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    (∑ i, Complex.normSq (((U : Matrix ι ι ℂ) *ᵥ v) i)) =
      ∑ i, Complex.normSq (v i) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    dotProduct, Pi.star_apply, Complex.star_def] using unitary_preserves_dotProduct U v v

/-- Every state in a supplied quantum algorithm has total measurement mass one. -/
theorem stateAfter_normSq {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) (t : ℕ) :
    (∑ s, Complex.normSq (A.stateAfter x t s)) = 1 := by
  induction t with
  | zero =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, unitary_preserves_normSq]
    simp [Pi.single_apply]
  | succ t ht =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, unitary_preserves_normSq,
      ← queryUnitary_eq_oracle x, unitary_preserves_normSq, ht]

@[simp] theorem finalState_normSq {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) : (∑ s, Complex.normSq (A.finalState x s)) = 1 :=
  stateAfter_normSq A x q

theorem acceptProb_nonneg {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) : 0 ≤ A.acceptProb x := by
  apply Finset.sum_nonneg
  intro s _
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem acceptProb_le_one {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) : A.acceptProb x ≤ 1 := by
  rw [← finalState_normSq A x]
  apply Finset.sum_le_sum
  intro s _
  split <;> simp [Complex.normSq_nonneg]


end Submission.Obl.Quartic__grover_successful_state

/-! Finite circuits, with exact accounting for standard bit-oracle calls. -/

namespace Submission.Obl.Quartic__grover_successful_state

open Matrix

/-- An alternating sequence of fixed unitaries and standard bit queries. -/
structure QueryProgram (n : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] where
  queries : ℕ
  U : ℕ → Matrix.unitaryGroup (Fin n × Bool × κ) ℂ

namespace QueryProgram

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The complete operator after a specified number of queries. -/
noncomputable def operator (P : QueryProgram n κ) (x : Fin n → Bool) :
    ℕ → Matrix.unitaryGroup (Fin n × Bool × κ) ℂ
  | 0 => P.U 0
  | t + 1 => P.U (t + 1) * queryUnitary x * P.operator x t

/-- Insert an input-independent unitary before the program. -/
noncomputable def prependFixed (P : QueryProgram n κ)
    (V : Matrix.unitaryGroup (Fin n × Bool × κ) ℂ) : QueryProgram n κ where
  queries := P.queries
  U t := if t = 0 then P.U 0 * V else P.U t

/-- Insert a standard bit query before the program. -/
noncomputable def prependQuery (P : QueryProgram n κ) : QueryProgram n κ where
  queries := P.queries + 1
  U t := match t with
    | 0 => 1
    | t + 1 => P.U t

@[simp] theorem operator_prependFixed (P : QueryProgram n κ)
    (V : Matrix.unitaryGroup (Fin n × Bool × κ) ℂ) (x : Fin n → Bool) (t : ℕ) :
    (P.prependFixed V).operator x t = P.operator x t * V := by
  induction t with
  | zero => simp [operator, prependFixed]
  | succ t ht =>
    simp only [operator, ht]
    simp [prependFixed, mul_assoc]

@[simp] theorem operator_prependQuery_succ (P : QueryProgram n κ)
    (x : Fin n → Bool) (t : ℕ) :
    P.prependQuery.operator x (t + 1) = P.operator x t * queryUnitary x := by
  induction t with
  | zero => simp [operator, prependQuery]
  | succ t ht =>
    change P.U (t + 1) * queryUnitary x * P.prependQuery.operator x (t + 1) =
      P.operator x (t + 1) * queryUnitary x
    rw [ht]
    simp only [operator, mul_assoc]

/-- Read a program as an algorithm in the model of `ChallengeDeps`. -/
noncomputable def toAlgorithm {w : ℕ} (P : QueryProgram n (Fin w))
    (init : QueryComplexity.QBasis n w) (accept : QueryComplexity.QBasis n w → Bool) :
    QueryComplexity.QuantumAlgorithm n w P.queries where
  U := P.U
  init := init
  accept := accept

@[simp] theorem toAlgorithm_stateAfter {w : ℕ} (P : QueryProgram n (Fin w))
    (init : QueryComplexity.QBasis n w) (accept : QueryComplexity.QBasis n w → Bool)
    (x : Fin n → Bool) (t : ℕ) :
    (P.toAlgorithm init accept).stateAfter x t =
      (P.operator x t : Matrix _ _ ℂ) *ᵥ Pi.single init 1 := by
  induction t with
  | zero => rfl
  | succ t ht =>
    rw [QueryComplexity.QuantumAlgorithm.stateAfter, ht]
    simp only [toAlgorithm, operator, Matrix.UnitaryGroup.mul_val,
      Matrix.mulVec_mulVec, queryUnitary_eq_oracle, Matrix.mul_assoc]

@[simp] theorem toAlgorithm_finalState {w : ℕ} (P : QueryProgram n (Fin w))
    (init : QueryComplexity.QBasis n w) (accept : QueryComplexity.QBasis n w → Bool)
    (x : Fin n → Bool) :
    (P.toAlgorithm init accept).finalState x =
      (P.operator x P.queries : Matrix _ _ ℂ) *ᵥ Pi.single init 1 :=
  P.toAlgorithm_stateAfter init accept x P.queries

end QueryProgram

/-- One gate in a finite circuit. Only `query` uses the input oracle. -/
inductive QueryGate (n : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ]
  | fixed (U : Matrix.unitaryGroup (Fin n × Bool × κ) ℂ)
  | query

namespace QueryGate

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def cost : QueryGate n κ → ℕ
  | fixed _ => 0
  | query => 1

noncomputable def operator (x : Fin n → Bool) :
    QueryGate n κ → Matrix.unitaryGroup (Fin n × Bool × κ) ℂ
  | fixed U => U
  | query => queryUnitary x

noncomputable def inverse : QueryGate n κ → QueryGate n κ
  | fixed U => fixed U⁻¹
  | query => query

@[simp] theorem cost_inverse (g : QueryGate n κ) : g.inverse.cost = g.cost := by
  cases g <;> rfl

@[simp] theorem operator_inverse (g : QueryGate n κ) (x : Fin n → Bool) :
    g.inverse.operator x = (g.operator x)⁻¹ := by
  cases g <;> simp [inverse, operator]

end QueryGate

abbrev QueryCircuit (n : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :=
  List (QueryGate n κ)

namespace QueryCircuit

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def cost (C : QueryCircuit n κ) : ℕ := (C.map QueryGate.cost).sum

@[simp] theorem cost_nil : cost ([] : QueryCircuit n κ) = 0 := rfl

@[simp] theorem cost_cons (g : QueryGate n κ) (C : QueryCircuit n κ) :
    cost (g :: C) = g.cost + C.cost := rfl

/-- Gates are listed in the order in which they act. -/
noncomputable def operator (x : Fin n → Bool) :
    QueryCircuit n κ → Matrix.unitaryGroup (Fin n × Bool × κ) ℂ
  | [] => 1
  | g :: C => operator x C * g.operator x

/-- Compile a circuit into an alternating sequence, merging adjacent fixed gates. -/
noncomputable def compile : QueryCircuit n κ → QueryProgram n κ
  | [] => ⟨0, fun _ => 1⟩
  | QueryGate.fixed U :: C => (compile C).prependFixed U
  | QueryGate.query :: C => (compile C).prependQuery

@[simp] theorem compile_queries (C : QueryCircuit n κ) : C.compile.queries = C.cost := by
  induction C with
  | nil => rfl
  | cons g C hC =>
    cases g <;> simp [compile, cost, QueryGate.cost, QueryProgram.prependFixed,
      QueryProgram.prependQuery, hC, Nat.add_comm]

@[simp] theorem compile_operator (C : QueryCircuit n κ) (x : Fin n → Bool) :
    C.compile.operator x C.compile.queries = C.operator x := by
  induction C with
  | nil => rfl
  | cons g C hC =>
    cases g with
    | fixed U =>
      change ((compile C).prependFixed U).operator x (compile C).queries =
        operator x C * U
      rw [QueryProgram.operator_prependFixed, hC]
    | query =>
      change (compile C).prependQuery.operator x ((compile C).queries + 1) =
        operator x C * queryUnitary x
      rw [QueryProgram.operator_prependQuery_succ, hC]

@[simp] theorem cost_append (C D : QueryCircuit n κ) :
    (C ++ D).cost = C.cost + D.cost := by simp [cost]

@[simp] theorem operator_append (C D : QueryCircuit n κ) (x : Fin n → Bool) :
    (C ++ D).operator x = D.operator x * C.operator x := by
  induction C with
  | nil => simp [operator]
  | cons g C hC => simp [operator, hC, mul_assoc]

/-- Reverse a circuit, retaining the standard oracle as its own inverse. -/
noncomputable def inverse (C : QueryCircuit n κ) : QueryCircuit n κ :=
  C.reverse.map QueryGate.inverse

@[simp] theorem cost_inverse (C : QueryCircuit n κ) : C.inverse.cost = C.cost := by
  simp [inverse, cost, List.map_map, Function.comp_def]

@[simp] theorem operator_inverse (C : QueryCircuit n κ) (x : Fin n → Bool) :
    C.inverse.operator x = (C.operator x)⁻¹ := by
  induction C with
  | nil => simp [inverse, operator]
  | cons g C hC =>
    rw [inverse, List.reverse_cons, List.map_append, operator_append]
    simp only [List.map_cons, List.map_nil, operator, one_mul]
    change g.inverse.operator x * operator x (inverse C) =
      (operator x C * g.operator x)⁻¹
    rw [hC, QueryGate.operator_inverse, _root_.mul_inv_rev]

/-- Write the first `t` query steps of a supplied algorithm as an explicit circuit. -/
def ofAlgorithmSteps {w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q) :
    ℕ → QueryCircuit n (Fin w)
  | 0 => [QueryGate.fixed (A.U 0)]
  | t + 1 => ofAlgorithmSteps A t ++ [QueryGate.query, QueryGate.fixed (A.U (t + 1))]

@[simp] theorem cost_ofAlgorithmSteps {w q : ℕ}
    (A : QueryComplexity.QuantumAlgorithm n w q) (t : ℕ) :
    (ofAlgorithmSteps A t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ht => rw [ofAlgorithmSteps, cost_append, ht]; rfl

@[simp] theorem operator_ofAlgorithmSteps {w q : ℕ}
    (A : QueryComplexity.QuantumAlgorithm n w q) (x : Fin n → Bool) (t : ℕ) :
    (ofAlgorithmSteps A t).operator x =
      (QueryProgram.mk q A.U).operator x t := by
  induction t with
  | zero => simp [ofAlgorithmSteps, operator, QueryGate.operator, QueryProgram.operator]
  | succ t ht =>
    simp only [ofAlgorithmSteps, operator_append, ht, operator,
      QueryGate.operator, one_mul, QueryProgram.operator]

end QueryCircuit

end Submission.Obl.Quartic__grover_successful_state

/-! The two query-free reflections used in amplitude amplification. -/

namespace Submission.Obl.Quartic__grover_successful_state

open Matrix

/-- Flip the phase on a designated set of computational basis states. -/
noncomputable def phaseFlipUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (good : ι → Bool) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal (fun i => if good i then (-1 : ℂ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      cases h : good i <;> simp [h]
    · simp [hij]⟩

@[simp] theorem phaseFlipUnitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (good : ι → Bool) (v : ι → ℂ) (i : ι) :
    ((phaseFlipUnitary good : Matrix ι ι ℂ) *ᵥ v) i =
      if good i then -v i else v i := by
  change (Matrix.diagonal _ *ᵥ v) i = _
  rw [Matrix.mulVec_diagonal]
  cases good i <;> simp

/-- The reflection fixing one computational basis vector and negating its complement. -/
noncomputable def basisReflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : ι) : Matrix.unitaryGroup ι ℂ :=
  phaseFlipUnitary (fun i => decide (i ≠ init))

@[simp] theorem basisReflection_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : ι) (v : ι → ℂ) :
    (basisReflection init : Matrix ι ι ℂ) *ᵥ v =
      (2 * v init) • Pi.single init 1 - v := by
  ext i
  simp only [basisReflection, phaseFlipUnitary_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = init
  · subst i
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      Pi.single_eq_same, mul_one]
    ring
  · simp [hi]

/-- Conjugating the initial reflection gives reflection about the prepared state. -/
noncomputable def preparedReflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) : Matrix.unitaryGroup ι ℂ :=
  A * basisReflection init * A⁻¹

theorem inverse_mulVec_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) (v : ι → ℂ) :
    ((A⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ).mulVec v init =
      star ((A : Matrix ι ι ℂ) *ᵥ Pi.single init 1) ⬝ᵥ v := by
  simp only [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
    Matrix.mulVec_single_one, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Pi.star_apply]
  rfl

theorem preparedReflection_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) (v : ι → ℂ) :
    (preparedReflection A init : Matrix ι ι ℂ) *ᵥ v =
      (2 * (star ((A : Matrix ι ι ℂ) *ᵥ Pi.single init 1) ⬝ᵥ v)) •
        ((A : Matrix ι ι ℂ) *ᵥ Pi.single init 1) - v := by
  simp only [preparedReflection, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec]
  rw [basisReflection_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hinv : (A : Matrix ι ι ℂ) *ᵥ
      (((A⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec]
    change (((A * A⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ v) = v
    simp
  rw [hinv, inverse_mulVec_coordinate]

/-- The component supported on successful computational-basis outcomes. -/
def goodPart {ι : Type*} (good : ι → Bool) (v : ι → ℂ) : ι → ℂ :=
  fun i => if good i then v i else 0

noncomputable def successMass {ι : Type*} [Fintype ι]
    (good : ι → Bool) (v : ι → ℂ) : ℝ :=
  ∑ i, if good i then Complex.normSq (v i) else 0

@[simp] theorem goodPart_add_compl {ι : Type*} (good : ι → Bool) (v : ι → ℂ) :
    goodPart good v + goodPart (fun i => !good i) v = v := by
  ext i
  cases hi : good i <;> simp [goodPart, hi]

theorem successMass_add_compl {ι : Type*} [Fintype ι]
    (good : ι → Bool) (v : ι → ℂ) :
    successMass good v + successMass (fun i => !good i) v = ∑ i, Complex.normSq (v i) := by
  rw [successMass, successMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases good i <;> simp

theorem dotProduct_goodPart {ι : Type*} [Fintype ι]
    (good : ι → Bool) (v : ι → ℂ) :
    star v ⬝ᵥ goodPart good v = (successMass good v : ℂ) := by
  simp only [dotProduct, successMass, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : good i <;> simp [goodPart, hi, Complex.normSq_eq_conj_mul_self]

@[simp] theorem phaseFlipUnitary_combination {ι : Type*} [Fintype ι] [DecidableEq ι]
    (good : ι → Bool) (v : ι → ℂ) (a b : ℂ) :
    (phaseFlipUnitary good : Matrix ι ι ℂ) *ᵥ
      (a • goodPart good v + b • goodPart (fun i => !good i) v) =
        (-a) • goodPart good v + b • goodPart (fun i => !good i) v := by
  ext i
  rw [phaseFlipUnitary_mulVec]
  cases hi : good i <;> simp [hi, goodPart]

/-- One Grover step is a prepared-state reflection after a successful-subspace phase flip. -/
noncomputable def groverUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) (good : ι → Bool) :
    Matrix.unitaryGroup ι ℂ := preparedReflection A init * phaseFlipUnitary good

/-- Grover evolution stays in the span of the successful and unsuccessful components.
The coefficients are polynomials in the original success probability. -/
theorem groverUnitary_combination {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) (good : ι → Bool) (a b : ℂ) :
    let v := (A : Matrix ι ι ℂ) *ᵥ Pi.single init 1
    let p : ℂ := successMass good v
    (groverUnitary A init good : Matrix ι ι ℂ) *ᵥ
      (a • goodPart good v + b • goodPart (fun i => !good i) v) =
        ((1 - 2 * p) * a + 2 * (1 - p) * b) • goodPart good v +
          ((-2 * p) * a + (1 - 2 * p) * b) • goodPart (fun i => !good i) v := by
  dsimp only
  let v := (A : Matrix ι ι ℂ) *ᵥ Pi.single init 1
  have hmass : successMass good v + successMass (fun i => !good i) v = 1 := by
    rw [successMass_add_compl, unitary_preserves_normSq]
    simp [Pi.single_apply]
  have hbad : star v ⬝ᵥ goodPart (fun i => !good i) v =
      1 - (successMass good v : ℂ) := by
    rw [dotProduct_goodPart]
    have he : successMass (fun i => !good i) v = 1 - successMass good v := by
      exact eq_sub_of_add_eq' hmass
    rw [he, Complex.ofReal_sub, Complex.ofReal_one]
  rw [groverUnitary, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
    phaseFlipUnitary_combination, preparedReflection_mulVec]
  change (2 * (star v ⬝ᵥ ((-a) • goodPart good v + b • goodPart (fun i => !good i) v))) • v -
    ((-a) • goodPart good v + b • goodPart (fun i => !good i) v) = _
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_goodPart, hbad]
  ext i
  cases hi : good i <;> simp [goodPart, hi, smul_eq_mul, v] <;> ring

/-- Polynomial amplitudes of Grover iteration, before normalizing either component. -/
def groverCoefficients (p : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | t + 1 =>
    let ab := groverCoefficients p t
    ((1 - 2 * p) * ab.1 + 2 * (1 - p) * ab.2,
      (-2 * p) * ab.1 + (1 - 2 * p) * ab.2)

/-- All iterates have a scalar successful component and a scalar unsuccessful component. -/
theorem groverUnitary_pow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) (good : ι → Bool) (t : ℕ) :
    let v := (A : Matrix ι ι ℂ) *ᵥ Pi.single init 1
    let ab := groverCoefficients (successMass good v) t
    ((groverUnitary A init good ^ t : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ v =
      ab.1 • goodPart good v + ab.2 • goodPart (fun i => !good i) v := by
  dsimp only
  induction t with
  | zero => simp [groverCoefficients]
  | succ t ht =>
    rw [pow_succ', Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, ht]
    exact groverUnitary_combination A init good _ _

/-- The unnormalized probability of every successful basis outcome has the same multiplier. -/
theorem groverUnitary_success_distribution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.unitaryGroup ι ℂ) (init : ι) (good : ι → Bool) (t : ℕ) (i : ι) :
    let v := (A : Matrix ι ι ℂ) *ᵥ Pi.single init 1
    (if good i then Complex.normSq
      ((((groverUnitary A init good ^ t : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *ᵥ v) i)
    else 0) =
      Complex.normSq ((groverCoefficients (successMass good v) t).1) *
        (if good i then Complex.normSq (v i) else 0) := by
  dsimp only
  rw [groverUnitary_pow_mulVec]
  cases hi : good i <;> simp [hi, goodPart, Complex.normSq_mul]

namespace QueryCircuit

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A single Grover step built only from the preparation, its inverse, and free phase flips. -/
noncomputable def groverStep (C : QueryCircuit n κ) (init : Fin n × Bool × κ)
    (good : (Fin n × Bool × κ) → Bool) : QueryCircuit n κ :=
  [QueryGate.fixed (phaseFlipUnitary good)] ++ C.inverse ++
    [QueryGate.fixed (basisReflection init)] ++ C

@[simp] theorem cost_groverStep (C : QueryCircuit n κ) (init : Fin n × Bool × κ)
    (good : (Fin n × Bool × κ) → Bool) : (C.groverStep init good).cost = 2 * C.cost := by
  simp [groverStep, two_mul, QueryGate.cost]

@[simp] theorem operator_groverStep (C : QueryCircuit n κ) (init : Fin n × Bool × κ)
    (good : (Fin n × Bool × κ) → Bool) (x : Fin n → Bool) :
    (C.groverStep init good).operator x = groverUnitary (C.operator x) init good := by
  simp [groverStep, operator, QueryGate.operator, groverUnitary, preparedReflection, mul_assoc]

/-- Run the initial preparation, followed by a fixed number of Grover steps. -/
noncomputable def amplify (C : QueryCircuit n κ) (init : Fin n × Bool × κ)
    (good : (Fin n × Bool × κ) → Bool) : ℕ → QueryCircuit n κ
  | 0 => C
  | t + 1 => amplify C init good t ++ C.groverStep init good

@[simp] theorem cost_amplify (C : QueryCircuit n κ) (init : Fin n × Bool × κ)
    (good : (Fin n × Bool × κ) → Bool) (t : ℕ) :
    (C.amplify init good t).cost = (2 * t + 1) * C.cost := by
  induction t with
  | zero => simp [amplify]
  | succ t ht =>
    rw [amplify, cost_append, cost_groverStep, ht]
    ring

@[simp] theorem operator_amplify (C : QueryCircuit n κ) (init : Fin n × Bool × κ)
    (good : (Fin n × Bool × κ) → Bool) (x : Fin n → Bool) (t : ℕ) :
    (C.amplify init good t).operator x =
      groverUnitary (C.operator x) init good ^ t * C.operator x := by
  induction t with
  | zero => simp [amplify]
  | succ t ht =>
    rw [amplify, operator_append, operator_groverStep, ht, pow_succ', mul_assoc]

end QueryCircuit

end Submission.Obl.Quartic__grover_successful_state

/-! Exact fixed-length amplification of supplied standard-bit algorithms. -/

namespace Submission.Obl.Quartic__grover_successful_state

open Matrix

/-- The circuit extracted from an algorithm prepares exactly its supplied state. -/
theorem ofAlgorithmSteps_state {n w c : ℕ} (A : QueryComplexity.QuantumAlgorithm n w c)
    (x : Fin n → Bool) (t : ℕ) :
    ((QueryCircuit.ofAlgorithmSteps A t).operator x :
      Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) *ᵥ
        Pi.single A.init 1 = A.stateAfter x t := by
  rw [QueryCircuit.operator_ofAlgorithmSteps]
  exact (QueryProgram.toAlgorithm_stateAfter (QueryProgram.mk c A.U)
    A.init A.accept x t).symm

/-- Fixed-length amplification preserves the successful outcome distribution exactly,
and uses exactly `(2t+1)c` standard bit queries. -/
theorem exists_fixed_amplification {n w c : ℕ}
    (A : QueryComplexity.QuantumAlgorithm n w c) (t : ℕ) :
    ∃ (q : ℕ) (B : QueryComplexity.QuantumAlgorithm n w q),
      q = (2 * t + 1) * c ∧
      ∀ (x : Fin n → Bool) (s : QueryComplexity.QBasis n w),
        (if A.accept s then Complex.normSq (B.finalState x s) else 0) =
          Complex.normSq ((groverCoefficients (A.acceptProb x) t).1) *
            (if A.accept s then Complex.normSq (A.finalState x s) else 0) := by
  let C := QueryCircuit.ofAlgorithmSteps A c
  let D := C.amplify A.init A.accept t
  let P := D.compile
  refine ⟨P.queries, P.toAlgorithm A.init A.accept, ?_, ?_⟩
  · simp [P, D, C]
  · intro x s
    have hstate : (C.operator x :
        Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) *ᵥ
          Pi.single A.init 1 = A.finalState x := ofAlgorithmSteps_state A x c
    have hprob : successMass A.accept (A.finalState x) = A.acceptProb x := rfl
    rw [QueryProgram.toAlgorithm_finalState]
    change (if A.accept s then Complex.normSq
      (((D.compile.operator x D.compile.queries :
        Matrix (QueryComplexity.QBasis n w) (QueryComplexity.QBasis n w) ℂ) *ᵥ
          Pi.single A.init 1) s) else 0) = _
    rw [QueryCircuit.compile_operator]
    simp only [D, QueryCircuit.operator_amplify, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec]
    have h := groverUnitary_success_distribution (C.operator x) A.init A.accept t s
    simpa only [hstate, hprob] using h

end Submission.Obl.Quartic__grover_successful_state
