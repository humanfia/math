import Submission.Obl.Quartic__forrelation_easy.QuantumPrograms

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.Quartic__forrelation_easy

open scoped BigOperators Matrix

noncomputable section

section Oracle

variable {n w : ℕ}

def oracleFlip (x : Fin n → Bool) (s : QueryComplexity.QBasis n w) :
    QueryComplexity.QBasis n w := (s.1, xor s.2.1 (x s.1), s.2.2)

@[simp] theorem oracleFlip_involutive (x : Fin n → Bool) :
    Function.Involutive (oracleFlip (w := w) x) := by
  rintro ⟨i, b, z⟩
  cases b <;> cases h : x i <;> simp [oracleFlip, h]

@[simp] theorem oracleFlip_twice (x : Fin n → Bool) (s : QueryComplexity.QBasis n w) :
    oracleFlip x (oracleFlip x s) = s := oracleFlip_involutive x s

/-- The supplied bit oracle is a permutation unitary. -/
def oracleUnitary (x : Fin n → Bool) : Matrix.unitaryGroup (QueryComplexity.QBasis n w) ℂ :=
  permutationUnitary ⟨oracleFlip x, oracleFlip x, oracleFlip_involutive x, oracleFlip_involutive x⟩

@[simp] theorem oracleUnitary_val (x : Fin n → Bool) :
    (oracleUnitary (w := w) x : Matrix (QueryComplexity.QBasis n w)
      (QueryComplexity.QBasis n w) ℂ) = QueryComplexity.oracle x := by
  ext s t
  have h : oracleFlip x s = t ↔ s = oracleFlip x t := by
    constructor
    · intro h
      simpa using congrArg (oracleFlip x) h
    · intro h
      simpa using congrArg (oracleFlip x) h
  change (if oracleFlip x s = t then 1 else 0) =
    (if s = oracleFlip x t then 1 else 0)
  simp only [h]

@[simp] theorem oracle_mulVec (x : Fin n → Bool) (v : QueryComplexity.QBasis n w → ℂ) :
    Matrix.mulVec (QueryComplexity.oracle x) v = v ∘ oracleFlip x := by
  rw [← oracleUnitary_val (w := w)]
  exact permutationUnitary_mulVec
    ⟨oracleFlip x, oracleFlip x, oracleFlip_involutive x, oracleFlip_involutive x⟩ v

end Oracle

/-- A diagonal gate with arbitrary Boolean-controlled signs. -/
def signUnitary {B : Type*} [Fintype B] [DecidableEq B] (f : B → Bool) :
    Matrix.unitaryGroup B ℂ :=
  ⟨Matrix.diagonal (fun s => bitSign (f s)), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    by_cases h : i = j
    · subst j
      cases hf : f i <;>
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.diagonal, Matrix.one_apply, bitSign, hf]
    · simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.diagonal, Matrix.one_apply, h, Ne.symm h]⟩

@[simp] theorem signUnitary_mulVec {B : Type*} [Fintype B] [DecidableEq B]
    (f : B → Bool) (v : B → ℂ) :
    Matrix.mulVec (signUnitary f : Matrix B B ℂ) v = fun s => bitSign (f s) * v s := by
  ext s
  simp [signUnitary, Matrix.mulVec, dotProduct, Matrix.diagonal]

namespace PhaseProgram

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

private def workspaceEquiv : I ≃ Fin (Fintype.card I) := Fintype.equivFin I

/-- Embed a workspace with a clean query index and a clean answer bit. -/
def embed (i₀ : Fin n) (v : I → ℂ) : QueryComplexity.QBasis n (Fintype.card I) → ℂ :=
  tensorState (Pi.single i₀ 1)
    (tensorState (Pi.single false 1) (v ∘ (workspaceEquiv (I := I)).symm))

@[simp] theorem embed_apply (i₀ : Fin n) (v : I → ℂ)
    (i : Fin n) (b : Bool) (z : Fin (Fintype.card I)) :
    embed i₀ v (i, b, z) =
      if i = i₀ ∧ b = false then v ((workspaceEquiv (I := I)).symm z) else 0 := by
  by_cases hi : i = i₀ <;> cases b <;>
    simp [embed, tensorState, Pi.single_apply, hi]

/-- Lift an input-independent workspace gate to the physical registers. -/
def liftGate (U : Matrix.unitaryGroup I ℂ) :
    Matrix.unitaryGroup (QueryComplexity.QBasis n (Fintype.card I)) ℂ :=
  tensorUnitary 1 (tensorUnitary 1 (relabelUnitary workspaceEquiv U))

@[simp] theorem liftGate_embed (i₀ : Fin n) (U : Matrix.unitaryGroup I ℂ) (v : I → ℂ) :
    Matrix.mulVec (liftGate (n := n) U : Matrix (QueryComplexity.QBasis n (Fintype.card I))
      (QueryComplexity.QBasis n (Fintype.card I)) ℂ) (embed i₀ v) =
      embed i₀ (Matrix.mulVec (U : Matrix I I ℂ) v) := by
  simp only [liftGate, embed, tensorUnitary_mulVec,
    Matrix.UnitaryGroup.one_val, Matrix.one_mulVec, relabelUnitary_mulVec]

/-- Reversibly load a workspace-dependent address by swapping it with the clean index. -/
def addressEquiv (i₀ : Fin n) (addr : I → Fin n) :
    Equiv.Perm (QueryComplexity.QBasis n (Fintype.card I)) where
  toFun s := (Equiv.swap i₀ (addr (workspaceEquiv.symm s.2.2)) s.1, s.2)
  invFun s := (Equiv.swap i₀ (addr (workspaceEquiv.symm s.2.2)) s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

def addressGate (i₀ : Fin n) (addr : I → Fin n) := permutationUnitary (addressEquiv i₀ addr)

def answerSignGate (active : I → Bool) :
    Matrix.unitaryGroup (QueryComplexity.QBasis n (Fintype.card I)) ℂ :=
  signUnitary (fun s => active (workspaceEquiv.symm s.2.2) && s.2.1)

/-- Load, phase, and unload. Both oracle calls are standard bit queries. -/
theorem phase_query_embed (i₀ : Fin n) (active : I → Bool) (addr : I → Fin n)
    (x : Fin n → Bool) (v : I → ℂ) :
    Matrix.mulVec (addressGate i₀ addr : Matrix (QueryComplexity.QBasis n (Fintype.card I))
      (QueryComplexity.QBasis n (Fintype.card I)) ℂ)
      (Matrix.mulVec (QueryComplexity.oracle x)
        (Matrix.mulVec (answerSignGate (n := n) active : Matrix (QueryComplexity.QBasis n (Fintype.card I))
          (QueryComplexity.QBasis n (Fintype.card I)) ℂ)
          (Matrix.mulVec (QueryComplexity.oracle x)
            (Matrix.mulVec (addressGate i₀ addr : Matrix (QueryComplexity.QBasis n (Fintype.card I))
      (QueryComplexity.QBasis n (Fintype.card I)) ℂ) (embed i₀ v))))) =
      embed i₀ (fun i => bitSign (active i && x (addr i)) * v i) := by
  ext ⟨i, b, z⟩
  by_cases hi : i = i₀
  · subst i
    cases b <;> cases ha : active (workspaceEquiv.symm z) <;>
      cases hx : x (addr (workspaceEquiv.symm z)) <;>
      simp [addressGate, permutationUnitary_mulVec, oracle_mulVec,
        signUnitary_mulVec, answerSignGate, Function.comp_def, oracleFlip,
        addressEquiv, embed_apply, ha, hx]
  · cases b <;>
      simp [addressGate, permutationUnitary_mulVec, oracle_mulVec,
        signUnitary_mulVec, answerSignGate, Function.comp_def, oracleFlip,
        addressEquiv, embed_apply, hi]

/-- Compile a phase program to a standard oracle program. -/
def compile (i₀ : Fin n) : PhaseProgram n I →
    OracleProgram (QueryComplexity.QBasis n (Fintype.card I))
  | .nil => ⟨1, []⟩
  | .gate U p => (p.compile i₀).prependGate (liftGate U)
  | .query active addr p =>
    (((((p.compile i₀).prependGate (addressGate i₀ addr)).prependQuery).prependGate
      (answerSignGate active)).prependQuery).prependGate (addressGate i₀ addr)

@[simp] theorem compile_cost (p : PhaseProgram n I) (i₀ : Fin n) :
    (p.compile i₀).rest.length = 2 * p.cost := by
  induction p <;> simp_all [compile, cost, OracleProgram.prependGate,
    OracleProgram.prependQuery] <;> omega

@[simp] theorem compile_run (p : PhaseProgram n I) (i₀ : Fin n)
    (x : Fin n → Bool) (v : I → ℂ) :
    (p.compile i₀).run (QueryComplexity.oracle x) (embed i₀ v) =
      embed i₀ (p.run x v) := by
  induction p generalizing v with
  | nil => simp [compile, run, OracleProgram.run]
  | gate U p ih =>
    simp only [compile, run, OracleProgram.run_prependGate, liftGate_embed]
    exact ih _
  | query active addr p ih =>
    simp only [compile, run, OracleProgram.run_prependGate, OracleProgram.run_prependQuery]
    rw [phase_query_embed]
    exact ih _


/-- The clean-register embedding preserves every workspace measurement probability. -/
theorem embed_probability (i₀ : Fin n) (v : I → ℂ) (accept : I → Bool) :
    (∑ s : QueryComplexity.QBasis n (Fintype.card I),
      if accept (workspaceEquiv.symm s.2.2) then Complex.normSq (embed i₀ v s) else 0) =
      ∑ i, if accept i then Complex.normSq (v i) else 0 := by
  have h : (∑ s : QueryComplexity.QBasis n (Fintype.card I),
      if accept (workspaceEquiv.symm s.2.2) then Complex.normSq (embed i₀ v s) else 0) =
      ∑ z : Fin (Fintype.card I),
        if accept (workspaceEquiv.symm z) then Complex.normSq (v (workspaceEquiv.symm z)) else 0 := by
    simp [embed, tensorState, Pi.single_apply, Complex.normSq_mul,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases ha : accept (workspaceEquiv.symm z) = true <;> simp [ha, apply_ite]
  rw [h]
  exact (workspaceEquiv (I := I)).symm.sum_comp
    (fun i => if accept i then Complex.normSq (v i) else 0)

@[simp] theorem embed_single (i₀ : Fin n) (i : I) :
    embed i₀ (Pi.single i 1) = Pi.single (i₀, false, workspaceEquiv i) 1 := by
  ext ⟨j, b, z⟩
  by_cases hj : j = i₀ <;> cases b <;>
    simp [embed_apply, Pi.single_apply, Prod.ext_iff, hj, Equiv.eq_symm_apply, eq_comm]

/-- Every finite masked phase program is an algorithm in the supplied bit-oracle model. -/
theorem exists_algorithm (p : PhaseProgram n I) (i₀ : Fin n) (init : I)
    (accept : I → Bool) :
    ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm n w q),
      q = 2 * p.cost ∧ ∀ x : Fin n → Bool, A.acceptProb x =
        ∑ i, if accept i then Complex.normSq (p.run x (Pi.single init 1) i) else 0 := by
  let C := p.compile i₀
  let A := C.toAlgorithm (i₀, false, workspaceEquiv init)
    (fun s => accept (workspaceEquiv.symm s.2.2))
  refine ⟨Fintype.card I, C.rest.length, A, compile_cost p i₀, ?_⟩
  intro x
  have hstate : A.finalState x = embed i₀ (p.run x (Pi.single init 1)) := by
    dsimp [A]
    rw [OracleProgram.finalState_toAlgorithm, ← embed_single]
    exact compile_run p i₀ x (Pi.single init 1)
  change (∑ s, if accept (workspaceEquiv.symm s.2.2) then
    Complex.normSq (A.finalState x s) else 0) = _
  rw [hstate]
  exact embed_probability i₀ (p.run x (Pi.single init 1)) accept

end PhaseProgram

end

end Submission.Obl.Quartic__forrelation_easy
