import Submission.Obl.Quartic__coherent_uniform_tests.Tensor

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace Submission.Obl.Quartic__coherent_uniform_tests
open Matrix

variable {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

theorem permGate_single (e : Equiv.Perm α) (s : α) :
    (permGate e).val *ᵥ Pi.single s 1 = Pi.single (e s) 1 := by
  rw [permGate_apply]
  ext t
  simp only [Pi.single_apply, Function.comp_apply, Equiv.symm_apply_eq]

/-- A logical state with the physical query index and answer bit clean. -/
def clean (i : Fin n) (v : α → ℝ) : (Fin n × Bool) × α → ℝ :=
  tensor (Pi.single (i, false) 1) v

theorem clean_single (i : Fin n) (s : α) :
    clean i (Pi.single s 1) = Pi.single ((i, false), s) 1 := tensor_single _ _

theorem clean_expand (i : Fin n) (v : α → ℝ) :
    clean i v = ∑ s, v s • Pi.single ((i, false), s) 1 := by
  ext ⟨a, s⟩
  by_cases ha : a = (i, false)
  · subst a
    simp [clean, tensor, Pi.single_apply, Prod.ext_iff, eq_comm]
  · have hn : ∀ t : α, (a, s) ≠ ((i, false), t) := by
      intro t he
      exact ha (congrArg Prod.fst he)
    simp [clean, tensor, Pi.single_apply, ha, hn]

theorem clean_sum {γ : Type*} (s : Finset γ) (v : γ → α → ℝ) (i : Fin n) :
    clean i (∑ t ∈ s, v t) = ∑ t ∈ s, clean i (v t) := by
  ext a
  simp [clean, tensor, Finset.mul_sum]

theorem clean_smul (i : Fin n) (c : ℝ) (v : α → ℝ) :
    clean i (c • v) = c • clean i v := by
  ext a
  simp [clean, tensor]
  ring

theorem clean_mulVec_of_single (i : Fin n)
    (A : Matrix ((Fin n × Bool) × α) ((Fin n × Bool) × α) ℝ)
    (B : Matrix α α ℝ)
    (h : ∀ s, A *ᵥ Pi.single ((i, false), s) 1 = clean i (B *ᵥ Pi.single s 1))
    (v : α → ℝ) : A *ᵥ clean i v = clean i (B *ᵥ v) := by
  rw [clean_expand, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, h]
  have he : B *ᵥ v = ∑ s, v s • (B *ᵥ Pi.single s 1) := by
    ext a
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [he, clean_sum]
  simp_rw [clean_smul]

/-- The physical oracle, with an arbitrary finite workspace alphabet. -/
def physicalOraclePerm (x : Fin n → Bool) : Equiv.Perm ((Fin n × Bool) × α) :=
  Equiv.mk (fun s => ((s.1.1, xor s.1.2 (x s.1.1)), s.2))
    (fun s => ((s.1.1, xor s.1.2 (x s.1.1)), s.2))
    (by rintro ⟨⟨i, b⟩, z⟩; simp [Bool.xor_assoc])
    (by rintro ⟨⟨i, b⟩, z⟩; simp [Bool.xor_assoc])

def physicalOracle (x : Fin n → Bool) : Gate ((Fin n × Bool) × α) :=
  permGate (physicalOraclePerm x)

/-- Route a logical address to the physical query index. -/
def route (i : Fin n) (address : α → Fin n) : Equiv.Perm ((Fin n × Bool) × α) :=
  Equiv.mk (fun s => ((Equiv.swap i (address s.2) s.1.1, s.1.2), s.2))
    (fun s => ((Equiv.swap i (address s.2) s.1.1, s.1.2), s.2))
    (by intro s; simp)
    (by intro s; simp)

def flipWithAnswer (Q : BitQuery n α) : Equiv.Perm ((Fin n × Bool) × α) :=
  Equiv.mk (fun s => (s.1, if s.1.2 then Q.flip s.2 else s.2))
    (fun s => (s.1, if s.1.2 then Q.flip s.2 else s.2))
    (by rintro ⟨⟨i, b⟩, z⟩; cases b <;> simp [Q.twice z])
    (by rintro ⟨⟨i, b⟩, z⟩; cases b <;> simp [Q.twice z])

def queryWord (i : Fin n) (Q : BitQuery n α) : QueryWord (Gate ((Fin n × Bool) × α)) :=
  .step (.step (.start (permGate (route i Q.address))) (permGate (flipWithAnswer Q)))
    (permGate (route i Q.address))

theorem queryWord_single (i : Fin n) (Q : BitQuery n α) (x : Fin n → Bool) (s : α) :
    ((queryWord i Q).eval (physicalOracle x)).val *ᵥ Pi.single ((i, false), s) 1 =
      Pi.single ((i, false), Q.apply x s) 1 := by
  simp only [queryWord, QueryWord.eval, gate_mul_apply, physicalOracle, permGate_single]
  congr 1
  cases h : x (Q.address s) <;>
    simp [route, physicalOraclePerm, flipWithAnswer, BitQuery.apply, h, Q.address_flip]

namespace Program

def compile (i : Fin n) : Program n α → QueryWord (Gate ((Fin n × Bool) × α))
  | .pure U => .start (blockGate fun _ : Fin n × Bool => U)
  | .query Q => queryWord i Q
  | .seq P Q => (P.compile i).concat (Q.compile i)

@[simp] theorem compile_cost (P : Program n α) (i : Fin n) :
    (P.compile i).cost = P.cost := by
  induction P <;> simp_all [compile, cost, queryWord, QueryWord.cost]

theorem compile_run (P : Program n α) (i : Fin n) (x : Fin n → Bool) (v : α → ℝ) :
    ((P.compile i).eval (physicalOracle x)).val *ᵥ clean i v =
      clean i ((P.run x).val *ᵥ v) := by
  induction P generalizing v with
  | pure U =>
    exact Program.run_right_tensor (.pure U) x (Pi.single (i, false) 1) v
  | query Q =>
    apply clean_mulVec_of_single
    intro s
    rw [compile, run, queryWord_single, permGate_single, clean_single]
    rfl
  | seq P Q ihP ihQ =>
    simp only [compile, QueryWord.eval_concat, gate_mul_apply, run]
    rw [ihP, ihQ]

end Program
end Submission.Obl.Quartic__coherent_uniform_tests
