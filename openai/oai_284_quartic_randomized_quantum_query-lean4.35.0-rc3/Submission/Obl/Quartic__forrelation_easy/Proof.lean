import Submission.Obl.Quartic__forrelation_easy.Arithmetic
import Submission.Lib.BooleanCircuit

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__forrelation_easy

def EasyStatement : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 1 ≤ c ∧ ∀ t : ℕ,
    ∃ (S : ℕ) (E : (Fin ((k + 2) * (4 ^ t)) → Bool) → Fin S → Bool)
      (V : Fin (S + 2) →
        QueryComplexity.DecisionTree (((k + 2) * (4 ^ t)) + S + 1)),
      S ≤ c * (4 ^ t) * (t + 1) ^ 2 ∧
      (∀ j, (V j).depth ≤ 3) ∧
      (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (y : Fin S → Bool) (b : Bool),
        (promise k t a = some b ∧ y = E a) ↔
          ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) ∧
      ∀ d : ℕ, ∃ (w q : ℕ)
        (B : QueryComplexity.QuantumAlgorithm ((k + 2) * (4 ^ t)) w q),
        q ≤ c * (d + 1) ∧
        ∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (b : Bool),
          promise k t a = some b →
            (if b then 1 - B.acceptProb a else B.acceptProb a) ≤ (1 / 4 : ℝ) ^ d

/-- Assemble the four mathematical stages; a completed stage can be supplied directly as a proved helper. All transcript verification
is proved in the accepted BooleanCircuit library; the other work here is arithmetic and constants. -/
theorem assemble (hprojection : ProjectionStatement)
    (hamplification : AmplificationStatement)
    (hwalsh : WalshProgramStatement)
    (hcompiler : BooleanCompilerStatement) : EasyStatement := by
  rcases hcompiler with ⟨C, hC, compile⟩
  intro k
  rcases hwalsh k with ⟨A, hA, programs⟩
  let delta : ℝ := 1 / (2 : ℝ) ^ (5 * (k + 2))
  have hdpos : 0 < delta := threshold_pos k
  have hdle : delta ≤ 1 := threshold_le_one k
  have hepspos : 0 < delta ^ 2 := by positivity
  have hepsle : delta ^ 2 ≤ 1 := by nlinarith
  rcases hamplification (delta ^ 2) hepspos hepsle with ⟨R, hR, amplify⟩
  let cT : ℕ := C * (k + A + 3) * (A + 6 * k + 14)
  let c : ℕ := 1 + cT + R * (2 * (k + 2))
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hcT : cT ≤ c := by dsimp [c]; omega
  have hcQ : R * (2 * (k + 2)) ≤ c := by dsimp [c]; omega
  refine ⟨c, hc, ?_⟩
  intro t
  have hm : 1 ≤ (4 : ℕ) ^ t := one_le_pow₀ (by norm_num)
  have hn : 1 ≤ (k + 2) * (4 ^ t) := by nlinarith
  have hL : 1 ≤ A * (t + 1) := by nlinarith
  rcases programs t with ⟨s, op, left, right, control, out, v, hs, hspec, hbound, hnum⟩
  rcases compile ((k + 2) * (4 ^ t)) s (A * (t + 1))
    (t * (k + 3)) (5 * (k + 2)) hn hL op left right control out v hspec hbound with
    ⟨G, opB, leftB, rightB, domain, answer, e, hG, hBspec, houtputs⟩
  rcases hBspec with ⟨hleft, hright, hinputs, hgates⟩
  let table : Submission.Lib.BooleanCircuit.GateTable ((k + 2) * (4 ^ t)) G :=
    ⟨opB, leftB, rightB, hleft, hright⟩
  have hp : ∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (b : Bool),
      promise k t a = some b ↔ e a domain = true ∧ e a answer = b := by
    intro a b
    rw [promise_eq_integer v out hnum]
    exact houtputs a b
  rcases table.verifies_values domain answer e hinputs hgates (promise k t) hp with
    ⟨E, V, hdepth, hverify⟩
  refine ⟨G, E, V, ?_, hdepth, hverify, ?_⟩
  · calc
      G ≤ cT * (4 ^ t) * (t + 1) ^ 2 :=
        transcript_size_bound k t A C s G hs hG
      _ ≤ c * (4 ^ t) * (t + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcT)
  · rcases hprojection k t with ⟨w, q, A0, hq, hprob⟩
    have hgap : ∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (b : Bool),
        promise k t a = some b →
          (if b then delta ^ 2 ≤ A0.acceptProb a
            else A0.acceptProb a ≤ delta ^ 2 / 4) := by
      intro a b hab
      rw [hprob a]
      exact promise_gap k t a b hab
    intro d
    rcases amplify ((k + 2) * (4 ^ t)) w q (promise k t) A0 hn hgap d with
      ⟨W, Q, B, hQ, herror⟩
    refine ⟨W, Q, B, ?_, herror⟩
    calc
      Q ≤ R * q * (d + 1) := hQ
      _ ≤ R * (2 * (k + 2)) * (d + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left R hq)
      _ ≤ c * (d + 1) := Nat.mul_le_mul_right _ hcQ

end Submission.Obl.Quartic__forrelation_easy
