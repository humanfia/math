import Submission.Obl.Quartic__coherent_uniform_tests.Gates

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.Quartic__coherent_uniform_tests

/-- A finite sequence of input-independent gates separated by oracle calls. -/
inductive QueryWord (G : Type*) where
  | start : G → QueryWord G
  | step : QueryWord G → G → QueryWord G

namespace QueryWord

variable {G H : Type*} [Monoid G] [Monoid H]

def cost : QueryWord G → ℕ
  | .start _ => 0
  | .step S _ => S.cost + 1

def eval (O : G) : QueryWord G → G
  | .start U => U
  | .step S U => U * O * S.eval O

def post : QueryWord G → G → QueryWord G
  | .start U, V => .start (V * U)
  | .step S U, V => .step S (V * U)

@[simp] theorem cost_post (S : QueryWord G) (U : G) : (S.post U).cost = S.cost := by
  cases S <;> rfl

@[simp] theorem eval_post (S : QueryWord G) (U O : G) :
    (S.post U).eval O = U * S.eval O := by
  cases S <;> simp [post, eval, mul_assoc]

/-- Run S first and T second, merging the two adjacent free gates. -/
def concat (S : QueryWord G) : QueryWord G → QueryWord G
  | .start U => S.post U
  | .step T U => .step (S.concat T) U

@[simp] theorem cost_concat (S T : QueryWord G) : (S.concat T).cost = S.cost + T.cost := by
  induction T with
  | start U => simp [concat, cost]
  | step T U ih => simp [concat, cost, ih, Nat.add_assoc]

@[simp] theorem eval_concat (S T : QueryWord G) (O : G) :
    (S.concat T).eval O = T.eval O * S.eval O := by
  induction T with
  | start U => simp [concat, eval]
  | step T U ih => simp [concat, eval, ih, mul_assoc]

def between : QueryWord G → ℕ → G
  | .start U, _ => U
  | .step S U, t => if t = S.cost + 1 then U else S.between t

def productAfter (U : ℕ → G) (O : G) : ℕ → G
  | 0 => U 0
  | t + 1 => U (t + 1) * O * productAfter U O t

theorem productAfter_congr (U V : ℕ → G) (O : G) (t : ℕ)
    (h : ∀ s, s ≤ t → U s = V s) : productAfter U O t = productAfter V O t := by
  induction t with
  | zero => exact h 0 le_rfl
  | succ t ih =>
    simp only [productAfter]
    rw [h (t + 1) le_rfl, ih (fun s hs => h s (by omega))]

theorem productAfter_between (S : QueryWord G) (O : G) :
    productAfter S.between O S.cost = S.eval O := by
  induction S with
  | start U => rfl
  | step S U ih =>
    simp only [cost, productAfter, between, ite_true, eq_self, eval]
    rw [productAfter_congr _ S.between O S.cost (by
      intro t ht
      exact if_neg (by omega)), ih]

def map (f : G → H) : QueryWord G → QueryWord H
  | .start U => .start (f U)
  | .step S U => .step (S.map f) (f U)

@[simp] theorem cost_map (f : G → H) (S : QueryWord G) : (S.map f).cost = S.cost := by
  induction S <;> simp_all [map, cost]

theorem eval_map (f : G →* H) (S : QueryWord G) (O : G) :
    (S.map f).eval (f O) = f (S.eval O) := by
  induction S <;> simp_all [map, eval]

end QueryWord
end Submission.Obl.Quartic__coherent_uniform_tests
