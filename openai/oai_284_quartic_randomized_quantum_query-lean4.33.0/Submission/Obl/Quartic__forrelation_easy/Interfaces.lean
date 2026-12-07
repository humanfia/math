import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import ChallengeDeps

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__forrelation_easy

def phi (k t : ℕ) : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ :=
  (fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1))))

def numerator (k t : ℕ) : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℤ :=
  (fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℤ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℤ) else 1)))

def promise (k t : ℕ) : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool :=
  fun a => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi k t a then some true else if |phi k t a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none

def ProgramSpec (n s : ℕ) (op : Fin s → Fin 4)
    (left right : Fin s → Fin (n + s)) (control : Fin s → Fin n)
    (v : (Fin n → Bool) → Fin (n + s) → ℤ) : Prop :=
  ((∀ j : Fin s, (left j).val < n + j.val) ∧ (∀ j : Fin s, (right j).val < n + j.val) ∧ (∀ (a : Fin n → Bool) (i : Fin n), v a (Fin.castAdd s i) = (if a i then (-1 : ℤ) else 1)) ∧ (∀ (a : Fin n → Bool) (j : Fin s), v a (Fin.natAdd n j) = (if op j = 0 then v a (left j) + v a (right j) else if op j = 1 then v a (left j) - v a (right j) else if op j = 2 then (if a (control j) then -v a (left j) else v a (left j)) else 1)))

def BooleanSpec (n G : ℕ) (opB : Fin G → Bool → Bool → Bool)
    (leftB rightB : Fin G → Fin (n + G))
    (e : (Fin n → Bool) → Fin (n + G) → Bool) : Prop :=
  ((∀ j : Fin G, (leftB j).val < n + j.val) ∧ (∀ j : Fin G, (rightB j).val < n + j.val) ∧ (∀ (a : Fin n → Bool) (i : Fin n), e a (Fin.castAdd G i) = a i) ∧ (∀ (a : Fin n → Bool) (j : Fin G), e a (Fin.natAdd n j) = opB j (e a (leftB j)) (e a (rightB j))))

def integerPromise {n s : ℕ} (v : (Fin n → Bool) → Fin (n + s) → ℤ)
    (out : Fin (n + s)) (r h : ℕ) : (Fin n → Bool) → Option Bool :=
  (fun a => if (2 : ℤ) ^ r ≤ (2 : ℤ) ^ h * v a out then some true else if (2 : ℤ) ^ (h + 1) * |v a out| ≤ (2 : ℤ) ^ r then some false else none)

def ProjectionStatement : Prop :=
  ∀ (k t : ℕ), ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm ((k + 2) * (4 ^ t)) w q), q ≤ 2 * (k + 2) ∧ ∀ a : Fin ((k + 2) * (4 ^ t)) → Bool, A.acceptProb a = (phi k t a) ^ 2

def AmplificationStatement : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 → ∃ R : ℕ, 1 ≤ R ∧ ∀ (n w q : ℕ) (P : (Fin n → Bool) → Option Bool) (A : QueryComplexity.QuantumAlgorithm n w q), 1 ≤ n → (∀ (a : Fin n → Bool) (b : Bool), P a = some b → (if b then epsilon ≤ A.acceptProb a else A.acceptProb a ≤ epsilon / 4)) → ∀ d : ℕ, ∃ (W Q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W Q), Q ≤ R * q * (d + 1) ∧ ∀ (a : Fin n → Bool) (b : Bool), P a = some b → (if b then 1 - B.acceptProb a else B.acceptProb a) ≤ (1 / 4 : ℝ) ^ d

def WalshProgramStatement : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, 1 ≤ A ∧ ∀ t : ℕ, ∃ (s : ℕ) (op : Fin s → Fin 4) (left right : Fin s → Fin (((k + 2) * (4 ^ t)) + s)) (control : Fin s → Fin ((k + 2) * (4 ^ t))) (out : Fin (((k + 2) * (4 ^ t)) + s)) (v : (Fin ((k + 2) * (4 ^ t)) → Bool) → Fin (((k + 2) * (4 ^ t)) + s) → ℤ), s ≤ A * (4 ^ t) * (t + 1) ∧ ProgramSpec ((k + 2) * (4 ^ t)) s op left right control v ∧ (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (i : Fin (((k + 2) * (4 ^ t)) + s)), |v a i| < (2 : ℤ) ^ (A * (t + 1))) ∧ ∀ a : Fin ((k + 2) * (4 ^ t)) → Bool, v a out = numerator k t a

def BooleanCompilerStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (n s L r h : ℕ), 1 ≤ n → 1 ≤ L → ∀ (op : Fin s → Fin 4) (left right : Fin s → Fin (n + s)) (control : Fin s → Fin n) (out : Fin (n + s)) (v : (Fin n → Bool) → Fin (n + s) → ℤ), ProgramSpec n s op left right control v → (∀ (a : Fin n → Bool) (i : Fin (n + s)), |v a i| < (2 : ℤ) ^ L) → ∃ (G : ℕ) (opB : Fin G → Bool → Bool → Bool) (leftB rightB : Fin G → Fin (n + G)) (domain answer : Fin (n + G)) (e : (Fin n → Bool) → Fin (n + G) → Bool), G ≤ C * (n + s + 1) * (L + r + h + 1) ∧ BooleanSpec n G opB leftB rightB e ∧ ∀ (a : Fin n → Bool) (b : Bool), integerPromise v out r h a = some b ↔ e a domain = true ∧ e a answer = b

end Submission.Obl.Quartic__forrelation_easy
