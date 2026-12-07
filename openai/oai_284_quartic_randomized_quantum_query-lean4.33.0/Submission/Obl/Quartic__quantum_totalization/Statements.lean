import Submission.Obl.Quartic__quantum_totalization.Encoding

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Quartic__quantum_totalization

def ComparisonStatement : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ C b : ℕ, 1 ≤ C ∧
  ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)), 1 ≤ N → (∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q),
  q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b →
    (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) =>
    ((fun (Win : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → Fin (4 ^ t) → Prop) =>
      ((fun (rounds : ℕ) => ∃ (w q : ℕ) (comp : Fin (4 ^ t) → Fin (4 ^ t) →
    QueryComplexity.QuantumAlgorithm (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) w q),
  1 ≤ q ∧ (q : ℝ) ≤ (C : ℝ) * (t + 1 : ℝ) ^ b ∧
  (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i : Fin (4 ^ t)), (comp i i).acceptProb x = 0) ∧
  (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i j : Fin (4 ^ t)), i ≠ j →
    (comp i j).acceptProb x + (comp j i).acceptProb x = 1) ∧
  (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i : Fin (4 ^ t)), Win x i →
    ∀ j : Fin (4 ^ t), j ≠ i →
      1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x)) (Nat.ceil (Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2)))) (fun x i => ∃ s : Fin (40 * (t + 1)) → Bool,
  (∀ j, read x (Sum.inl (i, j)) = true) ∧
  (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧
    (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) =
      E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧
  (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b =>
    read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false)))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j)))

def SearchStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (n k d a : ℕ)
  (tests : Fin k → QueryComplexity.DecisionTree n),
  1 ≤ n → 1 ≤ k → (∀ j, (tests j).depth ≤ d) →
  ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm n w q),
    (q : ℝ) ≤ (C : ℝ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) * (a + 1 : ℝ) ∧
    (∀ x : Fin n → Bool, (∀ j, (tests j).eval x = true) → A.acceptProb x = 1) ∧
    (∀ x : Fin n → Bool, (∃ j, (tests j).eval x = false) →
      A.acceptProb x ≤ (1 / 4 : ℝ) ^ a)

def VerificationStatement : Prop :=
  (∃ C : ℕ, 1 ≤ C ∧ ∀ (n k d a : ℕ)
  (tests : Fin k → QueryComplexity.DecisionTree n),
  1 ≤ n → 1 ≤ k → (∀ j, (tests j).depth ≤ d) →
  ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm n w q),
    (q : ℝ) ≤ (C : ℝ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) * (a + 1 : ℝ) ∧
    (∀ x : Fin n → Bool, (∀ j, (tests j).eval x = true) → A.acceptProb x = 1) ∧
    (∀ x : Fin n → Bool, (∃ j, (tests j).eval x = false) →
      A.acceptProb x ≤ (1 / 4 : ℝ) ^ a)) → ∀ c : ℕ, 1 ≤ c → ∃ C b : ℕ, 1 ≤ C ∧
  ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool)
  (V : Fin (S + 2) → QueryComplexity.DecisionTree (N + S + 1)) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)),
  1 ≤ N → S ≤ c * (4 ^ t) * (t + 1) ^ 2 → (∀ j, (V j).depth ≤ 3) →
  (∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
    (P a = some b ∧ y = E a) ↔ ∀ j,
      (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) →
  (∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q),
  q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b →
    (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) =>
    ((fun (Win : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → Fin (4 ^ t) → Prop) =>
      ((fun (rounds : ℕ) => ∃ (w q : ℕ) (ver : Fin (4 ^ t) → QueryComplexity.QuantumAlgorithm (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) w q),
  (q : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b ∧
  (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i : Fin (4 ^ t)), Win x i →
    1 - 1 / (1000 * (rounds : ℝ)) ≤ (ver i).acceptProb x) ∧
  (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i : Fin (4 ^ t)), ¬ Win x i →
    (ver i).acceptProb x ≤ 1 / (1000 * (rounds : ℝ)))) (Nat.ceil (Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2)))) (fun x i => ∃ s : Fin (40 * (t + 1)) → Bool,
  (∀ j, read x (Sum.inl (i, j)) = true) ∧
  (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧
    (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) =
      E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧
  (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b =>
    read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false)))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j)))

def ListStatement : Prop :=
  ∀ (n m r w q v p : ℕ) (F : QueryComplexity.BoolFun n)
  (A : QueryComplexity.QuantumAlgorithm n w q)
  (output : QueryComplexity.QBasis n w → Finset (Fin m))
  (ver : Fin m → QueryComplexity.QuantumAlgorithm n v p) (delta eta : ℝ),
  1 ≤ n → 1 ≤ m → 1 ≤ r → 0 ≤ delta → 0 ≤ eta →
  delta + (r + 1 : ℝ) * eta ≤ 1 / 3 →
  (∀ s, (output s).card ≤ r) →
  (∀ x : Fin n → Bool, F x = false → ∀ i, (ver i).acceptProb x ≤ eta) →
  (∀ x : Fin n → Bool, F x = true → ∃ i : Fin m,
    1 - delta ≤ (∑ s, if i ∈ output s then Complex.normSq (A.finalState x s) else 0) ∧
    1 - eta ≤ (ver i).acceptProb x) →
  ∃ (W T : ℕ) (B : QueryComplexity.QuantumAlgorithm n W T),
    T ≤ q + 2 * r * (p + 1) ∧ B.Computes F

def TournamentStatement : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2))))

def TargetStatement : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2)))) → ∀ c : ℕ, 1 ≤ c → ∃ K b : ℕ, 1 ≤ K ∧ ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool) (V : Fin (S + 2) → QueryComplexity.DecisionTree (N + S + 1)) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)), 1 ≤ N → S ≤ c * (4 ^ t) * (t + 1) ^ 2 → (∀ j, (V j).depth ≤ 3) → (∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool), (P a = some b ∧ y = E a) ↔ ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) → (∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q), q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b → (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) => ((fun (F : QueryComplexity.BoolFun (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))))) => (QueryComplexity.Q F : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b) (fun x => (fun (p : Prop) => @decide p (Classical.propDecidable p)) (∃ (i : Fin (4 ^ t)) (s : Fin (40 * (t + 1)) → Bool), (∀ j, read x (Sum.inl (i, j)) = true) ∧ (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧ (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) = E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧ (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false))))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j)))

end Submission.Obl.Quartic__quantum_totalization
