import Submission.Obl.Root.Asymptotics

set_option autoImplicit false
noncomputable section

open QueryComplexity

namespace Submission.Obl.Root

theorem prove_from_components
    (hard : ∀ k : ℕ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → ((fun (phi : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ((fun (P : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool) => ((fun (L : ℕ) => ∃ mu : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ, (∀ a, 0 ≤ mu a) ∧ (∑ a, mu a) = 1 ∧ (∀ a, P a = none → mu a = 0) ∧ ∀ T : QueryComplexity.DecisionTree ((k + 2) * (4 ^ t)), T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ (2 / 3 : ℝ)) (Nat.floor (((4 : ℝ) ^ t) ^ (1 - 1 / (k + 2 : ℝ)) / (t + 1 : ℝ) ^ 2)))) (fun a => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi a then some true else if |phi a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none))) ((fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))))
    (easy : ∀ k : ℕ, ∃ c : ℕ, 1 ≤ c ∧ ∀ t : ℕ, ((fun (phi : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ((fun (P : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool) => ∃ (S : ℕ) (E : (Fin ((k + 2) * (4 ^ t)) → Bool) → Fin S → Bool) (V : Fin (S + 2) → QueryComplexity.DecisionTree (((k + 2) * (4 ^ t)) + S + 1)), S ≤ c * (4 ^ t) * (t + 1) ^ 2 ∧ (∀ j, (V j).depth ≤ 3) ∧ (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (y : Fin S → Bool) (b : Bool), (P a = some b ∧ y = E a) ↔ ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) ∧ ∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm ((k + 2) * (4 ^ t)) w q), q ≤ c * (d + 1) ∧ ∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (b : Bool), P a = some b → (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) (fun a => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi a then some true else if |phi a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none))) ((fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))))
    (tournament : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2))))
    (quantum : (∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2)))) → ∀ c : ℕ, 1 ≤ c → ∃ K b : ℕ, 1 ≤ K ∧ ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool) (V : Fin (S + 2) → QueryComplexity.DecisionTree (N + S + 1)) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)), 1 ≤ N → S ≤ c * (4 ^ t) * (t + 1) ^ 2 → (∀ j, (V j).depth ≤ 3) → (∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool), (P a = some b ∧ y = E a) ↔ ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) → (∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q), q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b → (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) => ((fun (F : QueryComplexity.BoolFun (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))))) => (QueryComplexity.Q F : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b) (fun x => (fun (p : Prop) => @decide p (Classical.propDecidable p)) (∃ (i : Fin (4 ^ t)) (s : Fin (40 * (t + 1)) → Bool), (∀ j, read x (Sum.inl (i, j)) = true) ∧ (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧ (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) = E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧ (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false))))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j))))
    (product : ∀ (n r L : ℕ) (P : (Fin n → Bool) → Option Bool) (mu : (Fin n → Bool) → ℝ) (beta : ℝ), (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → 0 ≤ beta → beta ≤ 1 → (∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ beta) → ∀ (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool), ((fun (step : (Fin r → Fin n → Bool) → List Bool → List Bool) => (∀ (U : Fin r → Fin n → Bool) (h : Fin r), (∑ q ∈ Finset.range (r * L), if (next ((step U)^[q] [])).map Prod.fst = some h then 1 else 0) ≤ L) → (∑ U : Fin r → Fin n → Bool, (∏ h : Fin r, mu (U h)) * (if ∀ h : Fin r, P (U h) = some (guess ((step U)^[r * L] []) h) then (1 : ℝ) else 0)) ≤ beta ^ r) (fun U hist => match next hist with | none => hist | some (h, j) => hist ++ [U h j])))
    (randomized : (∀ (n r L : ℕ) (P : (Fin n → Bool) → Option Bool) (mu : (Fin n → Bool) → ℝ) (beta : ℝ), (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → 0 ≤ beta → beta ≤ 1 → (∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ beta) → ∀ (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool), ((fun (step : (Fin r → Fin n → Bool) → List Bool → List Bool) => (∀ (U : Fin r → Fin n → Bool) (h : Fin r), (∑ q ∈ Finset.range (r * L), if (next ((step U)^[q] [])).map Prod.fst = some h then 1 else 0) ≤ L) → (∑ U : Fin r → Fin n → Bool, (∏ h : Fin r, mu (U h)) * (if ∀ h : Fin r, P (U h) = some (guess ((step U)^[r * L] []) h) then (1 : ℝ) else 0)) ≤ beta ^ r) (fun U hist => match next hist with | none => hist | some (h, j) => hist ++ [U h j]))) → ∀ (t N S L : ℕ) (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)) (mu : (Fin N → Bool) → ℝ), 1 ≤ t → 1 ≤ L → L ≤ 4 ^ t → (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → (∀ a, P a = none → mu a = 0) → (∀ T : QueryComplexity.DecisionTree N, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ (2 / 3 : ℝ)) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) => ((fun (F : QueryComplexity.BoolFun (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))))) => (4 ^ t) * L / 100 < QueryComplexity.R F) (fun x => (fun (p : Prop) => @decide p (Classical.propDecidable p)) (∃ (i : Fin (4 ^ t)) (s : Fin (40 * (t + 1)) → Bool), (∀ j, read x (Sum.inl (i, j)) = true) ∧ (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧ (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) = E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧ (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false))))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j))))
    : ∀ α : ℝ, α < 4 → ∀ C : ℝ,
      ∃ (n : ℕ) (f : QueryComplexity.BoolFun n), 1 ≤ n ∧
        C * (1 + (QueryComplexity.Q f : ℝ)) ^ α < (QueryComplexity.R f : ℝ) := by
  classical
  intro α hα C
  let a : ℝ := max α 0
  let D : ℝ := max C 0
  have ha : 0 ≤ a := le_max_right _ _
  have ha4 : a < 4 := max_lt hα (by norm_num)
  have hD : 0 ≤ D := le_max_right _ _
  obtain ⟨k, hk⟩ := choose_order a ha4
  obtain ⟨t0, hhard⟩ := hard k
  obtain ⟨c, hc, heasy⟩ := easy k
  obtain ⟨K, b, hK, hquantum⟩ :=
    quantum tournament c hc
  obtain ⟨t, ht0, ht1, hL1, hLm, hscale⟩ := scale_exists k K b t0 a D hk
  obtain ⟨S, E, V, hS, hV, hcheck, hdecode⟩ := heasy t
  obtain ⟨mu, hmu0, hmu1, hmusupp, hmuhard⟩ := hhard t ht0
  let N := (k + 2) * (4 ^ t)
  let P := forrelation k t
  let decode := pointerEquiv t
  let f := winnerFunction t N S P E decode
  have hQ : (Q f : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b :=
    hquantum t N S P E V decode (by dsimp [N]; apply Nat.succ_le_of_lt; positivity) hS hV hcheck hdecode
  have hR : (4 ^ t) * lowerBudget k t / 100 < R f :=
    randomized product
      t N S (lowerBudget k t) P E decode mu ht1 hL1 hLm hmu0 hmu1 hmusupp hmuhard
  have hRreal : (4 : ℝ) ^ t * (lowerBudget k t : ℝ) / 100 < (R f : ℝ) := by
    have hh := nat_div_lt_real (show 0 < (100 : ℕ) by norm_num) hR
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hbase : (1 : ℝ) ≤ 1 + (Q f : ℝ) := by
    have hq0 : (0 : ℝ) ≤ (Q f : ℝ) := Nat.cast_nonneg (Q f)
    linarith only [hq0]
  have hpoly : (1 : ℝ) ≤ (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith))
  have hbound : 1 + (Q f : ℝ) ≤
      ((K : ℝ) + 1) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b := by
    nlinarith only [hQ, hpoly]
  refine ⟨Fintype.card (Layout t N S), f, layout_pos t N S, ?_⟩
  calc
    C * (1 + (Q f : ℝ)) ^ α ≤ D * (1 + (Q f : ℝ)) ^ α :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
    _ ≤ D * (1 + (Q f : ℝ)) ^ a :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)) hD
    _ ≤ D * (((K : ℝ) + 1) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbound ha) hD
    _ < (4 : ℝ) ^ t * (lowerBudget k t : ℝ) / 100 := hscale
    _ < (R f : ℝ) := hRreal


end Submission.Obl.Root
