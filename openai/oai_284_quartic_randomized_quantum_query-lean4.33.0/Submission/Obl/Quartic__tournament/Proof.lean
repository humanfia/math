import Submission.Obl.Quartic__tournament.Numeric
import ChallengeDeps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Obl.Quartic__tournament

noncomputable def samplerMiss {m : ℕ}
    (pivot : List (Fin m) → Fin m → ℝ) (halt : List (Fin m) → ℝ)
    (i : Fin m) : ℕ → List (Fin m) → ℝ
  | 0, h => if i ∈ h then 0 else 1
  | t + 1, h => if i ∈ h then 0 else halt h + ∑ p, pivot h p * samplerMiss pivot halt i t (p :: h)

theorem prove_from_components
    (amplification : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n w c m T : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ T → ∀ (A : QueryComplexity.QuantumAlgorithm n w c) (label : QueryComplexity.QBasis n w → Fin m), ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (sample : QueryComplexity.QBasis n W → Option (Fin m)), q ≤ K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ)) * (T + 1) ∧ ∀ x : Fin n → Bool, (∀ i : Fin m, (∑ s, if sample s = some i then Complex.normSq (B.finalState x s) else 0) ≤ (∑ s, if A.accept s = true ∧ label s = i then Complex.normSq (A.finalState x s) else 0) / A.acceptProb x) ∧ (1 / (2 * (m : ℝ)) ≤ A.acceptProb x → (∑ s, if sample s = none then Complex.normSq (B.finalState x s) else 0) ≤ 1 / (1000 * (T : ℝ))))
    (preparation : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ (comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c) (h : List (Fin m)), ∃ (W q : ℕ) (A : QueryComplexity.QuantumAlgorithm n W q) (label : QueryComplexity.QBasis n W → Fin m), q ≤ K * c * (h.length + 1) ∧ ∀ x : Fin n → Bool, (∀ i : Fin m, (∑ s, if A.accept s = true ∧ label s = i then Complex.normSq (A.finalState x s) else 0) = (h.map (fun p => (comp i p).acceptProb x)).prod / (m : ℝ)) ∧ A.acceptProb x = (∑ i : Fin m, (h.map (fun p => (comp i p).acceptProb x)).prod) / (m : ℝ))
    (execution : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T C : ℕ), 1 ≤ n → 1 ≤ m → ∀ (w q : List (Fin m) → ℕ) (A : ∀ h : List (Fin m), QueryComplexity.QuantumAlgorithm n (w h) (q h)) (read : ∀ h : List (Fin m), QueryComplexity.QBasis n (w h) → Option (Fin m)), (∀ h : List (Fin m), h.length < T → q h ≤ C) → ∃ (W Q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W Q) (output : QueryComplexity.QBasis n W → List (Fin m)), Q ≤ K * T * (C + 1) ∧ (∀ s, (output s).length ≤ T) ∧ ∀ (x : Fin n → Bool) (i : Fin m) (miss : ℕ → List (Fin m) → ℝ), (∀ h : List (Fin m), miss 0 h = if i ∈ h then 0 else 1) → (∀ (t : ℕ) (h : List (Fin m)), miss (t + 1) h = if i ∈ h then 0 else (∑ s, if read h s = none then Complex.normSq ((A h).finalState x s) else 0) + ∑ p : Fin m, (∑ s, if read h s = some p then Complex.normSq ((A h).finalState x s) else 0) * miss t (p :: h)) → (∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) = 1 - miss T [])
    (analysis : ∀     (m T : ℕ) (a : Fin m → Fin m → ℝ) (ε : ℝ)
    (pivot : List (Fin m) → Fin m → ℝ) (halt : List (Fin m) → ℝ)
    (ha : ∀ j p, 0 ≤ a j p)
    (hdiag : ∀ j, a j j = 0)
    (hcomp : ∀ j p, j ≠ p → a j p + a p j = 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hbudget : (T : ℝ) * ε ≤ 1 / 2)
    (hp0 : ∀ h p, 0 ≤ pivot h p)
    (hp_le : ∀ h p, pivot h p ≤ (h.map (fun q => a p q)).prod /
      ∑ j : Fin m, (h.map (fun q => a j q)).prod)
    (hh_le : ∀ h, h.length < T → (1 / 2 : ℝ) ≤
      (∑ j : Fin m, (h.map (fun q => a j q)).prod) → halt h ≤ ε)
    (i : Fin m) (hdom : ∀ p, p ≠ i → 1 - ε ≤ a i p)
    (miss : ℕ → List (Fin m) → ℝ)
    (hbase : ∀ h, miss 0 h = if i ∈ h then 0 else 1)
    (hstep : ∀ t h, miss (t + 1) h = if i ∈ h then 0 else
      halt h + ∑ p, pivot h p * miss t (p :: h)),
    miss T [] ≤ 2 * (m : ℝ) / 2 ^ T + (T : ℝ) * ε)
    : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2))) := by
  classical
  obtain ⟨ka, hka, amplify⟩ := amplification
  obtain ⟨kp, hkp, prepare⟩ := preparation
  obtain ⟨ke, hke, execute⟩ := execution
  refine ⟨2 * ke * (ka * (kp + 1) + 1) * 2000 ^ 3, ?_, ?_⟩
  · have hpos : 0 < 2 * ke * (ka * (kp + 1) + 1) * 2000 ^ 3 := by positivity
    omega
  intro n m w c hn hm hc comp hdiag hcomp
  let T := rounds m
  have hT : 1 ≤ T := rounds_pos m hm
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpreparations := fun h : List (Fin m) => prepare n m w c hn hm hc comp h
  choose wp qp prep label hqp hprep using hpreparations
  have hamplifications := fun h : List (Fin m) =>
    amplify n (wp h) (qp h) m T hn hm hT (prep h) (label h)
  choose wa qa sampler read hqa hsample using hamplifications
  let C := ka * (kp * c * (T + 1) + 1) * scale m * (T + 1)
  have hcap : ∀ h : List (Fin m), h.length < T → qa h ≤ C := by
    intro h hh
    apply (hqa h).trans
    dsimp only [C, scale]
    gcongr
    exact (hqp h).trans (Nat.mul_le_mul_left (kp * c) (by omega))
  obtain ⟨W, q, B, output, hq, hlength, hprob⟩ :=
    execute n m T C hn (by omega) wa qa sampler read hcap
  refine ⟨W, q, B, (fun s => (output s).toFinset), ?_, ?_, ?_⟩
  · exact cost_bound ka kp ke c m q hc hm hq
  · intro s
    exact (List.toFinset_card_le (output s)).trans (hlength s)
  intro x i hdom
  let a : Fin m → Fin m → ℝ := fun j p => (comp j p).acceptProb x
  let pivot : List (Fin m) → Fin m → ℝ := fun h p =>
    ∑ s, if read h s = some p then Complex.normSq ((sampler h).finalState x s) else 0
  let halt : List (Fin m) → ℝ := fun h =>
    ∑ s, if read h s = none then Complex.normSq ((sampler h).finalState x s) else 0
  let miss := samplerMiss pivot halt i
  have hmass : ∀ h p, pivot h p ≤ (h.map (fun j => a p j)).prod /
      ∑ j : Fin m, (h.map (fun p => a j p)).prod := by
    intro h p
    calc
      pivot h p ≤ (∑ s, if (prep h).accept s = true ∧ label h s = p then
          Complex.normSq ((prep h).finalState x s) else 0) / (prep h).acceptProb x :=
        (hsample h x).1 p
      _ = _ := by
        rw [(hprep h x).1 p, (hprep h x).2]
        exact div_div_div_cancel_right₀ (ne_of_gt hmpos) _ _
  have hhalt : ∀ h : List (Fin m), h.length < T → (1 / 2 : ℝ) ≤
      (∑ j : Fin m, (h.map (fun p => a j p)).prod) → halt h ≤ 1 / (1000 * (T : ℝ)) := by
    intro h hh hw
    apply (hsample h x).2
    rw [(hprep h x).2]
    simpa only [div_div] using div_le_div_of_nonneg_right hw hmpos.le
  have ha : ∀ j p, 0 ≤ a j p := by
    intro j p
    apply Finset.sum_nonneg
    intro s hs
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hp : ∀ h p, 0 ≤ pivot h p := by
    intro h p
    apply Finset.sum_nonneg
    intro s hs
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hterr : (T : ℝ) * (1 / (1000 * (T : ℝ))) = 1 / 1000 := by
    have htne : (T : ℝ) ≠ 0 := by linarith
    field_simp
  have hε1 : (1 / (1000 * (T : ℝ))) ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < 1000 * (T : ℝ))).mpr
    nlinarith
  have hmiss := analysis m T a (1 / (1000 * (T : ℝ)))
    pivot halt ha (hdiag x) (hcomp x) (by positivity) hε1
    (by rw [hterr]; norm_num) hp hmass hhalt i hdom miss
    (by intro h; rfl) (by intro t h; rfl)
  have htail : 2 * (m : ℝ) / (2 : ℝ) ^ T ≤ 2 / 1000 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ T)).mpr
    have hpower : (1000 : ℝ) * m ≤ (2 : ℝ) ^ T := rounds_power m hm
    nlinarith
  have hread := hprob x i miss (by intro h; rfl) (by intro t h; rfl)
  simp only [List.mem_toFinset]
  rw [hread]
  rw [hterr] at hmiss
  linarith


end Submission.Obl.Quartic__tournament
