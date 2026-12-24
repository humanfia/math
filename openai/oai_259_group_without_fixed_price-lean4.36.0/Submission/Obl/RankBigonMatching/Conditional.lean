import Submission.Obl.RankBigonMatching.Reading
import Submission.Obl.RankBigonMatching.Glue

set_option linter.unusedVariables false

/-- Exact frozen target, conditional only on the remaining scalar cyclic-run lemma. -/
theorem Submission.Obl.RankBigonMatching.conditional_target
    (cycle : Submission.Obl.RankBigonMatching.CyclicRuns) : ∀ (n:ℕ) (G:Type) (_:Group G) (x:Fin n → G) (A:Finset (Fin n)) (N d:ℕ) (q:Fin d → Option (Fin N)) (p:Option (Fin N) → List (Fin d)) (l:Fin d → Fin n × Bool) (g:Fin d → List (Fin n × Bool)) (ρ α φ:Equiv.Perm (Fin d)),(fun (V:List (Fin n × Bool) → G) => (fun (C:Fin d → ℝ) => (fun (M:Fin N → Fin d → Fin d → ℕ → Prop) => (∀ v,(p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i,i ∈ p v ↔ q i = v) → (∀ i,(l i).1 ∉ A ∧ ∀ u ∈ g i,u.1 ∈ A) → ((∀ i,α (α i) = i) ∧ ∀ i,l (α i) = ((l i).1,!(l i).2)) → φ = α * ρ → (∀ i:Fin d,((List.range (Function.minimalPeriod φ i)).map (fun j => V (g ((φ ^ j) i)))).prod = 1) → (∀ i j:Fin d,Relation.EqvGen (fun a b => b = α a ∨ b = ρ a) i j) → (∀ v w:Fin N,(Finset.univ.filter (fun i:Fin d => q i = some v ∧ q (α i) = some w)).card ≤ if v = w then 0 else 1) → (∀ i,φ i ≠ i) → (∀ v:Fin N,7 ≤ (p (some v)).length) → ((2:ℝ) ≤ Finset.univ.sum (fun v:Fin N => 2 - Finset.univ.sum (fun i:Fin d => if q i = some v then C i else 0))) → ((∃ (v:Fin N) (a b:Fin d),q a = none ∧ q b = some v ∧ (p none).length = (p (some v)).length ∧ ∀ j:ℕ,j < (p none).length → l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1,!(l ((ρ⁻¹ ^ j) b)).2) ∧ V (g ((ρ ^ j) a)) = (V (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹) ∨ ∃ (v w:Fin N) (a b a₂ b₂:Fin d) (k l:ℕ),v ≠ w ∧ M v a b k ∧ M w a₂ b₂ l ∧ ∀ i j:ℕ,i < k → j < l → (ρ ^ i) a ≠ (ρ ^ j) a₂)) (fun v a b k => q a = none ∧ q b = some v ∧ 0 < k ∧ k ≤ (p none).length ∧ k ≤ (p (some v)).length ∧ (p (some v)).length ≤ k + 3 ∧ (∀ j:ℕ,j < k → l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1,!(l ((ρ⁻¹ ^ j) b)).2)) ∧ ∀ j:ℕ,j + 1 < k → V (g ((ρ ^ j) a)) = (V (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹)) (fun i => if q i = none then 0 else if φ (φ i) = i then 0 else if q (φ.symm i) = none then (if q (φ i) = none then 1 else 1 / 2) else if q (φ i) = none then 1 / 2 else 1 / 3)) (fun Z => (Z.map (fun u => if u.2 then x u.1 else (x u.1)⁻¹)).prod) := by
  intro n G instG x A N d q p l g ρ α φ hp hproper hpair hφ hfaces hconn hsimp hmono hlarge hcurv
  let : Group G := instG
  exact Submission.Obl.RankBigonMatching.matching_of_children
    cycle Submission.Obl.RankBigonMatching.corner_model
    Submission.Obl.RankBigonMatching.match_reading q p l
    (fun i : Fin d => (List.map (fun u : Fin n × Bool => if u.2 then x u.1 else (x u.1)⁻¹) (g i)).prod)
    ρ α φ hp hpair hφ hfaces hsimp hmono hlarge hcurv
