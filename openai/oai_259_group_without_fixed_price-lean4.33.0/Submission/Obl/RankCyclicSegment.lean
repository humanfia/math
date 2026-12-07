import Submission.Obl.RankCyclicSegment.Glue
import Submission.Obl.RankTrackFilling
import Submission.Obl.RankDiagramReduction
import Submission.Obl.RankFaceCurvature
import Submission.Obl.RankBigonMatching
import Submission.Obl.RankMarkedCut

set_option autoImplicit false

namespace Submission

theorem RankCyclicSegment :
  ∀ (n : ℕ) (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (x : Fin n → PresentedGroup (Set.range (fun v : Fin n => (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))), x = (PresentedGroup.of : Fin n → PresentedGroup (Set.range (fun v : Fin n => (List.ofFn (fun i : Fin 100 => FreeGroup.of (c v i))).prod))) → ((∀ t : Fin n, ¬ (Finset.univ.image (c t)) ⊆ A → Function.Injective (c t) ∧ 91 ≤ ((Finset.univ.image (c t)) \ A).card) ∧ (∀ t u : Fin n, t ≠ u → ¬ (Finset.univ.image (c t)) ⊆ A → ¬ (Finset.univ.image (c u)) ⊆ A → ((Finset.univ.image (c t)) ∩ (Finset.univ.image (c u))).card ≤ 1)) → (∀ P tail : List (Fin n × Bool), ((P ++ tail).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = 1 → (∀ pre post : List (Fin n × Bool), P ++ tail = pre ++ post → (∀ (before inside after : List (Fin n × Bool)) (u : Fin n) (b : Bool), (post ++ pre) = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A → (∀ d ∈ inside, d.1 ∈ A) → ((inside).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod ≠ 1)) → 0 < (((P ++ tail).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length → (((tail).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ≤ 1 → (∃ pre Q post z : List (Fin n × Bool), P = pre ++ Q ++ post ∧ 88 ≤ (((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ∧ ((((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).map (fun d : Fin n × Bool => d.1)).Nodup ∧ (∀ d : Fin n × Bool, Q.head? = some d → d.1 ∉ A) ∧ (∀ d : Fin n × Bool, Q.getLast? = some d → d.1 ∉ A) ∧ 1 ≤ z.length ∧ z.length ≤ 12 ∧ ((z).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = ((Q).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod)) := by
  exact Obl.RankCyclicSegment.compose RankTrackFilling RankDiagramReduction
    RankFaceCurvature RankBigonMatching RankMarkedCut

end Submission
