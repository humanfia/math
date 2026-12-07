import Submission.P2M.Sol_561a7eb08c284910b306ceaf20d25b86
import Mathlib.Topology.Maps.OpenQuotient

open Topology Function Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.openQuotientMap_exists_openEmbedding_of_same_fibers {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X → Y) (q : X → Z) (hp : IsOpenQuotientMap p)
    (hq : Continuous q) (hqopen : IsOpenMap q)
    (hker : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y → Z, IsOpenEmbedding e ∧ e ∘ p = q ∧
      range e = range q ∧ ∀ d : Y → Z, d ∘ p = q → d = e := by
  first
    | (revert X Y Z p q hp hq hqopen hker; exact @_root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution)
    | (revert X Y Z p q hp hq hqopen hker; exact no_implicit_lambda% _root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution)
    | (revert X Y Z p q hp hq hqopen hker; exact _root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution)
    | (apply _root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution <;> assumption)
    | exact _root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution
    | (intros; apply _root_.P2M_Sol_561a7eb08c284910b306ceaf20d25b86.solution <;> assumption)
