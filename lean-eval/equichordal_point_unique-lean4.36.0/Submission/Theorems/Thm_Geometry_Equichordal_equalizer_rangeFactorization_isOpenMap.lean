import Submission.P2M.Sol_cf3f93f3308d449c8e10adbe9b8f62f9
import Mathlib.Topology.SeparatedMap

open Set Filter Topology

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.equalizer_rangeFactorization_isOpenMap {X M N E : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    (f : M → E) (g : N → E) (P : X → M × N)
    (hP : Continuous P) (hopen : IsOpenMap (fun x => (P x).1))
    (hg : IsLocallyInjective g) (hrel : ∀ x, f (P x).1 = g (P x).2) :
    IsOpenMap (rangeFactorization P) := by
  first
    | (revert X M N E f g P hP hopen hg hrel; exact @_root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution)
    | (revert X M N E f g P hP hopen hg hrel; exact no_implicit_lambda% _root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution)
    | (revert X M N E f g P hP hopen hg hrel; exact _root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution)
    | (apply _root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution <;> assumption)
    | exact _root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution
    | (intros; apply _root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution <;> assumption)
