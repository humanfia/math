import Submission.P2M.Sol_75c9f08f7f514f60ad6c7ef3f0432392
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Filter Topology

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitive_equalizer_isEmbedding_of_locally_injective {X M N E : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    (f : M → E) (g : N → E) (P : X → M × N)
    (hP : Continuous P) (hopen : IsOpenMap (fun x => (P x).1))
    (hg : IsLocallyInjective g) (hrel : ∀ x, f (P x).1 = g (P x).2)
    (hsep : Function.Injective (pointedImageGerm P)) :
    IsEmbedding P ∧ IsLocalHomeomorph (fun x => (P x).1) := by
  first
    | (revert X M N E f g P hP hopen hg hrel hsep; exact @_root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution)
    | (revert X M N E f g P hP hopen hg hrel hsep; exact no_implicit_lambda% _root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution)
    | (revert X M N E f g P hP hopen hg hrel hsep; exact _root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution)
    | (apply _root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution <;> assumption)
    | exact _root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution
    | (intros; apply _root_.P2M_Sol_75c9f08f7f514f60ad6c7ef3f0432392.solution <;> assumption)
