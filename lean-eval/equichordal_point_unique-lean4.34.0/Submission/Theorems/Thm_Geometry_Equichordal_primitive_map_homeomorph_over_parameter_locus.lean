import Submission.P2M.Sol_27c403cb04e148cdb5e7af7807bdea19
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitive_map_homeomorph_over_parameter_locus {X A B : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (p : X → A) (r : A → B) (hp : Continuous p)
    (hopen : IsOpenMap (r ∘ p))
    (hsep : Injective (pointedImageGerm p))
    (O : Set A) (hO : IsOpen O) (hrlocal : IsLocalHomeomorphOn r O)
    (hcover : O ⊆ range p) :
    IsLocalHomeomorphOn p (p ⁻¹' O) ∧
    IsLocalHomeomorphOn (r ∘ p) (p ⁻¹' O) ∧
    InjOn p (p ⁻¹' O) ∧
    ∃ e : (p ⁻¹' O) ≃ₜ O, ∀ x, (e x).val = p x.val := by
  first
    | (revert X A B p r hp hopen hsep O hO hrlocal hcover; exact @_root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution)
    | (revert X A B p r hp hopen hsep O hO hrlocal hcover; exact no_implicit_lambda% _root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution)
    | (revert X A B p r hp hopen hsep O hO hrlocal hcover; exact _root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution)
    | (apply _root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution <;> assumption)
    | exact _root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution
    | (intros; apply _root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution <;> assumption)
