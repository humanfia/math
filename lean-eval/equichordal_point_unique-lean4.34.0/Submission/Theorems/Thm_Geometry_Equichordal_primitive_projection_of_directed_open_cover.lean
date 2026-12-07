import Submission.P2M.Sol_d312f230bd074c2aadc20e509a336314
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.primitive_projection_of_directed_open_cover {I X A : Type*} {U B : I → Type*}
    [TopologicalSpace X] [∀ i, TopologicalSpace (U i)]
    (P : X → A) (e : ∀ i, U i → X) (j : ∀ i, B i → A)
    (p : ∀ i, U i → B i)
    (he : ∀ i, IsOpenEmbedding (e i)) (hj : ∀ i, Injective (j i))
    (hcover : ∀ x y : X, ∃ i a b, e i a = x ∧ e i b = y)
    (hcomm : ∀ i, P ∘ e i = j i ∘ p i)
    (hprimitive : ∀ i, Injective (pointedImageGerm (p i)))
    (hlocal : ∀ i a, ∃ V : Set (U i), IsOpen V ∧ a ∈ V ∧ InjOn (p i) V)
    (hnonconstant : ∀ i a, ¬ ∀ᶠ b in 𝓝 a, p i b = p i a) :
    Injective (pointedImageGerm P) ∧
      (∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ InjOn P V) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, P y = P x) ∧
      ∀ i a, pointedImageGerm P (e i a) =
        (j i (p i a), Filter.map (j i) (Filter.map (p i) (𝓝 a))) := by
  first
    | (revert I X A U B P e j p he hj hcover hcomm hprimitive hlocal hnonconstant; exact @_root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution)
    | (revert I X A U B P e j p he hj hcover hcomm hprimitive hlocal hnonconstant; exact no_implicit_lambda% _root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution)
    | (revert I X A U B P e j p he hj hcover hcomm hprimitive hlocal hnonconstant; exact _root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution)
    | (apply _root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution <;> assumption)
    | exact _root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution
    | (intros; apply _root_.P2M_Sol_d312f230bd074c2aadc20e509a336314.solution <;> assumption)
