import Submission.P2M.Context_774026195e8a4daeb9b2b3c6e9f17108
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_involution_geometry
                                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

theorem _root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution {O : Plane} {C : Set Plane}
    (hC : C ⊆ flipDomain O) (hmap : MapsTo (endpointFlip O) C C) :
    ∃ e : C ≃ₜ C, ∀ X : C, (e X : Plane) = endpointFlip O X := by
  let f : C → C := fun X => ⟨endpointFlip O X, hmap X.property⟩
  have hinv : Function.Involutive f := by
    intro X
    apply Subtype.ext
    exact (endpointFlip_involution_geometry (hC X.property)).2.2
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous (fun X : C => endpointFlip O X)
    apply continuous_iff_continuousAt.mpr
    intro X
    have hn : ‖(X : Plane) - O‖ ≠ 0 := (hC X.property).1.ne'
    exact continuousAt_subtype_val.sub
      (((continuousAt_subtype_val.sub continuousAt_const).norm.inv₀ hn).smul
        (continuousAt_subtype_val.sub continuousAt_const))
  exact ⟨{
    toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
    continuous_toFun := hf
    continuous_invFun := hf }, fun _ => rfl⟩

