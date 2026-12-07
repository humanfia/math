import Submission.P2M.Sol_fecdd06bcad448d796614c09d5b043bc
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.Real.Lemmas

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.scaling_coordinate_proper_of_compact_band {X : Type*} [TopologicalSpace X] [AddAction ℤ X]
    (r : X → ℝ) (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (μ a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ha : 0 < a)
    (hscale : ∀ x, r ((1 : ℤ) +ᵥ x) = μ * r x)
    (hact : ∀ n : ℤ, Continuous (fun x : X => n +ᵥ x))
    (hband : IsCompact {x | a ≤ r x ∧ r x ≤ a / μ}) :
    IsProperMap (fun x => (⟨r x, hrpos x⟩ : {t : ℝ // 0 < t})) := by
  first
    | (revert X r hr hrpos μ a hμ0 hμ1 ha hscale hact hband; exact @_root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution)
    | (revert X r hr hrpos μ a hμ0 hμ1 ha hscale hact hband; exact no_implicit_lambda% _root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution)
    | (revert X r hr hrpos μ a hμ0 hμ1 ha hscale hact hband; exact _root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution)
    | (apply _root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution <;> assumption)
    | exact _root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution
    | (intros; apply _root_.P2M_Sol_fecdd06bcad448d796614c09d5b043bc.solution <;> assumption)
