import Submission.P2M.Sol_ffa3d7a077684ba5a72679367de3cca0
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.NhdsWithin

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.closedMap_fiber_ncard_of_local_counts {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) (hf : IsClosedMap f) (y₀ : N)
    (hfinite : (f ⁻¹' {y₀}).Finite) (U : M → Set M) (e : M → ℕ)
    (hUopen : ∀ a ∈ f ⁻¹' {y₀}, IsOpen (U a))
    (hUa : ∀ a ∈ f ⁻¹' {y₀}, a ∈ U a)
    (hdisj : (f ⁻¹' {y₀}).PairwiseDisjoint U)
    (hlocal : ∀ a ∈ f ⁻¹' {y₀}, ∀ᶠ y in 𝓝[≠] y₀,
      (U a ∩ f ⁻¹' {y}).Finite ∧ (U a ∩ f ⁻¹' {y}).ncard = e a) :
    ∀ᶠ y in 𝓝[≠] y₀, (f ⁻¹' {y}).Finite ∧
      (f ⁻¹' {y}).ncard = ∑ᶠ a ∈ f ⁻¹' {y₀}, e a := by
  first
    | (revert M N f hf y₀ hfinite U e hUopen hUa hdisj hlocal; exact @_root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution)
    | (revert M N f hf y₀ hfinite U e hUopen hUa hdisj hlocal; exact no_implicit_lambda% _root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution)
    | (revert M N f hf y₀ hfinite U e hUopen hUa hdisj hlocal; exact _root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution)
    | (apply _root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution <;> assumption)
    | exact _root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution
    | (intros; apply _root_.P2M_Sol_ffa3d7a077684ba5a72679367de3cca0.solution <;> assumption)
