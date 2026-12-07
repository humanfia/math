import Submission.P2M.Sol_7c978809f9f748beb75200fb58e5a2b2
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Connected.Clopen

open Filter Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.closed_open_map_locally_analytic_exceptional_values {M B ι : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace B]
    [PreconnectedSpace B] [Finite ι]
    (q : M → B) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (Z : ι → Set M)
    (hlocal : ∀ i x, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        (chartAt ℂ x).symm z ∈ Z i ↔ f z = 0)
    (b : B) (havoid : ∀ x, q x = b → ∀ i, x ∉ Z i) :
    let S : Set M := ⋃ i, Z i
    let E : Set B := q '' S
    (∀ i x, ¬ ∀ᶠ t in 𝓝 x, t ∈ Z i) ∧
    IsClosed S ∧ IsDiscrete S ∧
    IsClosed E ∧ IsDiscrete E ∧ IsOpen Eᶜ ∧ Dense Eᶜ ∧ b ∉ E ∧
    (∀ K : Set B, IsCompact K → (K ∩ E).Finite) ∧
    (∀ y ∉ E, ∀ x, q x = y → ∀ i, x ∉ Z i) := by
  first
    | (revert M B ι q hclosed hopen Z hlocal b havoid; exact @_root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution)
    | (revert M B ι q hclosed hopen Z hlocal b havoid; exact no_implicit_lambda% _root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution)
    | (revert M B ι q hclosed hopen Z hlocal b havoid; exact _root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution)
    | (apply _root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution <;> assumption)
    | exact _root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution
    | (intros; apply _root_.P2M_Sol_7c978809f9f748beb75200fb58e5a2b2.solution <;> assumption)
