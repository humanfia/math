import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.ViewCharts

/-! One immutable width mask for every genuine parent and root layer in
a finite menu, all on the same normalized final mixture. -/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.ViewWidthMasks

open MeasureTheory Set Filter
open scoped ENNReal Topology
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split
open PathMeasures

noncomputable section

variable {α : Type*} [Fintype α] {root final : Code} {D S₀ η : ℝ}

abbrev Key (views : α → OriginalView root final D S₀ η) :=
  (a : α) × Fin (views a).count

def parents (views : α → OriginalView root final D S₀ η) (i : Key views) : Code :=
  (views i.1).parent

def suffixes (views : α → OriginalView root final D S₀ η) (i : Key views) :
    RefinementChain (parents views i) final := (views i.1).suffixChain

def bad (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (i : Key views) (k : ℕ) : Set (Fin (W (parents views i) ((suffixes views i).sample k)) × State) :=
  taggedEvent (WidthGeometry.narrowEvent ((views i.1).layerAt (ε i.1) i.2 k) (ε i.1) (u i.1))

def core (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ) (k : ℕ) :
    Set (Fin (W final k) × State) :=
  viewsMask (parents views) (suffixes views) (bad views ε u) k

theorem measurableSet_bad (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (i : Key views) (k : ℕ) : MeasurableSet (bad views ε u i k) :=
  (views i.1).measurableSet_narrowTagged (ε i.1) (u i.1) i.2 k

theorem measurableSet_core (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (k : ℕ) : MeasurableSet (core views ε u k) :=
  measurableSet_viewsMask _ _ _ (measurableSet_bad views ε u) k

/-- Simultaneous original width deletions cost power-small probability,
so the candidate window may be selected afterwards. -/
theorem eventually_core_mass_half (views : α → OriginalView root final D S₀ η)
    (hz : Exact final) (ε u : α → ℝ)
    (hε : ∀ a, 0 < ε a) (hu : ∀ a, 0 < u a) (huU : ∀ a, u a ≤ U (views a).parent)
    (hεsmall : ∀ a, ε a ≤ S (views a).parent * u a / 4) :
    ∀ᶠ k in atTop, ENNReal.ofReal (1 / 2 : ℝ) ≤
      normalizedWorldMixture final k (core views ε u k) := by
  apply eventually_viewsMask_mass_half (parents views) (suffixes views) (bad views ε u) hz
    (measurableSet_bad views ε u)
  intro i
  exact (views i.1).narrowTagged_powerSmall (ε i.1) (u i.1)
    (hε i.1) (hu i.1) (huU i.1) (hεsmall i.1) i.2

/-- Every later dominated common law inherits every original narrow-row
null event, with the same priors and original weights. -/
theorem current_narrow_null (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (k : ℕ) (ρ : Measure (Fin (W final k) × State))
    (hρ : ρ ≤ (normalizedWorldMixture final k).restrict (core views ε u k))
    (a : α) (j : Fin (views a).count) (g : Fin (W (views a).parent ((views a).suffixChain.sample k))) :
    (views a).suffixChain.submeasureWorldLaw k ρ g
      (WidthGeometry.narrowEvent ((views a).layerAt (ε a) j k) (ε a) (u a) g) = 0 := by
  apply (views a).suffixChain.submeasureWorldLaw_null k _
    ((views a).measurableSet_narrow (ε a) (u a) j k)
  have hn := restrict_viewsMask_null (parents views) (suffixes views) (bad views ε u)
    (measurableSet_bad views ε u) ⟨a, j⟩ k
  apply le_antisymm _ zero_le
  exact (hρ _).trans_eq hn

end

end Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.ViewWidthMasks
