import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Metric Function

/-- The closed forward saturation of a graph under product dynamics. -/
noncomputable def saturation (F G E : ℂ → ℂ) (V : Set ℂ) : Set (ℂ × ℂ) :=
  closure (⋃ n : ℕ, (Prod.map F G)^[n] '' ((fun w => (w, E w)) '' V))

lemma iterate_prod_map (F G : ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :
    (Prod.map F G)^[n] p = (F^[n] p.1, G^[n] p.2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, Prod.map_apply]

/-- Every pair of synchronized iterates of a point on the starting graph lies in the saturation. -/
theorem iterate_pair_mem_saturation (F G E : ℂ → ℂ) {V : Set ℂ} {w : ℂ}
    (hw : w ∈ V) (n : ℕ) :
    (F^[n] w, G^[n] (E w)) ∈ saturation F G E V := by
  apply subset_closure
  refine mem_iUnion.mpr ⟨n, ?_⟩
  exact ⟨(w, E w), ⟨w, hw, rfl⟩, iterate_prod_map F G n (w, E w)⟩

lemma graph_mem_saturation (F G E : ℂ → ℂ) {V : Set ℂ} {w : ℂ} (hw : w ∈ V) :
    (w, E w) ∈ saturation F G E V := by
  simpa using iterate_pair_mem_saturation F G E hw 0

lemma isClosed_saturation (F G E : ℂ → ℂ) (V : Set ℂ) :
    IsClosed (saturation F G E V) := isClosed_closure

/-- The fibre bound on the saturation transfers bounded forward orbits through the initial
analytic conjugacy. This implication itself is purely set theoretic. -/
theorem bounded_orbit_transfer (F G E : ℂ → ℂ) {V : Set ℂ}
    (hbounded : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ saturation F G E V → ‖x‖ ≤ r → ‖y‖ ≤ s)
    {w : ℂ} (hw : w ∈ V) (hFw : ∃ r : ℝ, ∀ n : ℕ, ‖F^[n] w‖ ≤ r) :
    ∃ s : ℝ, ∀ n : ℕ, ‖G^[n] (E w)‖ ≤ s := by
  obtain ⟨r, hr⟩ := hFw
  obtain ⟨s, hs⟩ := hbounded r
  exact ⟨s, fun n => hs _ _ (iterate_pair_mem_saturation F G E hw n) (hr n)⟩

/-- A uniform bound of the second coordinate over bounded first coordinates makes the part over
any compact base set compact. -/
theorem isCompact_slice {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbounded : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (C ∩ Prod.fst ⁻¹' K) := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨s, hs⟩ := hbounded r
  apply ((isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) s)).of_isClosed_subset
    (hC.inter (hK.isClosed.preimage continuous_fst))
  intro p hp
  exact ⟨mem_closedBall_zero_iff.mpr (hr _ hp.2),
    mem_closedBall_zero_iff.mpr (hs p.1 p.2 hp.1 (hr _ hp.2))⟩

/-- In particular each fibre of a closed set with the uniform bound is compact. -/
theorem isCompact_fiber {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbounded : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s) (x : ℂ) :
    IsCompact {y : ℂ | (x, y) ∈ C} := by
  obtain ⟨s, hs⟩ := hbounded ‖x‖
  apply (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset
    (hC.preimage (continuous_const.prodMk continuous_id))
  intro y hy
  exact mem_closedBall_zero_iff.mpr (hs x y hy le_rfl)

end Submission.Obl.basin_graph_saturation_local_equations
