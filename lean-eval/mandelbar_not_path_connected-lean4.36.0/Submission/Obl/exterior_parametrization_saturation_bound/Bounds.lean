import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- A local bound with a little room in the first coordinate passes to the closure. -/
theorem bound_on_closure {A : Set (ℂ × ℂ)} {r s : ℝ}
    (h : ∀ p ∈ A, ‖p.1‖ < r + 1 → ‖p.2‖ ≤ s) :
    ∀ p ∈ closure A, ‖p.1‖ ≤ r → ‖p.2‖ ≤ s := by
  intro p hp hpr
  have hmem : p ∈ closure (A ∩ {q : ℂ × ℂ | ‖q.1‖ < r + 1}) := by
    apply mem_closure_iff_nhds.mpr
    intro S hS
    have hB : {q : ℂ × ℂ | ‖q.1‖ < r + 1} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst.norm continuous_const).mem_nhds
        (lt_of_le_of_lt hpr (lt_add_one r))
    obtain ⟨q, hq, hqA⟩ := mem_closure_iff_nhds.mp hp (S ∩ _) (inter_mem hS hB)
    exact ⟨q, hq.1, hqA, hq.2⟩
  have hsub : A ∩ {q : ℂ × ℂ | ‖q.1‖ < r + 1} ⊆
      {q : ℂ × ℂ | ‖q.2‖ ≤ s} := fun q hq => h q hq.1 hq.2
  exact closure_minimal hsub (isClosed_le continuous_snd.norm continuous_const) hmem

/-- It suffices to prove the bound before taking the closure. -/
theorem fiber_bound_closure {A : Set (ℂ × ℂ)}
    (h : ∀ r : ℝ, ∃ s : ℝ, ∀ p ∈ A, ‖p.1‖ ≤ r → ‖p.2‖ ≤ s) :
    ∀ r : ℝ, ∃ s : ℝ, ∀ p ∈ closure A, ‖p.1‖ ≤ r → ‖p.2‖ ≤ s := by
  intro r
  obtain ⟨s, hs⟩ := h (r + 1)
  exact ⟨s, bound_on_closure (fun p hp hpr => hs p hp hpr.le)⟩

/-- A common bound on the two iterates is the exact remaining dynamical input. -/
theorem fiber_bound_saturation {F G e : ℂ → ℂ} {V : Set ℂ}
    (h : ∀ r : ℝ, ∃ s : ℝ, ∀ n : ℕ, ∀ w ∈ V,
      ‖F^[n] w‖ ≤ r → ‖G^[n] (e w)‖ ≤ s) :
    ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ closure (⋃ n : ℕ, (Prod.map F G)^[n] '' ((fun w => (w, e w)) '' V)) →
      ‖x‖ ≤ r → ‖y‖ ≤ s := by
  have hit (n : ℕ) (p : ℂ × ℂ) :
      (Prod.map F G)^[n] p = (F^[n] p.1, G^[n] p.2) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply', ih, Prod.map_apply]
  have hb : ∀ r : ℝ, ∃ s : ℝ,
      ∀ p ∈ ⋃ n : ℕ, (Prod.map F G)^[n] '' ((fun w => (w, e w)) '' V),
        ‖p.1‖ ≤ r → ‖p.2‖ ≤ s := by
    intro r
    obtain ⟨s, hs⟩ := h r
    refine ⟨s, ?_⟩
    intro p hp hpr
    obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.mp hp
    obtain ⟨w, hw, rfl⟩ := hq
    simpa only [hit] using hs n w hw (by simpa only [hit] using hpr)
  intro r
  obtain ⟨s, hs⟩ := fiber_bound_closure hb r
  exact ⟨s, fun x y hp hx => hs (x, y) hp hx⟩

end Submission.Obl.exterior_parametrization_saturation_bound
