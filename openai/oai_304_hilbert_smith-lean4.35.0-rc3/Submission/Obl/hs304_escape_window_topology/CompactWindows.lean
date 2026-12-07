import Submission.Obl.hs304_escape_window_topology.Continuity

namespace Submission.Obl.hs304_escape_window_topology

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Finite power windows in a compact set refine every identity neighbourhood. -/
lemma exists_power_window_subset (K : Set G) (hK : IsCompact K) (h1 : (1 : G) ∈ K)
    (hall : ∀ x : G, (∀ n : ℕ, x ^ n ∈ K) → x = 1)
    (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ n : ℕ, {x : G | ∀ i : ℕ, i ≤ n → x ^ i ∈ K} ⊆ U := by
  let W : ℕ → Set G := fun n => {x : G | ∀ i : ℕ, i ≤ n + 1 → x ^ i ∈ K}
  have hWclosed : ∀ n, IsClosed (W n) := by
    intro n
    dsimp [W]
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_iInter (fun _ => hK.isClosed.preimage (continuous_pow i)))
  have hWcompact : ∀ n, IsCompact (W n) := by
    intro n
    apply hK.of_isClosed_subset (hWclosed n)
    intro x hx
    simpa using hx 1 (by omega)
  have hWanti : Antitone W := by
    intro m n hmn x hx i hi
    exact hx i (by omega)
  have hInter : (⋂ n, W n) = ({1} : Set G) := by
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      apply hall x
      intro n
      exact (Set.mem_iInter.mp hx n) n (by omega)
    · rintro rfl
      simp [W, h1]
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hWanti.directed_ge hWcompact
    (show U ∈ nhdsSet (⋂ n, W n) by simpa only [hInter, nhdsSet_singleton] using hU)
  exact ⟨n + 1, hn⟩

/-- Strict sublevels of the reciprocal gauge refine all identity neighbourhoods. -/
lemma gauge_sublevel_refines (K : Set G) (hK : IsCompact K) (h1 : (1 : G) ∈ K)
    (hsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (U : Set G) (hU : U ∈ nhds (1 : G)) :
    ∃ ε : ℝ, 0 < ε ∧ {x : G | gauge K x < ε} ⊆ U := by
  obtain ⟨n, hn⟩ := exists_power_window_subset K hK h1
    (fun _ hx => eq_one_of_forall_pow_mem K hsym hNSS hx) U hU
  refine ⟨1 / ((n : ℝ) + 1), one_div_pos.mpr (Nat.cast_add_one_pos n), ?_⟩
  intro x hx
  apply hn
  apply (gauge_window K h1 x n).mpr
  have hlt : gauge K x * ((n : ℝ) + 1) < 1 :=
    (lt_div_iff₀ (Nat.cast_add_one_pos n)).mp hx
  exact le_of_lt (by simpa only [mul_comm] using hlt)

end Submission.Obl.hs304_escape_window_topology
