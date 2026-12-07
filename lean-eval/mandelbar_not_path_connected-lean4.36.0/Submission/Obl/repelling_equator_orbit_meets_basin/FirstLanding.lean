import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.CompactConnections

open Set Filter Topology Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

lemma preconnected_insert_closure {X : Type*} [TopologicalSpace X] {S : Set X} {p : X}
    (hS : IsPreconnected S) (hp : p ∈ closure S) : IsPreconnected (insert p S) :=
  hS.subset_closure (subset_insert p S) (insert_subset hp subset_closure)

lemma first_landing_of_left_limit {X : Type*} [MetricSpace X] {γ : ℝ → X} {p z : X}
    (hγ : Continuous γ) (hleft : Tendsto γ atBot (𝓝 p)) (hp : p ≠ z)
    (hland : ∃ t : ℝ, γ t = z) :
    ∃ a : ℝ, γ a = z ∧ ∀ t < a, γ t ≠ z := by
  let S : Set ℝ := {t | γ t = z}
  have hS : IsClosed S := isClosed_eq hγ continuous_const
  have hne : S.Nonempty := hland
  have hnot : ∀ᶠ t : ℝ in atBot, γ t ≠ z :=
    hleft.eventually (isOpen_compl_singleton.mem_nhds hp)
  obtain ⟨B, hB⟩ := eventually_atBot.mp hnot
  have hbdd : BddBelow S := ⟨B, fun t ht => le_of_not_gt (fun h => hB t h.le ht)⟩
  have ha : sInf S ∈ S := hS.csInf_mem hne hbdd
  refine ⟨sInf S, ha, fun t ht he => ?_⟩
  exact (not_le_of_gt ht) (csInf_le hbdd he)

/-- Joining the successive closure endpoints of connected sets keeps the whole
chain in one component of the punctured ambient set. -/
lemma closure_chain_component {X : Type*} [TopologicalSpace X] {K : Set X}
    {z q : X} {G : ℕ → Set X} {p : ℕ → X} {N : ℕ}
    (hG : ∀ k < N, IsPreconnected (G k)) (hGK : ∀ k < N, G k ⊆ K)
    (havoid : ∀ k < N, z ∉ G k)
    (hleft : ∀ k < N, 0 < k → p k ∈ closure (G k))
    (hright : ∀ k < N, p (k + 1) ∈ closure (G k))
    (hpK : ∀ k ≤ N, p k ∈ K)
    (hpne : ∀ k ≤ N, 0 < k → p k ≠ z)
    (hq : q ∈ G 0) :
    ∀ k ≤ N, 0 < k → p k ∈ connectedComponentIn (K \ {z}) q := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro _
    have hkN : k < N := by omega
    by_cases hk0 : k = 0
    · subst k
      have hC := preconnected_insert_closure (hG 0 hkN) (hright 0 hkN)
      apply hC.subset_connectedComponentIn (Or.inr hq) ?_ (mem_insert _ _)
      rintro x (rfl | hx)
      · exact ⟨hpK 1 hk, hpne 1 hk (by omega)⟩
      · exact ⟨hGK 0 hkN hx, fun he => havoid 0 hkN (he ▸ hx)⟩
    · have hpk := ih (by omega) (by omega)
      have hC0 := preconnected_insert_closure (hG k hkN) (hleft k hkN (by omega))
      have hC := preconnected_insert_closure hC0
        (closure_mono (subset_insert (p k) (G k)) (hright k hkN))
      rw [connectedComponentIn_eq hpk]
      apply hC.subset_connectedComponentIn (Or.inr (mem_insert _ _)) ?_ (mem_insert _ _)
      rintro x (rfl | rfl | hx)
      · exact ⟨hpK (k + 1) hk, hpne (k + 1) hk (by omega)⟩
      · exact ⟨hpK k (by omega), hpne k (by omega) (by omega)⟩
      · exact ⟨hGK k hkN hx, fun he => havoid k hkN (he ▸ hx)⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
