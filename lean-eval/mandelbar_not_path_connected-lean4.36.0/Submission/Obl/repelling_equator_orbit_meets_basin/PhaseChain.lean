import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.FirstLanding

open Set Filter Topology Metric Function

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- A first landing has a compact bypass to any point in the same punctured
component as its left limit. -/
lemma first_landing_with_compact_bypass {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (hlc : LocallyConnectedSpace K) {γ : ℝ → X} {p q z : X}
    (hγ : Continuous γ) (hγK : ∀ t, γ t ∈ K)
    (hleft : Tendsto γ atBot (𝓝 p)) (hpne : p ≠ z)
    (hq : q ∈ K \ {z}) (hpQ : p ∈ connectedComponentIn (K \ {z}) q)
    (hland : ∃ t, γ t = z) :
    ∃ a b : ℝ, γ a = z ∧ b < a ∧ (∀ t < a, γ t ≠ z) ∧
      ∃ D : Set X, IsCompact D ∧ IsPreconnected D ∧ D ⊆ K ∧ z ∉ D ∧
        γ b ∈ D ∧ q ∈ D := by
  obtain ⟨a, ha, hbefore⟩ := first_landing_of_left_limit hγ hleft hpne hland
  have hpcl : p ∈ closure (γ '' Iio a) := mem_closure_of_tendsto hleft
    ((eventually_lt_atBot a).mono fun t ht => mem_image_of_mem γ ht)
  have hC : IsPreconnected (insert p (γ '' Iio a)) :=
    preconnected_insert_closure (isPreconnected_Iio.image γ hγ.continuousOn) hpcl
  have hsub : insert p (γ '' Iio a) ⊆ K \ {z} := by
    rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact connectedComponentIn_subset _ _ hpQ
    · exact ⟨hγK t, hbefore t ht⟩
  have hbQ : γ (a - 1) ∈ connectedComponentIn (K \ {z}) q := by
    rw [connectedComponentIn_eq hpQ]
    exact hC.subset_connectedComponentIn (mem_insert _ _) hsub
      (Or.inr ⟨a - 1, by simp only [mem_Iio]; linarith, rfl⟩)
  have hzQ : z ∉ connectedComponentIn (K \ {z}) q := fun hz =>
    (connectedComponentIn_subset _ _ hz).2 rfl
  obtain ⟨D, hD, hDc, hDK, hzD, hbD, hqD⟩ := compact_bypass_of_preconnected hK hlc
    isPreconnected_connectedComponentIn
    (fun x hx => (connectedComponentIn_subset (K \ {z}) q hx).1)
    hbQ (mem_connectedComponentIn hq) hzQ
  exact ⟨a, a - 1, ha, by linarith, hbefore, D, hD, hDc, hDK, hzD, hbD, hqD⟩

/-- A finite chain of real curves whose consecutive closure endpoints join an
initial point to a separated open region must have a first landing at the
separating point. Its preceding links provide the compact bypass. -/
lemma phase_chain_first_landing {X : Type*} [MetricSpace X] {K U : Set X}
    (hK : IsCompact K) (hlc : LocallyConnectedSpace K)
    {γ : ℕ → ℝ → X} {p : ℕ → X} {q z : X} {N : ℕ} (hN : 0 < N)
    (hγ : ∀ k ≤ N, Continuous (γ k)) (hγK : ∀ k ≤ N, ∀ t, γ k t ∈ K)
    (hleft : ∀ k ≤ N, Tendsto (γ k) atBot (𝓝 (p k)))
    (hright : ∀ k < N, p (k + 1) ∈ closure (range (γ k)))
    (hpne : ∀ k ≤ N, 0 < k → p k ≠ z)
    (hzero : ∀ t, γ 0 t ≠ z) (hq : q ∈ range (γ 0))
    (hfinal : ∃ t, γ N t ∈ U)
    (hsep : ∀ C : Set X, C ⊆ K → IsPreconnected C → q ∈ C →
      (∃ w ∈ C, w ∈ U) → z ∈ C) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∃ a b : ℝ,
      γ k a = z ∧ b < a ∧ (∀ t < a, γ k t ≠ z) ∧
      ∃ D : Set X, IsCompact D ∧ IsPreconnected D ∧ D ⊆ K ∧ z ∉ D ∧
        γ k b ∈ D ∧ q ∈ D := by
  classical
  have hpK : ∀ k ≤ N, p k ∈ K := fun k hk => hK.isClosed.mem_of_tendsto
    (hleft k hk) (Eventually.of_forall (hγK k hk))
  have hqK : q ∈ K \ {z} := by
    obtain ⟨t, rfl⟩ := hq
    exact ⟨hγK 0 (by omega) t, hzero t⟩
  let Q := connectedComponentIn (K \ {z}) q
  have hzQ : z ∉ Q := fun hz => (connectedComponentIn_subset _ _ hz).2 rfl
  have hland : ∃ k : ℕ, k ≤ N ∧ ∃ t, γ k t = z := by
    by_contra hn
    have havoid : ∀ k ≤ N, z ∉ range (γ k) := by
      rintro k hk ⟨t, ht⟩
      exact hn ⟨k, hk, t, ht⟩
    have hpNQ : p N ∈ Q := closure_chain_component
      (fun k hk => isPreconnected_range (hγ k (by omega)))
      (fun k hk x hx => by obtain ⟨t, rfl⟩ := hx; exact hγK k (by omega) t)
      (fun k hk => havoid k (by omega))
      (fun k hk _ => mem_closure_of_tendsto (hleft k (by omega))
        (Eventually.of_forall (fun t => mem_range_self t)))
      hright hpK hpne hq N le_rfl hN
    have hC := preconnected_insert_closure (isPreconnected_range (hγ N le_rfl))
      (mem_closure_of_tendsto (hleft N le_rfl)
        (Eventually.of_forall (fun t => mem_range_self t)))
    have hCQ : insert (p N) (range (γ N)) ⊆ Q := by
      rw [show Q = connectedComponentIn (K \ {z}) (p N) from connectedComponentIn_eq hpNQ]
      apply hC.subset_connectedComponentIn (mem_insert _ _)
      rintro x (rfl | ⟨t, rfl⟩)
      · exact ⟨hpK N le_rfl, hpne N le_rfl hN⟩
      · exact ⟨hγK N le_rfl t, fun he => havoid N le_rfl ⟨t, he⟩⟩
    obtain ⟨t, ht⟩ := hfinal
    exact hzQ (hsep Q (fun x hx => (connectedComponentIn_subset _ _ hx).1)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hqK)
      ⟨γ N t, hCQ (Or.inr (mem_range_self t)), ht⟩)
  let k := Nat.find hland
  have hk : k ≤ N ∧ ∃ t, γ k t = z := Nat.find_spec hland
  have hk0 : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    obtain ⟨t, ht⟩ := hk.2
    exact hzero t (he ▸ ht)
  have havoid : ∀ j < k, z ∉ range (γ j) := by
    rintro j hj ⟨t, ht⟩
    exact Nat.find_min hland hj ⟨by omega, t, ht⟩
  have hpQ : p k ∈ Q := closure_chain_component
    (fun j hj => isPreconnected_range (hγ j (by omega)))
    (fun j hj x hx => by obtain ⟨t, rfl⟩ := hx; exact hγK j (by omega) t)
    havoid
    (fun j hj _ => mem_closure_of_tendsto (hleft j (by omega))
      (Eventually.of_forall (fun t => mem_range_self t)))
    (fun j hj => hright j (by omega))
    (fun j hj => hpK j (by omega)) (fun j hj => hpne j (by omega)) hq k le_rfl hk0
  obtain ⟨a, b, ha, hba, hbefore, D, hD, hDc, hDK, hzD, hbD, hqD⟩ :=
    first_landing_with_compact_bypass hK hlc (hγ k hk.1) (hγK k hk.1)
      (hleft k hk.1) (hpne k hk.1 hk0) hqK hpQ hk.2
  exact ⟨k, hk0, hk.1, a, b, ha, hba, hbefore, D, hD, hDc, hDK, hzD, hbD, hqD⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
