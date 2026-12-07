import Submission.Obl.FixedPriceTransfer.FiniteAmbientLaw
import Submission.Obl.FixedPriceTransfer.CylinderApproximation
import Submission.Obl.FixedPriceTransfer.ExpectedCounts
import Mathlib.Tactic.Push
import Mathlib.MeasureTheory.Constructions.UnitInterval

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {G Γ Ω I : Type*} [Group G] [Group Γ] [MeasurableSpace Ω] [Fintype I]

/-- A finite set of cylinder tests admits a finite-model labeling whose normalized
aggregate count is arbitrarily close to its Bernoulli expectation. -/
theorem exists_finiteAmbientName_count_average_le (ι : G →* Γ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ → ℕ) (σ : (k : ℕ) → G →* Equiv.Perm (Fin (n k)))
    (hn : ∀ k, 0 < n k)
    (hfree : ∀ g : G, g ≠ 1 → Tendsto
      (fun k => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ))
      atTop (nhds 0))
    (L : I → Set (Γ → Ω)) (B : Set (Γ → Ω))
    (hL : ∀ i, L i ∈ measurableCylinders (fun _ : Γ => Ω))
    (hB : B ∈ measurableCylinders (fun _ : Γ => Ω)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (z : Fin (n k) → Γ → Ω),
      ((∑ i : I, (Set.ncard {v : Fin (n k) | finiteAmbientName ι (σ k) v z ∈ L i} : ℝ)) +
        (Set.ncard {v : Fin (n k) | finiteAmbientName ι (σ k) v z ∈ B} : ℝ)) / (n k : ℝ) ≤
      (∑ i : I, (Measure.infinitePi (fun _ : Γ => P)).real (L i)) +
        (Measure.infinitePi (fun _ : Γ => P)).real B + ε := by
  classical
  let ν (k : ℕ) : Measure (Fin (n k) → Γ → Ω) :=
    Measure.infinitePi (fun _ : Fin (n k) => Measure.infinitePi (fun _ : Γ => P))
  let c : ℝ := (∑ i : I, (Measure.infinitePi (fun _ : Γ => P)).real (L i)) +
    (Measure.infinitePi (fun _ : Γ => P)).real B
  have hlim : Tendsto (fun k =>
      ((∑ i : I, ∑ v : Fin (n k), (ν k).real
          (finiteAmbientName ι (σ k) v ⁻¹' L i)) +
        (∑ v : Fin (n k), (ν k).real (finiteAmbientName ι (σ k) v ⁻¹' B))) / (n k : ℝ))
      atTop (nhds c) := by
    simpa only [c, ν, Finset.sum_div, add_div] using
      (tendsto_finsetSum Finset.univ (fun i _ =>
        tendsto_finiteAmbientName_average ι P n σ hn hfree (hL i))).add
        (tendsto_finiteAmbientName_average ι P n σ hn hfree hB)
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 (c + ε) (lt_add_of_pos_right c hε)).exists
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hex : ∃ z : Fin (n k) → Γ → Ω,
      ((∑ i : I, (Set.ncard {v : Fin (n k) | finiteAmbientName ι (σ k) v z ∈ L i} : ℝ)) +
        (Set.ncard {v : Fin (n k) | finiteAmbientName ι (σ k) v z ∈ B} : ℝ)) / (n k : ℝ) ≤ c + ε := by
    by_contra hnone
    push_neg at hnone
    have hbound (z : Fin (n k) → Γ → Ω) : (c + ε) * (n k : ℝ) ≤
        (∑ i : I, (Set.ncard {v : Fin (n k) | finiteAmbientName ι (σ k) v z ∈ L i} : ℝ)) +
          (Set.ncard {v : Fin (n k) | finiteAmbientName ι (σ k) v z ∈ B} : ℝ) :=
      ((lt_div_iff₀ hn').1 (hnone z)).le
    have hExp := le_sum_measureReal_of_le_sum_ncard (ν k)
      (fun i v => finiteAmbientName ι (σ k) v ⁻¹' L i)
      (fun i v => (MeasurableSet.of_mem_measurableCylinders (hL i)).preimage
        (measurable_finiteAmbientName ι (σ k) v))
      (fun v => finiteAmbientName ι (σ k) v ⁻¹' B)
      (fun v => (MeasurableSet.of_mem_measurableCylinders hB).preimage
        (measurable_finiteAmbientName ι (σ k) v)) ((c + ε) * (n k : ℝ)) hbound
    exact (not_le_of_gt hk) ((le_div_iff₀ hn').2 hExp)
  obtain ⟨z, hz⟩ := hex
  exact ⟨k, z, hz⟩

end Submission.Obl.FixedPriceTransfer
