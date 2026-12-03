import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Assembly
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.MeanSelection

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter Set MeasureTheory
open scoped Topology

theorem isOpen_lawDomain (L : ℝ) : IsOpen (lawDomain L) :=
  (isOpen_Ioo.preimage continuous_snd).and
    ((isOpen_lt continuous_const continuous_fst).and
      (isOpen_lt (by fun_prop) continuous_const))

/-- Restrict the frozen almost-everywhere laws to their strict aperture. -/
theorem ae_rateLaw_lawDomain
    (c : Fin 4 → ℝ) (m L : ℝ) (a : Fin 4 → (ℝ × ℝ) → ℝ)
    (S : ℝ → ℝ) {W : Set (ℝ × ℝ)}
    (hW : W = {q | q.2 ∈ Ioo (0 : ℝ) 1})
    (hlaw : ∀ᵐ q ∂volume.restrict W, 0 < q.1 → q.1 + L * q.2 < L →
      RateLaw c m L (deriv S q.2) (fun j => a j q)) :
    ∀ᵐ q ∂volume.restrict (lawDomain L),
      RateLaw c m L (deriv S q.2) (fun j => a j q) := by
  have hsubset : lawDomain L ⊆ W := by
    intro q hq
    rw [hW]
    exact hq.1
  filter_upwards [ae_restrict_mem (isOpen_lawDomain L).measurableSet,
    ae_restrict_of_ae_restrict_of_subset hsubset hlaw] with q hq hqLaw
  exact hqLaw hq.2.1 hq.2.2

/-- The analytic local regions imply the complete tuple selection. -/
theorem selection_of_localRegions
    (γ m L : ℝ) (c : Fin 4 → ℝ) (a : Fin 4 → (ℝ × ℝ) → ℝ)
    (D : (ℝ × ℝ) → ℝ) (b S : ℝ → ℝ)
    (hL : 0 < L) (hc0 : c 0 = 0)
    (hcap : ∀ q j, 0 ≤ a j q ∧ a j q ≤ 1)
    (hlaw : ∀ᵐ q ∂volume.restrict (lawDomain L),
      RateLaw c m L (deriv S q.2) (fun j => a j q))
    (hregions : LocalRegions γ L c a D b S) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ),
      (∀ k : Fin 2, HalfTrace D (b u) u (-deriv b u) (d k) k ∧
        ∀ j : Fin 4, c j ≠ -deriv b u →
          HalfTrace (a j) (b u) u (-deriv b u) (A k j) k) →
      0 ≤ -deriv b u → -deriv b u ≤ L →
      ∃ (r : Fin 3 → Fin 4 → ℝ) (δ : Fin 3 → ℝ),
        (∀ k, RateLaw c m L (deriv S u) (r k) ∧ 0 ≤ δ k) ∧
        (0 < -deriv b u → (∑ j, r 0 j) - 2 ≤ 0 ∧ γ ≤ r 0 0 ∧
          δ 0 = d 0 ∧ ∀ j, c j ≠ -deriv b u → r 0 j = A 0 j) ∧
        (-deriv b u < L → 0 ≤ (∑ j, r 1 j) - 2 ∧
          δ 1 = d 1 ∧ ∀ j, c j ≠ -deriv b u → r 1 j = A 1 j) ∧
        (-deriv b u = 0 → γ ≤ r 2 0 ∧
          δ 2 = d 1 ∧ ∀ j, c j ≠ -deriv b u → r 2 j = A 1 j) := by
  filter_upwards [hregions] with u hu
  intro A d htrace hp hpL
  obtain ⟨hd, hminus, hplus, hzero⟩ := hu A d htrace hp hpL
  apply assemble_inward_tuples γ m L (deriv S u) (-deriv b u) c A d hL hp
  · intro hp'
    obtain ⟨hγ, hR⟩ := hminus hp'
    obtain ⟨r, δ, hrlaw, hδ, hsign, hδd, hcoord⟩ :=
      exists_rate_tuple_of_approxRegions c m L (-deriv b u) a (A 0) S u (d 0)
        (fun r => (∑ j, r j) - 2) (by fun_prop) (B := 2) (by norm_num)
        (fun r hr => by
          have := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => (hr j).1
          linarith) hcap (hd 0) hlaw hR
    have hzero_ne : c 0 ≠ -deriv b u := by rw [hc0]; exact hp'.ne
    refine ⟨r, δ, hrlaw, hδ, hsign, ?_, hδd, hcoord⟩
    simpa only [hcoord 0 hzero_ne] using hγ
  · intro hp'
    obtain ⟨r, δ, hrlaw, hδ, hsign, hδd, hcoord⟩ :=
      exists_rate_tuple_of_approxRegions c m L (-deriv b u) a (A 1) S u (d 1)
        (fun r => 2 - ∑ j, r j) (by fun_prop) (B := 2) (by norm_num)
        (fun r hr => by
          have hsum : (∑ j, r j) ≤ 4 := by
            calc
              _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hr j).2
              _ = 4 := by norm_num
          linarith) hcap (hd 1) hlaw (hplus hp')
    exact ⟨r, δ, hrlaw, hδ, by linarith, hδd, hcoord⟩
  · intro hp'
    obtain ⟨r, δ, hrlaw, hδ, hsign, hδd, hcoord⟩ :=
      exists_rate_tuple_of_approxRegions c m L (-deriv b u) a (A 1) S u (d 1)
        (fun r => γ - r 0) (by fun_prop) (B := |γ| + 1) (by positivity)
        (fun r hr => by linarith [neg_abs_le γ, (hr 0).2])
        hcap (hd 1) hlaw (hzero hp')
    exact ⟨r, δ, hrlaw, hδ, by linarith, hδd, hcoord⟩

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
