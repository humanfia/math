-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootCoarseningCount.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootGridCoarsening

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- The fixed enlargement of an actual original-source root cap. -/
noncomputable def doubledRootCap (S : PacketSystem) (U : E2 →ₗᵢ[ℝ] E2)
    (z w : E2) (b a : ℝ) : Finset (Fin S.n) := by
  classical
  exact Finset.univ.filter fun i => S.co i ≠ 0 ∧
    InRect U z (2 * S.ε ^ b) (2 * S.ε ^ a) (S.V i) ∧
    InRect U w (2 * S.ε ^ b) (2 * S.ε ^ a) (S.X i)

/-- Accepted finite rounded covers control the doubled cap by625
original-width caps, with precisely the same orientation and depths. -/
private theorem card_doubledRootCap_le_aux {S : PacketSystem} (hε : 0 < S.ε)
    (M : ℕ) (hM : M = 2)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a B : ℝ)
    (hcount : ∀ z' w' : E2, ((activeRootCap S U z' w' b a).card : ℝ) ≤ B) :
    ((doubledRootCap S U z w b a).card : ℝ) ≤ 625 * B := by
  classical
  let C := Tags.CoverAlphabet M
  let vz (t : C) := Tags.tagCenter M U z (S.ε ^ b) (S.ε ^ a) t.1
  let xz (t : C) := Tags.tagCenter M U w (S.ε ^ b) (S.ε ^ a) t.2
  have hsub : doubledRootCap S U z w b a ⊆
      Finset.univ.biUnion (fun t : C => activeRootCap S U (vz t) (xz t) b a) := by
    intro i hi
    simp only [doubledRootCap, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hco := hi.1
    have hv := hi.2.1
    have hx := hi.2.2
    let t : C := (Tags.pointTag M U z (S.ε ^ b) (S.ε ^ a) (S.V i),
      Tags.pointTag M U w (S.ε ^ b) (S.ε ^ a) (S.X i))
    apply Finset.mem_biUnion.mpr
    refine ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ?_⟩
    refine ⟨Finset.mem_univ _, hco, ?_, ?_⟩
    · exact Tags.mem_tagged_rect U z (S.V i) (Real.rpow_pos_of_pos hε _)
        (Real.rpow_pos_of_pos hε _) (by simpa only [hM, Nat.cast_ofNat] using hv)
    · exact Tags.mem_tagged_rect U w (S.X i) (Real.rpow_pos_of_pos hε _)
        (Real.rpow_pos_of_pos hε _) (by simpa only [hM, Nat.cast_ofNat] using hx)
  calc
    _ ≤ ((Finset.univ.biUnion (fun t : C => activeRootCap S U (vz t) (xz t) b a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ t : C, ((activeRootCap S U (vz t) (xz t) b a).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _t : C, B := Finset.sum_le_sum fun t _ => hcount _ _
    _ = 625 * B := by norm_num [C, Tags.CoverAlphabet, Finset.sum_const, hM]

/-- A fixed cover of the doubled original root cap. -/
theorem card_doubledRootCap_le {S : PacketSystem} (hε : 0 < S.ε)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a B : ℝ)
    (hcount : ∀ z' w' : E2, ((activeRootCap S U z' w' b a).card : ℝ) ≤ B) :
    ((doubledRootCap S U z w b a).card : ℝ) ≤ 625 * B :=
  card_doubledRootCap_le_aux hε 2 rfl U z w b a B hcount

/-- Actual nonzero original atoms in the cells represented by one
rounded root-normal coarsening label. -/
noncomputable def rootCoarseningSources (S : PacketSystem) (w : ℝ)
    (q : Cut.RootNormalLabel) : Finset (Fin S.n) := by
  classical
  exact Finset.univ.filter fun i => S.co i ≠ 0 ∧
    Cut.rootNormalLabel w q.1 (Cut.rootGridKey w (S.V i) (S.X i)) = q

/-- The source list for the reverse coarsening is DERIVED from literal
cell geometry and original root-cap counts. It is valid for every biased
atom marginal and does not choose a source-dependent label center. -/
theorem card_rootCoarseningSources_le {S : PacketSystem} {ε j γ g : ℝ}
    (hεeq : ε = S.ε) (hε : 0 < ε) (hε1 : ε ≤ 1) (hj : 0 ≤ j)
    (hcount : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
      ((activeRootCap S U z w 0 j).card : ℝ) ≤ (1 / ε) ^ (g - apWeight γ 0 j))
    (q : Cut.RootNormalLabel) :
    ((rootCoarseningSources S (ε ^ j) q).card : ℝ) ≤
      625 * (1 / ε) ^ (g - (1 - γ) * j) := by
  classical
  have hw := Real.rpow_pos_of_pos hε j
  have hw1' : ε ^ j ≤ 1 := Real.rpow_le_one hε.le hε1 hj
  have hsub : rootCoarseningSources S (ε ^ j) q ⊆
      doubledRootCap S q.1 (Cut.rootNormalVelocity (ε ^ j) q)
        (Cut.rootNormalPosition (ε ^ j) q) 0 j := by
    intro i hi
    obtain ⟨-, hco, hlabel⟩ := Finset.mem_filter.mp hi
    have hgeo := Cut.root_cell_mem_normal_coarsening hw hw1' q.1 (S.V i) (S.X i)
      (Cut.rootGridKey (ε ^ j) (S.V i) (S.X i)) rfl
    rw [hlabel] at hgeo
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hco, ?_, ?_⟩
    · simpa only [← hεeq, Real.rpow_zero, mul_one] using hgeo.1
    · simpa only [← hεeq, Real.rpow_zero, mul_one] using hgeo.2
  have hc := card_doubledRootCap_le (S := S) (hεeq ▸ hε) q.1
    (Cut.rootNormalVelocity (ε ^ j) q) (Cut.rootNormalPosition (ε ^ j) q) 0 j
    ((1 / ε) ^ (g - apWeight γ 0 j)) (hcount q.1)
  have heq : apWeight γ 0 j = (1 - γ) * j := by simp only [apWeight, mul_zero, zero_add]
  rw [heq] at hc
  exact (show ((rootCoarseningSources S (ε ^ j) q).card : ℝ) ≤ _ by
    exact_mod_cast Finset.card_le_card hsub).trans hc

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
