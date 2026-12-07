import Submission.P2M.Context_ac4bcc8c55754b658f4d5bc27cb937c7
import Submission.Theorems.Thm_Geometry_Equichordal_fanCharacteristicSet_semigroup
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_finite_above
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
                                                                       
                                                                           
                                 
                                             
                     

open Geometry.Equichordal Set Filter Topology

theorem _root_.P2M_Sol_fa41d5efc0224e3aad7a7bc2277f361c.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ fanCharacteristicSet b) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (Tendsto (v ∘ σ) atTop (𝓝 0) ∨
        ∃ c ∈ fanCharacteristicSet b, ∀ n, v (σ n) = c) := by
  have hbnd := (fanCharacteristicSet_semigroup b hb hb1).2.1
  obtain ⟨c, hc, σ, hσ, ht⟩ := isCompact_Icc.tendsto_subseq
    (fun n => show v n ∈ Icc (0 : ℝ) 1 from ⟨(hbnd _ (hv n)).1.le, (hbnd _ (hv n)).2⟩)
  by_cases hc0 : c = 0
  · exact ⟨σ, hσ, Or.inl (hc0 ▸ ht)⟩
  have hcp : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
  let S := {x : ℝ | c / 2 ≤ x ∧ ∃ w : List Bool, fanWordCharacteristic b w = x}
  -- The positive cutoff makes every nonzero limiting characteristic isolated.
  have hS : S.Finite := fanWordCharacteristic_finite_above b hb hb1 (c / 2) (half_pos hcp)
  have hmem : ∀ᶠ n in atTop, v (σ n) ∈ S := by
    filter_upwards [ht.eventually (Ioi_mem_nhds (by linarith : c / 2 < c))] with n hn
    obtain ⟨w, _, hw⟩ := hv (σ n)
    exact ⟨hn.le, w, hw⟩
  have hclosed : IsClosed (S \ {c}) := hS.sdiff.isClosed
  have havoid : (S \ {c})ᶜ ∈ 𝓝 c :=
    hclosed.isOpen_compl.mem_nhds (by simp)
  have hevent : ∀ᶠ n in atTop, v (σ n) = c := by
    filter_upwards [hmem, ht.eventually havoid] with n hn hn'
    change v (σ n) ∉ S \ {c} at hn'
    by_contra hne
    exact hn' ⟨hn, hne⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  have hν : c ∈ fanCharacteristicSet b := by
    rw [← hN N le_rfl]
    exact hv (σ N)
  refine ⟨fun n => σ (n + N), hσ.comp (fun _ _ h => Nat.add_lt_add_right h N), Or.inr ?_⟩
  exact ⟨c, hν, fun n => hN (n + N) (Nat.le_add_left N n)⟩

