import Submission.Obl.k4_scalar_candidate_original_return.Prepared
import Submission.Obl.k4_scalar_true_atlas_terminal_lists.Basic

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set Filter

/-- In a fixed layer, the residual law on any assigned block is already
supported on that block's own original selected witness. -/
theorem assigned_block_diff_selected_null {p : Code} (hp : Exact p)
    {k B : ℕ} {r b h ε : ℝ} {flag : Bool} (a : Layer (W p k))
    (ha : ChartData p B r b h ε flag k
      a.T a.n a.world a.time a.prior a.selected a.u a.v a.width a.poly a.lists)
    (ρ : Fin (W p k) → Measure Inc) (hρ : ∀ g, ρ g ≤ mu p k g)
    (hsupport : ∀ g, ρ g {q | ∃ i, a.world i = g ∧ q ∈ a.selected i}ᶜ = 0)
    (i : Fin a.n) :
    ρ (a.world i) ((a.prior i ×ˢ I a.T (a.time i)) \ a.selected i) = 0 := by
  let F : Fin a.n → Set Inc := fun i => a.prior i ×ˢ I a.T (a.time i)
  have hpair := k4_scalar_true_atlas_terminal_lists.assigned_incidence_inter_null hp
    a.world a.time a.prior F ha.2.2.2.1 (fun _ => subset_rfl)
  have hsubset (j : Fin a.n) : a.selected j ⊆ F j :=
    (ha.2.2.2.2.1 j).trans inter_subset_right
  have hother (j : Fin a.n) : ∀ᵐ q ∂ρ (a.world i),
      j ≠ i → a.world j = a.world i → ¬(q ∈ F i ∧ q ∈ a.selected j) := by
    by_cases hji : j = i
    · subst j
      exact Eventually.of_forall (by simp)
    · by_cases hγ : a.world j = a.world i
      · have hzero : ρ (a.world i) (F i ∩ a.selected j) = 0 := by
          apply le_antisymm ?_ bot_le
          calc
            ρ (a.world i) (F i ∩ a.selected j) ≤
                mu p k (a.world i) (F i ∩ a.selected j) := hρ _ _
            _ ≤ mu p k (a.world i) (F i ∩ F j) :=
              measure_mono (fun q hq => ⟨hq.1, hsubset j hq.2⟩)
            _ = 0 := hpair i j (Ne.symm hji) hγ.symm
        have havoid : ∀ᵐ q ∂ρ (a.world i), ¬(q ∈ F i ∧ q ∈ a.selected j) := by
          apply ae_iff.mpr
          have heq : {q | ¬¬(q ∈ F i ∧ q ∈ a.selected j)} = F i ∩ a.selected j := by
            ext q
            simp
          rw [heq]
          exact hzero
        exact havoid.mono (fun q hq _ _ => hq)
      · exact Eventually.of_forall (by simp [hγ])
  have hselected : ∀ᵐ q ∂ρ (a.world i), ∃ j, a.world j = a.world i ∧ q ∈ a.selected j :=
    ae_iff.mpr (hsupport _)
  have hgood : ∀ᵐ q ∂ρ (a.world i), q ∈ F i → q ∈ a.selected i := by
    filter_upwards [hselected, ae_all_iff.mpr hother] with q hq hnot hF
    obtain ⟨j, hγ, hj⟩ := hq
    by_cases hji : j = i
    · simpa only [hji] using hj
    · exact False.elim (hnot j hji hγ ⟨hF, hj⟩)
  have hnull := ae_iff.mp hgood
  have heq : {q | ¬(q ∈ F i → q ∈ a.selected i)} = F i \ a.selected i := by
    ext q
    simp
  rw [heq] at hnull
  exact hnull

end Submission.Obl.k4_scalar_candidate_original_return
