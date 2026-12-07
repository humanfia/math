-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GroupedAnchors.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/GroupedAnchors.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ShearColors

/-! Anchor changes on selected subfamilies and on arbitrarily many groups
reuse ONE finite separation palette. No number of groups enters the class
bound. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem recolor_physical_anchor_on {n J : ℕ} (F : Finset (Fin n))
    (col : Fin n → Fin J) (V X : Fin n → E2)
    {ρ σ d : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hd : |d| * ρ ≤ σ)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖X i - X j‖) :
    ∃ g : Fin n → Fin (J * 104976 + 1),
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → g i = g j →
        ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖(X i + d • V i) - (X j + d • V j)‖ := by
  classical
  let e := Fintype.equivFin {i : Fin n // i ∈ F}
  let V' : Fin (Fintype.card {i : Fin n // i ∈ F}) → E2 := fun i => V (e.symm i).val
  let X' : Fin (Fintype.card {i : Fin n // i ∈ F}) → E2 := fun i => X (e.symm i).val
  let col' : Fin (Fintype.card {i : Fin n // i ∈ F}) → Fin J := fun i => col (e.symm i).val
  obtain ⟨f, hf⟩ := recolor_physical_anchor col' V' X' hρ hσ hd
    (fun i j hij hcol => hsep (e.symm i).val (e.symm i).property
      (e.symm j).val (e.symm j).property
      (fun heq => hij (e.symm.injective (Subtype.ext heq))) hcol)
  let g : Fin n → Fin (J * 104976 + 1) := fun i =>
    if hi : i ∈ F then f (e ⟨i, hi⟩) else ⟨0, by omega⟩
  refine ⟨g, ?_⟩
  intro i hi j hj hij hcolor
  have hc : f (e ⟨i, hi⟩) = f (e ⟨j, hj⟩) := by
    simpa only [g, dif_pos hi, dif_pos hj] using hcolor
  have hne : e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ := by
    intro heq
    exact hij (congrArg Subtype.val (e.injective heq))
  simpa only [V', X', Equiv.symm_apply_apply] using hf _ _ hne hc

/-- Each occupied group has its own anchor displacement; a SINGLE palette
works for all groups and all later subsets. The displacement bound is
required only for groups that occur. -/
theorem recolor_grouped_anchor {n J : ℕ} {K : Type*}
    (key : Fin n → K) (d : K → ℝ) (col : Fin n → Fin J) (V X : Fin n → E2)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hd : ∀ k, (∃ i, key i = k) → |d k| * ρ ≤ σ)
    (hsep : ∀ i j, i ≠ j → key i = key j → col i = col j →
      ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖X i - X j‖) :
    ∃ g : Fin n → Fin (J * 104976 + 1),
      ∀ i j, i ≠ j → key i = key j → g i = g j →
        ρ ≤ ‖V i - V j‖ ∨
          σ ≤ ‖(X i + d (key i) • V i) - (X j + d (key j) • V j)‖ := by
  classical
  have hgroup (k : K) : ∃ g : Fin n → Fin (J * 104976 + 1),
      ∀ i, key i = k → ∀ j, key j = k → i ≠ j → g i = g j →
        ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖(X i + d k • V i) - (X j + d k • V j)‖ := by
    let F := Finset.univ.filter (fun i : Fin n => key i = k)
    by_cases hF : F.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hF
      have hdk := hd k ⟨i₀, (Finset.mem_filter.mp hi₀).2⟩
      obtain ⟨g, hg⟩ := recolor_physical_anchor_on F col V X hρ hσ hdk
        (fun i hi j hj hij hcol => hsep i j hij
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hcol)
      refine ⟨g, ?_⟩
      intro i hi j hj hij hcol
      exact hg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) hij hcol
    · refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro i hi
      exact (hF ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim
  choose colors hcolors using hgroup
  refine ⟨fun i => colors (key i) i, ?_⟩
  intro i j hij hkey hcol
  have hc : colors (key i) i = colors (key i) j := by simpa only [← hkey] using hcol
  simpa only [← hkey] using hcolors (key i) i rfl j hkey.symm hij hc

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
