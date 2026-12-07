-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalizerColors.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalizerColors.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalizerPacking
import Submission.Obl.br3_kt_critical_incidence.MetricColoring

/-! One fixed separation palette for ALL earlier localizer families. Time
boxes are embedded as integer labels, so no count of time boxes, localizers,
or packets appears in the palette size. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem color_localizer_union {n l Jloc Jatom : ℕ}
    (loc : Fin n → Fin l) (time : Fin l → ℤ)
    (lcol : Fin l → Fin Jloc) (acol : Fin n → Fin Jatom)
    (V X : Fin n → E2) (VC XC : Fin l → E2)
    {ρ σ sv sx D : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hsv : 0 < sv) (hsx : 0 < sx)
    (hρsv : ρ ≤ sv) (hσsx : σ ≤ sx) (hD : 0 ≤ D)
    (hlsep : ∀ j j', j ≠ j' → time j = time j' → lcol j = lcol j' →
      sv ≤ ‖VC j - VC j'‖ ∨ sx ≤ ‖XC j - XC j'‖)
    (hasep : ∀ i i', i ≠ i' → loc i = loc i' → acol i = acol i' →
      ρ ≤ ‖V i - V i'‖ ∨ σ ≤ ‖X i - X i'‖)
    (hcenters : ∀ i, ‖V i - VC (loc i)‖ ≤ D * sv ∧ ‖X i - XC (loc i)‖ ≤ D * sx) :
    ∃ f : Fin n → Fin (⌈((Jloc : ℝ) * (8 * (D + 1) + 2) ^ 4) *
        ((Jatom : ℝ) * 10000)⌉₊ + 1),
      ∀ i j, i ≠ j → time (loc i) = time (loc j) → f i = f j →
        ρ ≤ ‖V i - V j‖ ∨ σ ≤ ‖X i - X j‖ := by
  classical
  let pos (i : Fin n) : ℝ × (E2 × E2) :=
    (2 * (time (loc i) : ℝ), ρ⁻¹ • V i, σ⁻¹ • X i)
  letI : PseudoMetricSpace (Fin n) := PseudoMetricSpace.induced pos inferInstance
  have hn {a : ℝ} (ha : 0 < a) (v w : E2) :
      ‖a⁻¹ • v - a⁻¹ • w‖ = ‖v - w‖ / a := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    ring
  have hd (i j : Fin n) : dist i j =
      max |2 * (time (loc i) : ℝ) - 2 * (time (loc j) : ℝ)|
        (max (‖V i - V j‖ / ρ) (‖X i - X j‖ / σ)) := by
    change ‖pos i - pos j‖ = _
    simp only [pos, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    rw [hn hρ, hn hσ]
  have hkey {i j : Fin n} (hij : dist i j ≤ 1) : time (loc i) = time (loc j) := by
    rw [hd] at hij
    have hh := abs_le.mp (max_le_iff.mp hij).1
    have hlo : (-1 : ℤ) ≤ 2 * time (loc i) - 2 * time (loc j) := by exact_mod_cast hh.1
    have hhi : 2 * time (loc i) - 2 * time (loc j) ≤ (1 : ℤ) := by exact_mod_cast hh.2
    omega
  have hnear {i j : Fin n} (hij : dist i j ≤ 1) : ‖V i - V j‖ ≤ ρ ∧ ‖X i - X j‖ ≤ σ := by
    rw [hd] at hij
    have hh := max_le_iff.mp (max_le_iff.mp hij).2
    exact ⟨(div_le_one hρ).mp hh.1, (div_le_one hσ).mp hh.2⟩
  let B : ℝ := ((Jloc : ℝ) * (8 * (D + 1) + 2) ^ 4) * ((Jatom : ℝ) * 10000)
  have hlocal (j : Fin n) (_hj : j ∈ (Finset.univ : Finset (Fin n))) :
      ((Finset.univ : Finset (Fin n)).filter (fun i => dist i j ≤ 1)).card ≤ ⌈B⌉₊ + 1 := by
    let F := (Finset.univ : Finset (Fin n)).filter (fun i => dist i j ≤ 1)
    have hcard := localizer_union_count F loc time (time (loc j)) lcol acol V X VC XC
      (V j) (X j) hρ hσ hsv hsx hρsv hσsx hD
      (fun i hi => hkey (Finset.mem_filter.mp hi).2) hlsep
      (fun i _ i' _ hii hloc hcol => hasep i i' hii hloc hcol)
      (fun i _ => hcenters i) (fun i hi => hnear (Finset.mem_filter.mp hi).2)
    have hc : F.card ≤ ⌈B⌉₊ := by exact_mod_cast hcard.trans (Nat.le_ceil B)
    exact hc.trans (Nat.le_succ _)
  obtain ⟨f, hf⟩ :=
    Submission.Obl.br3_kt_critical_incidence.metric_coloring_of_local_card
      Finset.univ (by norm_num : (0 : ℝ) ≤ 1) (Nat.succ_pos _) hlocal
  refine ⟨f, ?_⟩
  intro i j hij htime hcolor
  have hh := hf i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcolor
  rw [hd, htime, sub_self, abs_zero] at hh
  rcases lt_max_iff.mp hh with hbad | hphase
  · norm_num at hbad
  · rcases lt_max_iff.mp hphase with hv | hx
    · exact Or.inl ((one_lt_div hρ).mp hv).le
    · exact Or.inr ((one_lt_div hσ).mp hx).le

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
