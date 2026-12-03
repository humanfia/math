import Submission.Obl.br3_ren_wang.ForwardScalarGain
import Submission.Obl.br3_ren_wang.ReflectedScalarGain
import Submission.Obl.br3_ren_wang.StrictComponentReduction
import Submission.Obl.br3_ren_wang.SmallAngularBudgetSelection

/-!
A root-flat no-gain profile has simultaneous approximate point and pencil
contacts at arbitrarily short clocks. Both endpoint point excesses and
the pencil excess are small relative to that SAME clock.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

open Submission.Obl.br3_ren_wang.AngularBudgetSelection

/-- Simultaneous small contacts in the unresolved root-flat case. This
is an endpoint condition, not a uniform upper bound on all prefixes. -/
theorem exists_joint_small_contacts_of_root_flat_no_gain
    {h g : ℝ → ℝ} {s d γ K ε R : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hε : 0 < ε) (hR : 0 < R)
    (profiles : ExactProfilePair h g s d K)
    (hstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hflat : sSup (rootSlopes g) = s)
    (hno : ¬ ScalarProfileGain h g s d γ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c < R ∧
      h c - d * c ∈ Set.Icc 0 (ε * c) ∧
      h (1 - c) - d * (1 - c) ∈ Set.Icc 0 (ε * c) ∧
      g c - s * c ∈ Set.Icc 0 (ε * c) := by
  let ζ := γ / 8
  let ν := min ε (ζ * ε / (4 * (K + ζ)))
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hν : 0 < ν := lt_min hε (by positivity)
  have hνε : ν ≤ ε := min_le_left _ _
  have hνpoint : ν ≤ ζ * ε / (4 * (K + ζ)) := min_le_right _ _
  have hupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t := by
    intro t ht
    have hh := profiles.pencil_inc 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    simpa only [profiles.pencil_zero, sub_zero] using hh
  obtain ⟨c, α, β, hc, hc1, hcR, hsα, _hα1, hαA, _hβlow, hβ, hβs,
      hcoarse, hfine, hbudget⟩ :=
    exists_small_nearly_conserved_split hs hν profiles.pencil_zero profiles.pencil_cont
      profiles.pencil_base hupper hR hstrict
  have hαs : α = s := le_antisymm (by simpa only [hflat] using hαA) hsα
  subst α
  have hbudgetc : s - (s * c + β * (1 - c)) ≤ ν * c :=
    hbudget.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.le)
  have hbudgetpoint : s - (s * c + β * (1 - c)) ≤
      ζ * (ε * c) / (4 * (K + ζ)) := by
    have hh := mul_le_mul_of_nonneg_right hνpoint hc.le
    have heq : (ζ * ε / (4 * (K + ζ))) * c = ζ * (ε * c) / (4 * (K + ζ)) := by ring
    rw [heq] at hh
    exact hbudgetc.trans hh
  have hEc : h c - d * c ≤ ε * c := by
    by_contra! hh
    exact hno (scalarGain_of_forward_excess_at_original_coarse hs hγ hsd hds hK
      (mul_pos hε hc) hc hc1 hβ hβs profiles.point_zero profiles.point_base profiles.point_lip
      hcoarse hfine (by linarith only [hh]) hbudgetpoint)
  have hEtail : h (1 - c) - d * (1 - c) ≤ ε * c := by
    by_contra! hh
    have hAC : 0 ≤ d / 2 - (s / 2 - γ) := by linarith only [hsd, hγ]
    have hBC : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith only [hds, hγ]
    have hAF : 0 ≤ d / 2 - (β / 2 - γ) := by linarith only [hβs, hsd, hγ]
    have hBF : 0 ≤ 1 - d / 2 - (β / 2 - γ) := by linarith only [hβs, hds, hγ]
    have hζBF : ζ ≤ 1 - d / 2 - (β / 2 - γ) := by dsimp only [ζ]; linarith only [hβs, hds, hγ]
    have hζAC : ζ ≤ (d / 2 - (s / 2 - γ)) / 2 := by dsimp only [ζ]; linarith only [hsd, hγ]
    have hs1 : s ≤ 1 := by linarith only [hsd, hds]
    exact hno (scalarGain_of_reflected_excess hK hζ (mul_pos hε hc) hc hc1 hs hs1 hβ
      (hβs.trans hs1) hAC hBC hAF hBF hζBF hζAC profiles.point_zero profiles.point_base
      profiles.point_lip hcoarse hfine (by linarith only [hh]) hbudgetpoint)
  have laws := zeroContactLaws_of_no_gain hs hγ hsd hds hK profiles.point_zero
    profiles.point_one profiles.point_base profiles.point_lip profiles.pencil_zero
    profiles.pencil_cont profiles.pencil_inc profiles.pencil_base hno
  have hg1 : g 1 = s := by
    have hh := laws.reflect 0 ⟨le_rfl, zero_le_one⟩ (by simpa using profiles.pencil_zero)
    simpa only [sub_zero, mul_one] using hh
  have hF : g c - s * c ≤ ε * c := by
    have hh := hfine (1 - c) ⟨by linarith only [hc1], le_rfl⟩
    rw [show c + (1 - c) = 1 by ring, hg1] at hh
    have hm := mul_le_mul_of_nonneg_right hνε hc.le
    nlinarith only [hh, hbudgetc, hm]
  refine ⟨c, hc, hc1, hcR, ⟨?_, hEc⟩, ⟨?_, hEtail⟩, ⟨?_, hF⟩⟩
  · exact sub_nonneg.mpr (profiles.point_base c ⟨hc.le, hc1.le⟩)
  · exact sub_nonneg.mpr (profiles.point_base (1 - c) ⟨by linarith only [hc1], by linarith only [hc]⟩)
  · exact sub_nonneg.mpr (profiles.pencil_base c ⟨hc.le, hc1.le⟩)

end Submission.Obl.br3_ren_wang.ProfileFunctional
