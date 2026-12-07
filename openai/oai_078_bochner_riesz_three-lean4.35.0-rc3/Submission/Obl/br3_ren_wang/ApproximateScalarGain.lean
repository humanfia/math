import Submission.Obl.br3_ren_wang.ScalarProfileGain
import Submission.Obl.br3_ren_wang.BallUnequalCostStability

/-!
A genuine scalar witness is stable with the additive prefix allowance
used by the actual incidence backend. Coarse and fine exponents are
independent. All exponents and clocks are fixed before a neighborhood
of the two profiles is chosen.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ProfileFunctional

/-- The certificates and the cut cost of one fixed scheme. -/
def ApproximateScalarScheme (h g : ℝ → ℝ) (s d γ ι e a c α β : ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t + ι) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) (1 - a - c), β * t ≤ g (c + t) - g c + ι) ∧
  ∀ oP oQ u v p q r z : ℝ,
    0 ≤ oP → oP ≤ oQ → oQ ≤ a →
    0 ≤ u → u ≤ v → v ≤ 1 - a - c →
    u ≤ p → p ≤ q → q ≤ u + c →
    v ≤ r → r ≤ z → z ≤ v + c →
    (d + s) / 2 - γ + e ≤
      ballUnequalCost h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ)
        a c oP oQ u v p q r z

/-- An actual scalar witness with an additive allowance in its two
pencil prefix certificates. Its angular dimensions are strictly interior. -/
def ApproximateScalarProfileGain (h g : ℝ → ℝ) (s d γ ι e : ℝ) : Prop :=
  ∃ a c α β : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c < 1 ∧
    0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧
    ApproximateScalarScheme h g s d γ ι e a c α β

/-- A fixed strict scalar gain survives an arbitrarily prescribed
positive certificate allowance. In particular no equality alpha=s is
required by this stability statement. -/
theorem exists_robust_scalar_scheme
    {h g : ℝ → ℝ} {s d γ : ℝ}
    (hgain : ScalarProfileGain h g s d γ) :
    ∃ a c α β e : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c < 1 ∧
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 0 < e ∧
      ∀ ι : ℝ, 0 < ι → ∃ δ : ℝ, 0 < δ ∧
        ∀ h' g' : ℝ → ℝ,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t - g t| ≤ δ) →
          ApproximateScalarScheme h' g' s d γ ι e a c α β := by
  obtain ⟨a, c, α, β, e, ha, hc, hac, hα, hα1, hβ, hβ1, he,
    hcoarse, hfine, hcost⟩ := hgain
  let ζ := e / 4
  let α' := α - min α ζ / 2
  let β' := β - min β ζ / 2
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hα' : 0 < α' := by dsimp only [α']; linarith only [min_le_left α ζ, hα]
  have hα'α : α' ≤ α := by dsimp only [α']; linarith only [(lt_min hα hζ).le]
  have hα'1 : α' < 1 := by dsimp only [α']; linarith only [lt_min hα hζ, hα1]
  have hβ' : 0 < β' := by dsimp only [β']; linarith only [min_le_left β ζ, hβ]
  have hβ'β : β' ≤ β := by dsimp only [β']; linarith only [(lt_min hβ hζ).le]
  have hβ'1 : β' < 1 := by dsimp only [β']; linarith only [lt_min hβ hζ, hβ1]
  have hαclose : |(α' / 2 - γ) - (α / 2 - γ)| ≤ ζ := by
    dsimp only [α']
    rw [abs_le]
    constructor <;> linarith only [(lt_min hα hζ).le, min_le_right α ζ, hζ]
  have hβclose : |(β' / 2 - γ) - (β / 2 - γ)| ≤ ζ := by
    dsimp only [β']
    rw [abs_le]
    constructor <;> linarith only [(lt_min hβ hζ).le, min_le_right β ζ, hζ]
  refine ⟨a, c, α', β', e / 2, ha, hc, hac, hα', hα'1, hβ', hβ'1, half_pos he, ?_⟩
  intro ι hι
  let δ := min (ι / 2) (e / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδι : δ ≤ ι / 2 := min_le_left _ _
  have hδe : δ ≤ e / 16 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  intro h' g' hh hg
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith only [ht.2, hac, ha]⟩
    have hcmp := mul_le_mul_of_nonneg_right hα'α ht.1
    have hlim := hcoarse t ht
    have hdiff := (abs_le.mp (hg t ht1)).1
    linarith only [hcmp, hlim, hdiff, hδι, hι]
  · intro t ht
    have ht1 : c + t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hc, ht.1], by linarith only [ht.2, ha]⟩
    have hc1 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc, by linarith only [hac, ha]⟩
    have hcmp := mul_le_mul_of_nonneg_right hβ'β ht.1
    have hlim := hfine t ht
    have hdiff1 := (abs_le.mp (hg (c + t) ht1)).1
    have hdiff0 := (abs_le.mp (hg c hc1)).2
    linarith only [hcmp, hlim, hdiff1, hdiff0, hδι]
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hlim := hcost oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hdiff := ballUnequalCost_close hh hζ.le
      (show |(s / 2 - γ) - (s / 2 - γ)| ≤ ζ by simp only [sub_self, abs_zero]; exact hζ.le)
      hαclose hβclose ⟨ha, by linarith only [hac, hc]⟩
      hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hdiff' := (abs_le.mp hdiff).1
    dsimp only [ζ] at hdiff'
    linarith only [hlim, hdiff', hδe]

/-- A prescribed positive prefix allowance is a direct specialization
of the fixed-scheme stability theorem. -/
theorem scalarProfileGain_stable_with_prefix_allowance
    {h g : ℝ → ℝ} {s d γ ι : ℝ}
    (hgain : ScalarProfileGain h g s d γ) (hι : 0 < ι) :
    ∃ e δ : ℝ, 0 < e ∧ 0 < δ ∧
      ∀ h' g' : ℝ → ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t - g t| ≤ δ) →
        ApproximateScalarProfileGain h' g' s d γ ι e := by
  obtain ⟨a, c, α, β, e, ha, hc, hac, hα, hα1, hβ, hβ1, he, hstable⟩ :=
    exists_robust_scalar_scheme hgain
  obtain ⟨δ, hδ, hδstable⟩ := hstable ι hι
  refine ⟨e, δ, he, hδ, ?_⟩
  intro h' g' hh hg
  exact ⟨a, c, α, β, ha, hc, hac, hα, hα1, hβ, hβ1, hδstable h' g' hh hg⟩

end Submission.Obl.br3_ren_wang.ProfileFunctional
