-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/UniformGain.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.DimensionStability

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- A gain estimate with all its numerical witnesses fixed. -/
def GainAt (s d e η D c : ℝ) : Prop := by
  classical
  exact ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (M : ℝ) (P : Finset Plane)
    (T : Plane → Finset Plane), Configuration ρ η s d M P T →
      c * ρ ^ (-s - e) * M ≤ ((P.biUnion T).card : ℝ)

/-- Both dimension parameters can vary in one neighborhood, while the gain
and every numerical witness are kept fixed. -/
theorem DimensionGain.locally_uniform {s d e : ℝ} (he : 0 < e)
    (h : DimensionGain s d e) :
    ∃ ν η D c : ℝ, 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s' d' : ℝ, |s' - s| < ν → d - ν ≤ d' →
        GainAt s' d' (e / 2) η D c := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ := h
  let ν := min (η / 4) (e / 4)
  have hνη : ν ≤ η / 4 := min_le_left _ _
  have hνe : ν ≤ e / 4 := min_le_right _ _
  refine ⟨ν, η / 2, min 1 D, c, by dsimp [ν]; positivity,
    by positivity, lt_min zero_lt_one hD, hc, ?_⟩
  intro s' d' hs' hd' ρ hρ hρD M P T hcfg
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hslo := (abs_lt.mp hs').1
  have hshi := (abs_lt.mp hs').2
  have hPn : Nonconcentrated ρ d (ρ ^ (-η)) P :=
    nonconcentrated_dimension_with_loss hρ (by linarith) (by linarith) hcfg.point_nc
  have hTn : ∀ x ∈ P, Nonconcentrated ρ s (ρ ^ (-η)) (T x) := by
    intro x hx
    exact nonconcentrated_dimension_with_loss hρ (by linarith) (by linarith)
      (hcfg.line_nc x hx)
  have hcfg' : Configuration ρ η s d M P T :=
    ⟨hcfg.nonempty, hcfg.point_bound, hcfg.point_sep, hPn,
      hcfg.card_lower, hcfg.card_upper, hcfg.line_bound, hcfg.line_sep, hTn,
      hcfg.incident⟩
  have hpow : ρ ^ (-s' - e / 2) ≤ ρ ^ (-s - e) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hc.le) hcfg.mass_nonneg).trans
      (hest ρ hρ (hρD.trans_le (min_le_right _ _)) M P T hcfg')

/-- Fixed positive gains on a compact set of slope dimensions have common
witnesses. The resulting point-dimension interval extends below one. -/
theorem uniform_gain_on_compact {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hgain : ∀ s ∈ K, ∃ e : ℝ, 0 < e ∧ DimensionGain s 1 e) :
    ∃ e ν η D c : ℝ, 0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s ∈ K, ∀ d : ℝ, 1 - ν ≤ d → GainAt s d e η D c := by
  classical
  have hlocal (s : K) : ∃ e ν η D c : ℝ,
      0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
        ∀ s' d' : ℝ, |s' - s.val| < ν → 1 - ν ≤ d' →
          GainAt s' d' e η D c := by
    obtain ⟨e, he, hg⟩ := hgain s s.property
    obtain ⟨ν, η, D, c, hν, hη, hD, hc, hl⟩ := hg.locally_uniform he
    exact ⟨e / 2, ν, η, D, c, by positivity, hν, hη, hD, hc, hl⟩
  choose e ν η D c he hν hη hD hc hl using hlocal
  obtain ⟨F, hFcover⟩ := hK.elim_finite_subcover
    (fun s : K => Metric.ball s.val (ν s)) (fun _ => Metric.isOpen_ball) (by
      intro s hs
      apply Set.mem_iUnion.mpr
      exact ⟨⟨s, hs⟩, by simpa using hν ⟨s, hs⟩⟩)
  have hF : F.Nonempty := by
    obtain ⟨s, hs⟩ := hKne
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hFcover hs)
    obtain ⟨htF, _⟩ := Set.mem_iUnion.mp ht
    exact ⟨t, htF⟩
  let e₀ := F.inf' hF e
  let ν₀ := F.inf' hF ν
  let η₀ := F.inf' hF η
  let D₀ := min 1 (F.inf' hF D)
  let c₀ := F.inf' hF c
  have he₀ : 0 < e₀ := (Finset.lt_inf'_iff _).mpr (fun s _ => he s)
  have hν₀ : 0 < ν₀ := (Finset.lt_inf'_iff _).mpr (fun s _ => hν s)
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr (fun s _ => hη s)
  have hD₀ : 0 < D₀ := lt_min zero_lt_one
    ((Finset.lt_inf'_iff _).mpr (fun s _ => hD s))
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr (fun s _ => hc s)
  refine ⟨e₀, ν₀, η₀, D₀, c₀, he₀, hν₀, hη₀, hD₀, hc₀, ?_⟩
  intro s hs d hd ρ hρ hρD M P T hcfg
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hFcover hs)
  obtain ⟨htF, hst⟩ := Set.mem_iUnion.mp ht
  have hst' : |s - t.val| < ν t := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hst
  have he_le : e₀ ≤ e t := Finset.inf'_le _ htF
  have hν_le : ν₀ ≤ ν t := Finset.inf'_le _ htF
  have hη_le : η₀ ≤ η t := Finset.inf'_le _ htF
  have hD_le : D₀ ≤ D t := (min_le_right _ _).trans (Finset.inf'_le _ htF)
  have hc_le : c₀ ≤ c t := Finset.inf'_le _ htF
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hg := hl t s d hst' (by linarith) ρ hρ (hρD.trans_le hD_le) M P T
    (hcfg.weaken hρ hρ1 hη_le le_rfl le_rfl)
  have hpow : ρ ^ (-s - e₀) ≤ ρ ^ (-s - e t) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hc_le hpow (by positivity) (hc t).le) hcfg.mass_nonneg).trans hg

/-- The fixed bush theorem supplies a gain uniform on every compact subinterval
of slope dimensions strictly between zero and one. -/
theorem uniform_gain_on_compact_of_bush (h : SetBushInput) {K : Set ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKrange : K ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ e ν η D c : ℝ, 0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s ∈ K, ∀ d : ℝ, 1 - ν ≤ d → GainAt s d e η D c := by
  apply uniform_gain_on_compact hK hKne
  intro s hs
  exact dimension_gain_ge_one_of_bush h (hKrange hs).1 (hKrange hs).2 le_rfl

end Submission.Lib.BR3AffineGain.Affine.NormalChart
