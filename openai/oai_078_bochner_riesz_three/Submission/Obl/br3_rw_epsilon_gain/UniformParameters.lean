-- Adapted from this tree, o005, x0093, commitd2e0708, Submission/Obl/br3_ren_wang/UniformParameters.lean.
import Submission.Lib.BR3AffineGain.Affine.UniformGain

namespace Submission.Obl.br3_rw_epsilon_gain.NormalChart

open Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- Pointwise epsilon gains have common numerical witnesses on a compact
set of both the point and line dimension parameters. -/
theorem uniform_gain_on_parameter_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hgain : ∀ p ∈ K, ∃ e : ℝ, 0 < e ∧ DimensionGain p.1 p.2 e) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ p ∈ K, GainAt p.1 p.2 e η D c := by
  classical
  by_cases hKne : K.Nonempty
  · have hlocal (p : K) : ∃ e ν η D c : ℝ,
        0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
        ∀ q : ℝ × ℝ, dist q p.val < ν → GainAt q.1 q.2 e η D c := by
      obtain ⟨e, he, hg⟩ := hgain p p.property
      obtain ⟨ν, η, D, c, hν, hη, hD, hc, hl⟩ := Submission.Lib.BR3AffineGain.Affine.NormalChart.DimensionGain.locally_uniform he hg
      refine ⟨e / 2, ν, η, D, c, by linarith, hν, hη, hD, hc, ?_⟩
      intro q hqp
      have hh : |q.1 - p.val.1| < ν ∧ |q.2 - p.val.2| < ν := by
        simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff] using hqp
      exact hl q.1 q.2 hh.1 (by have := (abs_lt.mp hh.2).1; linarith)
    choose e ν η D c he hν hη hD hc hl using hlocal
    obtain ⟨F, hFcover⟩ := hK.elim_finite_subcover
      (fun p : K => Metric.ball p.val (ν p)) (fun _ => Metric.isOpen_ball) (by
        intro p hp
        exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, by simpa using hν ⟨p, hp⟩⟩)
    have hF : F.Nonempty := by
      obtain ⟨p, hp⟩ := hKne
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hFcover hp)
      obtain ⟨hqF, _⟩ := Set.mem_iUnion.mp hq
      exact ⟨q, hqF⟩
    let e₀ := F.inf' hF e
    let η₀ := F.inf' hF η
    let D₀ := min 1 (F.inf' hF D)
    let c₀ := F.inf' hF c
    have he₀ : 0 < e₀ := (Finset.lt_inf'_iff _).mpr (fun p _ => he p)
    have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr (fun p _ => hη p)
    have hD₀ : 0 < D₀ := lt_min zero_lt_one
      ((Finset.lt_inf'_iff _).mpr (fun p _ => hD p))
    have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr (fun p _ => hc p)
    refine ⟨e₀, η₀, D₀, c₀, he₀, hη₀, hD₀, hc₀, ?_⟩
    intro p hp ρ hρ hρD M P T hcfg
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hFcover hp)
    obtain ⟨hqF, hpq⟩ := Set.mem_iUnion.mp hq
    have hpq' : dist p q.val < ν q := by simpa only [Metric.mem_ball] using hpq
    have he_le : e₀ ≤ e q := Finset.inf'_le _ hqF
    have hη_le : η₀ ≤ η q := Finset.inf'_le _ hqF
    have hD_le : D₀ ≤ D q := (min_le_right _ _).trans (Finset.inf'_le _ hqF)
    have hc_le : c₀ ≤ c q := Finset.inf'_le _ hqF
    have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
    have hg := hl q p hpq' ρ hρ (hρD.trans_le hD_le) M P T
      (hcfg.weaken hρ hρ1 hη_le le_rfl le_rfl)
    have hpow : ρ ^ (-p.1 - e₀) ≤ ρ ^ (-p.1 - e q) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hc_le hpow (by positivity) (hc q).le) hcfg.mass_nonneg).trans hg
  · refine ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
    intro p hp
    exact (hKne ⟨p, hp⟩).elim

/-- The pointwise strict-middle epsilon input supplies a single gain on the
whole compact parameter region used by the subcritical recurrence. -/
theorem uniform_gain_on_middle_parameters
    (hgain : ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
      ∃ e : ℝ, 0 < e ∧ DimensionGain s d e)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        GainAt s d e η D c := by
  let K : Set (ℝ × ℝ) := (Set.Icc κ (1 - κ) ×ˢ Set.Icc (0 : ℝ) 2) ∩
    {p | p.1 + κ ≤ p.2 ∧ p.2 ≤ 2 - p.1}
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 + κ ≤ p.2 ∧ p.2 ≤ 2 - p.1} :=
    (isClosed_le (continuous_fst.add continuous_const) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hclosed
  obtain ⟨e, η, D, c, he, hη, hD, hc, hest⟩ := uniform_gain_on_parameter_compact hK (by
    intro p hp
    obtain ⟨⟨hs, hd⟩, hgap, htop⟩ := hp
    exact hgain p.1 p.2 (hκ.trans_le hs.1) (by linarith [hs.2]) (by linarith) htop)
  refine ⟨e, η, D, c, he, hη, hD, hc, ?_⟩
  intro s d hs hs1 hsd hd
  apply hest (s, d)
  have hs0 : 0 < s := hκ.trans_le hs
  exact ⟨⟨⟨hs, hs1⟩, ⟨by linarith, by linarith⟩⟩, hsd, hd⟩

end Submission.Obl.br3_rw_epsilon_gain.NormalChart
