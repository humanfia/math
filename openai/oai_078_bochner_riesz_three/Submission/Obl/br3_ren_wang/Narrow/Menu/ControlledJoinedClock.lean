-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ControlledJoinedClock.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ControlledJoinedClock.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit 8fef10cb,
-- file Submission/Obl/br3_ren_wang/ControlledJoinedClock.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ControlledChordClock

/-! Joined ordinary/B/ordinary costs on nearby clocks. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

noncomputable def controlledJoinedCost (h : ℝ → ℝ)
    (s γ eB a b D p q u v : ℝ) : ℝ :=
  windowCost h (s / 2 - γ) 0 a p q + ((D + s) / 2 - γ + eB) * (b - a) +
    windowCost h (s / 2 - γ) b 1 u v

/-- The B block uses its actual point increment, so moving its clock
has no inverse-length loss in the scalar cost. -/
theorem moved_B_block_cost_close
    {h h' : ℝ → ℝ} {δ K s γ eB a c A B D D' : ℝ}
    (hK : 0 ≤ K)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1)
    (hAa : |A - a| ≤ δ) (hBb : |B - (a + c)| ≤ δ)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * (B - A) = h' B - h' A) :
    |((D' + s) / 2 - γ + eB) * (B - A) - ((D + s) / 2 - γ + eB) * c| ≤
      (1 + K + 2 * |s / 2 - γ + eB|) * δ := by
  have hda := abs_le.mp (profile_observation_close hK hclose hlip
    ⟨hA, hAB.trans hB⟩ ⟨ha, by linarith only [hc, hac]⟩ hAa)
  have hdb := abs_le.mp (profile_observation_close hK hclose hlip
    ⟨hA.trans hAB, hB⟩ ⟨by linarith only [ha, hc], hac⟩ hBb)
  have hlen : |(B - A) - c| ≤ 2 * δ := by
    have haa := abs_le.mp hAa
    have hbb := abs_le.mp hBb
    rw [abs_le]
    constructor <;> linarith only [haa.1, haa.2, hbb.1, hbb.2]
  have hangle : |(s / 2 - γ + eB) * ((B - A) - c)| ≤ 2 * |s / 2 - γ + eB| * δ := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left hlen (abs_nonneg (s / 2 - γ + eB))
    nlinarith only [hh]
  have hang := abs_le.mp hangle
  rw [abs_le]
  constructor <;> nlinarith only [hda.1, hda.2, hdb.1, hdb.2, hang.1, hang.2, hD, hD']

/-- Every actual new head/tail cut is close to an admissible old cut.
The resulting joined cost error is uniform in all four selected cuts. -/
theorem controlled_joined_cost_close_with_clocks
    {h h' : ℝ → ℝ} {δ K s γ eB a c A B D D' p q u v : ℝ}
    (hK : 0 ≤ K)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t - h t| ≤ δ)
    (hlip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |h u - h v| ≤ K * |u - v|)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c ≤ 1)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1)
    (hAa : |A - a| ≤ δ) (hBb : |B - (a + c)| ≤ δ)
    (hD : D * c = h (a + c) - h a)
    (hD' : D' * (B - A) = h' B - h' A)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hqA : q ≤ A)
    (hBu : B ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∃ p₀ q₀ u₀ v₀ : ℝ,
      0 ≤ p₀ ∧ p₀ ≤ q₀ ∧ q₀ ≤ a ∧ a + c ≤ u₀ ∧ u₀ ≤ v₀ ∧ v₀ ≤ 1 ∧
      |controlledJoinedCost h' s γ eB A B D' p q u v -
        controlledJoinedCost h s γ eB a (a + c) D p₀ q₀ u₀ v₀| ≤
        (5 * K + 4 * |s / 2 - γ| + 9 + 2 * |s / 2 - γ + eB|) * δ := by
  let p₀ := min p a
  let q₀ := min q a
  let u₀ := max u (a + c)
  let v₀ := max v (a + c)
  have hp₀ : 0 ≤ p₀ := le_min hp ha
  have hpq₀ : p₀ ≤ q₀ := min_le_min_right a hpq
  have hq₀ : q₀ ≤ a := min_le_right _ _
  have hu₀ : a + c ≤ u₀ := le_max_right _ _
  have huv₀ : u₀ ≤ v₀ := max_le_max_right (a + c) huv
  have hv₀ : v₀ ≤ 1 := max_le hv hac
  have hpclose : |p - p₀| ≤ δ := head_cut_close (hpq.trans hqA) hAa
  have hqclose : |q - q₀| ≤ δ := head_cut_close hqA hAa
  have huclose : |u - u₀| ≤ δ := tail_cut_close hBu hBb
  have hvclose : |v - v₀| ≤ δ := tail_cut_close (hBu.trans huv) hBb
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hAa
  have ha1 : a ≤ 1 := by linarith only [hc, hac]
  have hA1 : A ≤ 1 := hAB.trans hB
  have hhead := abs_le.mp (windowCost_close_with_clocks (k := s / 2 - γ) hK hclose hlip
    (a := 0) (b := a) (A := 0) (B := A)
    ⟨le_rfl, zero_le_one⟩ ⟨hp₀, hpq₀.trans (hq₀.trans ha1)⟩
    ⟨hp₀.trans hpq₀, hq₀.trans ha1⟩ ⟨le_rfl, zero_le_one⟩
    ⟨hp, hpq.trans (hqA.trans hA1)⟩ ⟨hp.trans hpq, hqA.trans hA1⟩
    (by simpa only [sub_self, abs_zero] using hδ) hAa hpclose hqclose)
  have htail := abs_le.mp (windowCost_close_with_clocks (k := s / 2 - γ) hK hclose hlip
    (a := a + c) (b := 1) (A := B) (B := 1)
    ⟨by linarith only [ha, hc], hac⟩ ⟨(by linarith only [ha, hc] : 0 ≤ a + c).trans hu₀, huv₀.trans hv₀⟩
    ⟨((by linarith only [ha, hc] : 0 ≤ a + c).trans hu₀).trans huv₀, hv₀⟩
    ⟨hA.trans hAB, hB⟩ ⟨(hA.trans hAB).trans hBu, huv.trans hv⟩
    ⟨((hA.trans hAB).trans hBu).trans huv, hv⟩
    hBb (by simpa only [sub_self, abs_zero] using hδ) huclose hvclose)
  have hblock := abs_le.mp (moved_B_block_cost_close (s := s) (γ := γ) (eB := eB)
    hK hclose hlip ha hc hac hA hAB hB hAa hBb hD hD')
  refine ⟨p₀, q₀, u₀, v₀, hp₀, hpq₀, hq₀, hu₀, huv₀, hv₀, ?_⟩
  unfold controlledJoinedCost
  rw [show a + c - a = c by ring, abs_le]
  constructor <;> nlinarith only [hhead.1, hhead.2, htail.1, htail.2, hblock.1, hblock.2]

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
