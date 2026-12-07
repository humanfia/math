-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ScalarProfileGain.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ScalarProfileGain.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ScalarProfileGain.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.BallUnequalPencilCost

/-!
Actual scalar witnesses and consequences of their absence. The ordinary
head uses the original pencil dimension; both chart windows have their
own genuinely certified positive pencil dimensions. This file asserts no
geometric realization and no uniformity over profiles.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- A strict scalar gain with a genuine conditional pencil certificate.
Every tuple of the actual point cuts has to pay the same positive gain. -/
def ScalarProfileGain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ a c α β e : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c < 1 ∧
    0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
    0 < e ∧
    (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 - a - c), β * t ≤ g (c + t) - g c) ∧
    ∀ oP oQ u v p q r z : ℝ,
      0 ≤ oP → oP ≤ oQ → oQ ≤ a →
      0 ≤ u → u ≤ v → v ≤ 1 - a - c →
      u ≤ p → p ≤ q → q ≤ u + c →
      v ≤ r → r ≤ z → z ≤ v + c →
      (d + s) / 2 - γ + e ≤
        ballUnequalCost h (s / 2 - γ) (α / 2 - γ) (β / 2 - γ)
          a c oP oQ u v p q r z

/-- A point zero followed by a pencil contact cannot land at a positive
point excess without furnishing a strictly profitable window. -/
theorem scalarGain_of_contact_translation
    {h g : ℝ → ℝ} {s d γ K a c : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c < 1)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgc : g c = s * c) (hha : h a = d * a)
    (hexcess : d * (a + c) < h (a + c)) :
    ScalarProfileGain h g s d γ := by
  let ζ := γ / 4
  let θ := h (a + c) - d * (a + c)
  let e := ζ * θ / (4 * (K + ζ))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hθ : 0 < θ := sub_pos.mpr hexcess
  have he : 0 < e := by dsimp [e]; positivity
  have hA : 0 ≤ d / 2 - (s / 2 - γ) := by linarith
  have hB : 0 ≤ 1 - d / 2 - (s / 2 - γ) := by linarith
  have hζA : ζ ≤ d / 2 - (s / 2 - γ) := by dsimp [ζ]; linarith
  have hζB : ζ ≤ (1 - d / 2 - (s / 2 - γ)) / 2 := by dsimp [ζ]; linarith
  have hs1 : s ≤ 1 := by linarith only [hsd, hds]
  refine ⟨a, c, s, s, e, ha, hc, hac, hs, hs1, hs, hs1, he, ?_, ?_, ?_⟩
  · intro t ht
    exact hgbase t ⟨ht.1, by linarith [ht.2]⟩
  · intro t ht
    have hh := hgbase (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hgc]
    linarith only [hh]
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hamp : (4 * (K + ζ) / ζ) * (h a - d * a) + θ ≤
        h (a + c) - d * (a + c) := by rw [hha]; dsimp [θ]; ring_nf; exact le_rfl
    have hh := ballTubeCost_gap_of_amplification hA hB hK hζ hζA hζB ha hc hac.le
      hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz hhzero hhbase hhlip hamp
    change d / 2 + (s / 2 - γ) + e ≤
      ballTubeCost h (s / 2 - γ) a c oP oQ u v p q r z at hh
    change (d + s) / 2 - γ + e ≤
      ballTubeCost h (s / 2 - γ) a c oP oQ u v p q r z
    convert hh using 1 <;> ring

/-- A positive pencil excess reflected at a point zero gives a genuine
fine-pencil improvement, with no contact assumption on the coarse cut. -/
theorem scalarGain_of_pencil_at_point_zero
    {h g : ℝ → ℝ} {s d γ a : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (ha : 0 ≤ a) (ha1 : a < 1)
    (hhzero : h 0 = 0)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hginc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      u ≤ v → g v - g u ≤ v - u)
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hha : h a = d * a) (hexcess : s * (1 - a) < g (1 - a)) :
    ScalarProfileGain h g s d γ := by
  let θ := g (1 - a) - s * (1 - a)
  have hθ : 0 < θ := sub_pos.mpr hexcess
  have hL : 0 < 1 - a := sub_pos.mpr ha1
  have hL1 : 1 - a ≤ 1 := by linarith
  have hsub : Set.Icc (0 : ℝ) (1 - a) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨ht.1, ht.2.trans hL1⟩
  obtain ⟨c, β, hc, hcL, hsβ, _hβs, hβ1, _hlen, hcoarse, hfine, hcost⟩ :=
    exists_ball_gain_of_pencil_excess hs hγ hsd hds hL hL1 hθ hgzero
      (hgcont.mono hsub)
      (fun u hu v hv huv => hginc u (hsub hu) v (hsub hv) huv)
      (fun t ht => hgbase t (hsub ht))
      (show s * (1 - a) + θ ≤ g (1 - a) by dsimp [θ]; linarith)
      hhzero hhbase (by
        rw [show 1 - (1 - a) = a by ring, hha]
        have hh : 0 < min (θ / 4) (γ / 2) * θ / 8 := by positivity
        linarith only [hh])
  let e := min (θ / 4) (γ / 2) * θ / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hs1 : s ≤ 1 := by linarith only [hsd, hds]
  refine ⟨a, c, s, β, e, ha, hc, by linarith only [hcL], hs, hs1, hs.trans hsβ,
    hβ1.le, he, hcoarse, ?_, ?_⟩
  · simpa only [sub_sub] using hfine
  · intro oP oQ u v p q r z hoP hoPQ hoQ hu huv hv hup hpq hq hvr hrz hz
    have hh := hcost oP oQ u v p q r z hoP hoPQ (by linarith only [hoQ])
      hu huv (by linarith only [hv]) hup hpq hq hvr hrz hz
    dsimp only [e]
    convert hh using 1 <;> ring

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
