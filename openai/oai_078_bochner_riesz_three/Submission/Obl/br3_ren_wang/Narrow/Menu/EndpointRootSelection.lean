-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/EndpointRootSelection.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/EndpointRootSelection.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/EndpointRootSelection.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.ClassicalRootSelection

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

/-- An ordinary soft head followed by an endpoint-rate point window. -/
def EndpointTailGain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ a α e : ℝ, 0 < a ∧ a < 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < e ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 - a), α * t ≤ g t) ∧
    ∀ u v p : ℝ, 0 ≤ u → u ≤ v → v ≤ a → a ≤ p → p ≤ 1 →
      (d + s) / 2 - γ + e ≤
        windowCost h (s / 2 - γ) 0 a u v + endpointWindowCost h α a 1 p

/-- An endpoint coarse tube and a genuinely certified soft fine pencil. -/
def EndpointTubeGain (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ c α β e : ℝ, 0 < c ∧ c < 1 ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < e ∧
    (∀ t ∈ Set.Icc (0 : ℝ) c, α * t ≤ g t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (1 - c), β * t ≤ g (c + t) - g c) ∧
    ∀ u v p r : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 - c →
      u ≤ p → p ≤ u + c → v ≤ r → r ≤ v + c →
      (d + s) / 2 - γ + e ≤ endpointNestedCost h α (β / 2 - γ) c u v p r

theorem ordinaryEndpointCost_complement
    {h : ℝ → ℝ} {d : ℝ} (hhzero : h 0 = 0) (hhone : h 1 = d)
    (k α a u v p : ℝ) :
    windowCost h k 0 a u v + endpointWindowCost h α a 1 p = d - 1 +
      (classicalWindowCost (complementProfile h d) α 0 (1 - a) (1 - p) +
        windowCost (complementProfile h d) k (1 - a) 1 (1 - v) (1 - u)) := by
  unfold windowCost endpointWindowCost classicalWindowCost complementProfile
  simp only [sub_sub_cancel, sub_zero, hhzero, hhone]
  ring

theorem endpointTailGain_of_complement_head
    {h g : ℝ → ℝ} {s d γ : ℝ} (hhzero : h 0 = 0) (hhone : h 1 = d)
    (hgain : ClassicalHeadGain (complementProfile h d) g s (2 - d) γ) :
    EndpointTailGain h g s d γ := by
  obtain ⟨c, α, e, hc, hc1, hα, hα1, he, hcert, hcost⟩ := hgain
  refine ⟨1 - c, α, e, by linarith only [hc1], by linarith only [hc], hα, hα1, he, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using hcert
  · intro u v p hu huv hv hap hp1
    have hh := hcost (1 - p) (1 - v) (1 - u)
      (by linarith only [hp1]) (by linarith only [hap])
      (by linarith only [hv]) (by linarith only [huv]) (by linarith only [hu])
    rw [ordinaryEndpointCost_complement hhzero hhone]
    have heq : 1 - (1 - c) = c := by ring
    rw [heq]
    nlinarith only [hh]

theorem endpointTubeGain_of_complement_tube
    {h g : ℝ → ℝ} {s d γ : ℝ}
    (hgain : ClassicalTubeGain (complementProfile h d) g s (2 - d) γ) :
    EndpointTubeGain h g s d γ := by
  obtain ⟨c, α, β, e, hc, hc1, hα, hα1, hβ, hβ1, he, hcert, hfine, hcost⟩ := hgain
  refine ⟨c, α, β, e, hc, hc1, hα, hα1, hβ, hβ1, he, hcert, hfine, ?_⟩
  intro u v p r hu huv hv hup hpc hvr hrc
  have hh := hcost (1 - c - v) (1 - c - u) (1 - r) (1 - p)
    (by linarith only [hv]) (by linarith only [huv]) (by linarith only [hu])
    (by linarith only [hrc]) (by linarith only [hvr])
    (by linarith only [hpc]) (by linarith only [hup])
  rw [endpointNestedCost_complement h d]
  nlinarith only [hh]

/-- The upper-dimension saturation alternative is exactly the lower one
for the complemented point profile. No derivative or linearization at a
point endpoint is assumed. -/
theorem endpoint_gain_of_root_above_complement
    {h g : ℝ → ℝ} {s d γ K : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 ≤ K) (hhzero : h 0 = 0) (hhone : h 1 = d)
    (hhbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t)
    (hhlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hgzero : g 0 = 0) (hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t)
    (hgupper : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ t)
    (hgstrict : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s * t < g t)
    (hdA : 2 - d < sSup (Submission.Obl.br3_ren_wang.Narrow.Menu.AngularBudgetSelection.rootSlopes g)) :
    EndpointTailGain h g s d γ ∨ EndpointTubeGain h g s d γ := by
  have hD : s ≤ 2 - d := by linarith only [hds]
  have hDs : 2 - d + s ≤ 2 := by linarith only [hsd]
  have hzero : complementProfile h d 0 = 0 := by simp [complementProfile, hhone]
  have hbase : ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 - d) * t ≤ complementProfile h d t := by
    intro t ht
    have hh := hhbase (1 - t) ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    rw [← sub_nonneg, complementProfile_excess]
    linarith only [hh]
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(complementProfile h d x - (2 - d) * x) -
        (complementProfile h d y - (2 - d) * y)| ≤ K * |x - y| := by
    intro x hx y hy
    rw [complementProfile_excess, complementProfile_excess]
    have hh := hhlip (1 - x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
      (1 - y) ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
    have heq : 1 - x - (1 - y) = y - x := by ring
    simpa only [heq, abs_sub_comm y x] using hh
  rcases classical_gain_of_root_above_point hs hγ hD hDs hK hzero hbase hlip
      hgzero hgcont hgbase hgupper hgstrict hdA with hhead | htube
  · exact Or.inl (endpointTailGain_of_complement_head hhzero hhone hhead)
  · exact Or.inr (endpointTubeGain_of_complement_tube htube)

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
