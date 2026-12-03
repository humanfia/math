-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/StrictComponentReduction.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/StrictComponentReduction.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/StrictComponentReduction.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Submission.Obl.br3_ren_wang.Narrow.Menu.NoGainFiniteContacts
import Submission.Obl.br3_ren_wang.Narrow.Menu.ScalarGainRescaling

/-!
The no-gain contact grid reduces arbitrary nonflat exact profiles to a
terminal component whose point and pencil excesses are strictly positive
throughout the open unit interval. The chosen component has a length
bounded below in terms of the original point excess and Lipschitz bound.
The remaining strict-component exclusion is not asserted here.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional

structure ExactProfilePair (h g : ℝ → ℝ) (s d K : ℝ) : Prop where
  point_zero : h 0 = 0
  point_one : h 1 = d
  point_base : ∀ t ∈ Set.Icc (0 : ℝ) 1, d * t ≤ h t
  point_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|
  pencil_zero : g 0 = 0
  pencil_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1)
  pencil_base : ∀ t ∈ Set.Icc (0 : ℝ) 1, s * t ≤ g t
  pencil_inc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    u ≤ v → g v - g u ≤ v - u

/-- Failure for a nonflat exact pair already occurs for a pair having
only the two endpoint contacts. It uses the same s,d,gamma,K. -/
theorem strict_component_of_no_gain
    {h g : ℝ → ℝ} {s d γ K θ : ℝ}
    (hs : 0 < s) (hγ : 0 < γ) (hsd : s ≤ d) (hds : d + s ≤ 2)
    (hK : 0 < K) (hθ : 0 < θ) (profiles : ExactProfilePair h g s d K)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, d * x + θ ≤ h x)
    (hno : ¬ ScalarProfileGain h g s d γ) :
    ∃ L : ℝ, 0 < L ∧ min (θ / (2 * K)) 1 ≤ L ∧ L ≤ 1 ∧
      let H := fun t : ℝ => (h (1 - L + L * t) - h (1 - L)) / L
      let G := fun t : ℝ => g (L * t) / L
      ExactProfilePair H G s d K ∧
      G 1 = s ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, d * t < H t ∧ s * t < G t) ∧
      ¬ ScalarProfileGain H G s d γ := by
  obtain ⟨n, hn, hbound, hgrid, hstrict⟩ := finite_contacts_of_no_gain hs hγ hsd hds
    hK hθ profiles.point_zero profiles.point_one profiles.point_base profiles.point_lip
    hexcess profiles.pencil_zero profiles.pencil_cont profiles.pencil_inc profiles.pencil_base hno
  have laws := zeroContactLaws_of_no_gain hs hγ hsd hds hK.le
    profiles.point_zero profiles.point_one profiles.point_base profiles.point_lip
    profiles.pencil_zero profiles.pencil_cont profiles.pencil_inc profiles.pencil_base hno
  let L : ℝ := 1 / n
  let a : ℝ := 1 - L
  let H := fun t : ℝ => (h (a + L * t) - h a) / L
  let G := fun t : ℝ => g (L * t) / L
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hL : 0 < L := div_pos zero_lt_one hnR
  have hL1 : L ≤ 1 := (div_le_one hnR).mpr hn1
  have hLn : L * n = 1 := by dsimp only [L]; field_simp
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := by dsimp only [a]; constructor <;> linarith
  have hLa : L ∈ Set.Icc (0 : ℝ) 1 := ⟨hL.le, hL1⟩
  have hgL : g L = s * L :=
    (hgrid L hLa).2.mpr ⟨1, hn, by simp only [L, Nat.cast_one]⟩
  have hga : g a = s * a := laws.reflect L hLa hgL
  have hha : h a = d * a := (laws.same a ha).mpr hga
  have haL : a + L = 1 := by dsimp only [a]; ring
  have mapP (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : a + L * t ∈ Set.Icc (0 : ℝ) 1 := by
    have ht0 := mul_nonneg hL.le ht.1
    have ht1 := mul_le_mul_of_nonneg_left ht.2 hL.le
    constructor <;> nlinarith only [ht0, ht1, ha.1, haL]
  have mapG (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : L * t ∈ Set.Icc (0 : ℝ) 1 := by
    have ht0 := mul_nonneg hL.le ht.1
    have ht1 := mul_le_mul_of_nonneg_left ht.2 hL.le
    exact ⟨ht0, by nlinarith only [ht1, hL1]⟩
  have H_excess (t : ℝ) : H t - d * t = (h (a + L * t) - d * (a + L * t)) / L := by
    dsimp only [H]
    rw [hha]
    field_simp
    ring
  have hprofiles : ExactProfilePair H G s d K := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [H]
      simp
    · dsimp only [H]
      rw [mul_one, haL, profiles.point_one, hha]
      apply (div_eq_iff hL.ne').mpr
      nlinarith only [haL]
    · intro t ht
      have hh := profiles.point_base _ (mapP t ht)
      dsimp only [H]
      apply (le_div_iff₀ hL).mpr
      rw [hha]
      nlinarith only [hh]
    · intro x hx y hy
      rw [H_excess, H_excess, ← sub_div, abs_div, abs_of_pos hL]
      apply (div_le_iff₀ hL).mpr
      have hh := profiles.point_lip _ (mapP x hx) _ (mapP y hy)
      have heq : a + L * x - (a + L * y) = L * (x - y) := by ring
      rw [heq, abs_mul, abs_of_pos hL] at hh
      nlinarith only [hh]
    · dsimp only [G]
      simp only [mul_zero, profiles.pencil_zero, zero_div]
    · exact (profiles.pencil_cont.comp (by fun_prop) mapG).div_const L
    · intro t ht
      have hh := profiles.pencil_base _ (mapG t ht)
      dsimp only [G]
      apply (le_div_iff₀ hL).mpr
      nlinarith only [hh]
    · intro u hu v hv huv
      have huv' := mul_le_mul_of_nonneg_left huv hL.le
      have hh := profiles.pencil_inc _ (mapG u hu) _ (mapG v hv) huv'
      dsimp only [G]
      rw [← sub_div]
      apply (div_le_iff₀ hL).mpr
      nlinarith only [hh]
  have hG1 : G 1 = s := by dsimp only [G]; rw [mul_one, hgL]; field_simp
  have strict (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : d * t < H t ∧ s * t < G t := by
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hLt : L * t ∈ Set.Ioo (0 : ℝ) (1 / n) := by
      constructor
      · exact mul_pos hL ht.1
      · change L * t < L
        nlinarith only [mul_lt_mul_of_pos_left ht.2 hL]
    have hgpos := (hstrict _ hLt).2
    have hgp : s * t < G t := by
      dsimp only [G]
      apply (lt_div_iff₀ hL).mpr
      nlinarith only [hgpos]
    have hhpos : d * (a + L * t) < h (a + L * t) := by
      apply lt_of_le_of_ne (profiles.point_base _ (mapP t htI))
      intro heq
      have hgz := (laws.same _ (mapP t htI)).mp heq.symm
      have hgr := laws.reflect _ (mapP t htI) hgz
      have hz0 : 1 - (a + L * t) ∈ Set.Ioo (0 : ℝ) (1 / n) := by
        have he : 1 - (a + L * t) = L * (1 - t) := by dsimp only [a]; ring
        rw [he]
        constructor
        · exact mul_pos hL (sub_pos.mpr ht.2)
        · change L * (1 - t) < L
          nlinarith only [mul_pos hL ht.1]
      have hh := (hstrict _ hz0).2
      linarith only [hh, hgr]
    have hhp : d * t < H t := by
      dsimp only [H]
      apply (lt_div_iff₀ hL).mpr
      rw [hha]
      nlinarith only [hhpos]
    exact ⟨hhp, hgp⟩
  refine ⟨L, hL, ?_, hL1, hprofiles, hG1, strict, ?_⟩
  · apply (le_div_iff₀ hnR).mpr
    exact hbound
  · intro hgain
    exact hno (ScalarProfileGain.of_terminal_rescaling hL hL1 hsd hds hγ.le
      profiles.point_zero profiles.point_base hgain)

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileFunctional
