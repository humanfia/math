-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralProfileUniform.lean.
-- Original source attributions are retained below.
import Mathlib

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush.Profiles

open Finset
open scoped Classical

-- Generalized to an independently chosen terminal slope from this accepted source:
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.frontloading_terminal_interval, obligation o214,
--   Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/ProfileObstruction.lean:12-51, lib da2150fe199f.
/-- A terminal minimum controls both the remaining interval length and the
angular excess at its right endpoint, with an independently chosen slope loss. -/
theorem terminal_interval (F : ℕ → ℝ) {n K : ℕ} {s d τ : ℝ}
    (hKn : K ≤ n) (hτ : 0 ≤ τ) (hβ1 : s - τ ≤ 1)
    (hFn : F n = s * (n : ℝ))
    (hmono : ∀ i j, i ≤ j → j ≤ n → F i ≤ F j)
    (hfront : s * (K : ℝ) + d * n ≤ F K) :
    ∃ a : ℕ, K ≤ a ∧ a ≤ n ∧ (d - τ) * (n : ℝ) ≤ (a - K : ℕ) ∧
      F a - s * a ≤ τ * n ∧
      ∀ z, z ≤ a - K → F a - (s - τ) * (z : ℝ) ≤ F (a - z) := by
  obtain ⟨a, ha, hmin⟩ := (Icc K n).exists_min_image
    (fun i => F i - (s - τ) * (i : ℝ)) ⟨n, mem_Icc.mpr ⟨hKn, le_rfl⟩⟩
  obtain ⟨hKa, han⟩ := mem_Icc.mp ha
  have ham := hmin n (mem_Icc.mpr ⟨hKn, le_rfl⟩)
  rw [hFn] at ham
  have hKreal : (K : ℝ) ≤ a := by exact_mod_cast hKa
  have hb := mul_le_of_le_one_left (show 0 ≤ (a : ℝ) - K by linarith) hβ1
  have hspan : (d - τ) * (n : ℝ) ≤ (a : ℝ) - K := by
    have hm := hmono K a hKa han
    nlinarith only [ham, hm, hfront, hb, mul_nonneg hτ (Nat.cast_nonneg (α := ℝ) K)]
  refine ⟨a, hKa, han, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_sub hKa] using hspan
  · nlinarith only [ham, mul_nonneg hτ (Nat.cast_nonneg (α := ℝ) a)]
  · intro z hz
    have hza : z ≤ a := hz.trans (Nat.sub_le _ _)
    have hKsub : K ≤ a - z := by omega
    have hh := hmin (a - z) (mem_Icc.mpr ⟨hKsub, (Nat.sub_le _ _).trans han⟩)
    rw [Nat.cast_sub hza] at hh
    nlinarith only [hh]

/-- Frontloading contradicts the all-scale energy premise as soon as the
point slope exceeds the average angular slope. The late-level estimate uses
angular nonconcentration and the terminal excess from `terminal_interval`. -/
theorem frontloading_obstruction (G F : ℕ → ℝ) {n K H : ℕ} {s θ d τ E : ℝ}
    (hKn : K ≤ n) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hτ : 0 < τ) (hτs : τ ≤ s) (hE : 0 ≤ E) (hH : 0 < H)
    (hHsmall : (H : ℝ) ≤ (d - τ) * n)
    (hFn : F n = s * (n : ℝ))
    (hmono : ∀ i j, i ≤ j → j ≤ n → F i ≤ F j)
    (hpoint : ∀ t, H ≤ t → t ≤ n → θ * (t : ℝ) - E ≤ G t)
    (hupper : ∀ t, H ≤ t → t ≤ n → G t ≤ 2 * (t : ℝ) + E)
    (hbush : ∀ t, t ≤ n → s * (t : ℝ) - E ≤ F t)
    (hfront : s * (K : ℝ) + d * n ≤ F K)
    (hgap : 2 * E < τ * (H : ℝ))
    (hbudget : (τ * n + 5 * E) * (θ - s + τ) +
        (2 - s) * ((2 - s + τ) * H + 2 * E) <
      (θ - s) * (d - τ) * n * (θ - s + τ)) :
    ∃ a h : ℕ, a ≤ n ∧ 0 < h ∧ h ≤ a ∧
      ∀ y, h ≤ y → y ≤ a →
        F a + G h - F h + E < G y + F (a - y) := by
  obtain ⟨a, hKa, han, hspan, htop, htail⟩ := terminal_interval F hKn hτ.le
    (by linarith) hFn hmono hfront
  let ℓ := a - K
  have hℓa : ℓ ≤ a := Nat.sub_le _ _
  have hHℓ : H ≤ ℓ := by exact_mod_cast hHsmall.trans hspan
  obtain ⟨h, hh, hmin⟩ := (Icc H ℓ).exists_min_image
    (fun t => G t - (s - τ) * (t : ℝ)) ⟨H, mem_Icc.mpr ⟨le_rfl, hHℓ⟩⟩
  obtain ⟨hHh, hhℓ⟩ := mem_Icc.mp hh
  have hhn : h ≤ n := (hhℓ.trans hℓa).trans han
  have hq : 0 < θ - s + τ := by linarith
  have hg : 0 < θ - s := sub_pos.mpr hsθ
  have hb : 0 ≤ 2 - s := by linarith
  have hloc : (θ - s + τ) * (h : ℝ) ≤ (2 - s + τ) * H + 2 * E := by
    have hp := hpoint h hHh hhn
    have hu := hupper H le_rfl ((hHℓ.trans hℓa).trans han)
    have hm := hmin H (mem_Icc.mpr ⟨le_rfl, hHℓ⟩)
    nlinarith only [hp, hu, hm]
  have hscale : (θ - s) * (d - τ) * n * (θ - s + τ) ≤
      (θ - s) * (ℓ : ℝ) * (θ - s + τ) := by
    have hh := mul_le_mul_of_nonneg_left hspan (mul_nonneg hg.le hq.le)
    nlinarith only [hh]
  have hfar : τ * n + (2 - s) * h + 5 * E < (θ - s) * (ℓ : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hloc hb
    have hp : (τ * n + (2 - s) * h + 5 * E) * (θ - s + τ) <
        ((θ - s) * (ℓ : ℝ)) * (θ - s + τ) := by
      nlinarith only [hm, hbudget.trans_le hscale]
    exact (mul_lt_mul_iff_left₀ hq).mp hp
  have hgap' : 2 * E < τ * (h : ℝ) := hgap.trans_le
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hHh) hτ.le)
  refine ⟨a, h, han, hH.trans_le hHh, hhℓ.trans hℓa, ?_⟩
  intro y hhy hya
  have hbh := hbush h hhn
  by_cases hyℓ : y ≤ ℓ
  · have hm := hmin y (mem_Icc.mpr ⟨hHh.trans hhy, hyℓ⟩)
    have ht := htail y hyℓ
    nlinarith only [hm, ht, hbh, hgap']
  · have hℓy : (ℓ : ℝ) ≤ y := by exact_mod_cast (lt_of_not_ge hyℓ).le
    have hpy := hpoint y (hHh.trans hhy) (hya.trans han)
    have hby := hbush (a - y) ((Nat.sub_le _ _).trans han)
    rw [Nat.cast_sub hya] at hby
    have huh := hupper h hHh hhn
    have hh := mul_le_mul_of_nonneg_left hℓy hg.le
    nlinarith only [hpy, hby, huh, hbh, hh, hfar, htop]


/-- Positive parameters for the finite profile obstruction, chosen before
any palette size or profiles. -/
theorem obstruction_parameters {s θ d : ℝ} (hs : 0 < s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hd : 0 < d) :
    ∃ τ H₀ ε : ℝ, 0 < τ ∧ τ ≤ s ∧ 0 < H₀ ∧ 2 * H₀ ≤ d - τ ∧
      0 < ε ∧ 2 * ε < τ * H₀ ∧
      (τ + 5 * ε) * (θ - s + τ) +
        (2 - s) * ((2 - s + τ) * (2 * H₀) + 2 * ε) <
        (θ - s) * (d - τ) * (θ - s + τ) := by
  let g := θ - s
  have hg : 0 < g := sub_pos.mpr hsθ
  let τ := min (s / 2) (min (d / 4) (g * d / (4 * (g + 1))))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτs : τ ≤ s := (min_le_left _ _).trans (by linarith)
  have hτd : τ ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hτf : τ * (4 * (g + 1)) ≤ g * d :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  let L := g * (d - τ) - τ
  have hL : 0 < L := by
    dsimp [L]
    nlinarith only [hτf, mul_pos hg hd]
  let q := g + τ
  have hq : 0 < q := by dsimp [q]; positivity
  let b := 2 - s
  let c := 2 - s + τ
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hdt : 0 < d - τ := by linarith
  let H₀ := min ((d - τ) / 8) (q * L / (16 * b * c))
  have hH₀ : 0 < H₀ := by dsimp [H₀]; positivity
  have hHsmall : 2 * H₀ ≤ d - τ := by
    have hh : H₀ ≤ (d - τ) / 8 := min_le_left _ _
    linarith
  have hHbudget : 2 * b * c * H₀ ≤ q * L / 8 := by
    have hh : H₀ * (16 * b * c) ≤ q * L :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [hh]
  let ε := min (τ * H₀ / 8) (q * L / (16 * (5 * q + 2 * b)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hgap : 2 * ε < τ * H₀ := by
    have hh : ε ≤ τ * H₀ / 8 := min_le_left _ _
    nlinarith only [hh, mul_pos hτ hH₀]
  have hεbudget : (5 * q + 2 * b) * ε ≤ q * L / 16 := by
    have hh : ε * (16 * (5 * q + 2 * b)) ≤ q * L :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith only [hh]
  have htotal : (τ + 5 * ε) * q + b * (c * (2 * H₀) + 2 * ε) < (τ + L) * q := by
    nlinarith only [hHbudget, hεbudget, mul_pos hq hL]
  have hid : (τ + L) * q = g * (d - τ) * q := by dsimp [L]; ring
  rw [hid] at htotal
  exact ⟨τ, H₀, ε, hτ, hτs, hH₀, hHsmall, hε, hgap, htotal⟩

/-- All-scale energy inequalities rule out fixed angular frontloading when
`0 < s < θ ≤ 1`. No dimension-one normalization of the point profile is needed. -/
theorem small_frontloading {s θ d : ℝ} (hs : 0 < s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hd : 0 < d) :
    ∃ ε : ℝ, ∃ n₀ : ℕ, 0 < ε ∧ 0 < n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ G F : ℕ → ℝ,
        F n = s * (n : ℝ) →
        (∀ i j, i ≤ j → j ≤ n → F i ≤ F j) →
        (∀ t, t ≤ n → θ * (t : ℝ) - ε * n ≤ G t) →
        (∀ t, t ≤ n → G t ≤ 2 * (t : ℝ) + ε * n) →
        (∀ t, t ≤ n → s * (t : ℝ) - ε * n ≤ F t) →
        (∀ a h, a ≤ n → 0 < h → h ≤ a →
          ∃ y, h ≤ y ∧ y ≤ a ∧
            G y + F (a - y) ≤ F a + G h - F h + ε * n) →
        ∀ K, K ≤ n → F K < s * (K : ℝ) + d * n := by
  obtain ⟨τ, H₀, ε, hτ, hτs, hH₀, hHsmall, hε, hgap, hbudget⟩ :=
    obstruction_parameters hs hsθ hθ hd
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (1 / H₀) 1)
  have hn₀pos : 0 < n₀ := by exact_mod_cast (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ max (1 / H₀) 1) hn₀)
  refine ⟨ε, n₀, hε, hn₀pos, ?_⟩
  intro n hn G F hFn hmono hpoint hupper hbush henergy K hKn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀pos.trans_le hn
  have hn₀n : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hstart : 1 < H₀ * (n : ℝ) := by
    have hh : 1 / H₀ < (n : ℝ) := ((le_max_left _ _).trans_lt hn₀).trans_le hn₀n
    rw [div_lt_iff₀ hH₀] at hh
    nlinarith only [hh]
  let H : ℕ := ⌈H₀ * (n : ℝ)⌉₊
  have hHlower : H₀ * (n : ℝ) ≤ H := Nat.le_ceil _
  have hHupper : (H : ℝ) ≤ 2 * H₀ * n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ H₀ * (n : ℝ) by positivity)
    change (H : ℝ) < H₀ * (n : ℝ) + 1 at hh
    nlinarith only [hh, hstart]
  have hHpos : 0 < H := by
    exact_mod_cast (lt_trans zero_lt_one hstart).trans_le hHlower
  have hHsize : (H : ℝ) ≤ (d - τ) * n :=
    hHupper.trans (mul_le_mul_of_nonneg_right hHsmall hnR.le)
  have hgapN : 2 * (ε * n) < τ * (H : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hgap hnR
    have h2 := mul_le_mul_of_nonneg_left hHlower hτ.le
    nlinarith only [h1, h2]
  have hbudgetN : (τ * n + 5 * (ε * n)) * (θ - s + τ) +
      (2 - s) * ((2 - s + τ) * H + 2 * (ε * n)) <
        (θ - s) * (d - τ) * n * (θ - s + τ) := by
    have hb : 0 ≤ 2 - s := by linarith
    have hc : 0 ≤ 2 - s + τ := by linarith
    have h1 := mul_lt_mul_of_pos_right hbudget hnR
    have h2 := mul_le_mul_of_nonneg_left hHupper (mul_nonneg hb hc)
    nlinarith only [h1, h2]
  by_contra hfront
  push Not at hfront
  obtain ⟨a, h, han, hh, hha, hbad⟩ := frontloading_obstruction G F hKn hsθ hθ
    hτ hτs (show 0 ≤ ε * (n : ℝ) by positivity) hHpos hHsize hFn hmono
    (fun t _ ht => hpoint t ht) (fun t _ ht => hupper t ht) hbush hfront hgapN hbudgetN
  obtain ⟨y, hhy, hya, hy⟩ := henergy a h han hh hha
  exact (not_lt_of_ge hy) (hbad y hhy hya)

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush.Profiles
