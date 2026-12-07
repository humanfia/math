/-
Adapted from: here:o005
General scalar point-excess estimates, original-level small-pencil-charge
selection, boosted pencil blocks and additive-source-error budgets. No
geometric rate is assumed by these definitions and no full general-profile
selection is asserted. Integer profile data extend without changing any
original value or the excess Lipschitz constant.

Adapted from this LOT tree, o005, session x0093, commit6807abd4,
Submission/Obl/br3_ren_wang/ProfileFunctional.lean. The scalar expansion
and point-excess argument are retained below, generalized by own x0512
to an arbitrary original horizon N. No o005 theorem is imported.
-/
import Mathlib
import Submission.Lib.BR3ChartProfileTools.Pencil
set_option autoImplicit false

namespace Submission.Lib.BR3PointPencilGap

/-- The three branches `min(D,1,D/2+k)` integrated on a lower-convex
profile. No geometric realization is asserted by this scalar definition. -/
noncomputable def windowCost (h : ℝ → ℝ) (k a b u v : ℝ) : ℝ :=
  (h u + h v) / 2 - h a + k * (v - u) + (b - v)

/-- Two nested chart-window costs, after the actual coarse information
has canceled. Every cut is still explicit. -/
noncomputable def nestedCost (h : ℝ → ℝ) (k N c u v p q r z : ℝ) : ℝ :=
  ((h u + windowCost h k u (u + c) p q) +
    (h v + windowCost h k v (v + c) r z)) / 2 + k * (v - u) + (N - c - v)

/-- Exact bookkeeping: every cut displacement has a positive price
at a strict middle dimension. The four remaining terms are ACTUAL
point-profile excesses, with no concavity assumption. -/
theorem nestedCost_expansion (h : ℝ → ℝ) (d k N c u v p q r z : ℝ) :
    nestedCost h k N c u v p q r z - ((d / 2 + k) * N) =
      (d / 2 - k) * u + (1 - d / 2 - k) * (N - c - v) +
      ((d / 2 - k) * (p - u) + (1 - d / 2 - k) * (u + c - q) +
        (d / 2 - k) * (r - v) + (1 - d / 2 - k) * (v + c - z)) / 2 +
      ((h p - d * p) + (h q - d * q) + (h r - d * r) + (h z - d * z)) / 4 := by
  unfold nestedCost windowCost
  ring

/-- The ACTUAL coarse information cancels before any optimization over
the chart cuts. No replacement by its lower rate and no monotonicity
claim about a single minimum chart dimension are needed here. -/
theorem actual_information_cancellation {h H : ℝ → ℝ}
    {k N c u v p q r z I J L₀ L₁ LC : ℝ} (hzero : H 0 = 0)
    (hu : h u + windowCost h k u (u + c) p q - I - L₀ ≤ H u)
    (hv : h v + windowCost h k v (v + c) r z - I - L₁ ≤ H v)
    (hchart : windowCost H k 0 (N - c) u v - LC ≤ J) :
    nestedCost h k N c u v p q r z - (L₀ + L₁) / 2 - LC ≤ I + J := by
  unfold nestedCost
  unfold windowCost at hchart
  rw [hzero] at hchart
  linarith only [hu, hv, hchart]

private theorem gap_of_distance {X θ K ζ E G : ℝ}
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hθ : θ ≤ G + K * E) (hX : ζ * E + G / 4 ≤ X) :
    ζ * θ / (4 * (K + ζ)) ≤ X := by
  apply (div_le_iff₀ (by positivity : 0 < 4 * (K + ζ))).mpr
  have hmul := mul_le_mul_of_nonneg_left hX (show 0 ≤ 4 * (K + ζ) by positivity)
  have hθmul := mul_le_mul_of_nonneg_left hθ hζ.le
  have hEG := mul_nonneg hE hK
  have hζE := mul_nonneg hE hζ.le
  nlinarith [mul_nonneg hζ.le hEG, mul_nonneg hζ.le hζE, mul_nonneg hK hG]

/-- A uniform strict gap for every tuple of nested cuts. The profile
may be arbitrarily nonconcave. The only regularity used is a Lipschitz
bound for its excess, to charge a cut that avoids the known excess. -/
theorem nestedCost_gap {h : ℝ → ℝ} {d k N c θ K ζ u v p q r z : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k)
    (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (_hc : c ∈ Set.Icc 0 N) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) N, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ K * |c - q|) :
    (d / 2 + k) * N + ζ * θ / (4 * (K + ζ)) ≤ nestedCost h k N c u v p q r z := by
  have hp0 : 0 ≤ p := hu.trans hup
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hq1 : q ≤ N := by linarith
  have hp1 : p ≤ N := hpq.trans hq1
  have hr0 : 0 ≤ r := hu.trans (huv.trans hvr)
  have hz0 : 0 ≤ z := hr0.trans hrz
  have hz1 : z ≤ N := by linarith
  have hr1 : r ≤ N := hrz.trans hz1
  have hgp : 0 ≤ h p - d * p := sub_nonneg.mpr (hbase p ⟨hp0, hp1⟩)
  have hgq : 0 ≤ h q - d * q := sub_nonneg.mpr (hbase q ⟨hq0, hq1⟩)
  have hgr : 0 ≤ h r - d * r := sub_nonneg.mpr (hbase r ⟨hr0, hr1⟩)
  have hgz : 0 ≤ h z - d * z := sub_nonneg.mpr (hbase z ⟨hz0, hz1⟩)
  have hE : 0 ≤ u + (u + c - q) := by linarith
  have hdist : |c - q| ≤ u + (u + c - q) := by
    rw [abs_le]
    constructor <;> linarith
  have hθ : θ ≤ (h q - d * q) + K * (u + (u + c - q)) := by
    have hh := (le_abs_self ((h c - d * c) - (h q - d * q))).trans hlip
    have hm := mul_le_mul_of_nonneg_left hdist hK
    linarith
  have hcost : ζ * (u + (u + c - q)) + (h q - d * q) / 4 ≤
      nestedCost h k N c u v p q r z - ((d / 2 + k) * N) := by
    rw [nestedCost_expansion]
    have hAu := mul_le_mul_of_nonneg_right hζA hu
    have hBw := mul_le_mul_of_nonneg_right hζB (show 0 ≤ u + c - q by linarith)
    have houter := mul_nonneg hB (show 0 ≤ N - c - v by linarith)
    have hleft := mul_nonneg hA (show 0 ≤ p - u by linarith)
    have hright := mul_nonneg hA (show 0 ≤ r - v by linarith)
    have hlast := mul_nonneg hB (show 0 ≤ v + c - z by linarith)
    nlinarith only [hAu, hBw, houter, hleft, hright, hlast, hgp, hgr, hgz]
  have hh := gap_of_distance hK hζ hE hgq hθ hcost
  linarith only [hh]

/-- Coarse and chart pencils may have different middle coefficients. -/
noncomputable def nestedTailCost (h : ℝ → ℝ) (k kt N c u v p q r z : ℝ) : ℝ :=
  ((h u + windowCost h k u (u + c) p q) +
    (h v + windowCost h k v (v + c) r z)) / 2 + kt * (v - u) + (N - c - v)

theorem nestedTailCost_eq (h : ℝ → ℝ) (k ε N c u v p q r z : ℝ) :
    nestedTailCost h k (k - ε / 2) N c u v p q r z =
      nestedCost h k N c u v p q r z - ε / 2 * (v - u) := by
  unfold nestedTailCost nestedCost
  ring

/-- A small loss in the chart pencil spends at most half the point-excess
margin. This estimate is uniform over ALL actual nested cuts. -/
theorem nestedTailCost_gap {h : ℝ → ℝ} {d k ε N c θ K ζ u v p q r z : ℝ}
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hK : 0 ≤ K) (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k)
    (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (hc : c ∈ Set.Icc 0 N) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) N, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c)
    (hlip : |(h c - d * c) - (h q - d * q)| ≤ K * |c - q|)
    (hε : 0 ≤ ε) (hbudget : ε * N ≤ ζ * θ / (4 * (K + ζ))) :
    (d / 2 + k) * N + ζ * θ / (8 * (K + ζ)) ≤
      nestedTailCost h k (k - ε / 2) N c u v p q r z := by
  have hh := nestedCost_gap hA hB hK hζ hζA hζB hc hu huv hv hup hpq hq hvr hrz hz
    hbase hexcess hlip
  have hdiff : v - u ≤ N := by linarith [hc.1]
  have hmul := mul_le_mul_of_nonneg_left hdiff hε
  have hspend : ε / 2 * (v - u) ≤ (ζ * θ / (4 * (K + ζ))) / 2 := by
    nlinarith only [hmul, hbudget]
  have heq : ζ * θ / (8 * (K + ζ)) = (ζ * θ / (4 * (K + ζ))) / 2 := by
    have hden : K + ζ ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hK hζ)
    field_simp
    ring
  rw [heq, nestedTailCost_eq]
  linarith only [hh, hspend]

/-- The small pencil-charge case of general-profile selection. The
selected coarse level is an ORIGINAL integer level, its full conditional
pencil stays positive, and the strict point margin survives uniformly
for every nested cut tuple. The large-charge case is not asserted here. -/
theorem small_charge_profile_gap
    {h : ℝ → ℝ} {f : ℕ → ℝ} {n c : ℕ} {d k s ε E K θ ζ : ℝ}
    (hc : 0 < c) (hcn : c ≤ n) (hθ : 0 < θ)
    (hε : 0 < ε) (hεs : ε < s) (hK : 0 ≤ K)
    (hA : 0 ≤ d / 2 - k) (hB : 0 ≤ 1 - d / 2 - k)
    (hζ : 0 < ζ) (hζA : ζ ≤ d / 2 - k) (hζB : ζ ≤ (1 - d / 2 - k) / 2)
    (hfrost : ∀ j ≤ n, s * j - E ≤ f j - f 0)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) n, d * x ≤ h x)
    (hexcess : d * c + θ ≤ h c) (hend : h n - d * n ≤ θ / 4)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) n, ∀ y ∈ Set.Icc (0 : ℝ) n,
      |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|)
    (hcharge : K * (f c - f 0 - s * c + E) ≤ ε * θ / 2)
    (hbudget : ε * n ≤ ζ * (θ / 2) / (4 * (K + ζ))) :
    ∃ c' : ℕ, 0 < c' ∧ c ≤ c' ∧ c' < n ∧ 0 < s - ε ∧
      θ / 2 ≤ h c' - d * c' ∧
      (∀ j : ℕ, c' ≤ j → j ≤ n → (s - ε) * ((j : ℝ) - c') ≤ f j - f c') ∧
      ∀ u v p q r z : ℝ, 0 ≤ u → u ≤ v → v ≤ (n : ℝ) - c' →
        u ≤ p → p ≤ q → q ≤ u + c' → v ≤ r → r ≤ z → z ≤ v + c' →
        (d / 2 + k) * n + ζ * θ / (16 * (K + ζ)) ≤
          nestedTailCost h k (k - ε / 2) n c' u v p q r z := by
  have hcR : (c : ℝ) ∈ Set.Icc (0 : ℝ) n :=
    ⟨Nat.cast_nonneg c, Nat.cast_le.mpr hcn⟩
  have hpoint : θ ≤ (fun j : ℕ => h j - d * j) c := by dsimp; linarith only [hexcess]
  have hpointlip : ∀ j : ℕ, c ≤ j → j ≤ n →
      |(h j - d * j) - (h c - d * c)| ≤ K * ((j : ℝ) - c) := by
    intro j hcj hjn
    have hh := hlip j ⟨Nat.cast_nonneg j, Nat.cast_le.mpr hjn⟩ c hcR
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hcj))] at hh
    exact hh
  obtain ⟨c', hc'0, hcc', hc'n, hpoint', _hshift, hg, htail⟩ :=
    Submission.Lib.BR3ChartProfileTools.Pencil.exists_interior_good_tail
      f (fun j => h j - d * j) hc hcn hε hεs hK hθ hfrost hpoint hend hpointlip hcharge
  refine ⟨c', hc'0, hcc', hc'n, hg, hpoint', htail, ?_⟩
  intro u v p q r z hu huv hv hup hpq hq hvr hrz hz
  have hc'R : (c' : ℝ) ∈ Set.Icc (0 : ℝ) n :=
    ⟨Nat.cast_nonneg c', Nat.cast_le.mpr hc'n.le⟩
  have hqR : q ∈ Set.Icc (0 : ℝ) n := by constructor <;> linarith
  have hmargin := nestedTailCost_gap hA hB hK hζ hζA hζB hc'R hu huv hv hup hpq hq hvr hrz hz
    hbase (show d * (c' : ℝ) + θ / 2 ≤ h c' by linarith only [hpoint'])
    (hlip c' hc'R q hqR) hε.le hbudget
  have heq : ζ * (θ / 2) / (8 * (K + ζ)) = ζ * θ / (16 * (K + ζ)) := by
    have hden : K + ζ ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hK hζ)
    field_simp
    ring
  simpa only [heq] using hmargin

/-- The small-charge branch has positive budgets chosen BEFORE the
original horizon and profiles. No later choice of block length enters
these constants. -/
theorem uniform_small_charge_profile_gap {d k s K θ : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hleft : 0 < d / 2 - k) (hright : 0 < 1 - d / 2 - k) :
    ∃ ε e ψ : ℝ, 0 < ε ∧ ε < s ∧ 0 < e ∧ 0 < ψ ∧
      ∀ (n c : ℕ) (h : ℝ → ℝ) (f : ℕ → ℝ) (E : ℝ),
        0 < c → c ≤ n →
        (∀ j ≤ n, s * j - E ≤ f j - f 0) →
        (∀ x ∈ Set.Icc (0 : ℝ) n, d * x ≤ h x) →
        d * c + θ * n ≤ h c → h n - d * n ≤ θ * n / 4 →
        (∀ x ∈ Set.Icc (0 : ℝ) n, ∀ y ∈ Set.Icc (0 : ℝ) n,
          |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|) →
        f c - f 0 - s * c + E ≤ ψ * n →
        ∃ c' : ℕ, 0 < c' ∧ c ≤ c' ∧ c' < n ∧ 0 < s - ε ∧
          θ * n / 2 ≤ h c' - d * c' ∧
          (∀ j : ℕ, c' ≤ j → j ≤ n → (s - ε) * ((j : ℝ) - c') ≤ f j - f c') ∧
          ∀ u v p q r z : ℝ, 0 ≤ u → u ≤ v → v ≤ (n : ℝ) - c' →
            u ≤ p → p ≤ q → q ≤ u + c' → v ≤ r → r ≤ z → z ≤ v + c' →
            (d / 2 + k + e) * n ≤ nestedTailCost h k (k - ε / 2) n c' u v p q r z := by
  let ζ := min ((d / 2 - k) / 2) ((1 - d / 2 - k) / 4)
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hζA : ζ ≤ d / 2 - k := (min_le_left _ _).trans (by linarith)
  have hζB : ζ ≤ (1 - d / 2 - k) / 2 := (min_le_right _ _).trans (by linarith)
  have hden : 0 < K + ζ := add_pos_of_nonneg_of_pos hK hζ
  let e := ζ * θ / (16 * (K + ζ))
  have he : 0 < e := by dsimp [e]; positivity
  let ε := min (s / 2) e
  have hε : 0 < ε := lt_min (by positivity) he
  have hεs : ε < s := (min_le_left _ _).trans_lt (by linarith)
  have hεe : ε ≤ e := min_le_right _ _
  let ψ := ε * θ / (4 * (K + 1))
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  have hKψ : K * ψ ≤ ε * θ / 2 := by
    have hh := mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hψ.le
    have heq : (K + 1) * ψ = ε * θ / 4 := by
      dsimp [ψ]
      have hK1 : K + 1 ≠ 0 := ne_of_gt (by linarith)
      field_simp
    rw [heq] at hh
    have hpos := mul_pos hε hθ
    linarith only [hh, hpos]
  refine ⟨ε, e, ψ, hε, hεs, he, hψ, ?_⟩
  intro n c h f E hc hcn hfrost hbase hexcess hend hlip hpencil
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hc.trans_le hcn)
  have hcharge : K * (f c - f 0 - s * c + E) ≤ ε * (θ * n) / 2 := by
    calc
      _ ≤ K * (ψ * n) := mul_le_mul_of_nonneg_left hpencil hK
      _ = (K * ψ) * n := by ring
      _ ≤ (ε * θ / 2) * n := mul_le_mul_of_nonneg_right hKψ hn.le
      _ = _ := by ring
  have hbudget : ε * n ≤ ζ * ((θ * n) / 2) / (4 * (K + ζ)) := by
    calc
      _ ≤ (2 * e) * n := mul_le_mul_of_nonneg_right (hεe.trans (by linarith)) hn.le
      _ = _ := by
        dsimp [e]
        field_simp
        ring
  obtain ⟨c', hc'0, hcc', hc'n, hg, hpoint, htail, hcost⟩ :=
    small_charge_profile_gap hc hcn (mul_pos hθ hn) hε hεs hK
      hleft.le hright.le hζ hζA hζB hfrost hbase hexcess hend hlip hcharge hbudget
  refine ⟨c', hc'0, hcc', hc'n, hg, hpoint, htail, ?_⟩
  intro u v p q r z hu huv hv hup hpq hq hvr hrz hz
  have hh := hcost u v p q r z hu huv hv hup hpq hq hvr hrz hz
  have heq : (d / 2 + k) * n + ζ * (θ * n) / (16 * (K + ζ)) = (d / 2 + k + e) * n := by
    dsimp [e]
    ring
  rwa [heq] at hh

/-- A common additive profile error is paid exactly once, even though
the nested expression contains two coarse and four fine evaluations. -/
theorem nestedTailCost_add_const (h : ℝ → ℝ) (A k kt N c u v p q r z : ℝ) :
    nestedTailCost (fun x => h x + A) k kt N c u v p q r z =
      nestedTailCost h k kt N c u v p q r z + A := by
  unfold nestedTailCost windowCost
  ring

/-- Coarse windows keep their original pencil, while the chart uses
the selected positive conditional tail. Their ACTUAL information
cancels with exactly the displayed source errors. -/
theorem actual_tail_information_cancellation {h H : ℝ → ℝ}
    {k kt N c u v p q r z I J L₀ L₁ LC : ℝ} (hzero : H 0 = 0)
    (hu : h u + windowCost h k u (u + c) p q - I - L₀ ≤ H u)
    (hv : h v + windowCost h k v (v + c) r z - I - L₁ ≤ H v)
    (hchart : windowCost H kt 0 (N - c) u v - LC ≤ J) :
    nestedTailCost h k kt N c u v p q r z - (L₀ + L₁) / 2 - LC ≤ I + J := by
  unfold nestedTailCost
  unfold windowCost at hchart
  rw [hzero] at hchart
  linarith only [hu, hv, hchart]

/-- The original-level small-charge branch tolerates additive errors
in the point Frostman law and terminal normalization. Every budget is
chosen before the horizon, profiles and source errors. -/
theorem uniform_small_charge_profile_gap_with_error {d k s K θ : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hleft : 0 < d / 2 - k) (hright : 0 < 1 - d / 2 - k) :
    ∃ ε e ψ η : ℝ, 0 < ε ∧ ε < s ∧ 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ (n c : ℕ) (h : ℝ → ℝ) (f : ℕ → ℝ) (E A : ℝ),
        0 < c → c ≤ n → 0 ≤ A → A ≤ η * n →
        (∀ j ≤ n, s * j - E ≤ f j - f 0) →
        (∀ x ∈ Set.Icc (0 : ℝ) n, d * x - A ≤ h x) →
        d * c + θ * n ≤ h c → h n - d * n ≤ A →
        (∀ x ∈ Set.Icc (0 : ℝ) n, ∀ y ∈ Set.Icc (0 : ℝ) n,
          |(h x - d * x) - (h y - d * y)| ≤ K * |x - y|) →
        f c - f 0 - s * c + E ≤ ψ * n →
        ∃ c' : ℕ, 0 < c' ∧ c ≤ c' ∧ c' < n ∧ 0 < s - ε ∧
          θ * n / 4 ≤ h c' - d * c' ∧
          (∀ j : ℕ, c' ≤ j → j ≤ n → (s - ε) * ((j : ℝ) - c') ≤ f j - f c') ∧
          ∀ u v p q r z : ℝ, 0 ≤ u → u ≤ v → v ≤ (n : ℝ) - c' →
            u ≤ p → p ≤ q → q ≤ u + c' → v ≤ r → r ≤ z → z ≤ v + c' →
            (d / 2 + k + e) * n ≤ nestedTailCost h k (k - ε / 2) n c' u v p q r z := by
  obtain ⟨ε, e₀, ψ, hε, hεs, he₀, hψ, hselect⟩ :=
    uniform_small_charge_profile_gap hs hK hθ hleft hright
  let η := min (θ / 8) (e₀ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨ε, e₀ / 2, ψ, η, hε, hεs, by positivity, hψ, hη, ?_⟩
  intro n c h f E A hc hcn hA hAη hfrost hbase hexcess hend hlip hpencil
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAθ : A ≤ θ * n / 8 := by
    calc
      A ≤ η * n := hAη
      _ ≤ (θ / 8) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn
      _ = _ := by ring
  have hAe : A ≤ e₀ * n / 2 := by
    calc
      A ≤ η * n := hAη
      _ ≤ (e₀ / 2) * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn
      _ = _ := by ring
  have hbase' : ∀ x ∈ Set.Icc (0 : ℝ) n, d * x ≤ (fun y => h y + A) x := by
    intro x hx
    dsimp
    linarith only [hbase x hx]
  have hexcess' : d * c + θ * n ≤ (fun y => h y + A) c := by
    dsimp
    linarith only [hexcess, hA]
  have hend' : (fun y => h y + A) n - d * n ≤ θ * n / 4 := by
    dsimp
    linarith only [hend, hAθ]
  have hlip' : ∀ x ∈ Set.Icc (0 : ℝ) n, ∀ y ∈ Set.Icc (0 : ℝ) n,
      |((fun z => h z + A) x - d * x) - ((fun z => h z + A) y - d * y)| ≤
        K * |x - y| := by
    intro x hx y hy
    convert hlip x hx y hy using 1
    congr 1
    ring
  obtain ⟨c', hc'0, hcc', hc'n, hg, hpoint, htail, hcost⟩ :=
    hselect n c (fun y => h y + A) f E hc hcn hfrost hbase' hexcess' hend' hlip' hpencil
  refine ⟨c', hc'0, hcc', hc'n, hg, ?_, htail, ?_⟩
  · have hθn : 0 ≤ θ * (n : ℝ) := mul_nonneg hθ.le hn
    linarith only [hpoint, hAθ, hθn]
  · intro u v p q r z hu huv hv hup hpq hq hvr hrz hz
    have hh := hcost u v p q r z hu huv hv hup hpq hq hvr hrz hz
    rw [nestedTailCost_add_const] at hh
    nlinarith only [hh, hAe]

/-- An improved conditional chart pencil contributes on its actual
middle length. The original coarse coefficient is unchanged. -/
theorem nestedTailCost_shift (h : ℝ → ℝ) (k δ N c u v p q r z : ℝ) :
    nestedTailCost h k (k + δ) N c u v p q r z =
      nestedCost h k N c u v p q r z + δ * (v - u) := by
  unfold nestedTailCost nestedCost
  ring

/-- A chart-pencil improvement gives a gap even without a point
excess. If the chart's middle interval is short, the two outer
displacement prices supply the same gain. The point-profile deficit
is paid once. Producing this pencil improvement is a separate premise. -/
theorem boosted_chart_gap {h : ℝ → ℝ} {d k δ ζ A N c u v p q r z : ℝ}
    (hζ : 0 ≤ ζ) (hζA : ζ ≤ d / 2 - k) (hζB : ζ ≤ 1 - d / 2 - k)
    (hδ : ζ ≤ δ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N - c)
    (hup : u ≤ p) (hpq : p ≤ q) (hq : q ≤ u + c)
    (hvr : v ≤ r) (hrz : r ≤ z) (hz : z ≤ v + c)
    (hbase : ∀ x ∈ Set.Icc (0 : ℝ) N, d * x - A ≤ h x) :
    (d / 2 + k) * N + ζ * (N - c) - A ≤
      nestedTailCost h k (k + δ) N c u v p q r z := by
  have hA : 0 ≤ d / 2 - k := hζ.trans hζA
  have hB : 0 ≤ 1 - d / 2 - k := hζ.trans hζB
  have hpR : p ∈ Set.Icc (0 : ℝ) N := by constructor <;> linarith
  have hqR : q ∈ Set.Icc (0 : ℝ) N := by constructor <;> linarith
  have hrR : r ∈ Set.Icc (0 : ℝ) N := by constructor <;> linarith
  have hzR : z ∈ Set.Icc (0 : ℝ) N := by constructor <;> linarith
  have hpu : 0 ≤ p - u := sub_nonneg.mpr hup
  have hucq : 0 ≤ u + c - q := sub_nonneg.mpr hq
  have hrv : 0 ≤ r - v := sub_nonneg.mpr hvr
  have hvcz : 0 ≤ v + c - z := sub_nonneg.mpr hz
  have hfine : 0 ≤ (d / 2 - k) * (p - u) + (1 - d / 2 - k) * (u + c - q) +
      (d / 2 - k) * (r - v) + (1 - d / 2 - k) * (v + c - z) := by positivity
  have houter : ζ * (N - c) ≤ (d / 2 - k) * u +
      (1 - d / 2 - k) * (N - c - v) + δ * (v - u) := by
    have hh₀ := mul_le_mul_of_nonneg_right hζA hu
    have hh₁ := mul_le_mul_of_nonneg_right hζB (show 0 ≤ N - c - v by linarith)
    have hh₂ := mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr huv)
    nlinarith only [hh₀, hh₁, hh₂]
  have hxp := hbase p hpR
  have hxq := hbase q hqR
  have hxr := hbase r hrR
  have hxz := hbase z hzR
  have hexpand := nestedCost_expansion h d k N c u v p q r z
  rw [nestedTailCost_shift]
  linarith only [hexpand, houter, hfine, hxp, hxq, hxr, hxz]

/-- A large original pencil excess produces a genuinely improved
conditional pencil on a long ORIGINAL interval. Its right endpoint is
the original excess level `c`, not an artificial extension of the
horizon. The left endpoint may be zero, which remains explicit. -/
theorem exists_boosted_pencil_block (f : ℕ → ℝ) {n c : ℕ} {s θ U : ℝ}
    (hn : 0 < n) (hcn : c ≤ n) (hs : 0 ≤ s) (hθ : 0 < θ)
    (hexcess : θ * n ≤ f c - f 0 - s * c)
    (hupper : ∀ i j : ℕ, i ≤ j → j ≤ c → f j - f i ≤ (j : ℝ) - i + U) :
    ∃ k : ℕ, k < c ∧
      f k - f 0 ≤ (s + θ / 2) * k ∧
      θ * n / 2 ≤ f c - f k - (s + θ / 2) * ((c : ℝ) - k) ∧
      θ * n / 2 - U ≤ (c : ℝ) - k ∧
      ∀ j : ℕ, k ≤ j → j ≤ c →
        (s + θ / 2) * ((j : ℝ) - k) ≤ f j - f k := by
  let S := Finset.Icc 0 c
  have hS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le c⟩⟩
  let φ := fun j : ℕ => f j - (s + θ / 2) * j
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_inf' hS φ
  have hk' := Finset.mem_Icc.mp hk
  have hmin (j : ℕ) (hj : j ∈ S) : φ k ≤ φ j := by
    rw [← hval]
    exact Finset.inf'_le φ hj
  have hzero : 0 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le c⟩
  have hstart : f k - f 0 ≤ (s + θ / 2) * k := by
    have hh := hmin 0 hzero
    dsimp only [φ] at hh
    norm_num only [Nat.cast_zero, mul_zero, sub_zero] at hh
    linarith only [hh]
  have hcnR : (c : ℝ) ≤ n := Nat.cast_le.mpr hcn
  have hθc := mul_le_mul_of_nonneg_left hcnR hθ.le
  have hslack : θ * n / 2 ≤ f c - f k - (s + θ / 2) * ((c : ℝ) - k) := by
    nlinarith only [hexcess, hstart, hθc]
  have hkn : k < c := by
    by_contra hnot
    have heq : k = c := le_antisymm hk'.2 (Nat.le_of_not_gt hnot)
    have hθn : 0 < θ * (n : ℝ) := mul_pos hθ (Nat.cast_pos.mpr hn)
    subst k
    simp only [sub_self, mul_zero] at hslack
    linarith only [hslack, hθn]
  have hlength : θ * n / 2 - U ≤ (c : ℝ) - k := by
    have hh := hupper k c hk'.2 le_rfl
    have hdim : 0 ≤ (s + θ / 2) * ((c : ℝ) - k) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hk'.2))
    linarith only [hh, hslack, hdim]
  refine ⟨k, hkn, hstart, hslack, hlength, ?_⟩
  intro j hkj hjc
  have hh := hmin j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjc⟩)
  dsimp only [φ] at hh
  nlinarith only [hh]

/-- Original integer profile data admit a real extension with exactly
the same excess Lipschitz constant and additive lower error. Every
original value is preserved. The construction uses Mathlib's real
Lipschitz extension and clips only below the known lower bound. -/
theorem exists_real_profile_extension (H : ℕ → ℝ) {n : ℕ} {d K A : ℝ}
    (hK : 0 ≤ K) (hbase : ∀ j ≤ n, d * j - A ≤ H j)
    (hlip : ∀ i ≤ n, ∀ j ≤ n,
      |(H i - d * i) - (H j - d * j)| ≤ K * |(i : ℝ) - j|) :
    ∃ h : ℝ → ℝ, (∀ j : ℕ, j ≤ n → h j = H j) ∧
      (∀ x : ℝ, d * x - A ≤ h x) ∧
      ∀ x y : ℝ, |(h x - d * x) - (h y - d * y)| ≤ K * |x - y| := by
  let S : Set ℝ := {x | ∃ j : ℕ, j ≤ n ∧ x = (j : ℝ)}
  let F : ℝ → ℝ := fun x => H ⌊x⌋₊ - d * x
  have hF : LipschitzOnWith (NNReal.mk K hK) F S := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨i, hin, rfl⟩ y ⟨j, hjn, rfl⟩
    simpa only [F, Nat.floor_natCast, Real.dist_eq, NNReal.coe_mk] using hlip i hin j hjn
  obtain ⟨G, hG, heq⟩ := hF.extend_real
  let h : ℝ → ℝ := fun x => d * x + max (-A) (G x)
  refine ⟨h, ?_, ?_, ?_⟩
  · intro j hjn
    have hjS : (j : ℝ) ∈ S := ⟨j, hjn, rfl⟩
    have hGj : G j = H j - d * j := by
      simpa only [F, Nat.floor_natCast] using (heq hjS).symm
    have hlow : -A ≤ H j - d * j := by linarith only [hbase j hjn]
    dsimp only [h]
    rw [hGj, max_eq_right hlow]
    ring
  · intro x
    have hh := le_max_left (-A) (G x)
    dsimp only [h]
    linarith only [hh]
  · intro x y
    have hh := (hG.const_max (-A)).dist_le_mul x y
    simpa only [h, add_sub_cancel_left, Real.dist_eq, NNReal.coe_mk] using hh

end Submission.Lib.BR3PointPencilGap
