-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Limit.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Limit.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Grid

/-!
# A uniform limit of finite original profiles

Own code of session x0827 (o209). A sequence of finite original profiles with errors `ε m → 0`
and horizons `n m → ∞` has a subsequence whose Lipschitz extensions converge uniformly on
`[0, 1]` (Arzelà–Ascoli, `BoundedContinuousFunction.arzela_ascoli`). The limit is an exact
continuum profile `ContProfile s d θ H F`.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

open Submission.Obl.br3_ren_wang.Narrow (FiniteOriginalProfiles)
open Filter Topology BoundedContinuousFunction

theorem lipExt_continuous (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (h : ℕ → ℝ) :
    Continuous (lipExt n L h) := by
  have : LipschitzWith ⟨L, hL⟩ (lipExt n L h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_lipExt_sub_le n hL h x y
  exact this.continuous

/-- The pair of extensions as a bounded continuous map on `[0, 1]`. -/
noncomputable def extPair (n : ℕ) (h f : ℕ → ℝ) : Set.Icc (0 : ℝ) 1 →ᵇ ℝ × ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (lipExt n 2 h x, lipExt n 1 f x),
      ((lipExt_continuous n (by norm_num) h).comp continuous_subtype_val).prodMk
        ((lipExt_continuous n (by norm_num) f).comp continuous_subtype_val)⟩

theorem extPair_apply (n : ℕ) (h f : ℕ → ℝ) (x : Set.Icc (0 : ℝ) 1) :
    extPair n h f x = (lipExt n 2 h x, lipExt n 1 f x) := rfl

section Limit

variable {s d θ : ℝ}

theorem extPair_bounds {ε : ℝ} {n : ℕ} {h f : ℕ → ℝ}
    (P : FiniteOriginalProfiles s d ε (ε * n) n h f) (hn : 0 < n) (hε1 : ε ≤ 1)
    (x : Set.Icc (0 : ℝ) 1) :
    extPair n h f x ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
  rw [extPair_apply]
  have hx0 := x.2.1
  have hx1 := x.2.2
  have h0 : lipExt n 2 h 0 = 0 := by
    have := hExt_grid P hn (Nat.zero_le n)
    simpa [P.point_zero] using this
  have hf0lo : -ε ≤ lipExt n 1 f 0 := by
    have := fExt_grid_lower P hn (Nat.zero_le n)
    simpa [P.pencil_zero] using this
  have hf0hi : lipExt n 1 f 0 ≤ 0 := by
    have := fExt_grid_upper (n := n) (f := f) (Nat.zero_le n)
    simpa [P.pencil_zero] using this
  have hH := abs_lipExt_sub_le n (by norm_num : (0 : ℝ) ≤ 2) h (x : ℝ) 0
  have hF := abs_lipExt_sub_le n (by norm_num : (0 : ℝ) ≤ 1) f (x : ℝ) 0
  rw [sub_zero, abs_of_nonneg hx0] at hH hF
  rw [h0, sub_zero] at hH
  rw [abs_le] at hH hF
  have hε0 := eps_nonneg P hn
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩


/-- Profile properties pass to a uniform limit. -/
theorem contProfile_of_approx (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (N : ℕ → ℕ) (hh ff : ℕ → ℕ → ℝ) (εε : ℕ → ℝ)
    (hNpos : ∀ m, 0 < N m)
    (hP : ∀ m, FiniteOriginalProfiles s d (εε m) (εε m * N m) (N m) (hh m) (ff m))
    (hexc : ∀ m, ∃ k ≤ N m, d * k + θ * N m ≤ hh m k)
    (H F : ℝ → ℝ) (hHc : ContinuousOn H (Set.Icc 0 1))
    (hsmall : ∀ η > 0, ∃ m, (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt (N m) 2 (hh m) x - H x| ≤ η ∧ |lipExt (N m) 1 (ff m) x - F x| ≤ η) ∧
      1 / (N m : ℝ) ≤ η ∧ εε m ≤ η) :
    ContProfile s d θ H F := by
  have zero_of : ∀ a : ℝ, (∀ η > 0, |a| ≤ η) → a = 0 := by
    intro a ha
    by_contra hne
    have := ha (|a| / 2) (by positivity)
    have : 0 < |a| := abs_pos.mpr hne
    linarith
  have top_h : ∀ m, |hh m (N m) / N m - d| ≤ 2 * εε m := by
    intro m
    have hn' : (0 : ℝ) < N m := Nat.cast_pos.mpr (hNpos m)
    have h1 := (hP m).point_terminal
    have h2 := (hP m).point_lower (N m) le_rfl
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hn']; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn']; nlinarith [eps_nonneg (hP m) (hNpos m)]
  have top_f : ∀ m, |ff m (N m) / N m - s| ≤ 2 * εε m := by
    intro m
    have hn' : (0 : ℝ) < N m := Nat.cast_pos.mpr (hNpos m)
    have h1 := (hP m).pencil_terminal
    have h2 := (hP m).pencil_lower (N m) le_rfl
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hn']; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn']; nlinarith [eps_nonneg (hP m) (hNpos m)]
  have hNN : ∀ m, ((N m : ℕ) : ℝ) / (N m : ℝ) = 1 := fun m =>
    div_self (Nat.cast_ne_zero.mpr (hNpos m).ne')
  have flo : ∀ m (x : ℝ), 0 ≤ x → x ≤ 1 →
      ⌊x * N m⌋₊ ≤ N m ∧ x - 1 / (N m : ℝ) ≤ (⌊x * N m⌋₊ : ℝ) / N m ∧
        (⌊x * N m⌋₊ : ℝ) / N m ≤ x := by
    intro m x hx0 hx1
    have h1 := floor_grid_le (n := N m) hx1 hx0
    have h2 := floor_grid_close (hNpos m) hx0
    exact ⟨h1, by linarith [h2.2], by linarith [h2.1]⟩
  have hmono_floor : ∀ m (x y : ℝ), 0 ≤ x → x ≤ y → ⌊x * N m⌋₊ ≤ ⌊y * N m⌋₊ := by
    intro m x y hx hxy
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _))
  -- lower grid bounds in rescaled form
  have low_h : ∀ m (i : ℕ), i ≤ N m →
      d * ((i : ℝ) / N m) - 2 * εε m ≤ hh m i / N m := by
    intro m i hi
    have hn' : (0 : ℝ) < N m := Nat.cast_pos.mpr (hNpos m)
    have hl := (hP m).point_lower i hi
    rw [le_div_iff₀ hn']
    have : (d * ((i : ℝ) / N m) - 2 * εε m) * N m = d * i - εε m * N m - εε m * N m := by
      field_simp; ring
    linarith
  have low_f : ∀ m (i : ℕ), i ≤ N m →
      s * ((i : ℝ) / N m) - 2 * εε m ≤ ff m i / N m := by
    intro m i hi
    have hn' : (0 : ℝ) < N m := Nat.cast_pos.mpr (hNpos m)
    have hl := (hP m).pencil_lower i hi
    rw [le_div_iff₀ hn']
    have : (s * ((i : ℝ) / N m) - 2 * εε m) * N m = s * i - εε m * N m - εε m * N m := by
      field_simp; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- h_zero
    apply zero_of
    intro η hη
    obtain ⟨m, hm, -, -⟩ := hsmall η hη
    have h0 := hExt_grid (hP m) (hNpos m) (Nat.zero_le (N m))
    simp only [Nat.cast_zero, zero_div, (hP m).point_zero] at h0
    have := (hm 0 le_rfl zero_le_one).1
    rw [h0, abs_sub_comm, sub_zero] at this
    exact this
  · -- h_one
    rw [← sub_eq_zero]
    apply zero_of
    intro η hη
    obtain ⟨m, hm, -, hε⟩ := hsmall (η / 3) (by positivity)
    have h1 := hExt_grid (hP m) (hNpos m) (le_refl (N m))
    rw [hNN m] at h1
    have h2 := (hm 1 zero_le_one le_rfl).1
    rw [h1] at h2
    have h3 := top_h m
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  · -- h_mono
    intro x y hx hxy hy
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, hn, -⟩ := hsmall (η / 8) (by positivity)
    have hx1 : x ≤ 1 := hxy.trans hy
    have hy0 : 0 ≤ y := hx.trans hxy
    have nx := hExt_near (hP m) (hNpos m) hx hx1
    have ny := hExt_near (hP m) (hNpos m) hy0 hy
    have fy := flo m y hy0 hy
    have hmon := (hP m).point_mono _ _ (hmono_floor m x y hx hxy) fy.1
    have hdiv : hh m ⌊x * N m⌋₊ / N m ≤ hh m ⌊y * N m⌋₊ / N m :=
      div_le_div_of_nonneg_right hmon (Nat.cast_nonneg _)
    have ax := (hm x hx hx1).1
    have ay := (hm y hy0 hy).1
    rw [abs_le] at nx ny ax ay
    have h2n : 2 / (N m : ℝ) = 2 * (1 / (N m : ℝ)) := by ring
    linarith
  · -- h_lip
    intro x y hx hxy hy
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, -, -⟩ := hsmall (η / 2) (by positivity)
    have hx1 : x ≤ 1 := hxy.trans hy
    have hy0 : 0 ≤ y := hx.trans hxy
    have hl := abs_lipExt_sub_le (N m) (by norm_num : (0 : ℝ) ≤ 2) (hh m) y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hl
    have ax := (hm x hx hx1).1
    have ay := (hm y hy0 hy).1
    rw [abs_le] at hl ax ay
    linarith
  · -- h_lower
    intro x hx hx1
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, hn, hε⟩ := hsmall (η / 8) (by positivity)
    have nx := hExt_near (hP m) (hNpos m) hx hx1
    have fx := flo m x hx hx1
    have hdiv := low_h m _ fx.1
    have ax := (hm x hx hx1).1
    rw [abs_le] at nx ax
    have h1 : d * (x - 1 / (N m : ℝ)) ≤ d * ((⌊x * N m⌋₊ : ℝ) / N m) :=
      mul_le_mul_of_nonneg_left fx.2.1 hd0
    have h2 : d * (1 / (N m : ℝ)) ≤ 2 * (1 / (N m : ℝ)) :=
      mul_le_mul_of_nonneg_right hd2 (by positivity)
    have h2n : 2 / (N m : ℝ) = 2 * (1 / (N m : ℝ)) := by ring
    nlinarith
  · -- h_excess
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := fun x => H x - d * x)
      (Set.nonempty_Icc.mpr zero_le_one)
      (hHc.sub ((continuousOn_const (c := d)).mul continuousOn_id))
    refine ⟨x0, hx0.1, hx0.2, ?_⟩
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, -, -⟩ := hsmall η hη
    obtain ⟨k, hk, hkv⟩ := hexc m
    have hn' : (0 : ℝ) < N m := Nat.cast_pos.mpr (hNpos m)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N m := by positivity
    have hk1 : (k : ℝ) / N m ≤ 1 := by
      rw [div_le_one hn']; exact_mod_cast hk
    have hg := hExt_grid (hP m) (hNpos m) hk
    have ak := (hm _ hk0 hk1).1
    rw [hg, abs_le] at ak
    have hq : d * ((k : ℝ) / N m) + θ ≤ hh m k / N m := by
      rw [le_div_iff₀ hn']
      have : (d * ((k : ℝ) / N m) + θ) * N m = d * k + θ * N m := by field_simp
      linarith
    have hmx : H ((k : ℝ) / N m) - d * ((k : ℝ) / N m) ≤ H x0 - d * x0 := hmax ⟨hk0, hk1⟩
    linarith
  · -- f_zero
    apply zero_of
    intro η hη
    obtain ⟨m, hm, -, hε⟩ := hsmall (η / 2) (by positivity)
    have hlo := fExt_grid_lower (hP m) (hNpos m) (Nat.zero_le (N m))
    have hhi := fExt_grid_upper (n := N m) (f := ff m) (Nat.zero_le (N m))
    simp only [Nat.cast_zero, zero_div, (hP m).pencil_zero] at hlo hhi
    have := (hm 0 le_rfl zero_le_one).2
    rw [abs_le] at this ⊢
    constructor <;> linarith
  · -- f_one
    rw [← sub_eq_zero]
    apply zero_of
    intro η hη
    obtain ⟨m, hm, -, hε⟩ := hsmall (η / 4) (by positivity)
    have hlo := fExt_grid_lower (hP m) (hNpos m) (le_refl (N m))
    have hhi := fExt_grid_upper (n := N m) (f := ff m) (le_refl (N m))
    rw [hNN m] at hlo hhi
    have h2 := (hm 1 zero_le_one le_rfl).2
    have h3 := top_f m
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  · -- f_mono
    intro x y hx hxy hy
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, hn, hε⟩ := hsmall (η / 8) (by positivity)
    have hx1 : x ≤ 1 := hxy.trans hy
    have hy0 : 0 ≤ y := hx.trans hxy
    have nx := fExt_near (hP m) (hNpos m) hx hx1
    have ny := fExt_near (hP m) (hNpos m) hy0 hy
    have fy := flo m y hy0 hy
    have hmon := (hP m).pencil_mono _ _ (hmono_floor m x y hx hxy) fy.1
    have hdiv : ff m ⌊x * N m⌋₊ / N m ≤ ff m ⌊y * N m⌋₊ / N m :=
      div_le_div_of_nonneg_right hmon (Nat.cast_nonneg _)
    have ax := (hm x hx hx1).2
    have ay := (hm y hy0 hy).2
    rw [abs_le] at nx ny ax ay
    linarith
  · -- f_lip
    intro x y hx hxy hy
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, -, -⟩ := hsmall (η / 2) (by positivity)
    have hx1 : x ≤ 1 := hxy.trans hy
    have hy0 : 0 ≤ y := hx.trans hxy
    have hl := abs_lipExt_sub_le (N m) (by norm_num : (0 : ℝ) ≤ 1) (ff m) y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hl
    have ax := (hm x hx hx1).2
    have ay := (hm y hy0 hy).2
    rw [abs_le] at hl ax ay
    linarith
  · -- f_lower
    intro x hx hx1
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨m, hm, hn, hε⟩ := hsmall (η / 8) (by positivity)
    have nx := fExt_near (hP m) (hNpos m) hx hx1
    have fx := flo m x hx hx1
    have hdiv := low_f m _ fx.1
    have ax := (hm x hx hx1).2
    rw [abs_le] at nx ax
    have h1 : s * (x - 1 / (N m : ℝ)) ≤ s * ((⌊x * N m⌋₊ : ℝ) / N m) :=
      mul_le_mul_of_nonneg_left fx.2.1 hs0
    have h2 : s * (1 / (N m : ℝ)) ≤ 1 * (1 / (N m : ℝ)) :=
      mul_le_mul_of_nonneg_right hs1 (by positivity)
    nlinarith

/-- Arzelà–Ascoli for a sequence of finite original profiles. -/
theorem exists_limit_profile (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (n : ℕ → ℕ) (h f : ℕ → ℕ → ℝ) (ε : ℕ → ℝ)
    (hn : ∀ m, m + 1 ≤ n m) (hε : ∀ m, ε m ≤ 1 / ((m : ℝ) + 1))
    (hP : ∀ m, FiniteOriginalProfiles s d (ε m) (ε m * n m) (n m) (h m) (f m))
    (hexc : ∀ m, ∃ k ≤ n m, d * k + θ * n m ≤ h m k) :
    ∃ (H F : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ContProfile s d θ H F ∧
      ∀ η > 0, ∀ᶠ m in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |lipExt (n (φ m)) 2 (h (φ m)) x - H x| ≤ η ∧
          |lipExt (n (φ m)) 1 (f (φ m)) x - F x| ≤ η := by
  have hnpos : ∀ m, 0 < n m := fun m => lt_of_lt_of_le (Nat.succ_pos m) (hn m)
  have hε1 : ∀ m, ε m ≤ 1 := by
    intro m
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact (hε m).trans h1
  let G : ℕ → Set.Icc (0 : ℝ) 1 →ᵇ ℝ × ℝ := fun m => extPair (n m) (h m) (f m)
  let A : Set (Set.Icc (0 : ℝ) 1 →ᵇ ℝ × ℝ) := Set.range G
  have hbox : IsCompact (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3) :=
    isCompact_Icc.prod isCompact_Icc
  have hin : ∀ (g : Set.Icc (0 : ℝ) 1 →ᵇ ℝ × ℝ) (x : Set.Icc (0 : ℝ) 1), g ∈ A →
      g x ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (-3 : ℝ) 3 := by
    rintro g x ⟨m, rfl⟩
    exact extPair_bounds (hP m) (hnpos m) (hε1 m) x
  have heq : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → ℝ × ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r => 2 * r)
    · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using this
    · rintro x y ⟨g, m, rfl⟩
      change dist (extPair (n m) (h m) (f m) x) (extPair (n m) (h m) (f m) y) ≤ 2 * dist x y
      rw [extPair_apply, extPair_apply, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        Subtype.dist_eq, Real.dist_eq]
      have h1 := abs_lipExt_sub_le (n m) (by norm_num : (0 : ℝ) ≤ 2) (h m) (x : ℝ) y
      have h2 := abs_lipExt_sub_le (n m) (by norm_num : (0 : ℝ) ≤ 1) (f m) (x : ℝ) y
      have : (0 : ℝ) ≤ |(x : ℝ) - y| := abs_nonneg _
      exact max_le h1 (by linarith)
  have hcpt := arzela_ascoli _ hbox A hin heq
  obtain ⟨Gs, -, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (x := G) (fun m => subset_closure ⟨m, rfl⟩)
  let H : ℝ → ℝ := fun x => (Gs (Set.projIcc 0 1 zero_le_one x)).1
  let F : ℝ → ℝ := fun x => (Gs (Set.projIcc 0 1 zero_le_one x)).2
  -- uniform convergence on [0, 1]
  have hconv : ∀ η > 0, ∀ᶠ m in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt (n (φ m)) 2 (h (φ m)) x - H x| ≤ η ∧
        |lipExt (n (φ m)) 1 (f (φ m)) x - F x| ≤ η := by
    intro η hη
    have := (Metric.tendsto_atTop.mp hlim) η hη
    obtain ⟨M, hM⟩ := this
    filter_upwards [eventually_ge_atTop M] with m hm
    intro x hx0 hx1
    have hd := hM m hm
    have hpt := dist_coe_le_dist (f := G (φ m)) (g := Gs) (⟨x, hx0, hx1⟩ : Set.Icc (0 : ℝ) 1)
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hx0, hx1⟩ :=
      Set.projIcc_of_mem _ ⟨hx0, hx1⟩
    change dist (extPair _ _ _ _) _ ≤ _ at hpt
    rw [extPair_apply, Prod.dist_eq] at hpt
    have hd' : dist ((Function.comp G φ) m) Gs < η := hd
    simp only [Function.comp_apply] at hd'
    have hmax := hpt.trans hd'.le
    have h1 := (le_max_left _ _).trans hmax
    have h2 := (le_max_right _ _).trans hmax
    simp only [Real.dist_eq] at h1 h2
    simp only [H, F, hproj]
    exact ⟨h1, h2⟩
  -- every tolerance is eventually small along the subsequence
  have hsmall : ∀ η > 0, ∃ m, (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |lipExt (n (φ m)) 2 (h (φ m)) x - H x| ≤ η ∧
        |lipExt (n (φ m)) 1 (f (φ m)) x - F x| ≤ η) ∧
      1 / (n (φ m) : ℝ) ≤ η ∧ ε (φ m) ≤ η := by
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
    obtain ⟨m, hm1, hm2⟩ := ((hconv η hη).and (eventually_ge_atTop M)).exists
    refine ⟨m, hm1, ?_, ?_⟩
    · have hle : (M : ℝ) + 1 ≤ n (φ m) := by
        have := hn (φ m)
        have h2 : M ≤ φ m := hm2.trans (hφ.id_le m)
        exact_mod_cast (Nat.succ_le_succ h2).trans this
      have : 1 / (n (φ m) : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith
    · have hle : (M : ℝ) + 1 ≤ (φ m : ℝ) + 1 := by
        have h2 : M ≤ φ m := hm2.trans (hφ.id_le m)
        exact_mod_cast Nat.succ_le_succ h2
      have : 1 / ((φ m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith [hε (φ m)]
  refine ⟨H, F, φ, hφ, ?_, hconv⟩
  have hHc : ContinuousOn H (Set.Icc 0 1) := by
    have : Continuous H :=
      continuous_fst.comp (Gs.continuous.comp continuous_projIcc)
    exact this.continuousOn
  exact contProfile_of_approx hd0 hd2 hs0 hs1 (fun m => n (φ m)) (fun m => h (φ m))
    (fun m => f (φ m)) (fun m => ε (φ m)) (fun m => hnpos (φ m)) (fun m => hP (φ m))
    (fun m => hexc (φ m)) H F hHc hsmall

end Limit

end Submission.Obl.br3_ren_wang.Narrow.Scalar
