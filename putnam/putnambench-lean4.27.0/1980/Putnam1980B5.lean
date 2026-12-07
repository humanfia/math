import Mathlib

open Set

abbrev putnam_1980_b5_solution : ℝ → Prop := fun t : ℝ => 1 ≥ t
-- fun t : ℝ => 1 ≥ t

private lemma putnam_1980_b5_combo_mem_Icc
    {u v s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    s * u + (1 - s) * v ∈ Icc (0 : ℝ) 1 := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hsu0 : 0 ≤ s * u := mul_nonneg hs0 hu.1
  have hsv0 : 0 ≤ (1 - s) * v := mul_nonneg h1s0 hv.1
  have hsu1 : s * u ≤ s * 1 := mul_le_mul_of_nonneg_left hu.2 hs0
  have hsv1 : (1 - s) * v ≤ (1 - s) * 1 :=
    mul_le_mul_of_nonneg_left hv.2 h1s0
  constructor <;> nlinarith

private lemma putnam_1980_b5_same_monotone_sub_mul_nonneg
    {T : Set ℝ} {f g : ℝ → ℝ} {u v : ℝ}
    (hf : StrictMonoOn f T) (hg : StrictMonoOn g T)
    (hu : u ∈ T) (hv : v ∈ T) :
    0 ≤ (f u - f v) * (g u - g v) := by
  rcases lt_trichotomy u v with huv | huv | huv
  · have hfu : f u ≤ f v := le_of_lt (hf hu hv huv)
    have hgu : g u ≤ g v := le_of_lt (hg hu hv huv)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hfu) (sub_nonpos.mpr hgu)
  · subst v
    simp
  · have hfu : f v ≤ f u := le_of_lt (hf hv hu huv)
    have hgu : g v ≤ g u := le_of_lt (hg hv hu huv)
    exact mul_nonneg (sub_nonneg.mpr hfu) (sub_nonneg.mpr hgu)

private lemma putnam_1980_b5_discrete_product
    {t a x y z b u v w : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : t * y ≤ z)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : t * v ≤ w) :
    t * ((a + 2 * x + y) * (b + 2 * u + v) -
        2 * ((a + x) * (b + u)) + a * b) ≤
      (a + 3 * x + 2 * y + z) * (b + 3 * u + 2 * v + w) -
        2 * ((a + 2 * x + y) * (b + 2 * u + v)) + (a + x) * (b + u) := by
  have hZ : 0 ≤ z - t * y := sub_nonneg.mpr hz
  have hW : 0 ≤ w - t * v := sub_nonneg.mpr hw
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have haW : 0 ≤ a * (w - t * v) := mul_nonneg ha hW
  have hbZ : 0 ≤ b * (z - t * y) := mul_nonneg hb hZ
  have hxW : 0 ≤ x * (w - t * v) := mul_nonneg hx hW
  have hyW : 0 ≤ y * (w - t * v) := mul_nonneg hy hW
  have huZ : 0 ≤ u * (z - t * y) := mul_nonneg hu hZ
  have hvZ : 0 ≤ v * (z - t * y) := mul_nonneg hv hZ
  have hZW : 0 ≤ (z - t * y) * (w - t * v) := mul_nonneg hZ hW
  have hxv : 0 ≤ x * v := mul_nonneg hx hv
  have hyu : 0 ≤ y * u := mul_nonneg hy hu
  have hyv : 0 ≤ y * v := mul_nonneg hy hv
  have hxu : 0 ≤ x * u := mul_nonneg hx hu
  have h1txu : 0 ≤ (1 - t) * (x * u) := mul_nonneg h1t hxu
  have h2t : 0 ≤ 2 + t := by nlinarith
  have h23t : 0 ≤ 2 + 3 * t + t ^ 2 := by nlinarith [sq_nonneg t]
  have h2tyW : 0 ≤ (2 + t) * (y * (w - t * v)) :=
    mul_nonneg h2t (mul_nonneg hy hW)
  have h2tvZ : 0 ≤ (2 + t) * (v * (z - t * y)) :=
    mul_nonneg h2t (mul_nonneg hv hZ)
  have h2txv : 0 ≤ (2 + t) * (x * v) := mul_nonneg h2t hxv
  have h2tyu : 0 ≤ (2 + t) * (y * u) := mul_nonneg h2t hyu
  have h23tyv : 0 ≤ (2 + 3 * t + t ^ 2) * (y * v) := mul_nonneg h23t hyv
  have hgap :
      0 ≤
        ((a + 3 * x + 2 * y + z) * (b + 3 * u + 2 * v + w) -
            2 * ((a + 2 * x + y) * (b + 2 * u + v)) + (a + x) * (b + u)) -
          t * ((a + 2 * x + y) * (b + 2 * u + v) -
            2 * ((a + x) * (b + u)) + a * b) := by
    have hdecomp :
        ((a + 3 * x + 2 * y + z) * (b + 3 * u + 2 * v + w) -
            2 * ((a + 2 * x + y) * (b + 2 * u + v)) + (a + x) * (b + u)) -
          t * ((a + 2 * x + y) * (b + 2 * u + v) -
            2 * ((a + x) * (b + u)) + a * b) =
        a * (w - t * v) + b * (z - t * y) + 3 * (x * (w - t * v)) +
          (2 + t) * (y * (w - t * v)) + 3 * (u * (z - t * y)) +
          (2 + t) * (v * (z - t * y)) + (z - t * y) * (w - t * v) +
          (2 + t) * (x * v) + (2 + t) * (y * u) +
          (2 + 3 * t + t ^ 2) * (y * v) + 2 * ((1 - t) * (x * u)) := by
      ring
    rw [hdecomp]
    nlinarith
  nlinarith

private lemma putnam_1980_b5_mul_convex
    {T : Set ℝ} (hT : T = Icc (0 : ℝ) 1) {f g : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ T, 0 ≤ f x) (hg_nonneg : ∀ x ∈ T, 0 ≤ g x)
    (hf_strict : StrictMonoOn f T) (hg_strict : StrictMonoOn g T)
    (hf_conv : ∀ u ∈ T, ∀ v ∈ T, ∀ s ∈ T,
      f (s * u + (1 - s) * v) ≤ s * f u + (1 - s) * f v)
    (hg_conv : ∀ u ∈ T, ∀ v ∈ T, ∀ s ∈ T,
      g (s * u + (1 - s) * v) ≤ s * g u + (1 - s) * g v) :
    ∀ u ∈ T, ∀ v ∈ T, ∀ s ∈ T,
      (f * g) (s * u + (1 - s) * v) ≤
        s * (f * g) u + (1 - s) * (f * g) v := by
  intro u hu v hv s hs
  have huI : u ∈ Icc (0 : ℝ) 1 := by simpa [hT] using hu
  have hvI : v ∈ Icc (0 : ℝ) 1 := by simpa [hT] using hv
  have hsI : s ∈ Icc (0 : ℝ) 1 := by simpa [hT] using hs
  have hs0 : 0 ≤ s := hsI.1
  have hs1 : s ≤ 1 := hsI.2
  have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  set x : ℝ := s * u + (1 - s) * v
  have hxI : x ∈ Icc (0 : ℝ) 1 := by
    simpa [x] using putnam_1980_b5_combo_mem_Icc huI hvI hsI
  have hx : x ∈ T := by simpa [hT] using hxI
  have hfx := hf_conv u hu v hv s hs
  have hgx := hg_conv u hu v hv s hs
  have hgx0 : 0 ≤ g x := hg_nonneg x hx
  have hfA0 : 0 ≤ s * f u + (1 - s) * f v := by
    have hsu : 0 ≤ s * f u := mul_nonneg hs0 (hf_nonneg u hu)
    have hsv : 0 ≤ (1 - s) * f v := mul_nonneg h1s0 (hf_nonneg v hv)
    nlinarith
  have hmul_to_chord :
      f x * g x ≤
        (s * f u + (1 - s) * f v) * (s * g u + (1 - s) * g v) := by
    exact mul_le_mul hfx hgx hgx0 hfA0
  have hsame :
      0 ≤ (f u - f v) * (g u - g v) :=
    putnam_1980_b5_same_monotone_sub_mul_nonneg hf_strict hg_strict hu hv
  have hweight : 0 ≤ s * (1 - s) := mul_nonneg hs0 h1s0
  have hcheb :
      (s * f u + (1 - s) * f v) * (s * g u + (1 - s) * g v) ≤
        s * (f u * g u) + (1 - s) * (f v * g v) := by
    have hnonneg : 0 ≤ s * (1 - s) * ((f u - f v) * (g u - g v)) :=
      mul_nonneg hweight hsame
    nlinarith
  calc
    (f * g) (s * u + (1 - s) * v) = f x * g x := by simp [x]
    _ ≤ (s * f u + (1 - s) * f v) * (s * g u + (1 - s) * g v) :=
      hmul_to_chord
    _ ≤ s * (f u * g u) + (1 - s) * (f v * g v) := hcheb
    _ = s * (f * g) u + (1 - s) * (f * g) v := by simp
/--
A function $f$ is convex on $[0, 1]$ if and only if $$f(su + (1-s)v) \le sf(u) + (1 - s)f(v)$$ for all $s \in [0, 1]$.
Let $S_t$ denote the set of all nonnegative increasing convex continuous functions $f : [0, 1] \rightarrow \mathbb{R}$ such that $$f(1) - 2f\left(\frac{2}{3}\right) + f\left(\frac{1}{3}\right) \ge t\left(f\left(\frac{2}{3}\right) - 2f\left(\frac{1}{3}\right) + f(0)\right).$$
For which real numbers $t \ge 0$ is $S_t$ closed under multiplication?
-/
theorem putnam_1980_b5
    (T : Set ℝ)
    (hT : T = Icc 0 1)
    (P : ℝ → (ℝ → ℝ) → Prop)
    (IsConvex : (ℝ → ℝ) → Prop)
    (S : ℝ → Set (ℝ → ℝ))
    (P_def : ∀ t f, P t f ↔ f 1 - 2*f (2/3) + f (1/3) ≥ t*(f (2/3) - 2*f (1/3) + f 0))
    (IsConvex_def : ∀ f, IsConvex f ↔ ∀ u ∈ T, ∀ v ∈ T, ∀ s ∈ T, f (s*u + (1 - s)*v) ≤ s*(f u) + (1 - s)*(f v))
    (hS : S = fun t : ℝ => {f : ℝ → ℝ | (∀ x ∈ T, f x ≥ 0) ∧ StrictMonoOn f T ∧ IsConvex f ∧ ContinuousOn f T ∧ P t f})
    (t : ℝ) (ht : t ≥ 0) :
    putnam_1980_b5_solution t ↔ (∀ f ∈ S t, ∀ g ∈ S t, f * g ∈ S t) :=
by
  change (1 ≥ t) ↔ (∀ f ∈ S t, ∀ g ∈ S t, f * g ∈ S t)
  constructor
  · intro ht1 f hf g hg
    rw [hS] at hf hg ⊢
    rcases hf with ⟨hf_nonneg, hf_strict, hf_convex, hf_cont, hfP⟩
    rcases hg with ⟨hg_nonneg, hg_strict, hg_convex, hg_cont, hgP⟩
    have h0T : (0 : ℝ) ∈ T := by rw [hT]; norm_num
    have h13T : (1 / 3 : ℝ) ∈ T := by rw [hT]; norm_num
    have h23T : (2 / 3 : ℝ) ∈ T := by rw [hT]; norm_num
    have h12T : (1 / 2 : ℝ) ∈ T := by rw [hT]; norm_num
    refine ⟨?nonneg, ?strict, ?convex, ?cont, ?putnam⟩
    · intro x hx
      exact mul_nonneg (hf_nonneg x hx) (hg_nonneg x hx)
    · intro x hx y hy hxy
      have hfx_lt : f x < f y := hf_strict hx hy hxy
      have hgx_lt : g x < g y := hg_strict hx hy hxy
      have hgy_pos : 0 < g y := lt_of_le_of_lt (hg_nonneg x hx) hgx_lt
      have hleft : f x * g x ≤ f x * g y :=
        mul_le_mul_of_nonneg_left (le_of_lt hgx_lt) (hf_nonneg x hx)
      have hright : f x * g y < f y * g y :=
        mul_lt_mul_of_pos_right hfx_lt hgy_pos
      simpa using lt_of_le_of_lt hleft hright
    · apply (IsConvex_def (f * g)).mpr
      exact putnam_1980_b5_mul_convex hT hf_nonneg hg_nonneg hf_strict hg_strict
        ((IsConvex_def f).mp hf_convex) ((IsConvex_def g).mp hg_convex)
    · exact hf_cont.mul hg_cont
    · apply (P_def t (f * g)).mpr
      have ht0 : 0 ≤ t := ht
      have ht_le_one : t ≤ 1 := ht1
      have hf01 : f 0 ≤ f (1 / 3) :=
        le_of_lt (hf_strict h0T h13T (by norm_num))
      have hg01 : g 0 ≤ g (1 / 3) :=
        le_of_lt (hg_strict h0T h13T (by norm_num))
      have hfB_nonneg : 0 ≤ f (2 / 3) - 2 * f (1 / 3) + f 0 := by
        have hconv := ((IsConvex_def f).mp hf_convex) 0 h0T (2 / 3) h23T (1 / 2) h12T
        norm_num at hconv
        nlinarith
      have hgB_nonneg : 0 ≤ g (2 / 3) - 2 * g (1 / 3) + g 0 := by
        have hconv := ((IsConvex_def g).mp hg_convex) 0 h0T (2 / 3) h23T (1 / 2) h12T
        norm_num at hconv
        nlinarith
      have hfPineq :
          t * (f (2 / 3) - 2 * f (1 / 3) + f 0) ≤
            f 1 - 2 * f (2 / 3) + f (1 / 3) :=
        (P_def t f).mp hfP
      have hgPineq :
          t * (g (2 / 3) - 2 * g (1 / 3) + g 0) ≤
            g 1 - 2 * g (2 / 3) + g (1 / 3) :=
        (P_def t g).mp hgP
      have hdisc := putnam_1980_b5_discrete_product
        (t := t)
        (a := f 0)
        (x := f (1 / 3) - f 0)
        (y := f (2 / 3) - 2 * f (1 / 3) + f 0)
        (z := f 1 - 2 * f (2 / 3) + f (1 / 3))
        (b := g 0)
        (u := g (1 / 3) - g 0)
        (v := g (2 / 3) - 2 * g (1 / 3) + g 0)
        (w := g 1 - 2 * g (2 / 3) + g (1 / 3))
        ht0 ht_le_one (hf_nonneg 0 h0T) (sub_nonneg.mpr hf01) hfB_nonneg hfPineq
        (hg_nonneg 0 h0T) (sub_nonneg.mpr hg01) hgB_nonneg hgPineq
      have htarget :
          t * (f (2 / 3) * g (2 / 3) - 2 * (f (1 / 3) * g (1 / 3)) +
              f 0 * g 0) ≤
            f 1 * g 1 - 2 * (f (2 / 3) * g (2 / 3)) +
              f (1 / 3) * g (1 / 3) := by
        nlinarith [hdisc]
      simpa using htarget
  · intro hclosed
    by_contra ht_not
    have ht_gt_one : 1 < t := not_le.mp ht_not
    let l : ℝ → ℝ := fun x => x + 1
    have hl_mem : l ∈ S t := by
      rw [hS]
      refine ⟨?lin_nonneg, ?lin_strict, ?lin_convex, ?lin_cont, ?lin_putnam⟩
      · intro x hx
        have hxI : x ∈ Icc (0 : ℝ) 1 := by simpa [hT] using hx
        dsimp [l]
        nlinarith [hxI.1]
      · intro x hx y hy hxy
        dsimp [l]
        nlinarith
      · apply (IsConvex_def l).mpr
        intro u hu v hv s hs
        dsimp [l]
        ring_nf
        exact le_rfl
      · exact (continuous_id.add continuous_const).continuousOn
      · apply (P_def t l).mpr
        dsimp [l]
        norm_num
    have hprod_mem : l * l ∈ S t := hclosed l hl_mem l hl_mem
    have hprod_P : P t (l * l) := by
      rw [hS] at hprod_mem
      exact hprod_mem.2.2.2.2
    have hineq := (P_def t (l * l)).mp hprod_P
    norm_num [l] at hineq
    nlinarith
