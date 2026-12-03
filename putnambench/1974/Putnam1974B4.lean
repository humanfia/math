import Mathlib

open Set Nat Polynomial Filter Topology
open scoped BigOperators

noncomputable def putnam_1974_b4_tent (t : ℝ) : ℝ := max 0 (1 - |t|)

lemma putnam_1974_b4_continuous_tent : Continuous putnam_1974_b4_tent := by
  unfold putnam_1974_b4_tent
  exact continuous_const.max (continuous_const.sub continuous_abs)

lemma putnam_1974_b4_tent_eq_zero_of_one_le_abs {t : ℝ} (h : 1 ≤ |t|) :
    putnam_1974_b4_tent t = 0 := by
  unfold putnam_1974_b4_tent
  rw [max_eq_left]
  linarith

lemma putnam_1974_b4_abs_lt_one_of_tent_ne_zero {t : ℝ}
    (h : putnam_1974_b4_tent t ≠ 0) : |t| < 1 := by
  by_contra hlt
  exact h (putnam_1974_b4_tent_eq_zero_of_one_le_abs (le_of_not_gt hlt))

lemma putnam_1974_b4_tent_support {z : ℝ} {a : ℤ}
    (h : putnam_1974_b4_tent (z - (a : ℝ)) ≠ 0) :
    a = ⌊z⌋ ∨ a = ⌊z⌋ + 1 := by
  have habs : |z - (a : ℝ)| < 1 := putnam_1974_b4_abs_lt_one_of_tent_ne_zero h
  have hzlt : z < (a : ℝ) + 1 := by
    have := abs_lt.mp habs
    linarith
  have halt : (a : ℝ) < z + 1 := by
    have := abs_lt.mp habs
    linarith
  have hlo : ⌊z⌋ ≤ a := Int.floor_le_iff.mpr hzlt
  have hltreal : (a : ℝ) < ((⌊z⌋ : ℤ) : ℝ) + 2 := by
    have hf := Int.lt_floor_add_one z
    linarith
  have hltint : a < ⌊z⌋ + 2 := by exact_mod_cast hltreal
  have hhi : a ≤ ⌊z⌋ + 1 := by omega
  omega

lemma putnam_1974_b4_tent_fract (z : ℝ) :
    putnam_1974_b4_tent (Int.fract z) = 1 - Int.fract z := by
  unfold putnam_1974_b4_tent
  rw [abs_of_nonneg (Int.fract_nonneg z)]
  exact max_eq_right (sub_nonneg.mpr (Int.fract_lt_one z).le)

lemma putnam_1974_b4_tent_fract_sub_one (z : ℝ) :
    putnam_1974_b4_tent (Int.fract z - 1) = Int.fract z := by
  unfold putnam_1974_b4_tent
  have habs : |Int.fract z - 1| = 1 - Int.fract z := by
    rw [abs_of_nonpos]
    · ring
    · linarith [Int.fract_lt_one z]
  rw [habs]
  ring_nf
  exact max_eq_right (Int.fract_nonneg z)

lemma putnam_1974_b4_sum_tent_eq_pair {z : ℝ} {S : Finset ℤ}
    (h0 : ⌊z⌋ ∈ S) (h1 : ⌊z⌋ + 1 ∈ S) (F : ℤ → ℝ) :
    (∑ k ∈ S, putnam_1974_b4_tent (z - (k : ℝ)) * F k) =
      (1 - Int.fract z) * F ⌊z⌋ + Int.fract z * F (⌊z⌋ + 1) := by
  classical
  let T : Finset ℤ := {⌊z⌋, ⌊z⌋ + 1}
  have hsub : T ⊆ S := by
    intro k hk
    simp [T] at hk
    rcases hk with hk | hk
    · simpa [hk] using h0
    · simpa [hk] using h1
  have hzero : ∀ x ∈ S, x ∉ T → putnam_1974_b4_tent (z - (x : ℝ)) * F x = 0 := by
    intro x hx hxT
    have ht : putnam_1974_b4_tent (z - (x : ℝ)) = 0 := by
      by_contra hne
      have hsupp := putnam_1974_b4_tent_support (z := z) (a := x) hne
      exact hxT (by simpa [T] using hsupp)
    simp [ht]
  have hsum := Finset.sum_subset hsub hzero
  rw [← hsum]
  simp [T, add_comm]
  rw [putnam_1974_b4_tent_fract]
  have hrewrite : z - ((⌊z⌋ : ℝ) + 1) = Int.fract z - 1 := by
    linarith [Int.self_sub_floor z]
  rw [hrewrite, putnam_1974_b4_tent_fract_sub_one]
  ring

lemma putnam_1974_b4_grid_floor_eventually (x : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let z : ℝ := (n + 1 : ℝ) * x
      let S : Finset ℤ := Finset.Icc (-((n + 1 : ℤ) ^ 2)) ((n + 1 : ℤ) ^ 2)
      ⌊z⌋ ∈ S ∧ ⌊z⌋ + 1 ∈ S := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|x| + 2)
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  dsimp
  have hnR : |x| + 2 ≤ (n : ℝ) := by
    exact le_trans hN (by exact_mod_cast hn)
  have hMpos : 0 < (n + 1 : ℝ) := by positivity
  have hxlt : |x| < (n + 1 : ℝ) := by linarith
  have hcastsq : (((n + 1 : ℤ) ^ 2 : ℤ) : ℝ) = (n + 1 : ℝ) ^ 2 := by norm_num
  have habslt : |(n + 1 : ℝ) * x| < (n + 1 : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (le_of_lt hMpos), pow_two]
    nlinarith [abs_nonneg x]
  have hlowreal : (-(((n + 1 : ℤ) ^ 2 : ℤ) : ℝ)) ≤ (n + 1 : ℝ) * x := by
    have h := (abs_lt.mp habslt).1
    nlinarith [hcastsq]
  have hupperReal : (n + 1 : ℝ) * x < (((n + 1 : ℤ) ^ 2 : ℤ) : ℝ) := by
    have h := (abs_lt.mp habslt).2
    nlinarith [hcastsq]
  have hlow : -((n + 1 : ℤ) ^ 2) ≤ ⌊(n + 1 : ℝ) * x⌋ := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg] using hlowreal
  have hupper : ⌊(n + 1 : ℝ) * x⌋ ≤ ((n + 1 : ℤ) ^ 2) - 1 := by
    apply Int.floor_le_iff.mpr
    have : (((n + 1 : ℤ) ^ 2 - 1 : ℤ) : ℝ) + 1 =
        (((n + 1 : ℤ) ^ 2 : ℤ) : ℝ) := by norm_num
    rwa [this]
  constructor
  · rw [Finset.mem_Icc]
    constructor
    · exact hlow
    · exact le_trans hupper (by omega)
  · rw [Finset.mem_Icc]
    constructor
    · omega
    · omega

lemma putnam_1974_b4_floor_grid_dist_le (x : ℝ) (n : ℕ) :
    dist (((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) / (n + 1 : ℝ)) x ≤
      1 / (n + 1 : ℝ) := by
  have hMpos : 0 < (n + 1 : ℝ) := by positivity
  have hle : (((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) / (n + 1 : ℝ)) ≤ x := by
    rw [div_le_iff₀ hMpos]
    have hf : ((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) ≤ (n + 1 : ℝ) * x := Int.floor_le _
    nlinarith
  have hlt : x < ((((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) + 1) / (n + 1 : ℝ)) := by
    rw [lt_div_iff₀' hMpos]
    exact Int.lt_floor_add_one ((n + 1 : ℝ) * x)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  have hlt' : x - (((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) / (n + 1 : ℝ)) <
      1 / (n + 1 : ℝ) := by
    field_simp [hMpos.ne'] at hlt ⊢
    linarith
  linarith

lemma putnam_1974_b4_floor_grid_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) / (n + 1 : ℝ)))
      atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (putnam_1974_b4_floor_grid_dist_le x)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma putnam_1974_b4_ceil_grid_dist_le (x : ℝ) (n : ℕ) :
    dist ((((⌊(n + 1 : ℝ) * x⌋ + 1 : ℤ) : ℝ) / (n + 1 : ℝ))) x ≤
      1 / (n + 1 : ℝ) := by
  have hMpos : 0 < (n + 1 : ℝ) := by positivity
  have hle : x ≤ ((((⌊(n + 1 : ℝ) * x⌋ + 1 : ℤ) : ℝ) / (n + 1 : ℝ))) := by
    rw [le_div_iff₀' hMpos]
    have h := (Int.lt_floor_add_one ((n + 1 : ℝ) * x)).le
    simpa [Int.cast_add, Int.cast_one, mul_comm] using h
  have hupper : ((((⌊(n + 1 : ℝ) * x⌋ + 1 : ℤ) : ℝ) / (n + 1 : ℝ))) - x ≤
      1 / (n + 1 : ℝ) := by
    have hf : ((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) ≤ (n + 1 : ℝ) * x := Int.floor_le _
    field_simp [hMpos.ne']
    rw [Int.cast_add, Int.cast_one]
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hupper

lemma putnam_1974_b4_ceil_grid_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => ((((⌊(n + 1 : ℝ) * x⌋ + 1 : ℤ) : ℝ) / (n + 1 : ℝ))))
      atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (putnam_1974_b4_ceil_grid_dist_le x)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma putnam_1974_b4_tendsto_convex_pair {a b r : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 L))
    (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1) :
    Tendsto (fun n => (1 - r n) * a n + r n * b n) atTop (𝓝 L) := by
  rw [tendsto_iff_dist_tendsto_zero] at ha hb ⊢
  have hsum : Tendsto (fun n => dist (a n) L + dist (b n) L) atTop (𝓝 0) := by
    simpa using ha.add hb
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hsum
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have hrewrite : (1 - r n) * a n + r n * b n - L =
      (1 - r n) * (a n - L) + r n * (b n - L) := by ring
  rw [hrewrite]
  calc
    |(1 - r n) * (a n - L) + r n * (b n - L)|
        ≤ |(1 - r n) * (a n - L)| + |r n * (b n - L)| := abs_add_le _ _
    _ = |1 - r n| * |a n - L| + |r n| * |b n - L| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |a n - L| + 1 * |b n - L| := by
      have h0r : 0 ≤ 1 - r n := by linarith [hr1 n]
      have habs1 : |1 - r n| ≤ 1 := by
        rw [abs_of_nonneg h0r]
        linarith [hr0 n]
      have habs2 : |r n| ≤ 1 := by
        rw [abs_of_nonneg (hr0 n)]
        exact hr1 n
      gcongr
    _ = |a n - L| + |b n - L| := by ring

noncomputable def putnam_1974_b4_approx (f : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-((n + 1 : ℤ) ^ 2)) ((n + 1 : ℤ) ^ 2),
    putnam_1974_b4_tent ((n + 1 : ℝ) * p.1 - (k : ℝ)) *
      f ⟨(k : ℝ) / (n + 1 : ℝ), p.2⟩

lemma putnam_1974_b4_approx_continuous (f : ℝ × ℝ → ℝ)
    (hfconty : ∀ x : ℝ, Continuous (fun y => f ⟨x, y⟩)) (n : ℕ) :
    Continuous (putnam_1974_b4_approx f n) := by
  unfold putnam_1974_b4_approx
  apply continuous_finset_sum
  intro k hk
  exact (putnam_1974_b4_continuous_tent.comp
    ((continuous_const.mul continuous_fst).sub continuous_const)).mul
    ((hfconty ((k : ℝ) / (n + 1 : ℝ))).comp continuous_snd)

lemma putnam_1974_b4_approx_tendsto (f : ℝ × ℝ → ℝ)
    (hfcontx : ∀ y : ℝ, Continuous (fun x => f ⟨x, y⟩)) (x y : ℝ) :
    Tendsto (fun n => putnam_1974_b4_approx f n ⟨x, y⟩) atTop (𝓝 (f ⟨x, y⟩)) := by
  let A : ℕ → ℝ := fun n => f ⟨(((⌊(n + 1 : ℝ) * x⌋ : ℤ) : ℝ) / (n + 1 : ℝ)), y⟩
  let B : ℕ → ℝ := fun n => f ⟨((((⌊(n + 1 : ℝ) * x⌋ + 1 : ℤ) : ℝ) /
    (n + 1 : ℝ))), y⟩
  let R : ℕ → ℝ := fun n => Int.fract ((n + 1 : ℝ) * x)
  have hA : Tendsto A atTop (𝓝 (f ⟨x, y⟩)) := by
    simpa [A, Function.comp_def] using
      (hfcontx y).tendsto x |>.comp (putnam_1974_b4_floor_grid_tendsto x)
  have hB : Tendsto B atTop (𝓝 (f ⟨x, y⟩)) := by
    simpa [B, Function.comp_def] using
      (hfcontx y).tendsto x |>.comp (putnam_1974_b4_ceil_grid_tendsto x)
  have hconv : Tendsto (fun n => (1 - R n) * A n + R n * B n) atTop (𝓝 (f ⟨x, y⟩)) :=
    putnam_1974_b4_tendsto_convex_pair hA hB
      (fun n => Int.fract_nonneg ((n + 1 : ℝ) * x))
      (fun n => (Int.fract_lt_one ((n + 1 : ℝ) * x)).le)
  have heq : (fun n => putnam_1974_b4_approx f n ⟨x, y⟩) =ᶠ[atTop]
      (fun n => (1 - R n) * A n + R n * B n) := by
    filter_upwards [putnam_1974_b4_grid_floor_eventually x] with n hn
    rcases hn with ⟨h0, h1⟩
    unfold putnam_1974_b4_approx A B R
    simpa [sub_eq_add_neg] using
      (putnam_1974_b4_sum_tent_eq_pair
        (z := (n + 1 : ℝ) * x)
        (S := Finset.Icc (-((n + 1 : ℤ) ^ 2)) ((n + 1 : ℤ) ^ 2))
        h0 h1 (fun k : ℤ => f ⟨(k : ℝ) / (n + 1 : ℝ), y⟩))
  exact Filter.Tendsto.congr' heq.symm hconv

/--
Let $f : \mathbb{R} \to \mathbb{R}$ be continuous in each variable seperately. Show that there exists a sequence of continuous functions $g_n : \mathbb{R}^2 \to \mathbb{R}$ such that $f(x,y) = \lim_{n \to \infty} g_n(x,y)$ for all $(x,y) \in \mathbb{R}^2$.
-/
theorem putnam_1974_b4
(f : ℝ × ℝ → ℝ)
(hfcontx : ∀ y : ℝ, Continuous (fun x => f ⟨x, y⟩))
(hfconty : ∀ x : ℝ, Continuous (fun y => f ⟨x, y⟩))
: ∃ g : ℕ → (ℝ × ℝ → ℝ), (∀ n : ℕ, Continuous (g n)) ∧ (∀ x y : ℝ, Tendsto (fun n => g n ⟨x, y⟩) atTop (𝓝 (f ⟨x, y⟩))) :=
by
  refine ⟨putnam_1974_b4_approx f, ?_, ?_⟩
  · intro n
    exact putnam_1974_b4_approx_continuous f hfconty n
  · intro x y
    exact putnam_1974_b4_approx_tendsto f hfcontx x y
