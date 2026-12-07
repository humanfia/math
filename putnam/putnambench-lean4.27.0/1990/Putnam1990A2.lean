import Mathlib

open Filter Topology Nat

abbrev putnam_1990_a2_solution : Prop := True
-- True

private noncomputable def putnam_1990_a2_floorSeq (c : ℝ) (k : ℕ) : ℝ :=
  ((Nat.floor (((k : ℝ) + c) ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) - (k : ℝ)

private lemma putnam_1990_a2_floorSeq_bound (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ k : ℕ in atTop,
      |putnam_1990_a2_floorSeq c k - c| ≤
        (1 : ℝ) / (((k : ℝ) + c) ^ 2) := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  dsimp [putnam_1990_a2_floorSeq]
  let t : ℝ := (k : ℝ) + c
  let n : ℕ := Nat.floor (t ^ 3)
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht_pos : 0 < t := by
    dsimp [t]
    have hk0 : (0 : ℝ) < k := by
      exact_mod_cast (Nat.succ_le_iff.mp hk)
    linarith
  have ht3_nonneg : 0 ≤ t ^ 3 := by positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hu3 : u ^ 3 = (n : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hn_le : (n : ℝ) ≤ t ^ 3 := by
    dsimp [n]
    exact Nat.floor_le ht3_nonneg
  have hlt_one : t ^ 3 - (n : ℝ) < 1 := by
    dsimp [n]
    linarith [Nat.lt_floor_add_one (t ^ 3)]
  have hu_le_t : u ≤ t := by
    have hpow : u ^ 3 ≤ t ^ 3 := by
      simpa [hu3] using hn_le
    exact (pow_le_pow_iff_left₀ hu_nonneg ht_nonneg
      (show (3 : ℕ) ≠ 0 by norm_num)).mp hpow
  have hdiff_nonneg : 0 ≤ t - u := sub_nonneg.mpr hu_le_t
  have hfactor : t ^ 3 - u ^ 3 = (t - u) * (t ^ 2 + t * u + u ^ 2) := by
    ring
  have hdenom_ge : t ^ 2 ≤ t ^ 2 + t * u + u ^ 2 := by
    nlinarith [mul_nonneg ht_nonneg hu_nonneg, sq_nonneg u]
  have hmain_mul : (t - u) * t ^ 2 < 1 := by
    have hle :
        (t - u) * t ^ 2 ≤ (t - u) * (t ^ 2 + t * u + u ^ 2) := by
      exact mul_le_mul_of_nonneg_left hdenom_ge hdiff_nonneg
    have hlt : (t - u) * (t ^ 2 + t * u + u ^ 2) < 1 := by
      rw [← hfactor]
      simpa [hu3] using hlt_one
    exact lt_of_le_of_lt hle hlt
  have hbound : t - u ≤ (1 : ℝ) / t ^ 2 := by
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    exact le_of_lt ((lt_div_iff₀ ht2_pos).mpr hmain_mul)
  have habs : |u - (k : ℝ) - c| = t - u := by
    have hrewrite : u - (k : ℝ) - c = -(t - u) := by
      dsimp [t]
      ring
    rw [hrewrite, abs_neg, abs_of_nonneg hdiff_nonneg]
  calc
    |(((Nat.floor (((k : ℝ) + c) ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) - (k : ℝ) - c)|
        = t - u := by simpa [n, u, t] using habs
    _ ≤ (1 : ℝ) / t ^ 2 := hbound
    _ = (1 : ℝ) / (((k : ℝ) + c) ^ 2) := by rfl

private lemma putnam_1990_a2_tendsto_floorSeq (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (putnam_1990_a2_floorSeq c) atTop (𝓝 c) := by
  have hzero :
      Tendsto (fun k : ℕ => (1 : ℝ) / (((k : ℝ) + c) ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => (k : ℝ) + c) atTop atTop := by
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun k : ℕ => ((k : ℝ) + c) ^ 2) atTop atTop := by
      exact (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num)).comp ht
    exact tendsto_const_nhds.div_atTop ht2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos_event :
      ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (((k : ℝ) + c) ^ 2) < ε :=
    (tendsto_order.mp hzero).2 ε hε
  filter_upwards [putnam_1990_a2_floorSeq_bound c hc, hpos_event] with k hbound hsmall
  rw [dist_eq_norm, Real.norm_eq_abs]
  exact lt_of_le_of_lt hbound hsmall

/--
Is $\sqrt{2}$ the limit of a sequence of numbers of the form $\sqrt[3]{n}-\sqrt[3]{m}$ ($n,m=0,1,2,\dots$)?
-/
theorem putnam_1990_a2
  (numform : ℝ → Prop)
  (hnumform : ∀ x : ℝ, numform x ↔ ∃ n m : ℕ, x = n ^ ((1 : ℝ) / 3) - m ^ ((1 : ℝ) / 3)) :
  putnam_1990_a2_solution ↔
  (∃ s : ℕ → ℝ,
    (∀ i : ℕ, numform (s i)) ∧
    Tendsto s atTop (𝓝 (Real.sqrt 2))) :=
by
  constructor
  · intro _
    refine ⟨putnam_1990_a2_floorSeq (Real.sqrt 2), ?_, ?_⟩
    · intro i
      rw [hnumform]
      refine ⟨Nat.floor (((i : ℝ) + Real.sqrt 2) ^ 3), i ^ 3, ?_⟩
      have hi_cube :
          (((i ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) = (i : ℝ) := by
        rw [Nat.cast_pow]
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (Nat.cast_nonneg i)]
        norm_num
      dsimp [putnam_1990_a2_floorSeq]
      rw [hi_cube]
    · exact putnam_1990_a2_tendsto_floorSeq (Real.sqrt 2) (Real.sqrt_nonneg 2)
  · intro _
    trivial
