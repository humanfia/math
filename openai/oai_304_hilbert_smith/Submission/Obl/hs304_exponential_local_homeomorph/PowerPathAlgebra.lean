import Submission.Obl.hs304_exponential_local_homeomorph.Basic
import Submission.Obl.hs304_exponential_trotter_defect.Product

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G]

theorem length_zpow_le_abs (l : GroupNorm G) (x : G) (m : ℤ) :
    l (x ^ m) ≤ |(m : ℝ)| * l x := by
  cases m with
  | ofNat n =>
    simpa using Submission.Obl.hs304_exponential_trotter_defect.length_pow_le l x n
  | negSucc n =>
    rw [zpow_negSucc, map_inv_eq_map]
    calc
      l (x ^ (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) * l x :=
        Submission.Obl.hs304_exponential_trotter_defect.length_pow_le l x (n + 1)
      _ = |((Int.negSucc n : ℤ) : ℝ)| * l x := by
        congr 1
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]

theorem abs_floor_mul_le (a t : ℝ) (ha : 0 < a) :
    |(⌊t / a⌋ : ℝ)| * a ≤ |t| + a := by
  have hfloor : |(⌊t / a⌋ : ℝ)| ≤ |t / a| + 1 := by
    have herr : |(⌊t / a⌋ : ℝ) - t / a| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · linarith [Int.lt_floor_add_one (t / a)]
      · linarith [Int.floor_le (t / a)]
    calc
      |(⌊t / a⌋ : ℝ)| = |((⌊t / a⌋ : ℝ) - t / a) + t / a| := by congr 1; ring
      _ ≤ |(⌊t / a⌋ : ℝ) - t / a| + |t / a| := by
        simpa only [Real.norm_eq_abs] using norm_add_le ((⌊t / a⌋ : ℝ) - t / a) (t / a)
      _ ≤ |t / a| + 1 := by linarith
  calc
    |(⌊t / a⌋ : ℝ)| * a ≤ (|t / a| + 1) * a := mul_le_mul_of_nonneg_right hfloor ha.le
    _ = |t| + a := by rw [abs_div, abs_of_pos ha]; field_simp

theorem normalized_power_length_le (l : GroupNorm G) (x : G) (hx : 0 < l x) (t : ℝ) :
    l (x ^ ⌊t / l x⌋) ≤ |t| + l x :=
  (length_zpow_le_abs l x _).trans (abs_floor_mul_le (l x) t hx)

/-- The defect of the integer-floor power path is bounded by one step. -/
theorem normalized_power_add_defect (l : GroupNorm G) (x : G) (s t : ℝ) :
    l ((x ^ ⌊(s + t) / l x⌋)⁻¹ * (x ^ ⌊s / l x⌋ * x ^ ⌊t / l x⌋)) ≤ l x := by
  let i := ⌊s / l x⌋
  let j := ⌊t / l x⌋
  let q := ⌊(s + t) / l x⌋
  have hle : i + j ≤ q := by simpa only [i, j, q, add_div] using Int.le_floor_add (s / l x) (t / l x)
  have hge : q - 1 ≤ i + j := by
    simpa only [i, j, q, add_div] using Int.le_floor_add_floor (s / l x) (t / l x)
  have hm : -q + (i + j) = 0 ∨ -q + (i + j) = -1 := by omega
  change l ((x ^ q)⁻¹ * (x ^ i * x ^ j)) ≤ l x
  rw [← zpow_add, ← zpow_neg, ← zpow_add]
  rcases hm with hm | hm
  · rw [hm]
    simp
  · rw [hm]
    simp

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- An additive one-parameter map with a gauge speed bound is continuous. -/
theorem continuous_of_gauge_speed (l : GroupNorm G)
    (hsmall : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U)
    (p : ℝ → G) (hadd : ∀ s t : ℝ, p (s + t) = p s * p t)
    (hspeed : ∀ t : ℝ, l (p t) ≤ |t|) : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_def]
  intro U hU
  have hmul : Tendsto (fun y : G => p t * y) (nhds 1) (nhds (p t)) := by
    have hcont : Continuous (fun y : G => p t * y) := continuous_const.mul continuous_id
    simpa only [mul_one] using hcont.tendsto (1 : G)
  obtain ⟨ε, hε, hball⟩ := hsmall _ (hmul.eventually hU)
  apply mem_of_superset (Metric.ball_mem_nhds t hε)
  intro z hz
  have hz' : |z - t| < ε := by simpa only [mem_ball, Real.dist_eq] using hz
  have hmem := hball ((hspeed (z - t)).trans_lt hz')
  change p t * p (z - t) ∈ U at hmem
  have heq : p t * p (z - t) = p z := by rw [← hadd]; congr 1; ring
  rwa [heq] at hmem

/-- Pointwise limits of normalized power paths are continuous one-parameter subgroups. -/
theorem one_parameter_of_normalized_power_limit (l : GroupNorm G) (hl : Continuous l)
    (hsmall : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U)
    {F : Filter ℕ} [F.NeBot] (x : ℕ → G) (hx : ∀ n : ℕ, 0 < l (x n))
    (hzero : Tendsto (fun n => l (x n)) F (nhds 0))
    (p : ℝ → G) (hp : ∀ t : ℝ, Tendsto
      (fun n : ℕ => x n ^ ⌊t / l (x n)⌋) F (nhds (p t))) :
    Continuous p ∧ (∀ s t : ℝ, p (s + t) = p s * p t) ∧
      ∀ t : ℝ, l (p t) ≤ |t| := by
  have hadd : ∀ s t : ℝ, p (s + t) = p s * p t := by
    intro s t
    have hdefzero : Tendsto
        (fun n => l ((x n ^ ⌊(s + t) / l (x n)⌋)⁻¹ *
          (x n ^ ⌊s / l (x n)⌋ * x n ^ ⌊t / l (x n)⌋))) F (nhds 0) :=
      squeeze_zero (fun _ => apply_nonneg l _)
        (fun n => normalized_power_add_defect l (x n) s t) hzero
    have hdeflim : Tendsto
        (fun n => l ((x n ^ ⌊(s + t) / l (x n)⌋)⁻¹ *
          (x n ^ ⌊s / l (x n)⌋ * x n ^ ⌊t / l (x n)⌋))) F
        (nhds (l ((p (s + t))⁻¹ * (p s * p t)))) :=
      (hl.tendsto _).comp ((hp (s + t)).inv.mul ((hp s).mul (hp t)))
    exact inv_mul_eq_one.mp (eq_one_of_map_eq_zero l (tendsto_nhds_unique hdeflim hdefzero))
  have hspeed : ∀ t : ℝ, l (p t) ≤ |t| := by
    intro t
    have hconst : Tendsto (fun _ : ℕ => |t|) F (nhds |t|) := tendsto_const_nhds
    have hupper : Tendsto (fun n => |t| + l (x n)) F (nhds |t|) := by
      simpa using hconst.add hzero
    exact le_of_tendsto_of_tendsto ((hl.tendsto _).comp (hp t)) hupper
      (Eventually.of_forall fun n => normalized_power_length_le l (x n) (hx n) t)
  exact ⟨continuous_of_gauge_speed l hsmall p hadd hspeed, hadd, hspeed⟩

end Submission.Obl.hs304_exponential_local_homeomorph
