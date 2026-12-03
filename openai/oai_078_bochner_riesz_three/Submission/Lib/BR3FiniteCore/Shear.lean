import Mathlib

/-!
# Point Frostman bounds through a bounded shear

Adapted from: here:o103
Written by session x0379 (Mathlib only).  For the paper's Section 7 chain
tests at distinct clocks: suppose that, conditional on each label `t`, the
joint law of the coordinates `X` and `Y + c t * X` is at most `K` times the
product of its conditional marginals, and that these conditional marginals
have Frostman dimensions `x` and `y` (constant `A`).  If `|c t| ≤ 1`, the law
of the pre-label point `(X, Y)` has Frostman dimension `x + y` with constant
`K A² 2^y` on every square `|X - z₀| ≤ r`, `|Y - z₁| ≤ r`.
-/

namespace Submission.Lib.BR3FiniteCore

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- Mass of the event `P` on the label fiber `θ = t`. -/
noncomputable def labelMass (π : Ω → ℝ) (θ : Ω → ℕ) (t : ℕ) (P : Ω → Prop) [DecidablePred P] :
    ℝ :=
  ∑ ω ∈ univ.filter (fun ω => θ ω = t ∧ P ω), π ω

theorem square_frostman_of_label_products (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω)
    (hπ1 : ∑ ω, π ω ≤ 1) (X Y : Ω → ℝ) (θ : Ω → ℕ) (c : ℕ → ℝ) (hc : ∀ ω, |c (θ ω)| ≤ 1)
    {K A x y : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hprod : ∀ (t : ℕ) (a b r r' : ℝ),
      labelMass π θ t (fun ω => |X ω - a| ≤ r ∧ |Y ω + c t * X ω - b| ≤ r') *
          labelMass π θ t (fun _ => True) ≤
        K * labelMass π θ t (fun ω => |X ω - a| ≤ r) *
          labelMass π θ t (fun ω => |Y ω + c t * X ω - b| ≤ r'))
    {ρ : ℝ}
    (hX : ∀ (t : ℕ) (a r : ℝ), ρ ≤ r → r ≤ 1 →
      labelMass π θ t (fun ω => |X ω - a| ≤ r) ≤ A * r ^ x * labelMass π θ t (fun _ => True))
    (hY : ∀ (t : ℕ) (b r : ℝ), ρ ≤ r → r ≤ 2 →
      labelMass π θ t (fun ω => |Y ω + c t * X ω - b| ≤ r) ≤
        A * r ^ y * labelMass π θ t (fun _ => True))
    (z₀ z₁ r : ℝ) (hr : ρ ≤ r) (hr1 : r ≤ 1) (hρ : 0 < ρ) :
    ∑ ω ∈ univ.filter (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r), π ω ≤
      K * A ^ 2 * 2 ^ y * r ^ (x + y) := by
  classical
  have hr0 : 0 < r := hρ.trans_le hr
  -- split by labels
  let T := univ.image θ
  have hsplit : ∑ ω ∈ univ.filter (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r), π ω =
      ∑ t ∈ T, labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r) := by
    unfold labelMass
    rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r))
      (t := T) (g := θ) (fun ω _ => mem_image_of_mem θ (mem_univ ω))]
    refine sum_congr rfl fun t _ => sum_congr ?_ fun _ _ => rfl
    ext ω; simp [and_comm]
  have htotal : ∑ t ∈ T, labelMass π θ t (fun _ => True) = ∑ ω, π ω := by
    unfold labelMass
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := θ)
      (fun ω _ => mem_image_of_mem θ (mem_univ ω))]
    refine sum_congr rfl fun t _ => sum_congr ?_ fun _ _ => rfl
    ext ω; simp
  -- each label: the square sits in a shear rectangle
  have hlabel : ∀ t ∈ T, labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r) ≤
      K * A ^ 2 * 2 ^ y * r ^ (x + y) * labelMass π θ t (fun _ => True) := by
    intro t ht
    obtain ⟨ω₀, -, rfl⟩ := mem_image.mp ht
    set t := θ ω₀
    have hct : |c t| ≤ 1 := hc ω₀
    set m := labelMass π θ t (fun _ => True)
    have hm : 0 ≤ m := sum_nonneg fun _ _ => hπ _
    have hsub : labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r) ≤
        labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω + c t * X ω - (z₁ + c t * z₀)| ≤ 2 * r) := by
      unfold labelMass
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hπ _)
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      refine ⟨hω.1, hω.2.1, ?_⟩
      have e : Y ω + c t * X ω - (z₁ + c t * z₀) = (Y ω - z₁) + c t * (X ω - z₀) := by ring
      rw [e]
      calc |(Y ω - z₁) + c t * (X ω - z₀)| ≤ |Y ω - z₁| + |c t| * |X ω - z₀| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ r + 1 * r := by gcongr; exact hω.2.2; exact hω.2.1
        _ = 2 * r := by ring
    have hP := hprod t z₀ (z₁ + c t * z₀) r (2 * r)
    have hXb := hX t z₀ r hr hr1
    have hYb := hY t (z₁ + c t * z₀) (2 * r) (by linarith) (by linarith)
    have hXn : 0 ≤ labelMass π θ t (fun ω => |X ω - z₀| ≤ r) := sum_nonneg fun _ _ => hπ _
    have hYn : 0 ≤ labelMass π θ t (fun ω => |Y ω + c t * X ω - (z₁ + c t * z₀)| ≤ 2 * r) :=
      sum_nonneg fun _ _ => hπ _
    have hpow : (2 * r) ^ y = 2 ^ y * r ^ y := Real.mul_rpow (by norm_num) hr0.le
    have hxy : r ^ (x + y) = r ^ x * r ^ y := Real.rpow_add hr0 x y
    rcases hm.eq_or_lt with h0 | hmpos
    · -- empty label fiber
      have : labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r) ≤ m := by
        unfold labelMass
        exact sum_le_sum_of_subset_of_nonneg (by intro ω; simp; tauto) (fun _ _ _ => hπ _)
      rw [← h0] at this ⊢
      simpa using this
    · -- divide the product bound by the label mass
      have key : labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω + c t * X ω - (z₁ + c t * z₀)| ≤
          2 * r) * m ≤ K * (A * r ^ x * m) * (A * (2 * r) ^ y * m) := by
        refine hP.trans ?_
        have := mul_le_mul hXb hYb hYn (by positivity)
        calc K * labelMass π θ t (fun ω => |X ω - z₀| ≤ r) *
              labelMass π θ t (fun ω => |Y ω + c t * X ω - (z₁ + c t * z₀)| ≤ 2 * r)
            = K * (labelMass π θ t (fun ω => |X ω - z₀| ≤ r) *
              labelMass π θ t (fun ω => |Y ω + c t * X ω - (z₁ + c t * z₀)| ≤ 2 * r)) := by ring
          _ ≤ K * ((A * r ^ x * m) * (A * (2 * r) ^ y * m)) := mul_le_mul_of_nonneg_left this hK
          _ = _ := by ring
      have key' : labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω + c t * X ω - (z₁ + c t * z₀)| ≤
          2 * r) ≤ K * A ^ 2 * 2 ^ y * r ^ (x + y) * m := by
        rw [hxy, ← mul_le_mul_iff_left₀ hmpos]
        calc _ ≤ K * (A * r ^ x * m) * (A * (2 * r) ^ y * m) := key
          _ = K * A ^ 2 * 2 ^ y * (r ^ x * r ^ y) * m * m := by rw [hpow]; ring
      exact hsub.trans key'
  rw [hsplit]
  calc ∑ t ∈ T, labelMass π θ t (fun ω => |X ω - z₀| ≤ r ∧ |Y ω - z₁| ≤ r)
      ≤ ∑ t ∈ T, K * A ^ 2 * 2 ^ y * r ^ (x + y) * labelMass π θ t (fun _ => True) :=
        sum_le_sum hlabel
    _ = K * A ^ 2 * 2 ^ y * r ^ (x + y) * ∑ ω, π ω := by rw [← mul_sum, htotal]
    _ ≤ K * A ^ 2 * 2 ^ y * r ^ (x + y) * 1 :=
        mul_le_mul_of_nonneg_left hπ1 (by positivity)
    _ = _ := by ring

end Submission.Lib.BR3FiniteCore
