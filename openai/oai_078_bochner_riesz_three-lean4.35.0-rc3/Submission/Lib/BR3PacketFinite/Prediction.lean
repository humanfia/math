import Submission.Lib.BR3PacketFinite.CoarseLabels

/-!
Fine velocity-bin prediction from perturbed normals, and the corresponding
finite-list entropy cost. The predictor can depend arbitrarily on every
displayed coarse label.
-/

open MeasureTheory ProbabilityTheory

namespace Submission.Lib.BR3PacketFinite

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Perturbing the normal moves a component by at most angle times residual
size; changing the measured point contributes its own distance. -/
theorem normal_component_error (n n' x y z : E) (hn' : ‖n'‖ ≤ 1) :
    |inner ℝ n (x - z) - inner ℝ n' (y - z)| ≤
      ‖n - n'‖ * ‖x - z‖ + ‖x - y‖ := by
  have hid : inner ℝ n (x - z) - inner ℝ n' (y - z) =
      inner ℝ (n - n') (x - z) + inner ℝ n' (x - y) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hid]
  calc
    _ ≤ |inner ℝ (n - n') (x - z)| + |inner ℝ n' (x - y)| := abs_add_le _ _
    _ ≤ ‖n - n'‖ * ‖x - z‖ + ‖n'‖ * ‖x - y‖ :=
      add_le_add (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (n - n') (x - z))
        (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) n' (x - y))
    _ ≤ ‖n - n'‖ * ‖x - z‖ + ‖x - y‖ := by
      have ht : ‖n'‖ * ‖x - y‖ ≤ ‖x - y‖ := by
        simpa using mul_le_mul_of_nonneg_right hn' (norm_nonneg (x - y))
      linarith

/-- Integer quantization of two nearby scalar observations has bounded error. -/
theorem floor_prediction_error {a b : ℝ} {N : ℕ} (hab : |a - b| ≤ (N : ℝ)) :
    |⌊a⌋ - ⌊b⌋| ≤ (N : ℤ) + 1 := by
  have hlo := (abs_le.mp hab).1
  have hhi := (abs_le.mp hab).2
  have hfa := Int.floor_le a
  have hfb := Int.floor_le b
  have hfa' := Int.lt_floor_add_one a
  have hfb' := Int.lt_floor_add_one b
  have hreal : |(⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)| ≤ (N : ℝ) + 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast hreal

theorem scaled_floor_prediction_error {a b s : ℝ} {N : ℕ} (hs : 0 < s)
    (hab : |a - b| ≤ (N : ℝ) * s) :
    |⌊a / s⌋ - ⌊b / s⌋| ≤ (N : ℤ) + 1 := by
  apply floor_prediction_error
  rw [← sub_div, abs_div, abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr hab

/-- The uncertainty-scale angle and residual bounds cancel exactly. A normal
within `Cn*e^h`, a residual of size `Cr*e^(u-h)` and a candidate within
`Cv*e^u` determine the fine `e^u` bin up to a fixed integer list. -/
theorem normal_bin_prediction {e h u Cn Cr Cv : ℝ} {N : ℕ}
    (he : 0 < e) (hCn : 0 ≤ Cn)
    (hbudget : Cn * Cr + Cv ≤ (N : ℝ))
    (n n' x y z : E) (hn' : ‖n'‖ ≤ 1)
    (hangle : ‖n - n'‖ ≤ Cn * e ^ h)
    (hresidual : ‖x - z‖ ≤ Cr * e ^ (u - h))
    (hcandidate : ‖x - y‖ ≤ Cv * e ^ u) :
    |⌊inner ℝ n (x - z) / e ^ u⌋ -
      ⌊inner ℝ n' (y - z) / e ^ u⌋| ≤ (N : ℤ) + 1 := by
  have hpow : e ^ h * e ^ (u - h) = e ^ u := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  apply scaled_floor_prediction_error (Real.rpow_pos_of_pos he u)
  calc
    _ ≤ ‖n - n'‖ * ‖x - z‖ + ‖x - y‖ := normal_component_error n n' x y z hn'
    _ ≤ (Cn * e ^ h) * (Cr * e ^ (u - h)) + Cv * e ^ u :=
      add_le_add (mul_le_mul hangle hresidual (norm_nonneg _)
        (mul_nonneg hCn (Real.rpow_pos_of_pos he h).le)) hcandidate
    _ = (Cn * Cr + Cv) * e ^ u := by
      calc
        _ = Cn * Cr * (e ^ h * e ^ (u - h)) + Cv * e ^ u := by ring
        _ = _ := by rw [hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_pos_of_pos he u).le

end Geometry

section PredictionSelection

open scoped Classical

/-- Averaging two conditionally independent observations can be replaced by
one deterministic prediction for every coarse label, including unused labels. -/
theorem exists_deterministic_prediction_of_pair_mass
    {P N : Type*} [Fintype P] [Fintype N] [Nonempty N]
    (weight : P → ℝ) (kernel : P → N → ℝ) (close : P → N → N → Prop)
    (hweight : ∀ p, 0 ≤ weight p) (hkernel : ∀ p n, 0 ≤ kernel p n)
    (hsum : ∀ p, ∑ n, kernel p n = 1) :
    ∃ predict : P → N,
      (∑ p, weight p * ∑ n, ∑ k,
        kernel p n * kernel p k * (if close p n k then 1 else 0)) ≤
      ∑ p, weight p * ∑ n, if close p n (predict p) then kernel p n else 0 := by
  let score (p : P) (k : N) := ∑ n, if close p n k then kernel p n else 0
  have hmax (p : P) : ∃ k : N, ∀ j, score p j ≤ score p k := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (score p) Finset.univ_nonempty
    exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩
  choose predict hpredict using hmax
  refine ⟨predict, Finset.sum_le_sum fun p _ => ?_⟩
  apply mul_le_mul_of_nonneg_left _ (hweight p)
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (hpredict p k) (hkernel p k)
  rw [← Finset.sum_mul, hsum p, one_mul] at h
  calc
    _ = ∑ k, kernel p k * score p k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hc : close p n k <;> simp [hc, mul_comm]
    _ ≤ _ := h

end PredictionSelection

namespace Information

variable {Ω S T U P : Type*}
  [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] [MeasurableSpace P]
  [Fintype Ω] [Fintype S] [Fintype T] [Fintype U] [Fintype P]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U]
  [MeasurableSingletonClass P] [Nonempty S]

open scoped Classical

/-- An integer predictor with an error of at most `N` leaves at most `2N+1`
possible fine labels, independently of how the predictor varies with the label. -/
theorem conditional_le_log_of_integer_prediction (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (index : S → ℤ) (hinj : Function.Injective index)
    (predict : T → ℤ) (N : ℕ)
    (herror : ∀ᵐ ω ∂μ, |index (X ω) - predict (Y ω)| ≤ (N : ℤ)) :
    conditional μ X Y ≤ Real.log (2 * N + 1 : ℕ) := by
  let list (y : T) := Finset.univ.filter (fun x : S => |index x - predict y| ≤ (N : ℤ))
  apply conditional_le_log_of_ae_lists μ X Y list (by omega)
  · filter_upwards [herror] with ω hω
    simpa only [list, Finset.mem_filter, Finset.mem_univ, true_and] using hω
  · intro y
    calc
      (list y).card = ((list y).image index).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.Icc (predict y - N) (predict y + N)).card := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        have hx' := (Finset.mem_filter.mp hx).2
        have hb := abs_le.mp hx'
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ = 2 * N + 1 := by rw [Int.card_Icc]; omega

/-- First list the possible old coarse labels, then use that label's own
normal and integer predictor. Their entropy costs add on the assembled law. -/
theorem conditional_prediction_cost (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (D : Ω → T) (Z : Ω → U) (P₀ : Ω → P)
    (index : S → ℤ) (hinj : Function.Injective index)
    (predict : P × T × U → ℤ) (N : ℕ) {η : ℝ}
    (hcoarse : conditional μ P₀ (fun ω => (D ω, Z ω)) ≤ η)
    (herror : ∀ᵐ ω ∂μ,
      |index (X ω) - predict (P₀ ω, D ω, Z ω)| ≤ (N : ℤ)) :
    conditional μ X (fun ω => (D ω, Z ω)) ≤ η + Real.log (2 * N + 1 : ℕ) := by
  have htri := conditional_triangle μ (X := X) (P := P₀)
    (Z := fun ω => (D ω, Z ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hpred := conditional_le_log_of_integer_prediction μ X
    (fun ω => (P₀ ω, D ω, Z ω)) index hinj predict N herror
  linarith

end Information

end Submission.Lib.BR3PacketFinite
