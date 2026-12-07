import Submission.Helpers

namespace Submission.Geometry

open Metric MeasureTheory Module Set

open scoped Classical ENNReal Function

/-!
This file contains the geometric estimates used after the number-field
construction.  The proof pattern in `card_le_of_bounded_separated` is the
parametric version of Mathlib's
`Besicovitch.card_le_of_separated`: put disjoint half-separation balls around
the points and compare their total Haar volume with one larger ball.
-/

section Packing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite set in a radius-`R` ball whose distinct points are
`ε`-separated has cardinal at most the corresponding volume ratio. -/
theorem card_le_of_bounded_separated
    (s : Finset E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ ‖x - y‖) :
    (s.card : ℝ) ≤ ((R + ε / 2) / (ε / 2)) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℝ := ε / 2
  let R' : ℝ := R + r
  have hr : 0 < r := by simp only [r]; positivity
  have hR' : 0 < R' := add_pos_of_nonneg_of_pos hR hr
  set A := ⋃ x ∈ s, ball (x : E) r with hA
  have hdisj : Set.Pairwise (s : Set E) (Disjoint on fun x ↦ ball (x : E) r) := by
    rintro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    calc
      r + r = ε := by simp [r]
      _ ≤ ‖x - y‖ := hsep x hx y hy hxy
  have hsubset : A ⊆ ball (0 : E) R' := by
    refine iUnion₂_subset fun x hx ↦ ?_
    apply ball_subset_ball'
    calc
      r + dist x 0 = r + ‖x‖ := by rw [dist_zero_right]
      _ ≤ r + R := add_le_add le_rfl (hs x hx)
      _ = R' := by simp [R', add_comm]
  have hmeasure :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (R' ^ finrank ℝ E) * μ (ball 0 1) := by
    calc
      (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset hdisj fun x _ ↦ measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hr, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) R') := measure_mono hsubset
      _ = ENNReal.ofReal (R' ^ finrank ℝ E) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ hR']
  have hcancel :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ finrank ℝ E) ≤
        ENNReal.ofReal (R' ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left
      (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).1 hmeasure
  have hreal : (s.card : ℝ) * r ^ finrank ℝ E ≤ R' ^ finrank ℝ E := by
    have h := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR'.le _) hcancel
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using h
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr _)).2 hreal

/-- The packing estimate in the precise product of complex planes used by the
Minkowski construction.  A denominator bound `D` gives separation `D⁻¹`;
the ambient real dimension is exactly `2 * f`. -/
theorem card_complex_pi_le_of_bounded_separated
    {f : ℕ} (s : Finset (Fin f → ℂ)) {R D : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → D⁻¹ ≤ ‖x - y‖) :
    (s.card : ℝ) ≤ (1 + 2 * R * D) ^ (2 * f) := by
  have h := card_le_of_bounded_separated s hR (inv_pos.mpr hD) hs hsep
  convert h using 1
  · congr 1
    · field_simp
      ring
    · rw [Module.finrank_pi_fintype]
      simp [mul_comm]

/-- Exponential form of the complex packing estimate.  The mild normalization
`1 ≤ 2RD` is exactly what is used in the natural-language proof to replace
`1 + 2RD` by `4RD`. -/
theorem card_complex_pi_le_exp
    {f : ℕ} (s : Finset (Fin f → ℂ)) {R D : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D) (hRD : 1 ≤ 2 * R * D)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → D⁻¹ ≤ ‖x - y‖) :
    0 < 2 * Real.log (4 * R * D) ∧
      (s.card : ℝ) ≤ Real.exp ((2 * Real.log (4 * R * D)) * f) := by
  have hC : 0 < 4 * R * D := by nlinarith
  have hC_one : 1 < 4 * R * D := by nlinarith
  constructor
  · exact mul_pos (by norm_num) (Real.log_pos hC_one)
  · calc
      (s.card : ℝ) ≤ (1 + 2 * R * D) ^ (2 * f) :=
        card_complex_pi_le_of_bounded_separated s hR hD hs hsep
      _ ≤ (4 * R * D) ^ (2 * f) := by
        gcongr
        nlinarith
      _ = Real.exp ((2 * Real.log (4 * R * D)) * f) := by
        calc
          (4 * R * D) ^ (2 * f) =
              (Real.exp (Real.log (4 * R * D))) ^ (2 * f) := by
            rw [Real.exp_log hC]
          _ = Real.exp ((2 * f) * Real.log (4 * R * D)) :=
            by simpa using (Real.exp_nat_mul (Real.log (4 * R * D)) (2 * f)).symm
          _ = Real.exp ((2 * Real.log (4 * R * D)) * f) := by
            congr 1
            ring

/-- A product lower bound over all complex coordinates forces a lower bound
in the product (sup) norm.  This is the formal geometric content of the
nonzero-integral-norm argument in equation (3.8). -/
theorem inv_le_norm_of_pow_le_prod_norm
    {f : ℕ} (hf : 0 < f) {D : ℝ} (hD : 0 < D) (z : Fin f → ℂ)
    (hprod : (D⁻¹) ^ f ≤ ∏ i, ‖z i‖) :
    D⁻¹ ≤ ‖z‖ := by
  have hprod_le : ∏ i, ‖z i‖ ≤ ‖z‖ ^ f := by
    calc
      ∏ i, ‖z i‖ ≤ ∏ _i : Fin f, ‖z‖ := by
        exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg (z i))
          (fun i _ ↦ norm_le_pi_norm z i)
      _ = ‖z‖ ^ f := by simp
  exact (pow_le_pow_iff_left₀ (inv_nonneg.mpr hD.le) (norm_nonneg z) hf.ne').mp
    (hprod.trans hprod_le)

/-- Packing bound stated directly with the product separation delivered by
the field norm. -/
theorem card_complex_pi_le_exp_of_pow_le_prod_norm
    {f : ℕ} (hf : 0 < f) (s : Finset (Fin f → ℂ)) {R D : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D) (hRD : 1 ≤ 2 * R * D)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hprod : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (D⁻¹) ^ f ≤ ∏ i, ‖x i - y i‖) :
    0 < 2 * Real.log (4 * R * D) ∧
      (s.card : ℝ) ≤ Real.exp ((2 * Real.log (4 * R * D)) * f) := by
  apply card_complex_pi_le_exp s hR hD hRD hs
  intro x hx y hy hxy
  apply inv_le_norm_of_pow_le_prod_norm hf hD (x - y)
  simpa only [Pi.sub_apply] using hprod x hx y hy hxy

end Packing

section Overlap

/-- A ball centred halfway between `0` and `-v` lies in the overlap of two
radius-`R` closed balls whose centres differ by a vector of norm at most one.
This elementary inclusion replaces the need for an explicit formula for the
area of two overlapping discs. -/
theorem ball_half_shift_subset_overlap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {v : E} (hv : ‖v‖ ≤ 1) :
    ball (-(1 / 2 : ℝ) • v) (R - 1 / 2) ⊆
      closedBall (0 : E) R ∩ {x | x + v ∈ closedBall (0 : E) R} := by
  intro x hx
  have hy : ‖x + (1 / 2 : ℝ) • v‖ < R - 1 / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hx
  have hhalf : ‖(1 / 2 : ℝ) • v‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    nlinarith
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x + (1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v‖ := by
        congr 1
        module
      _ ≤ ‖x + (1 / 2 : ℝ) • v‖ + ‖(1 / 2 : ℝ) • v‖ := norm_sub_le _ _
      _ ≤ R := by linarith
  · change x + v ∈ closedBall (0 : E) R
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x + v‖ = ‖(x + (1 / 2 : ℝ) • v) + (1 / 2 : ℝ) • v‖ := by
        congr 1
        module
      _ ≤ ‖x + (1 / 2 : ℝ) • v‖ + ‖(1 / 2 : ℝ) • v‖ := norm_add_le _ _
      _ ≤ R := by linarith

/-- Haar-volume lower bound for the overlap in
`ball_half_shift_subset_overlap`.  In real dimension `m`, its relative loss
against a radius-`R` ball is at most `(1 - 1/(2R))^m`. -/
theorem haar_overlap_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {R : ℝ} (hR : 1 / 2 < R) {v : E} (hv : ‖v‖ ≤ 1) :
    ENNReal.ofReal ((R - 1 / 2) ^ finrank ℝ E) *
        μ (ball (0 : E) 1) ≤
      μ
        (closedBall (0 : E) R ∩ {x | x + v ∈ closedBall (0 : E) R}) := by
  calc
    ENNReal.ofReal ((R - 1 / 2) ^ finrank ℝ E) *
        μ (ball (0 : E) 1) =
        μ (ball (-(1 / 2 : ℝ) • v) (R - 1 / 2)) := by
          symm
          exact μ.addHaar_ball_of_pos _ (sub_pos.mpr hR)
    _ ≤ _ := measure_mono (ball_half_shift_subset_overlap hv)

end Overlap

section Projection

/-- Directed pairs in `X` whose translation vector belongs to `U`. -/
noncomputable def translationWitnesses {V : Type*} [AddCommGroup V]
    (X U : Finset V) : Finset (X × X) :=
  Finset.univ.filter fun xy ↦ (xy.2 : V) - (xy.1 : V) ∈ U

@[simp]
theorem mem_translationWitnesses {V : Type*} [AddCommGroup V]
    (X U : Finset V) (xy : X × X) :
    xy ∈ translationWitnesses X U ↔ (xy.2 : V) - (xy.1 : V) ∈ U := by
  simp [translationWitnesses]

theorem card_translationWitnesses_le_sq {V : Type*} [AddCommGroup V]
    (X U : Finset V) :
    (translationWitnesses X U).card ≤ X.card ^ 2 := by
  calc
    (translationWitnesses X U).card ≤ (Finset.univ : Finset (X × X)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = X.card ^ 2 := by simp [pow_two]

/-- Translation witnesses have unit length in the first coordinate when all
allowed translation vectors do. -/
theorem translationWitnesses_firstCoordinate_unit
    {f : ℕ} (hf : 0 < f) (X U : Finset (Fin f → ℂ))
    (hU : ∀ u ∈ U, ‖u ⟨0, hf⟩‖ = 1) :
    ∀ xy ∈ translationWitnesses X U,
      dist ((xy.1 : Fin f → ℂ) ⟨0, hf⟩)
        ((xy.2 : Fin f → ℂ) ⟨0, hf⟩) = 1 := by
  intro xy hxy
  have hu := hU ((xy.2 : Fin f → ℂ) - (xy.1 : Fin f → ℂ))
    (mem_translationWitnesses X U xy |>.mp hxy)
  rw [dist_eq_norm]
  simpa only [Pi.sub_apply, norm_sub_rev] using hu

/-- The first coordinate embeds a finite Minkowski-space point set whenever
it is injective on that set. -/
private noncomputable def firstCoordinateEmbedding
    {f : ℕ} (hf : 0 < f) (X : Finset (Fin f → ℂ))
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x ⟨0, hf⟩ = y ⟨0, hf⟩ → x = y) : X ↪ ℂ where
  toFun x := x.1 ⟨0, hf⟩
  inj' x y h := Subtype.ext (hinj x x.property y y.property h)

private noncomputable def embeddingIntoMapUniv {X Y : Type*} [Fintype X]
    (e : X ↪ Y) : X ↪ ((Finset.univ : Finset X).map e) where
  toFun x := ⟨e x, Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  inj' _x _y h := e.injective (congr_arg Subtype.val h)

/-- Project a finite set in `ℂ^f` and a finset of directed witnesses to the
complex plane, preserving both cardinalities and unit distances. -/
theorem exists_projected_complex_witnesses
    {f : ℕ} (hf : 0 < f) (X : Finset (Fin f → ℂ)) (E : Finset (X × X))
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x ⟨0, hf⟩ = y ⟨0, hf⟩ → x = y)
    (hunit : ∀ xy ∈ E,
      dist ((xy.1 : Fin f → ℂ) ⟨0, hf⟩) ((xy.2 : Fin f → ℂ) ⟨0, hf⟩) = 1) :
    ∃ (P : Finset ℂ) (W : Finset (P × P)),
      P.card = X.card ∧ W.card = E.card ∧
      ∀ xy ∈ W, dist (xy.1 : ℂ) (xy.2 : ℂ) = 1 := by
  classical
  let e : X ↪ ℂ := firstCoordinateEmbedding hf X hinj
  let P : Finset ℂ := (Finset.univ : Finset X).map e
  let eP : X ↪ P := embeddingIntoMapUniv e
  let ePP : X × X ↪ P × P := Function.Embedding.prodMap eP eP
  let W : Finset (P × P) := E.map ePP
  refine ⟨P, W, ?_, Finset.card_map ePP, ?_⟩
  · simp [P]
  · intro xy hxy
    simp only [W, Finset.mem_map] at hxy
    obtain ⟨zw, hzw, rfl⟩ := hxy
    exact hunit zw hzw

end Projection

section Averaging

/-- Measure-explicit form of strict average selection. -/
theorem exists_pos_and_mul_lt_of_integral_mul_lt_measure
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (pointCount edgeCount : A → ℝ) (c : ℝ)
    (hpoint_int : Integrable pointCount μ)
    (hedge_int : Integrable edgeCount μ)
    (hpoint_nonneg : ∀ a, 0 ≤ pointCount a)
    (hzero : ∀ a, pointCount a = 0 → edgeCount a = 0)
    (havg : c * ∫ a, pointCount a ∂μ < ∫ a, edgeCount a ∂μ) :
    ∃ a, 0 < pointCount a ∧ c * pointCount a < edgeCount a := by
  by_contra! hbad
  have hpointwise : edgeCount ≤ fun a ↦ c * pointCount a := by
    intro a
    rcases (hpoint_nonneg a).eq_or_lt with ha | ha
    · simp [← ha, hzero a ha.symm]
    · exact hbad a ha
  have hintegral := integral_mono hedge_int (hpoint_int.const_mul c) hpointwise
  rw [integral_const_mul] at hintegral
  exact (not_le_of_gt havg) hintegral

/-- A strict average advantage yields one nonempty sample with the same
pointwise advantage.  In the application, `pointCount a = 0` forces
`edgeCount a = 0`, and the strict inequality comes from
`log ρ_R > -γ/2`. -/
theorem exists_pos_and_mul_lt_of_integral_mul_lt
    {A : Type*} [MeasureSpace A]
    (pointCount edgeCount : A → ℝ) (c : ℝ)
    (hpoint_int : Integrable pointCount)
    (hedge_int : Integrable edgeCount)
    (hpoint_nonneg : ∀ a, 0 ≤ pointCount a)
    (hzero : ∀ a, pointCount a = 0 → edgeCount a = 0)
    (havg : c * ∫ a, pointCount a < ∫ a, edgeCount a) :
    ∃ a, 0 < pointCount a ∧ c * pointCount a < edgeCount a := by
  exact exists_pos_and_mul_lt_of_integral_mul_lt_measure volume
    pointCount edgeCount c hpoint_int hedge_int hpoint_nonneg hzero havg

end Averaging

section AmplifierInterface

open LeanEval.Combinatorics

/-- End-to-end geometric amplifier interface with separation stated directly
in the product (sup) norm.  This is convenient when integrality is used by
contradiction to show that every nonzero lattice vector has norm at least
`D⁻¹`, without first recording a product-of-coordinates inequality. -/
theorem erdos_unit_distance_of_minkowski_separated_data
    {γ R D : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R) (hD : 0 < D)
    (hRD : 1 ≤ 2 * R * D)
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (X : Finset (Fin (d + 1) → ℂ)) (E : Finset (X × X)),
        N ≤ X.card ∧
        2 ≤ Real.exp (γ * (d + 1) / 4) ∧
        (∀ x ∈ X, ‖x‖ ≤ R) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → D⁻¹ ≤ ‖x - y‖) ∧
        (∀ x ∈ X, ∀ y ∈ X, x 0 = y 0 → x = y) ∧
        (X.card : ℝ) * Real.exp (γ * (d + 1) / 2) ≤ (E.card : ℝ) ∧
        ∀ xy ∈ E,
          dist ((xy.1 : Fin (d + 1) → ℂ) 0)
            ((xy.2 : Fin (d + 1) → ℂ) 0) = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDist P : ℝ) := by
  let B : ℝ := 2 * Real.log (4 * R * D)
  have hC_one : 1 < 4 * R * D := by nlinarith
  have hB : 0 < B := mul_pos (by norm_num) (Real.log_pos hC_one)
  apply Submission.Helpers.erdos_unit_distance_of_complex_witness_data hγ hB
  intro N
  obtain ⟨d, X, E, hN, habsorb, hbounded, hseparated, hinj, hEcard, hunit⟩ :=
    hdata (max N 1)
  obtain ⟨P, W, hPcard, hWcard, hWunit⟩ :=
    exists_projected_complex_witnesses (Nat.succ_pos d) X E hinj hunit
  have hpacking :=
    (card_complex_pi_le_exp X hR hD hRD hbounded hseparated).2
  refine ⟨d + 1, P, W, ?_, ?_, ?_, ?_, ?_, hWunit⟩
  · rw [hPcard]
    exact (le_max_left N 1).trans hN
  · rw [hPcard]
    exact Nat.zero_lt_one.trans_le ((le_max_right N 1).trans hN)
  · rw [hPcard]
    simpa [B, Nat.cast_add, Nat.cast_one] using hpacking
  · exact habsorb
  · simpa only [hPcard, hWcard] using hEcard

/-- End-to-end geometric amplifier interface.

The remaining datum is exactly what the arithmetic construction and the
random-coset averaging argument produce in Minkowski space: a bounded finite
set `X`, sufficiently many directed translations `E`, first-coordinate
injectivity/unit length, and the product separation coming from a nonzero
integral norm.  This theorem proves the original challenge from that datum.
-/
theorem erdos_unit_distance_of_minkowski_witness_data
    {γ R D : ℝ} (hγ : 0 < γ) (hR : 0 ≤ R) (hD : 0 < D)
    (hRD : 1 ≤ 2 * R * D)
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (X : Finset (Fin (d + 1) → ℂ)) (E : Finset (X × X)),
        N ≤ X.card ∧
        2 ≤ Real.exp (γ * (d + 1) / 4) ∧
        (∀ x ∈ X, ‖x‖ ≤ R) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
          (D⁻¹) ^ (d + 1) ≤ ∏ i, ‖x i - y i‖) ∧
        (∀ x ∈ X, ∀ y ∈ X, x 0 = y 0 → x = y) ∧
        (X.card : ℝ) * Real.exp (γ * (d + 1) / 2) ≤ (E.card : ℝ) ∧
        ∀ xy ∈ E,
          dist ((xy.1 : Fin (d + 1) → ℂ) 0)
            ((xy.2 : Fin (d + 1) → ℂ) 0) = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDist P : ℝ) := by
  let B : ℝ := 2 * Real.log (4 * R * D)
  have hC_one : 1 < 4 * R * D := by nlinarith
  have hB : 0 < B := mul_pos (by norm_num) (Real.log_pos hC_one)
  apply Submission.Helpers.erdos_unit_distance_of_complex_witness_data hγ hB
  intro N
  obtain ⟨d, X, E, hN, habsorb, hbounded, hseparated, hinj, hEcard, hunit⟩ :=
    hdata (max N 1)
  obtain ⟨P, W, hPcard, hWcard, hWunit⟩ :=
    exists_projected_complex_witnesses (Nat.succ_pos d) X E hinj hunit
  have hpacking :=
    (card_complex_pi_le_exp_of_pow_le_prod_norm (Nat.succ_pos d) X
      hR hD hRD hbounded hseparated).2
  refine ⟨d + 1, P, W, ?_, ?_, ?_, ?_, ?_, hWunit⟩
  · rw [hPcard]
    exact (le_max_left N 1).trans hN
  · rw [hPcard]
    exact Nat.zero_lt_one.trans_le ((le_max_right N 1).trans hN)
  · rw [hPcard]
    simpa [B, Nat.cast_add, Nat.cast_one] using hpacking
  · exact habsorb
  · simpa only [hPcard, hWcard] using hEcard

end AmplifierInterface

end Submission.Geometry
