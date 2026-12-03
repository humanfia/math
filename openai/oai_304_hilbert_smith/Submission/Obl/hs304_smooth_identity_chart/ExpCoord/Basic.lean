import Mathlib

/-!
# Exponential coordinates: the chart at `1` and the local group law

`LocalExp L G` is `ExpCoordinates` on a general normed space `L`, with the radius normalised
to `r ≤ 1` and the constant to `1 ≤ C`. We build the chart `E.chart` (the exponential on the
ball of radius `r`, a local homeomorphism onto an open neighbourhood of `1`), its inverse
`E.log`, and the local group law `E.mu X Y = log (exp X * exp Y)` with its `C^{1,1}` estimate.
-/

open Filter Topology Metric Set

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

/-- Exponential coordinates on a normed space `L`, with normalised constants. -/
structure LocalExp (L G : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G]
    [TopologicalSpace G] where
  exp : L → G
  continuous_exp : Continuous exp
  exp_add_smul : ∀ (X : L) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  exists_eq_exp_smul : ∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) →
    ∃ X, ∀ t, φ t = exp (t • X)
  r : ℝ
  r_pos : 0 < r
  r_le_one : r ≤ 1
  injOn : Set.InjOn exp (ball 0 r)
  image_mem_nhds : ∀ ε > 0, exp '' ball 0 ε ∈ 𝓝 (1 : G)
  trotter : ∀ X Y : L,
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • X) * exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (exp (X + Y)))
  C : ℝ
  one_le_C : 1 ≤ C
  c11 : ∀ X Y : L, ‖X‖ < r → ‖Y‖ < r →
    ∃ Z, exp X * exp Y = exp Z ∧ ‖Z - X - Y‖ ≤ C * ‖X‖ * ‖Y‖

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]
variable (E : LocalExp L G)

lemma C_pos : 0 < E.C := lt_of_lt_of_le one_pos E.one_le_C

lemma exp_zero : E.exp 0 = 1 := by
  have h := E.exp_add_smul 0 0 0
  simp only [add_zero, smul_zero] at h
  exact (mul_eq_left.mp h.symm)

lemma exp_add_smul' (X : L) (s t : ℝ) : E.exp (s • X + t • X) = E.exp (s • X) * E.exp (t • X) := by
  rw [← add_smul, E.exp_add_smul]

lemma exp_neg (X : L) : E.exp (-X) = (E.exp X)⁻¹ := by
  have h := E.exp_add_smul X 1 (-1)
  simp only [add_neg_cancel, zero_smul, one_smul, neg_smul, exp_zero] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

lemma exp_nsmul (X : L) (n : ℕ) : E.exp ((n : ℝ) • X) = E.exp X ^ n := by
  induction n with
  | zero => simp [E.exp_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, Nat.cast_succ, E.exp_add_smul, one_smul]

lemma exp_smul_comm (X : L) (s t : ℝ) :
    E.exp (s • X) * E.exp (t • X) = E.exp (t • X) * E.exp (s • X) := by
  rw [← E.exp_add_smul, ← E.exp_add_smul, add_comm]

section Chart

variable [IsTopologicalGroup G]

/-- The exponential maps every open subset of the ball of radius `r` onto an open set. -/
lemma isOpen_image_of_subset {U : Set L} (hU : IsOpen U) (hUr : U ⊆ ball 0 E.r) :
    IsOpen (E.exp '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X₀, hX₀, rfl⟩
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.mp hU X₀ hX₀
  have hX₀r : ‖X₀‖ < E.r := by simpa using hUr hX₀
  set ε' := min (ε / (1 + E.C * E.r)) E.r with hε'
  have hCr : 0 < 1 + E.C * E.r := by have := E.C_pos; have := E.r_pos; positivity
  have ε'pos : 0 < ε' := lt_min (div_pos εpos hCr) E.r_pos
  have hcont : Continuous fun g : G => (E.exp X₀)⁻¹ * g := continuous_const.mul continuous_id
  have hmem : E.exp '' ball 0 ε' ∈ 𝓝 ((E.exp X₀)⁻¹ * E.exp X₀) := by
    rw [inv_mul_cancel]; exact E.image_mem_nhds ε' ε'pos
  filter_upwards [hcont.continuousAt.preimage_mem_nhds hmem] with g hg
  obtain ⟨Y, hY, hYg⟩ := hg
  have hY' : ‖Y‖ < ε' := by simpa using hY
  obtain ⟨Z, hZ, hZest⟩ := E.c11 X₀ Y hX₀r (lt_of_lt_of_le hY' (min_le_right _ _))
  refine ⟨Z, hε ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have h1 : ‖Z - X₀‖ ≤ ‖Z - X₀ - Y‖ + ‖Y‖ := by
      calc ‖Z - X₀‖ = ‖(Z - X₀ - Y) + Y‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have h2 : E.C * ‖X₀‖ * ‖Y‖ ≤ E.C * E.r * ‖Y‖ := by
      have := E.C_pos
      gcongr
    have h3 : (1 + E.C * E.r) * ‖Y‖ < ε := by
      have := (lt_div_iff₀' hCr).mp (lt_of_lt_of_le hY' (min_le_left _ _))
      linarith
    nlinarith
  · rw [← hZ, hYg, mul_inv_cancel_left]

/-- The chart at `1`: the exponential on the ball of radius `r`. -/
noncomputable def chart : OpenPartialHomeomorph L G :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (E.injOn.toPartialEquiv E.exp (ball 0 E.r))
    E.continuous_exp.continuousOn
    (by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
      convert E.isOpen_image_of_subset (hW.inter isOpen_ball) inter_subset_right using 1
      ext g; constructor
      · rintro ⟨⟨X, hX⟩, hXW, rfl⟩; exact ⟨X, ⟨hXW, hX⟩, rfl⟩
      · rintro ⟨X, ⟨hXW, hX⟩, rfl⟩; exact ⟨⟨X, hX⟩, hXW, rfl⟩)
    isOpen_ball

lemma chart_source : E.chart.source = ball 0 E.r := rfl

lemma chart_target : E.chart.target = E.exp '' ball 0 E.r := rfl

lemma coe_chart : (E.chart : L → G) = E.exp := rfl

/-- The local logarithm, inverse of `exp` on the ball of radius `r`. -/
noncomputable def log : G → L := E.chart.symm

lemma log_exp {X : L} (hX : ‖X‖ < E.r) : E.log (E.exp X) = X := by
  have : X ∈ E.chart.source := by rw [chart_source, mem_ball, dist_zero_right]; exact hX
  simpa [log, coe_chart] using E.chart.left_inv this

lemma exp_log {g : G} (hg : g ∈ E.exp '' ball 0 E.r) : E.exp (E.log g) = g := by
  have : g ∈ E.chart.target := hg
  simpa [log, coe_chart] using E.chart.right_inv this

lemma norm_log_lt {g : G} (hg : g ∈ E.exp '' ball 0 E.r) : ‖E.log g‖ < E.r := by
  have : g ∈ E.chart.target := hg
  simpa [log, chart_source] using E.chart.map_target this

lemma isOpen_target : IsOpen (E.exp '' ball 0 E.r) := E.chart.open_target

lemma continuousOn_log : ContinuousOn E.log (E.exp '' ball 0 E.r) :=
  E.chart.continuousOn_symm

lemma one_mem_target : (1 : G) ∈ E.exp '' ball 0 E.r :=
  ⟨0, by simp [E.r_pos], E.exp_zero⟩

lemma log_one : E.log 1 = 0 := by
  have h := E.log_exp (X := 0) (by simp [E.r_pos])
  rwa [E.exp_zero] at h

/-- Two vectors of the ball of radius `r` with the same exponential are equal. -/
lemma eq_of_exp_eq {X Y : L} (hX : ‖X‖ < E.r) (hY : ‖Y‖ < E.r) (h : E.exp X = E.exp Y) :
    X = Y :=
  E.injOn (by simpa using hX) (by simpa using hY) h

/-- If `exp (t • V)` stays in `exp '' ball 0 (r / 2)` for `t ∈ [0, 1]`, then `‖V‖ < r / 2`. -/
lemma norm_lt_of_forall_exp_smul_mem {V : L}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, E.exp (t • V) ∈ E.exp '' ball 0 (E.r / 2)) :
    ‖V‖ < E.r / 2 := by
  by_contra hV
  rw [not_lt] at hV
  have hr2 : 0 < E.r / 2 := half_pos E.r_pos
  have hVpos : 0 < ‖V‖ := lt_of_lt_of_le hr2 hV
  set t := E.r / 2 / ‖V‖
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hVpos).mpr hV
  obtain ⟨W, hW, hWV⟩ := h t ⟨ht0, ht1⟩
  have hW' : ‖W‖ < E.r / 2 := by simpa using hW
  have htV : ‖t • V‖ = E.r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hVpos.ne']
  have := E.eq_of_exp_eq (lt_of_lt_of_le hW' (by linarith [E.r_pos]))
    (by rw [htV]; linarith [E.r_pos]) hWV
  rw [this, htV] at hW'
  exact lt_irrefl _ hW'

/-! ### The local group law -/

/-- The small radius: products of two elements of the `δ`-ball stay in the `3δ`-ball. -/
noncomputable def δ : ℝ := E.r / (4 * E.C)

lemma δ_pos : 0 < E.δ := div_pos E.r_pos (by linarith [E.one_le_C])

lemma C_mul_δ : E.C * E.δ = E.r / 4 := by
  rw [δ]; field_simp [E.C_pos.ne']

lemma C_mul_δ_le : E.C * E.δ ≤ 1 / 4 := by
  rw [C_mul_δ]; linarith [E.r_le_one]

lemma δ_le : E.δ ≤ E.r / 4 := by
  have h := E.C_mul_δ
  have h1 : E.δ ≤ E.C * E.δ := le_mul_of_one_le_left E.δ_pos.le E.one_le_C
  linarith

/-- The local group law in exponential coordinates. -/
noncomputable def mu (X Y : L) : L := E.log (E.exp X * E.exp Y)

lemma mu_eq {X Y Z : L} (hZ : ‖Z‖ < E.r) (h : E.exp X * E.exp Y = E.exp Z) : E.mu X Y = Z := by
  rw [mu, h, E.log_exp hZ]

/-- The `C^{1,1}` estimate for the local group law, on the `δ`-ball. -/
lemma mu_spec {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) :
    ‖E.mu X Y‖ < 3 * E.δ ∧ E.exp (E.mu X Y) = E.exp X * E.exp Y ∧
      ‖E.mu X Y - X - Y‖ ≤ E.C * ‖X‖ * ‖Y‖ := by
  have hδr := E.δ_le
  have hr := E.r_pos
  obtain ⟨Z, hZ, hZest⟩ := E.c11 X Y (by linarith) (by linarith)
  have hCXY : E.C * ‖X‖ * ‖Y‖ ≤ ‖Y‖ / 4 := by
    have h1 : E.C * ‖X‖ ≤ E.C * E.δ := by gcongr; exact E.C_pos.le
    have h2 := E.C_mul_δ_le
    calc E.C * ‖X‖ * ‖Y‖ ≤ (1 / 4) * ‖Y‖ := by gcongr; linarith
      _ = ‖Y‖ / 4 := by ring
  have hZn : ‖Z‖ < 3 * E.δ := by
    have : ‖Z‖ ≤ ‖Z - X - Y‖ + ‖X‖ + ‖Y‖ := by
      calc ‖Z‖ = ‖(Z - X - Y) + X + Y‖ := by abel_nf
        _ ≤ ‖(Z - X - Y) + X‖ + ‖Y‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    linarith [norm_nonneg Y]
  have hm : E.mu X Y = Z := E.mu_eq (by linarith) hZ
  rw [hm]
  exact ⟨hZn, hZ.symm, hZest⟩

lemma norm_mu_lt {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) : ‖E.mu X Y‖ < 3 * E.δ :=
  (E.mu_spec hX hY).1

lemma exp_mu {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) :
    E.exp (E.mu X Y) = E.exp X * E.exp Y :=
  (E.mu_spec hX hY).2.1

lemma norm_mu_sub_le {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) :
    ‖E.mu X Y - X - Y‖ ≤ E.C * ‖X‖ * ‖Y‖ :=
  (E.mu_spec hX hY).2.2

/-- The product estimate: a product of exponentials of vectors of small total length is the
exponential of a vector close to their sum. -/
lemma exists_prod_exp (cs : List L) (hcs : (cs.map (‖·‖)).sum < E.δ / 2) :
    ∃ P : L, (cs.map E.exp).prod = E.exp P ∧ ‖P‖ ≤ 2 * (cs.map (‖·‖)).sum ∧
      ‖P - cs.sum‖ ≤ 2 * E.C * (cs.map (‖·‖)).sum ^ 2 := by
  induction cs with
  | nil => exact ⟨0, by simp [E.exp_zero], by simp, by simp⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hcs ⊢
    set S := (cs.map (‖·‖)).sum with hS
    have hS0 : 0 ≤ S := List.sum_nonneg (by simp)
    have hc0 := norm_nonneg c
    obtain ⟨P, hP, hPn, hPest⟩ := ih (by linarith)
    have hδ := E.δ_pos
    have hPδ : ‖P‖ < E.δ := by linarith
    have hcδ : ‖c‖ < E.δ := by linarith
    refine ⟨E.mu c P, ?_, ?_, ?_⟩
    · rw [hP, E.exp_mu hcδ hPδ]
    · have h1 := E.norm_mu_sub_le hcδ hPδ
      have hCS : E.C * (‖c‖ + S) ≤ 1 / 8 := by
        have := E.C_mul_δ_le
        have : E.C * (‖c‖ + S) ≤ E.C * (E.δ / 2) := by gcongr; exact E.C_pos.le
        linarith
      have h2 : ‖E.mu c P‖ ≤ ‖E.mu c P - c - P‖ + ‖c‖ + ‖P‖ := by
        calc ‖E.mu c P‖ = ‖(E.mu c P - c - P) + c + P‖ := by abel_nf
          _ ≤ ‖(E.mu c P - c - P) + c‖ + ‖P‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      have h3 : E.C * ‖c‖ * ‖P‖ ≤ ‖c‖ := by
        have : E.C * ‖P‖ ≤ 1 := by
          have h4 : E.C * ‖P‖ ≤ E.C * (2 * S) := by gcongr; exact E.C_pos.le
          have h5 : E.C * S ≤ E.C * (‖c‖ + S) := by gcongr; exact E.C_pos.le; linarith
          linarith
        nlinarith
      linarith
    · have h1 := E.norm_mu_sub_le hcδ hPδ
      have h2 : ‖E.mu c P - (c + cs.sum)‖ ≤ ‖E.mu c P - c - P‖ + ‖P - cs.sum‖ := by
        calc ‖E.mu c P - (c + cs.sum)‖ = ‖(E.mu c P - c - P) + (P - cs.sum)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      have h3 : E.C * ‖c‖ * ‖P‖ ≤ E.C * ‖c‖ * (2 * S) := by
        gcongr; exact mul_nonneg E.C_pos.le hc0
      have hC := E.C_pos
      nlinarith [mul_nonneg hC.le (mul_nonneg hc0 hS0), mul_nonneg hC.le (mul_nonneg hc0 hc0)]

end Chart

end LocalExp

end Submission.Obl.hs304_smooth_identity_chart
