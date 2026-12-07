import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Basic

/-!
# The global Böttcher coordinate: potentials, angles, rays

From `BoettcherHyp c b`: `b : Ω ≃ {‖u‖ > 1}` biholomorphic, `b (f w) = conj (b w) ^ 2`,
`b w / w → 1`. We record the consequences used later, in terms of
`Bpt b ρ φ = b⁻¹ (exp (ρ + 2π i φ))` (potential `ρ > 0`, angle `φ` in turns).

Key facts: `f (Bpt ρ φ) = Bpt (2ρ) (-2φ)`, `-(Bpt ρ φ) = Bpt ρ (φ + 1/2)` (from
`b (-w) = - b w`, proved by continuity of `b (-w) / b w ∈ {±1}` on the connected set `Ω`
and its limit `-1` at `∞`).
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem source_eq (hB : BoettcherHyp c b) : b.source = (Kset c)ᶜ := by
  rw [hB.1]
  rfl

/-! ### Elementary consequences of `BoettcherHyp` -/

theorem Boettcher_mem_source (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    w ∈ b.source := by
  rw [source_eq hB]
  exact hw

theorem Boettcher_mem_target (hB : BoettcherHyp c b) {u : ℂ} (hu : 1 < ‖u‖) :
    u ∈ b.target := by
  rw [hB.2.1]
  exact hu

theorem Boettcher_one_lt_norm (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    1 < ‖b w‖ := by
  have := b.map_source (Boettcher_mem_source hB hw)
  rw [hB.2.1] at this
  exact this

theorem Boettcher_symm_not_mem_Kset (hB : BoettcherHyp c b) {u : ℂ} (hu : 1 < ‖u‖) :
    b.symm u ∉ Kset c := by
  have := b.map_target (Boettcher_mem_target hB hu)
  rw [source_eq hB] at this
  exact this

theorem Boettcher_b_symm (hB : BoettcherHyp c b) {u : ℂ} (hu : 1 < ‖u‖) : b (b.symm u) = u :=
  b.right_inv (Boettcher_mem_target hB hu)

theorem Boettcher_symm_b (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    b.symm (b w) = w :=
  b.left_inv (Boettcher_mem_source hB hw)

theorem Boettcher_ne_zero (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) : b w ≠ 0 := by
  intro h0
  have := Boettcher_one_lt_norm hB hw
  rw [h0, norm_zero] at this
  linarith

theorem Boettcher_continuousOn (hB : BoettcherHyp c b) : ContinuousOn b (Kset c)ᶜ := by
  rw [← source_eq hB]
  exact b.continuousOn

theorem Tantibar_not_mem_Kset {w : ℂ} (hw : w ∉ Kset c) : Tantibar c w ∉ Kset c := by
  rwa [tantibar_mem_Kset_iff]

theorem iterate_Tantibar_not_mem_Kset {w : ℂ} (hw : w ∉ Kset c) (n : ℕ) :
    (Tantibar c)^[n] w ∉ Kset c := by
  rwa [iterate_mem_Kset_iff]

theorem b_Tantibar (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    b (Tantibar c w) = conj (b w) ^ 2 :=
  hB.2.2.2.2.1 w (Boettcher_mem_source hB hw)

/-- `‖exp (ρ + 2π i φ)‖ = e ^ ρ`. -/
theorem norm_exp_Bpt_arg (ρ φ : ℝ) :
    ‖Complex.exp ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ))‖ = Real.exp ρ := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem one_lt_norm_exp_Bpt_arg {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    1 < ‖Complex.exp ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ))‖ := by
  rw [norm_exp_Bpt_arg]
  exact Real.one_lt_exp_iff.2 hρ

/-! ### Behaviour at infinity -/

theorem exists_norm_b_div_sub_one_lt (hB : BoettcherHyp c b) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ‖c‖ + 2 ≤ R₀ ∧ ∀ w : ℂ, R₀ ≤ ‖w‖ → ‖b w / w - 1‖ < ε := by
  have h := hB.2.2.2.2.2.eventually (Metric.ball_mem_nhds (1 : ℂ) hε)
  rw [Filter.hasBasis_cocompact.eventually_iff] at h
  obtain ⟨K, hK, hKs⟩ := h
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max r (‖c‖ + 2) + 1, by linarith [le_max_right r (‖c‖ + 2)], fun w hw => ?_⟩
  have hwK : w ∈ Kᶜ := fun hwK => by
    have := hr hwK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_max_left r (‖c‖ + 2)]
  have := hKs hwK
  rwa [dist_eq_norm] at this

theorem exists_norm_b_bounds (hB : BoettcherHyp c b) :
    ∃ R₀ : ℝ, ‖c‖ + 2 ≤ R₀ ∧
      ∀ w : ℂ, R₀ ≤ ‖w‖ → ‖w‖ / 2 ≤ ‖b w‖ ∧ ‖b w‖ ≤ 2 * ‖w‖ := by
  obtain ⟨R₀, hR₀, h⟩ := exists_norm_b_div_sub_one_lt hB (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨R₀, hR₀, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw
    linarith [norm_nonneg c]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 := h w hw
  have h2 := abs_norm_sub_norm_le (b w / w) 1
  rw [norm_one] at h2
  have h3 : ‖b w‖ = ‖b w / w‖ * ‖w‖ := by
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
  have h4 : |‖b w / w‖ - 1| < 1 / 2 := lt_of_le_of_lt h2 h1
  rw [abs_lt] at h4
  obtain ⟨h4l, h4r⟩ := h4
  rw [h3]
  constructor <;> nlinarith

/-- `b.symm` maps bounded subsets of the target to bounded sets (helper). -/
theorem exists_norm_symm_le (hB : BoettcherHyp c b) (A : ℝ) :
    ∃ M : ℝ, ∀ u : ℂ, 1 < ‖u‖ → ‖u‖ ≤ A → ‖b.symm u‖ ≤ M := by
  obtain ⟨R₀, -, hR₀⟩ := exists_norm_b_bounds hB
  refine ⟨max R₀ (2 * A), fun u hu hA => ?_⟩
  by_cases h : R₀ ≤ ‖b.symm u‖
  · have := (hR₀ _ h).1
    rw [Boettcher_b_symm hB hu] at this
    exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (le_of_lt (not_le.1 h))

/-- `‖b w‖ ≤ max (2 ‖w‖) A` on the escaping set: points of bounded norm have bounded
potential. Proved by induction on the time the orbit needs to leave a large disc. -/
theorem exists_norm_b_le_max (hB : BoettcherHyp c b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ w : ℂ, w ∉ Kset c → ‖b w‖ ≤ max (2 * ‖w‖) A := by
  obtain ⟨R₀, hR₀c, hR₀⟩ := exists_norm_b_bounds hB
  have hR₀2 : 2 ≤ R₀ := by linarith [norm_nonneg c]
  have hA1 : 1 ≤ 2 * (R₀ ^ 2 + ‖c‖) := by nlinarith [norm_nonneg c]
  refine ⟨2 * (R₀ ^ 2 + ‖c‖), hA1, ?_⟩
  have key : ∀ n : ℕ, ∀ w : ℂ, w ∉ Kset c → R₀ ≤ ‖(Tantibar c)^[n] w‖ →
      ‖b w‖ ≤ max (2 * ‖w‖) (2 * (R₀ ^ 2 + ‖c‖)) := by
    intro n
    induction n with
    | zero =>
      intro w hw hn
      exact le_max_of_le_left (hR₀ w hn).2
    | succ n ih =>
      intro w hw hn
      rw [Function.iterate_succ_apply] at hn
      have h1 := ih _ (Tantibar_not_mem_Kset hw) hn
      by_cases hw0 : R₀ ≤ ‖w‖
      · exact le_max_of_le_left (hR₀ w hw0).2
      · have hw0' : ‖w‖ < R₀ := lt_of_not_ge hw0
        have h2 : 2 * ‖Tantibar c w‖ ≤ 2 * (R₀ ^ 2 + ‖c‖) := by
          have := norm_Tantibar_le c w
          have : ‖w‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg w]
          linarith
        have h3 : ‖b (Tantibar c w)‖ ≤ 2 * (R₀ ^ 2 + ‖c‖) := h1.trans (max_le h2 le_rfl)
        rw [b_Tantibar hB hw, norm_pow, Complex.norm_conj] at h3
        have h4 := Boettcher_one_lt_norm hB hw
        refine le_max_of_le_right ?_
        nlinarith
  intro w hw
  have hex : ∃ n, R₀ ≤ ‖(Tantibar c)^[n] w‖ := by
    by_contra h'
    exact hw ⟨R₀, fun n => le_of_lt (not_le.1 fun hn => h' ⟨n, hn⟩)⟩
  obtain ⟨n, hn⟩ := hex
  exact key n w hw hn

/-! ### Iterates -/

theorem b_iterate_two (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    b ((Tantibar c)^[2] w) = (b w) ^ 4 := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    b_Tantibar hB (Tantibar_not_mem_Kset hw), b_Tantibar hB hw, map_pow, Complex.conj_conj,
    ← pow_mul]

theorem b_iterate_two_mul (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) (n : ℕ) :
    b ((Tantibar c)^[2 * n] w) = (b w) ^ (4 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply,
      b_iterate_two hB (iterate_Tantibar_not_mem_Kset hw _), ih, ← pow_mul, pow_succ]

theorem b_iterate_ten (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    b ((Tantibar c)^[10] w) = (b w) ^ 1024 := by
  have := b_iterate_two_mul hB hw 5
  norm_num at this
  exact this

theorem b_iterate_five (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    b ((Tantibar c)^[5] w) = (conj (b w)) ^ 32 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply',
    b_Tantibar hB (iterate_Tantibar_not_mem_Kset hw 4), show (4 : ℕ) = 2 * 2 from rfl,
    b_iterate_two_mul hB hw 2, map_pow, ← pow_mul]
  norm_num

/-! ### Symmetry -/

/-- The target `{1 < ‖u‖}` is connected (image of a half-plane under `exp`). -/
theorem isPreconnected_one_lt_norm : IsPreconnected {u : ℂ | 1 < ‖u‖} := by
  have : {u : ℂ | 1 < ‖u‖} = Complex.exp '' {ζ : ℂ | 0 < ζ.re} := by
    ext u
    constructor
    · intro hu
      have hu' : 1 < ‖u‖ := hu
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, norm_zero] at hu'
        linarith
      refine ⟨Complex.log u, ?_, Complex.exp_log hu0⟩
      show 0 < (Complex.log u).re
      rw [Complex.log_re]
      exact Real.log_pos hu'
    · rintro ⟨ζ, hζ, rfl⟩
      show 1 < ‖Complex.exp ζ‖
      rw [Complex.norm_exp]
      exact Real.one_lt_exp_iff.2 hζ
  rw [this]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- The escaping set is connected. -/
theorem isPreconnected_compl_Kset (hB : BoettcherHyp c b) : IsPreconnected (Kset c)ᶜ := by
  rw [← source_eq hB, ← b.symm_image_target_eq_source]
  have h := b.continuousOn_symm
  rw [hB.2.1] at h ⊢
  exact isPreconnected_one_lt_norm.image _ h

theorem b_neg (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) : b (-w) = -b w := by
  -- the squares agree
  have hsq : ∀ v : ℂ, v ∉ Kset c → b (-v) ^ 2 = b v ^ 2 := by
    intro v hv
    have hnv : -v ∉ Kset c := by rwa [neg_mem_Kset_iff]
    have h := b_Tantibar hB hnv
    rw [Tantibar_neg, b_Tantibar hB hv] at h
    have := congrArg conj h
    simp only [map_pow, Complex.conj_conj] at this
    exact this.symm
  -- the quotient `b (-v) / b v` takes values in `{1, -1}`
  have hcont : ContinuousOn (fun v => b (-v) / b v) (Kset c)ᶜ := by
    have hb := Boettcher_continuousOn hB
    refine ContinuousOn.div ?_ hb fun v hv => Boettcher_ne_zero hB hv
    refine hb.comp continuous_neg.continuousOn fun v hv => ?_
    show -v ∉ Kset c
    rw [neg_mem_Kset_iff]
    exact hv
  have hmaps : MapsTo (fun v => b (-v) / b v) (Kset c)ᶜ {1, -1} := by
    intro v hv
    have h1 : (b (-v) / b v) ^ 2 = 1 := by
      rw [div_pow, hsq v hv]
      exact div_self (pow_ne_zero 2 (Boettcher_ne_zero hB hv))
    rcases sq_eq_one_iff.1 h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  -- near infinity the quotient is `-1`
  obtain ⟨R₀, hR₀, hR₀'⟩ := exists_norm_b_div_sub_one_lt hB (by norm_num : (0 : ℝ) < 1 / 2)
  have hR₀pos : 0 ≤ R₀ := by linarith [norm_nonneg c]
  have hw₀ : ‖(R₀ : ℂ)‖ = R₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR₀pos]
  have hw₀Ω : (R₀ : ℂ) ∉ Kset c := not_mem_Kset_of_norm_ge (by rw [hw₀]; exact hR₀)
  have hval : b (-(R₀ : ℂ)) / b (R₀ : ℂ) = -1 := by
    rcases hmaps hw₀Ω with h1 | h1
    · exfalso
      have h1' : b (-(R₀ : ℂ)) / b (R₀ : ℂ) = 1 := h1
      have e1 := hR₀' (R₀ : ℂ) (le_of_eq hw₀.symm)
      have e2 := hR₀' (-(R₀ : ℂ)) (by rw [norm_neg, hw₀])
      have hb : b (-(R₀ : ℂ)) = b (R₀ : ℂ) :=
        (div_eq_one_iff_eq (Boettcher_ne_zero hB hw₀Ω)).1 h1'
      rw [hb, div_neg] at e2
      have e3 : ‖(-(b (R₀ : ℂ) / (R₀ : ℂ)) - 1) + (b (R₀ : ℂ) / (R₀ : ℂ) - 1)‖ < 1 := by
        calc _ ≤ ‖-(b (R₀ : ℂ) / (R₀ : ℂ)) - 1‖ + ‖b (R₀ : ℂ) / (R₀ : ℂ) - 1‖ :=
              norm_add_le _ _
          _ < 1 := by linarith
      have e4 : (-(b (R₀ : ℂ) / (R₀ : ℂ)) - 1) + (b (R₀ : ℂ) / (R₀ : ℂ) - 1) = (-2 : ℂ) := by
        ring
      rw [e4] at e3
      norm_num at e3
    · exact h1
  have hconst : b (-w) / b w = b (-(R₀ : ℂ)) / b (R₀ : ℂ) :=
    (isPreconnected_compl_Kset hB).constant_of_mapsTo
      (Set.toFinite _).isDiscrete hcont hmaps hw hw₀Ω
  rw [hval, div_eq_iff (Boettcher_ne_zero hB hw)] at hconst
  rw [hconst]
  ring

/-! ### Potentials and angles -/

theorem Bpt_not_mem_Kset (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    Bpt b ρ φ ∉ Kset c :=
  Boettcher_symm_not_mem_Kset hB (one_lt_norm_exp_Bpt_arg hρ φ)

theorem b_Bpt (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    b (Bpt b ρ φ) = Complex.exp ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)) :=
  Boettcher_b_symm hB (one_lt_norm_exp_Bpt_arg hρ φ)

theorem Bpt_add_int (ρ φ : ℝ) (n : ℤ) : Bpt b ρ (φ + n) = Bpt b ρ φ := by
  unfold Bpt
  congr 1
  rw [show (ρ : ℂ) + 2 * (Real.pi : ℂ) * I * ((φ + n : ℝ) : ℂ) =
      ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)) + (n : ℂ) * (2 * (Real.pi : ℂ) * I) by
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem tantibar_Bpt (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    Tantibar c (Bpt b ρ φ) = Bpt b (2 * ρ) (-2 * φ) := by
  have hw := Bpt_not_mem_Kset hB hρ φ
  rw [← Boettcher_symm_b hB (Tantibar_not_mem_Kset hw), b_Tantibar hB hw, b_Bpt hB hρ]
  unfold Bpt
  congr 1
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem neg_Bpt (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    -Bpt b ρ φ = Bpt b ρ (φ + 1 / 2) := by
  have hw := Bpt_not_mem_Kset hB hρ φ
  have hnw : -Bpt b ρ φ ∉ Kset c := by rwa [neg_mem_Kset_iff]
  rw [← Boettcher_symm_b hB hnw, b_neg hB hw, b_Bpt hB hρ]
  unfold Bpt
  congr 1
  rw [show (ρ : ℂ) + 2 * (Real.pi : ℂ) * I * ((φ + 1 / 2 : ℝ) : ℂ) =
      ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)) + (Real.pi : ℂ) * I by
    push_cast
    ring]
  rw [Complex.exp_add ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)) ((Real.pi : ℂ) * I),
    Complex.exp_pi_mul_I]
  ring

theorem continuousOn_Bpt (hB : BoettcherHyp c b) :
    ContinuousOn (fun q : ℝ × ℝ => Bpt b q.1 q.2) {q : ℝ × ℝ | 0 < q.1} := by
  have hexp : Continuous (fun q : ℝ × ℝ =>
      Complex.exp ((q.1 : ℂ) + 2 * (Real.pi : ℂ) * I * (q.2 : ℂ))) := by
    fun_prop
  refine b.continuousOn_symm.comp hexp.continuousOn ?_
  intro q hq
  exact Boettcher_mem_target hB (one_lt_norm_exp_Bpt_arg hq q.2)

/-- Every escaping point has a potential and an angle. -/
theorem exists_Bpt_eq (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ φ : ℝ, w = Bpt b ρ φ := by
  have hu := Boettcher_one_lt_norm hB hw
  have hu0 := Boettcher_ne_zero hB hw
  refine ⟨Real.log ‖b w‖, Real.log_pos hu, Complex.arg (b w) / (2 * Real.pi), ?_⟩
  unfold Bpt
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : 2 * (Real.pi : ℂ) * I * ((Complex.arg (b w) / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg (b w) : ℂ) * I := by
    push_cast
    field_simp
  have : ((Real.log ‖b w‖ : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * I *
      ((Complex.arg (b w) / (2 * Real.pi) : ℝ) : ℂ) = Complex.log (b w) := by
    rw [e]
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [this, Complex.exp_log hu0, Boettcher_symm_b hB hw]

theorem Bpt_inj (hB : BoettcherHyp c b) {ρ ρ' φ φ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : Bpt b ρ φ = Bpt b ρ' φ') : ρ = ρ' ∧ ∃ n : ℤ, φ' = φ + n := by
  have h2 := congrArg b h
  rw [b_Bpt hB hρ, b_Bpt hB hρ'] at h2
  have hρeq : ρ = ρ' := by
    have := congrArg norm h2
    rw [norm_exp_Bpt_arg, norm_exp_Bpt_arg] at this
    exact Real.exp_injective this
  refine ⟨hρeq, ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hπ
  push_cast
  linear_combination -this

/-- Points of bounded potential are bounded. -/
theorem norm_Bpt_le (hB : BoettcherHyp c b) (ρ₀ : ℝ) :
    ∃ M : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ‖Bpt b ρ φ‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_symm_le hB (Real.exp ρ₀)
  refine ⟨M, fun ρ φ hρ hρ₀ => hM _ (one_lt_norm_exp_Bpt_arg hρ φ) ?_⟩
  rw [norm_exp_Bpt_arg]
  exact Real.exp_le_exp.2 hρ₀

/-- Points of large potential are large. -/
theorem norm_Bpt_ge (hB : BoettcherHyp c b) (M : ℝ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ φ : ℝ, ρ₁ ≤ ρ → M < ‖Bpt b ρ φ‖ := by
  obtain ⟨A, hA1, hA⟩ := exists_norm_b_le_max hB
  set T : ℝ := max (2 * M) A + 1 with hT
  have hTpos : 0 < T := by
    have := le_max_right (2 * M) A
    linarith
  refine ⟨max (Real.log T) 1, lt_max_of_lt_right one_pos, fun ρ φ hρ => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (lt_max_of_lt_right one_pos) hρ
  have h1 := hA _ (Bpt_not_mem_Kset hB hρ0 φ)
  rw [b_Bpt hB hρ0, norm_exp_Bpt_arg] at h1
  have h2 : T ≤ Real.exp ρ := by
    calc T = Real.exp (Real.log T) := (Real.exp_log hTpos).symm
      _ ≤ Real.exp ρ := Real.exp_le_exp.2 (le_trans (le_max_left _ _) hρ)
  have h3 := le_trans h2 h1
  rcases le_max_iff.1 h3 with h4 | h4
  · have := le_max_left (2 * M) A
    linarith
  · have := le_max_right (2 * M) A
    linarith

/-- `b.symm` is holomorphic on the target. -/
theorem differentiableOn_symm (hB : BoettcherHyp c b) :
    DifferentiableOn ℂ (fun u => b.symm u) {u : ℂ | 1 < ‖u‖} := by
  rw [← hB.2.1]
  exact hB.2.2.2.1.differentiableOn

/-- `b.symm` maps bounded subsets of the target to bounded sets. -/
theorem norm_symm_le (hB : BoettcherHyp c b) (A : ℝ) :
    ∃ M : ℝ, ∀ u : ℂ, 1 < ‖u‖ → ‖u‖ ≤ A → ‖b.symm u‖ ≤ M :=
  exists_norm_symm_le hB A

theorem symm_not_mem_Kset (hB : BoettcherHyp c b) {u : ℂ} (hu : 1 < ‖u‖) :
    b.symm u ∉ Kset c :=
  Boettcher_symm_not_mem_Kset hB hu

theorem b_symm_apply (hB : BoettcherHyp c b) {u : ℂ} (hu : 1 < ‖u‖) : b (b.symm u) = u :=
  Boettcher_b_symm hB hu

theorem symm_b_apply (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) : b.symm (b w) = w :=
  Boettcher_symm_b hB hw

theorem one_lt_norm_b (hB : BoettcherHyp c b) {w : ℂ} (hw : w ∉ Kset c) : 1 < ‖b w‖ :=
  Boettcher_one_lt_norm hB hw

/-! ### Rays -/

/-- The image of a landing ray under `f` lands at the image point. -/
theorem rayLands_tantibar (hB : BoettcherHyp c b) {φ : ℝ} {p : ℂ} (h : RayLands b φ p) :
    RayLands b (-2 * φ) (Tantibar c p) := by
  unfold RayLands at h ⊢
  have h2 : Tendsto (fun ρ : ℝ => ρ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have : Tendsto (fun ρ : ℝ => ρ / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact Set.mem_Ioi.2 (half_pos (Set.mem_Ioi.1 hρ))
  have h3 := ((Tantibar_continuous c).tendsto p).comp (h.comp h2)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : 0 < ρ := hρ
  simp only [Function.comp]
  rw [tantibar_Bpt hB (half_pos hρ')]
  congr 1
  ring

theorem rayLands_neg (hB : BoettcherHyp c b) {φ : ℝ} {p : ℂ} (h : RayLands b φ p) :
    RayLands b (φ + 1 / 2) (-p) := by
  unfold RayLands at h ⊢
  refine h.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact neg_Bpt hB hρ φ

theorem rayLands_add_int {φ : ℝ} {p : ℂ} (h : RayLands b φ p) (n : ℤ) :
    RayLands b (φ + n) p := by
  unfold RayLands at h ⊢
  exact h.congr fun ρ => (Bpt_add_int ρ φ n).symm

/-- A ray lands at no more than one point. -/
theorem rayLands_unique {φ : ℝ} {p q : ℂ} (hp : RayLands b φ p) (hq : RayLands b φ q) :
    p = q :=
  tendsto_nhds_unique hp hq

/-- Landing points of rays are in the filled Julia set and not in its interior. -/
theorem rayLands_mem_Kset (hB : BoettcherHyp c b) {φ : ℝ} {p : ℂ} (h : RayLands b φ p) :
    p ∈ Kset c := by
  by_contra hp
  have hcont : ContinuousAt b p := b.continuousAt (Boettcher_mem_source hB hp)
  have h1 : Tendsto (fun ρ => ‖b (Bpt b ρ φ)‖) (𝓝[>] 0) (𝓝 ‖b p‖) :=
    (hcont.tendsto.comp h).norm
  have h2 : Tendsto (fun ρ => ‖b (Bpt b ρ φ)‖) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun ρ : ℝ => Real.exp ρ) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Real.exp_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [b_Bpt hB hρ, norm_exp_Bpt_arg]
  have h3 := tendsto_nhds_unique h1 h2
  have h4 := Boettcher_one_lt_norm hB hp
  linarith

theorem rayLands_not_mem_interior (hB : BoettcherHyp c b) {φ : ℝ} {p : ℂ}
    (h : RayLands b φ p) : p ∉ interior (Kset c) := by
  intro hp
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Bpt b ρ φ ∈ interior (Kset c) :=
    h (isOpen_interior.mem_nhds hp)
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Bpt b ρ φ ∉ Kset c := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact Bpt_not_mem_Kset hB hρ φ
  obtain ⟨ρ, h1ρ, h2ρ⟩ := (h1.and h2).exists
  exact h2ρ (interior_subset h1ρ)

end Submission.Obl.root_essential_loop_component_classification
