import Mathlib
import Submission.Obl.br3_reference_phase_root_fourier_frame.BoxFourier

/-
Adapted from session x0099, root branch x0099, commit 4e24291,
Submission/Obl/Root/WindowFrame.lean (developed in this LOT tree), renamed into this obligation's
namespace.
-/

/-!
# Local Fourier frames from squared partitions of unity

Let `χⱼ` be windows with `∑ⱼ |χⱼ|² = 1`, each supported in the box `cⱼ + s • box a` of side `s`,
and let `m` be a unimodular multiplier. The atoms
`atom j n (y) = (s^d)^{-1/2} χⱼ(y) m(y) exp (2πi n·(y - cⱼ)/s)`, `n ∈ ℤᵈ`,
form a Parseval frame of `L²(ℝᵈ)`: for `f, g ∈ L²`, with `coef j n f = ∫ conj (atom j n) f`,
`∑_{j,n} conj (coef j n g) coef j n f = ∫ conj g f` and `∑_{j,n} |coef j n f|² = ‖f‖₂²`.
This is the expansion behind the finite packet decomposition (Lemma 9.3 of the supplied paper);
there `m` is the phase factor `exp (-iλΦ(C_r, X_J, ·))`.
-/

open MeasureTheory Set
open scoped ComplexConjugate Real ENNReal

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.WindowFrame

open BoxFourier

variable {d : Type*} [Fintype d]

/-- The affine map `w ↦ c + s • w`. -/
def aff (c : d → ℝ) (s : ℝ) (w : d → ℝ) : d → ℝ := c + s • w

theorem integral_comp_aff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (d → ℝ) → E)
    (c : d → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ w, F (aff c s w) = ((s ^ Fintype.card d)⁻¹ : ℝ) • ∫ y, F y := by
  have h := Measure.integral_comp_smul (volume : Measure (d → ℝ)) (fun w => F (c + w)) s
  rw [Module.finrank_fintype_fun_eq_card, integral_add_left_eq_self (fun y => F y) c,
    abs_of_pos (by positivity)] at h
  exact h

theorem measurePreserving_aff (c : d → ℝ) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (aff c s) volume
      (ENNReal.ofReal ((s ^ Fintype.card d)⁻¹) • (volume : Measure (d → ℝ))) := by
  have hmeas : Measurable (aff c s) := measurable_const.add (measurable_const_smul s)
  refine ⟨hmeas, ?_⟩
  have h1 : aff c s = (fun y => c + y) ∘ (fun w => s • w) := rfl
  rw [h1, ← Measure.map_map (measurable_const_add c) (measurable_const_smul s),
    Measure.map_addHaar_smul _ hs.ne', Module.finrank_fintype_fun_eq_card,
    abs_of_pos (by positivity), Measure.map_smul,
    (measurePreserving_add_left (volume : Measure (d → ℝ)) c).map_eq]
  exact (measurable_const_add c).aemeasurable

theorem memLp_comp_aff {f : (d → ℝ) → ℂ} (hf : MemLp f 2 volume) (c : d → ℝ) {s : ℝ}
    (hs : 0 < s) : MemLp (fun w => f (aff c s w)) 2 volume :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (measurePreserving_aff c hs)

/-- The atoms of the local Fourier frame. -/
noncomputable def atom (χ m : (d → ℝ) → ℂ) (c : d → ℝ) (s : ℝ) (n : d → ℤ) (y : d → ℝ) : ℂ :=
  ((Real.sqrt (s ^ Fintype.card d))⁻¹ : ℝ) * χ y * m y * boxExp n (s⁻¹ • (y - c))

/-- Coefficients against the atoms. -/
noncomputable def coef (χ m : (d → ℝ) → ℂ) (c : d → ℝ) (s : ℝ) (n : d → ℤ) (f : (d → ℝ) → ℂ) : ℂ :=
  ∫ y, conj (atom χ m c s n y) * f y

/-- The rescaled windowed input on the unit box. -/
noncomputable def boxInput (χ m : (d → ℝ) → ℂ) (c : d → ℝ) (s : ℝ) (f : (d → ℝ) → ℂ)
    (w : d → ℝ) : ℂ :=
  conj (χ (aff c s w) * m (aff c s w)) * f (aff c s w)

omit [Fintype d] in
theorem aff_mem_iff {c : d → ℝ} {s : ℝ} (hs : 0 < s) (w : d → ℝ) :
    (s⁻¹ • (aff c s w - c)) = w := by
  simp [aff, smul_smul, inv_mul_cancel₀ hs.ne']

omit [Fintype d] in
theorem boxInput_eq_zero {χ m : (d → ℝ) → ℂ} {c a : d → ℝ} {s : ℝ}
    (hsupp : ∀ y, χ y ≠ 0 → s⁻¹ • (y - c) ∈ box a) (hs : 0 < s) (f : (d → ℝ) → ℂ) {w : d → ℝ}
    (hw : w ∉ box a) : boxInput χ m c s f w = 0 := by
  have : χ (aff c s w) = 0 := by
    by_contra h
    have := hsupp _ h
    rw [aff_mem_iff hs w] at this
    exact hw this
  simp [boxInput, this]

/-- The coefficients are box Fourier coefficients of the rescaled windowed input. -/
theorem coef_eq {χ m : (d → ℝ) → ℂ} {c a : d → ℝ} {s : ℝ}
    (hsupp : ∀ y, χ y ≠ 0 → s⁻¹ • (y - c) ∈ box a) (hs : 0 < s) (n : d → ℤ)
    (f : (d → ℝ) → ℂ) :
    coef χ m c s n f = (Real.sqrt (s ^ Fintype.card d) : ℂ) *
      ∫ w in box a, conj (boxExp n w) * boxInput χ m c s f w := by
  have hsd : 0 < s ^ Fintype.card d := by positivity
  have hsq : 0 < Real.sqrt (s ^ Fintype.card d) := Real.sqrt_pos.mpr hsd
  have hcv := integral_comp_aff (fun y => conj (atom χ m c s n y) * f y) c hs
  have hrw : (fun w => conj (atom χ m c s n (aff c s w)) * f (aff c s w)) =
      fun w => ((Real.sqrt (s ^ Fintype.card d))⁻¹ : ℂ) *
        (conj (boxExp n w) * boxInput χ m c s f w) := by
    ext w
    simp only [atom, boxInput, aff_mem_iff hs w, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp only [coef]
  rw [hrw, integral_const_mul] at hcv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
    rw [boxInput_eq_zero hsupp hs f hw, mul_zero])]
  have hsC : (Real.sqrt (s ^ Fintype.card d) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hsdC : ((s ^ Fintype.card d)⁻¹ : ℂ) ≠ 0 := by
    have : (s ^ Fintype.card d : ℂ) ≠ 0 := by exact_mod_cast hsd.ne'
    exact inv_ne_zero this
  rw [Complex.real_smul] at hcv
  push_cast at hcv
  have hsqsq : (Real.sqrt (s ^ Fintype.card d) : ℂ) * (Real.sqrt (s ^ Fintype.card d) : ℂ) =
      (s ^ Fintype.card d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsd.le]; push_cast; ring
  -- solve for the integral
  calc ∫ y, conj (atom χ m c s n y) * f y
      = (s : ℂ) ^ Fintype.card d * (((s : ℂ) ^ Fintype.card d)⁻¹ *
          ∫ y, conj (atom χ m c s n y) * f y) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hsd.ne'), one_mul]
    _ = (s : ℂ) ^ Fintype.card d * ((Real.sqrt (s ^ Fintype.card d) : ℂ)⁻¹ *
          ∫ w, conj (boxExp n w) * boxInput χ m c s f w) := by rw [← hcv]
    _ = (Real.sqrt (s ^ Fintype.card d) : ℂ) *
          ∫ w, conj (boxExp n w) * boxInput χ m c s f w := by
        rw [← hsqsq]; field_simp

omit [Fintype d] in
theorem norm_le_one_of_hasSum {ι : Type*} {χ : ι → (d → ℝ) → ℂ}
    (hpart : ∀ y, HasSum (fun j => ‖χ j y‖ ^ 2) 1) (j : ι) (y : d → ℝ) : ‖χ j y‖ ≤ 1 := by
  have h := (hpart y).summable.le_tsum j (fun k _ => by positivity)
  rw [(hpart y).tsum_eq] at h
  nlinarith [norm_nonneg (χ j y)]

theorem memLp_boxInput {χ m : (d → ℝ) → ℂ} (hχ : Measurable χ) (hm : Measurable m)
    (hχ1 : ∀ y, ‖χ y‖ ≤ 1) (hm1 : ∀ y, ‖m y‖ = 1) {c a : d → ℝ} {s : ℝ} (hs : 0 < s)
    {f : (d → ℝ) → ℂ} (hf : MemLp f 2 volume) :
    MemLp (boxInput χ m c s f) 2 (volume.restrict (box a)) := by
  have hf' := (memLp_comp_aff hf c hs).restrict (box a)
  have hb : AEStronglyMeasurable (fun w => conj (χ (aff c s w) * m (aff c s w)))
      (volume.restrict (box a)) := by
    have hmeas : Measurable (aff c s) := measurable_const.add (measurable_const_smul s)
    exact (Complex.continuous_conj.measurable.comp
      ((hχ.comp hmeas).mul (hm.comp hmeas))).aestronglyMeasurable
  refine MemLp.of_le_mul (c := (1 : ℝ)) hf' (hb.mul hf'.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w => ?_)
  simp only [boxInput, norm_mul, Complex.norm_conj, hm1, mul_one, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)


omit [Fintype d] in
theorem conj_boxInput_mul (χ m : (d → ℝ) → ℂ) (hm1 : ∀ y, ‖m y‖ = 1) (c : d → ℝ) (s : ℝ)
    (f g : (d → ℝ) → ℂ) (w : d → ℝ) :
    conj (boxInput χ m c s g w) * boxInput χ m c s f w =
      ((‖χ (aff c s w)‖ ^ 2 : ℝ) : ℂ) * (conj (g (aff c s w)) * f (aff c s w)) := by
  have hm : m (aff c s w) * conj (m (aff c s w)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hm1]; simp
  have hχ : χ (aff c s w) * conj (χ (aff c s w)) = ((‖χ (aff c s w)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [boxInput, map_mul, Complex.conj_conj]
  calc χ (aff c s w) * m (aff c s w) * conj (g (aff c s w)) *
        (conj (χ (aff c s w)) * conj (m (aff c s w)) * f (aff c s w))
      = (χ (aff c s w) * conj (χ (aff c s w))) * (m (aff c s w) * conj (m (aff c s w))) *
          (conj (g (aff c s w)) * f (aff c s w)) := by ring
    _ = _ := by rw [hχ, hm, mul_one]

omit [Fintype d] in
theorem norm_boxInput_sq (χ m : (d → ℝ) → ℂ) (hm1 : ∀ y, ‖m y‖ = 1) (c : d → ℝ) (s : ℝ)
    (f : (d → ℝ) → ℂ) (w : d → ℝ) :
    ‖boxInput χ m c s f w‖ ^ 2 = ‖χ (aff c s w)‖ ^ 2 * ‖f (aff c s w)‖ ^ 2 := by
  simp only [boxInput, norm_mul, Complex.norm_conj, hm1, mul_one, mul_pow]

/-- Parseval for one window. -/
theorem hasSum_window {χ m : (d → ℝ) → ℂ} (hχ : Measurable χ) (hm : Measurable m)
    (hχ1 : ∀ y, ‖χ y‖ ≤ 1) (hm1 : ∀ y, ‖m y‖ = 1) {c a : d → ℝ} {s : ℝ} (hs : 0 < s)
    (hsupp : ∀ y, χ y ≠ 0 → s⁻¹ • (y - c) ∈ box a) {f g : (d → ℝ) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    HasSum (fun n => conj (coef χ m c s n g) * coef χ m c s n f)
      (∫ y, ((‖χ y‖ ^ 2 : ℝ) : ℂ) * (conj (g y) * f y)) := by
  have hsd : 0 < s ^ Fintype.card d := by positivity
  have hbox := hasSum_box_parseval a (memLp_boxInput hχ hm hχ1 hm1 (a := a) (c := c) hs hf)
    (memLp_boxInput hχ hm hχ1 hm1 (a := a) (c := c) hs hg)
  have h := hbox.mul_left ((s ^ Fintype.card d : ℝ) : ℂ)
  have hterm : ∀ n, conj (coef χ m c s n g) * coef χ m c s n f =
      ((s ^ Fintype.card d : ℝ) : ℂ) * (conj (∫ w in box a, conj (boxExp n w) *
        boxInput χ m c s g w) * ∫ w in box a, conj (boxExp n w) * boxInput χ m c s f w) := by
    intro n
    rw [coef_eq hsupp hs, coef_eq hsupp hs, map_mul, Complex.conj_ofReal]
    have : ((Real.sqrt (s ^ Fintype.card d)) : ℂ) * (Real.sqrt (s ^ Fintype.card d) : ℂ) =
        ((s ^ Fintype.card d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsd.le]
    rw [← this]; ring
  simp_rw [← hterm] at h
  convert h using 1
  -- the value
  have hzero : ∀ w ∉ box a, conj (boxInput χ m c s g w) * boxInput χ m c s f w = 0 := by
    intro w hw
    rw [boxInput_eq_zero hsupp hs f hw, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp_rw [conj_boxInput_mul χ m hm1 c s f g]
  have hcv := integral_comp_aff
    (fun y => ((‖χ y‖ ^ 2 : ℝ) : ℂ) * (conj (g y) * f y)) c hs
  rw [hcv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsd.ne',
    Complex.ofReal_one, one_mul]

/-- Parseval for the norms of one window. -/
theorem hasSum_window_sq {χ m : (d → ℝ) → ℂ} (hχ : Measurable χ) (hm : Measurable m)
    (hχ1 : ∀ y, ‖χ y‖ ≤ 1) (hm1 : ∀ y, ‖m y‖ = 1) {c a : d → ℝ} {s : ℝ} (hs : 0 < s)
    (hsupp : ∀ y, χ y ≠ 0 → s⁻¹ • (y - c) ∈ box a) {f : (d → ℝ) → ℂ}
    (hf : MemLp f 2 volume) :
    HasSum (fun n => ‖coef χ m c s n f‖ ^ 2) (∫ y, ‖χ y‖ ^ 2 * ‖f y‖ ^ 2) := by
  have hsd : 0 < s ^ Fintype.card d := by positivity
  have hbox := hasSum_box_parseval_sq a (memLp_boxInput hχ hm hχ1 hm1 (a := a) (c := c) hs hf)
  have h := hbox.mul_left (s ^ Fintype.card d)
  have hterm : ∀ n, ‖coef χ m c s n f‖ ^ 2 = s ^ Fintype.card d *
      ‖∫ w in box a, conj (boxExp n w) * boxInput χ m c s f w‖ ^ 2 := by
    intro n
    rw [coef_eq hsupp hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hsd.le]
  simp_rw [← hterm] at h
  convert h using 1
  have hzero : ∀ w ∉ box a, ‖boxInput χ m c s f w‖ ^ 2 = 0 := by
    intro w hw
    rw [boxInput_eq_zero hsupp hs f hw, norm_zero]; ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp_rw [norm_boxInput_sq χ m hm1 c s f]
  have hcv := integral_comp_aff (fun y => ‖χ y‖ ^ 2 * ‖f y‖ ^ 2) c hs
  rw [hcv, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hsd.ne', one_mul]


section Frame

open Filter Topology

variable {ι : Type*} [Countable ι]

/-- Summing a squared partition of unity under the integral. -/
theorem hasSum_integral_partition {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {χ : ι → (d → ℝ) → ℂ} (hχ : ∀ j, Measurable (χ j))
    (hpart : ∀ y, HasSum (fun j => ‖χ j y‖ ^ 2) 1) {H : (d → ℝ) → G}
    (hH : Integrable H volume) :
    HasSum (fun j => ∫ y, ‖χ j y‖ ^ 2 • H y) (∫ y, H y) := by
  have hle : ∀ (S : Finset ι) y, ∑ j ∈ S, ‖χ j y‖ ^ 2 ≤ 1 := fun S y =>
    sum_le_hasSum S (fun j _ => by positivity) (hpart y)
  have hmeasχ : ∀ j, Measurable (fun y => ‖χ j y‖ ^ 2) := fun j =>
    (continuous_norm.measurable.comp (hχ j)).pow_const 2
  have hint : ∀ j, Integrable (fun y => ‖χ j y‖ ^ 2 • H y) volume := by
    intro j
    refine hH.norm.mono' ((hmeasχ j).aestronglyMeasurable.smul hH.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := norm_le_one_of_hasSum hpart j y
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg (χ j y)])
  show Tendsto (fun S : Finset ι => ∑ j ∈ S, ∫ y, ‖χ j y‖ ^ 2 • H y) atTop (𝓝 (∫ y, H y))
  have heq : (fun S : Finset ι => ∑ j ∈ S, ∫ y, ‖χ j y‖ ^ 2 • H y) =
      fun S => ∫ y, (∑ j ∈ S, ‖χ j y‖ ^ 2) • H y := by
    ext S
    rw [← integral_finsetSum S (fun j _ => hint j)]
    congr 1; ext y
    rw [Finset.sum_smul]
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖H y‖)
    (Filter.Eventually.of_forall fun S => ?_) (Filter.Eventually.of_forall fun S => ?_)
    hH.norm (Filter.Eventually.of_forall fun y => ?_)
  · exact (Finset.measurable_sum S fun j _ => hmeasχ j).aestronglyMeasurable.smul
      hH.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hle S y)
  · have h1 : Tendsto (fun S : Finset ι => ∑ j ∈ S, ‖χ j y‖ ^ 2) atTop (𝓝 1) := hpart y
    have h2 : Tendsto (fun S : Finset ι => (∑ j ∈ S, ‖χ j y‖ ^ 2) • H y) atTop
        (𝓝 ((1 : ℝ) • H y)) := h1.smul_const (H y)
    simpa using h2

/-- **Parseval for the norms of a local Fourier frame.** -/
theorem hasSum_frame_sq {χ : ι → (d → ℝ) → ℂ} {c : ι → d → ℝ} {m : (d → ℝ) → ℂ}
    (hχ : ∀ j, Measurable (χ j)) (hm : Measurable m) (hm1 : ∀ y, ‖m y‖ = 1)
    (hpart : ∀ y, HasSum (fun j => ‖χ j y‖ ^ 2) 1) {a : d → ℝ} {s : ℝ} (hs : 0 < s)
    (hsupp : ∀ j y, χ j y ≠ 0 → s⁻¹ • (y - c j) ∈ box a) {f : (d → ℝ) → ℂ}
    (hf : MemLp f 2 volume) :
    HasSum (fun p : ι × (d → ℤ) => ‖coef (χ p.1) m (c p.1) s p.2 f‖ ^ 2) (∫ y, ‖f y‖ ^ 2) := by
  have hfib : ∀ j, HasSum (fun n => ‖coef (χ j) m (c j) s n f‖ ^ 2)
      (∫ y, ‖χ j y‖ ^ 2 * ‖f y‖ ^ 2) := fun j =>
    hasSum_window_sq (hχ j) hm (norm_le_one_of_hasSum hpart j) hm1 hs (hsupp j) hf
  have hf2 : Integrable (fun y => ‖f y‖ ^ 2) volume := hf.integrable_norm_pow (by norm_num)
  have hsum : HasSum (fun j => ∫ y, ‖χ j y‖ ^ 2 * ‖f y‖ ^ 2) (∫ y, ‖f y‖ ^ 2) := by
    simpa only [smul_eq_mul] using hasSum_integral_partition hχ hpart hf2
  have hsumm : Summable (fun p : ι × (d → ℤ) => ‖coef (χ p.1) m (c p.1) s p.2 f‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun p => by positivity)]
    refine ⟨fun j => (hfib j).summable, ?_⟩
    simpa only [(hfib _).tsum_eq] using hsum.summable
  convert hsumm.hasSum using 1
  rw [hsumm.tsum_prod]
  simp only [(hfib _).tsum_eq]
  exact hsum.tsum_eq.symm

/-- **Parseval for pairings of a local Fourier frame.** -/
theorem hasSum_frame {χ : ι → (d → ℝ) → ℂ} {c : ι → d → ℝ} {m : (d → ℝ) → ℂ}
    (hχ : ∀ j, Measurable (χ j)) (hm : Measurable m) (hm1 : ∀ y, ‖m y‖ = 1)
    (hpart : ∀ y, HasSum (fun j => ‖χ j y‖ ^ 2) 1) {a : d → ℝ} {s : ℝ} (hs : 0 < s)
    (hsupp : ∀ j y, χ j y ≠ 0 → s⁻¹ • (y - c j) ∈ box a) {f g : (d → ℝ) → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    HasSum (fun p : ι × (d → ℤ) =>
        conj (coef (χ p.1) m (c p.1) s p.2 g) * coef (χ p.1) m (c p.1) s p.2 f)
      (∫ y, conj (g y) * f y) := by
  have hfib : ∀ j, HasSum (fun n => conj (coef (χ j) m (c j) s n g) * coef (χ j) m (c j) s n f)
      (∫ y, ((‖χ j y‖ ^ 2 : ℝ) : ℂ) * (conj (g y) * f y)) := fun j =>
    hasSum_window (hχ j) hm (norm_le_one_of_hasSum hpart j) hm1 hs (hsupp j) hf hg
  have hgf : Integrable (fun y => conj (g y) * f y) volume := by
    have hg' : MemLp (fun y => conj (g y)) 2 volume :=
      hg.of_le_mul (c := (1 : ℝ)) (Complex.continuous_conj.comp_aestronglyMeasurable
        hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by simp)
    exact hg'.integrable_mul hf
  have hsum : HasSum (fun j => ∫ y, ((‖χ j y‖ ^ 2 : ℝ) : ℂ) * (conj (g y) * f y))
      (∫ y, conj (g y) * f y) := by
    simpa only [Complex.real_smul] using hasSum_integral_partition hχ hpart hgf
  have hsg := hasSum_frame_sq hχ hm hm1 hpart hs hsupp hg
  have hsf := hasSum_frame_sq hχ hm hm1 hpart hs hsupp hf
  have hsumm : Summable (fun p : ι × (d → ℤ) =>
      conj (coef (χ p.1) m (c p.1) s p.2 g) * coef (χ p.1) m (c p.1) s p.2 f) := by
    refine Summable.of_norm_bounded (hsg.summable.add hsf.summable) fun p => ?_
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg (coef (χ p.1) m (c p.1) s p.2 g),
      norm_nonneg (coef (χ p.1) m (c p.1) s p.2 f),
      sq_nonneg (‖coef (χ p.1) m (c p.1) s p.2 g‖ - ‖coef (χ p.1) m (c p.1) s p.2 f‖)]
  convert hsumm.hasSum using 1
  rw [hsumm.tsum_prod]
  simp only [(hfib _).tsum_eq]
  exact hsum.tsum_eq.symm

end Frame

end Submission.Obl.br3_reference_phase_root_fourier_frame.WindowFrame
