import Submission.Obl.k4_profile_adapted_degree_reduction.EngineClasses
import Submission.Obl.k4_profile_adapted_degree_reduction.EngineSheets
import Submission.Obl.k4_profile_adapted_degree_reduction.EngineTests

/-!
# The broad engine, abstract form

`engine_main` chains the three stages of the steep-sheet engine.

* The source rows: a bound of the cleared rows at the discovery points spreads to the whole box
  by the class Remez bound (`em_box_rows`), with the supremum `Nsup` of the row masses there.
* Curved case (`η^(1/4) < Nsup`): stage II (`engine_classes_dichotomy`) gives one conic class
  (its flat branch is excluded at a near-maximal discovery point); stage III (`engine_sheets`)
  at that point, where the row error of the class is absorbed into the curvature `μ`; stage IV
  (`engine_tests`) gives the two tests.
* Flat case: stage III with the standard conic `w₀ w₂ = w₁²` (`em_stdM`, `em_stdP`); the
  hidden-linear graph tests of the two sheets suffice (`em_graph_tests`).

`em_engine_main_Nb` takes any bound `Nb` of the rows at the discovery points, paid for in the
smallness hypothesis; `engine_main` is its case `Nb = A`.

The steep form needs no bound of the rows themselves: its stage III is `engine_sheets_steep`,
whose smallness involves only `|a|` times the row error. `em_engine_main_steep_Na` takes a bound
`Na` of `|a|` times the rows on the box, `em_engine_main_K` the bound `K A²` with a smallness
hypothesis free of the rows, and `engine_main_steep` is its case `K = 1`. Finally `|a|` times
the rows is bounded through the discriminant (`8 a · clearedRow = 2 Δ D²Δ - (DΔ)²` with
`Δ = disc a b g`, and Markov: `em_rows_of_disc`), so that `engine_main_disc` has no row
hypothesis at all.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Set MeasureTheory

noncomputable section

theorem em_qform_smul (N : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (d : Fin 3 → ℝ) :
    qform N (fun i => c * d i) = c ^ 2 * qform N d := by
  unfold qform
  simp only [Fin.sum_univ_three]
  ring

def em_stdM : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1/4; 0, -1/2, 0; 1/4, 0, 0]

def em_t (i : Fin 7) : ℝ := ((i : ℕ) : ℝ) / 4 - 3 / 4

def em_stdP (i : Fin 7) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, em_t i, em_t i ^ 2]

theorem em_stdM_symm : em_stdM.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [em_stdM, Matrix.transpose_apply]

theorem em_stdM_qmass : qmass em_stdM = 1 := by
  unfold qmass em_stdM
  simp [Fin.sum_univ_three]
  norm_num

theorem em_stdM_det : em_stdM.det = 1 / 32 := by
  rw [Matrix.det_fin_three]
  simp [em_stdM]
  norm_num

theorem em_stdP_apply (i : Fin 7) (k : Fin 3) : (em_stdP i) k = ![1, em_t i, em_t i ^ 2] k := by
  simp [em_stdP]

theorem em_t_abs (i : Fin 7) : |em_t i| ≤ 3 / 4 := by
  have hi : ((i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show (i : ℕ) ≤ 6 by omega)
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [em_t, abs_le]
  constructor <;> linarith

theorem em_t_sep (i j : Fin 7) (hij : i ≠ j) : 1 / 4 ≤ |em_t i - em_t j| := by
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  have e : em_t i - em_t j = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / 4 := by
    unfold em_t; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith

theorem em_stdP_norm (i : Fin 7) : ‖em_stdP i‖ ≤ 2 := by
  have ht := em_t_abs i
  have ht2 : em_t i ^ 2 ≤ 1 := by
    have : |em_t i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (em_t i)]
    rwa [sq_abs] at this
  have ht4 : (em_t i ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (em_t i)]
  rw [EuclideanSpace.norm_eq]
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_three, em_stdP_apply, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith

theorem em_stdP_zero (i : Fin 7) : (em_stdP i) 0 = 1 := by
  rw [em_stdP_apply]; simp

theorem em_stdP_qform (i : Fin 7) : qform em_stdM (fun k => em_stdP i k) = 0 := by
  unfold qform
  simp only [Fin.sum_univ_three, em_stdP_apply, em_stdM]
  simp
  ring

theorem em_stdP_det (i j k : Fin 7) :
    Matrix.det (Matrix.of fun r t : Fin 3 => (![em_stdP i, em_stdP j, em_stdP k] r) t) =
      (em_t j - em_t i) * (em_t k - em_t i) * (em_t k - em_t j) := by
  rw [Matrix.det_fin_three]
  simp [em_stdP]
  ring

theorem em_stdP_det_abs (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    1 / 64 ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![em_stdP i, em_stdP j, em_stdP k] r) t)| := by
  rw [em_stdP_det, abs_mul, abs_mul]
  have h1 := em_t_sep j i (Ne.symm hij)
  have h2 := em_t_sep k i (Ne.symm hik)
  have h3 := em_t_sep k j (Ne.symm hjk)
  have := mul_le_mul (mul_le_mul h1 h2 (by norm_num) (abs_nonneg _)) h3 (by norm_num)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  linarith

/-- The Remez constant of the box-wide row bound. -/
def em_rmz (q : ℕ) (A : ℝ) : ℝ := (32 * (((2 * q + 2 : ℕ) : ℝ) + 1) * (A + 1)) ^ (3 * (2 * q + 2))

theorem em_rmz_one_le (q : ℕ) {A : ℝ} (hA : 0 ≤ A) : 1 ≤ em_rmz q A := by
  unfold em_rmz
  apply one_le_pow₀
  have : (1 : ℝ) ≤ ((2 * q + 2 : ℕ) : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (2 * q + 2); linarith
  nlinarith

/-- **Box-wide rows.** Source rows bounded by `Nsup` and a capped source give the bound
`48 em_rmz Nsup` for the cleared-row form on the whole box. -/
theorem em_box_rows (q : ℕ) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (hg : g.totalDegree ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
    (Z : Ω → Fin 3 → ℝ) (A Nsup : ℝ) (hA : 2 ≤ A) (hpos : μ S ≠ 0)
    (hcap : ∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E)
    (hbox : ∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1) (hN : 0 ≤ Nsup)
    (hsrc : ∀ ω ∈ S, ∀ e : Fin 3 → ℝ,
      |eval (Z ω) (clearedRow a b g e)| ≤ Nsup * (∑ i, |e i|) ^ 2) :
    ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
      |eval z (clearedRow a b g e)| ≤ 48 * em_rmz q A * Nsup * (∑ i, |e i|) ^ 2 := by
  obtain ⟨t, -, -, hR⟩ := exists_class_remez μ S hpos Z A (by linarith) hcap hbox
    ({()} : Finset Unit) (fun _ => ()) (fun _ _ => Finset.mem_singleton_self _)
    (2 * q + 2) 6 (fun _ i => clearedRow a b g (ec_sixDir i))
    (fun _ i => ec_totalDegree_clearedRow q a b g hb hg _) (4 * Nsup) (by positivity)
    (by
      intro ω hω i
      have h := hsrc ω hω (ec_sixDir i)
      have hl := ec_sixDir_l1 i
      have hl0 : 0 ≤ ∑ k, |ec_sixDir i k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      have hsq : (∑ k, |ec_sixDir i k|) ^ 2 ≤ 4 := by nlinarith
      calc _ ≤ Nsup * (∑ k, |ec_sixDir i k|) ^ 2 := h
        _ ≤ Nsup * 4 := mul_le_mul_of_nonneg_left hsq hN
        _ = 4 * Nsup := by ring)
  have hcard : ((({()} : Finset Unit).card : ℕ) : ℝ) = 1 := by simp
  intro z hz e
  have hK : ∀ i, |qform (ec_rowMat a b g z) (ec_sixDir i)| ≤ em_rmz q A * (4 * Nsup) := by
    intro i
    rw [← ec_eval_clearedRow]
    have h := hR i z hz
    rw [hcard, mul_one] at h
    simpa [em_rmz] using h
  have hq := ec_qmass_le_of_six _ (ec_rowMat_isSymm a b g z) _ hK
  rw [ec_eval_clearedRow]
  have hS0 : 0 ≤ (∑ i, |e i|) ^ 2 := sq_nonneg _
  calc _ ≤ qmass (ec_rowMat a b g z) * (∑ i, |e i|) ^ 2 := ec_abs_qform_le _ _
    _ ≤ 12 * (em_rmz q A * (4 * Nsup)) * (∑ i, |e i|) ^ 2 :=
        mul_le_mul_of_nonneg_right hq hS0
    _ = 48 * em_rmz q A * Nsup * (∑ i, |e i|) ^ 2 := by ring

/-- **Graph tests.** Two-sheet closeness on every window line gives the two hidden-linear graph
tests, with unit hidden derivative and zero curvature. -/
theorem em_graph_tests (a : ℝ) (b ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (hℓ : ℓ.totalDegree ≤ 1) (hφ : φ₂.totalDegree ≤ 2) (A Er : ℝ) (hA : 2 ≤ A)
    {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ tev : ι → ℝ)
    (hclose : ∀ l,
      let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
      let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
      let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
        eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
      (|a * F₁ (tev l)| ≤ |F₂ (tev l)| → ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ Er) ∧
      (|F₂ (tev l)| < |a * F₁ (tev l)| → a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ Er)) :
    ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
      ∀ l,
        let pt : ℝ → Fin 4 → ℝ := fun t =>
          Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
        ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
          (∀ t ∈ Icc (0 : ℝ) 1,
            |eval (pt t) T| ≤ Er ∧
            |eval (pt t) (pderiv (Fin.last 3) T)| ≤ 1 ∧
            |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ 1) ∧
          (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  have hsB : (shearB a b ℓ).totalDegree ≤ 1 := by
    unfold shearB
    refine (totalDegree_add _ _).trans (max_le hb ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact hℓ
  have hΦ₁ : (ℓ + φ₂).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) hφ)
  have hΦ₂ : (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) ?_)
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg]; exact hφ
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; exact hsB.trans (by norm_num)
  refine ⟨et_graphTest (ℓ + φ₂), et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)),
    et_totalDegree_graphTest _ hΦ₁, et_totalDegree_graphTest _ hΦ₂, ?_⟩
  intro l pt
  have hA0 : 0 < 2 * A := by linarith
  have hfloor : (2 * A)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hA0]; linarith
  obtain ⟨hcA, hcB⟩ := hclose l
  by_cases hcase : |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
      eval (fun i => z₀ l i + tev l * d l i) φ₂)| ≤
      |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ +
        eval (fun i => z₀ l i + tev l * d l i) φ₂) +
        eval (fun i => z₀ l i + tev l * d l i) (shearB a b ℓ)|
  · refine ⟨et_graphTest (ℓ + φ₂), Or.inl rfl, ?_, ?_⟩
    · intro t ht
      refine ⟨?_, ?_, ?_⟩
      · have h := hcA hcase t ht
        simp only [pt, et_eval_graphTest, eval_add]
        convert h using 2
        ring
      · rw [et_pderiv_graphTest]; simp
      · rw [et_pderiv_pderiv_graphTest]; simp
    · rw [et_pderiv_graphTest]; simpa using hfloor
  · obtain ⟨ha0, hB⟩ := hcB (lt_of_not_ge hcase)
    refine ⟨et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)), Or.inr rfl, ?_, ?_⟩
    · intro t ht
      refine ⟨?_, ?_, ?_⟩
      · have h := hB t ht
        simp only [pt, et_eval_graphTest, eval_add, eval_sub, eval_neg, eval_mul, eval_C]
        convert h using 2
        field_simp
        ring
      · rw [et_pderiv_graphTest]; simp
      · rw [et_pderiv_pderiv_graphTest]; simp
    · rw [et_pderiv_graphTest]; simpa using hfloor

theorem em_eta_le_one {η Cm : ℝ} (hη : 0 < η) (hCm : 1 ≤ Cm) (h : η ^ (1 / Cm) ≤ 1) : η ≤ 1 := by
  have hCm0 : Cm ≠ 0 := by linarith
  have h1 : (η ^ (1 / Cm)) ^ Cm = η := by
    rw [one_div, Real.rpow_inv_rpow hη.le hCm0]
  rw [← h1]
  exact Real.rpow_le_one (Real.rpow_nonneg hη.le _) h (by linarith)

theorem em_eta_le_root {η Cm : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hCm : 1 ≤ Cm) :
    η ≤ η ^ (1 / Cm) := by
  have h := Real.rpow_le_rpow_of_exponent_ge hη hη1 (show 1 / Cm ≤ (1 : ℝ) by
    rw [div_le_one (by linarith)]; exact hCm)
  rwa [Real.rpow_one] at h

/-- The dichotomy smallness for `s = 2 Ce A η^(1/(2Ce))` and `θ = η^(1/4) Nsup`. -/
theorem em_dich_small {Ce A η Nsup : ℝ} (hCe : 1 ≤ Ce) (hA : 0 < A) (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : η ^ (1 / 4 : ℝ) < Nsup) :
    Ce * (A / (2 * Ce * A * η ^ (1 / (2 * Ce)))) ^ Ce *
      (η / (η ^ (1 / 4 : ℝ) * Nsup) + η) ≤ 1 := by
  have hCe0 : 0 < Ce := by linarith
  have hq0 : 0 < η ^ (1 / (2 * Ce)) := Real.rpow_pos_of_pos hη _
  have h4 : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη _
  have h2 : 0 < η ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hη _
  -- (A/s) = (2 Ce η^(1/(2Ce)))⁻¹
  have hAs : A / (2 * Ce * A * η ^ (1 / (2 * Ce))) = (2 * Ce * η ^ (1 / (2 * Ce)))⁻¹ := by
    field_simp
  rw [hAs]
  have hpow : (2 * Ce * η ^ (1 / (2 * Ce)))⁻¹ ^ Ce = ((2 * Ce) ^ Ce)⁻¹ * (η ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hq0.le, mul_inv]
    congr 2
    rw [← Real.rpow_mul hη.le]
    congr 1
    field_simp
  rw [hpow]
  -- η/θ + η ≤ 2 η^(1/2)
  have hsq : η ^ (1 / 4 : ℝ) * η ^ (1 / 4 : ℝ) = η ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hη]; norm_num
  have hsq2 : η ^ (1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) = η := by
    rw [← Real.rpow_add hη]; norm_num
  have hθ : η ^ (1 / 2 : ℝ) < η ^ (1 / 4 : ℝ) * Nsup := by
    rw [← hsq]; exact mul_lt_mul_of_pos_left hN h4
  have hdiv : η / (η ^ (1 / 4 : ℝ) * Nsup) ≤ η ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ (h2.trans hθ)]
    calc η = η ^ (1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) := hsq2.symm
      _ ≤ η ^ (1 / 2 : ℝ) * (η ^ (1 / 4 : ℝ) * Nsup) :=
        mul_le_mul_of_nonneg_left hθ.le h2.le
  have hle : η ≤ η ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hη hη1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hsum : η / (η ^ (1 / 4 : ℝ) * Nsup) + η ≤ 2 * η ^ (1 / 2 : ℝ) := by linarith
  have h2Ce : 2 * Ce ≤ (2 * Ce) ^ Ce := Real.self_le_rpow_of_one_le (by linarith) hCe
  have hpos : 0 < (2 * Ce) ^ Ce := Real.rpow_pos_of_pos (by linarith) _
  calc Ce * (((2 * Ce) ^ Ce)⁻¹ * (η ^ (1 / 2 : ℝ))⁻¹) * (η / (η ^ (1 / 4 : ℝ) * Nsup) + η)
      ≤ Ce * (((2 * Ce) ^ Ce)⁻¹ * (η ^ (1 / 2 : ℝ))⁻¹) * (2 * η ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsum; positivity
    _ = 2 * Ce / (2 * Ce) ^ Ce := by field_simp
    _ ≤ 1 := by rw [div_le_one hpos]; exact h2Ce

theorem em_sixDir_l1_ge (i : Fin 6) : 1 ≤ ∑ k, |ec_sixDir i k| := by
  fin_cases i <;> simp [ec_sixDir, Fin.sum_univ_three, Pi.single_apply]

theorem em_rmz_le (q : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    em_rmz q A ≤ (64 * (((2 * q + 2 : ℕ) : ℝ) + 1)) ^ (3 * (2 * q + 2)) * A ^ (3 * (2 * q + 2)) := by
  unfold em_rmz
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h0 : (0 : ℝ) ≤ ((2 * q + 2 : ℕ) : ℝ) + 1 := by positivity
  nlinarith

theorem em_stdP_l1 (i : Fin 7) : ∑ k, |(em_stdP i) k| ≤ 3 := by
  have ht := em_t_abs i
  have ht2 : |em_t i ^ 2| ≤ 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg (em_t i)]
  simp only [Fin.sum_univ_three, em_stdP_apply]
  simp
  nlinarith [abs_nonneg (em_t i), sq_abs (em_t i), abs_pow (em_t i) 2]

theorem em_pderiv_pderiv_eq_zero {b : MvPolynomial (Fin 3) ℝ} (hb : b.totalDegree ≤ 1)
    (k l : Fin 3) : pderiv k (pderiv l b) = 0 := by
  have h1 : (pderiv l b).totalDegree = 0 := by
    have := Submission.Lib.K4PolynomialPotential.totalDegree_pderiv_le b l
    omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h1, pderiv_C]

theorem em_eval_pderiv_disc (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ)
    (k : Fin 3) :
    eval y (pderiv k (disc a b g)) =
      2 * eval y b * eval y (pderiv k b) - 4 * a * eval y (pderiv k g) := by
  simp only [disc, map_sub, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero,
    add_zero, eval_add, eval_mul, eval_C]
  ring

theorem em_eval_pderiv2_disc (a : ℝ) {b : MvPolynomial (Fin 3) ℝ} (g : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (y : Fin 3 → ℝ) (k l : Fin 3) :
    eval y (pderiv k (pderiv l (disc a b g))) =
      2 * eval y (pderiv k b) * eval y (pderiv l b) -
        4 * a * eval y (pderiv k (pderiv l g)) := by
  have h0 := em_pderiv_pderiv_eq_zero hb k l
  simp only [disc, map_sub, map_add, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_C, h0,
    mul_zero, zero_add, add_zero, eval_mul, eval_C]
  ring

/-- `8 a` times the cleared-row matrix is `2 Δ ∇²Δ - ∇Δ ∇Δᵀ`, `Δ = disc a b g`. -/
theorem em_rowMat_disc (a : ℝ) {b : MvPolynomial (Fin 3) ℝ} (g : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (y : Fin 3 → ℝ) (k l : Fin 3) :
    8 * a * ec_rowMat a b g y k l =
      2 * eval y (disc a b g) * eval y (pderiv k (pderiv l (disc a b g))) -
        eval y (pderiv k (disc a b g)) * eval y (pderiv l (disc a b g)) := by
  rw [em_eval_pderiv2_disc a g hb, em_eval_pderiv_disc, em_eval_pderiv_disc, eval_disc]
  simp only [ec_rowMat]
  ring

/-- **Rows from the discriminant.** On the box, `|a|` times the cleared rows is bounded by the
square of the discriminant bound (through `em_rowMat_disc` and the Markov bound of the
coefficient norm). -/
theorem em_rows_of_disc (q : ℕ) :
    ∃ Kd : ℝ, 0 ≤ Kd ∧ ∀ (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (A : ℝ),
      b.totalDegree ≤ 1 → (disc a b g).totalDegree ≤ q → 0 ≤ A →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b g)| ≤ A) →
      ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |a| * |eval z (clearedRow a b g e)| ≤ Kd * A ^ 2 * (∑ i, |e i|) ^ 2 := by
  obtain ⟨C, hC, hcoef⟩ :=
    Submission.Lib.K4QuadraticSheetCore.exists_coeffL1_bound_on_unit_cube (n := 3) q
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨9 * ((2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8), by positivity, ?_⟩
  intro a b g A hb hΔ hA hdisc z hz e
  have hz1 : ∀ k, |z k| ≤ 1 := fun k => abs_le.mpr
    ⟨by have := hz.1 k; simp only [Pi.zero_apply] at this; linarith,
      by have := hz.2 k; simpa using this⟩
  have hL : Submission.Lib.K4ChartLifting.coeffL1 (disc a b g) ≤ C * A :=
    hcoef _ hΔ A hA hdisc
  have hdeg1 : ∀ l, (pderiv l (disc a b g)).totalDegree ≤ q := fun l =>
    (Submission.Lib.K4PolynomialPotential.totalDegree_pderiv_le _ l).trans (by omega)
  have hL1 : ∀ l, Submission.Lib.K4ChartLifting.coeffL1 (pderiv l (disc a b g)) ≤
      q * (C * A) := fun l =>
    (Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le _ l).trans
      (mul_le_mul (by exact_mod_cast hΔ) hL (Submission.Lib.K4ChartLifting.coeffL1_nonneg _) hq0)
  have hL2 : ∀ k l, Submission.Lib.K4ChartLifting.coeffL1 (pderiv k (pderiv l (disc a b g))) ≤
      q * (q * (C * A)) := fun k l =>
    (Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le _ k).trans
      (mul_le_mul (by exact_mod_cast hdeg1 l) (hL1 l)
        (Submission.Lib.K4ChartLifting.coeffL1_nonneg _) hq0)
  have hv0 : |eval z (disc a b g)| ≤ A := hdisc z hz
  have hv1 : ∀ l, |eval z (pderiv l (disc a b g))| ≤ q * (C * A) := fun l =>
    (Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 _ z hz1).trans (hL1 l)
  have hv2 : ∀ k l, |eval z (pderiv k (pderiv l (disc a b g)))| ≤ q * (q * (C * A)) :=
    fun k l => (Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 _ z hz1).trans (hL2 k l)
  have hent : ∀ k l, |a| * |ec_rowMat a b g z k l| ≤
      (2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8 * A ^ 2 := by
    intro k l
    have h8 : 8 * (|a| * |ec_rowMat a b g z k l|) =
        |2 * eval z (disc a b g) * eval z (pderiv k (pderiv l (disc a b g))) -
          eval z (pderiv k (disc a b g)) * eval z (pderiv l (disc a b g))| := by
      rw [← em_rowMat_disc a g hb z k l, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      ring
    have h1 : |2 * eval z (disc a b g) * eval z (pderiv k (pderiv l (disc a b g))) -
        eval z (pderiv k (disc a b g)) * eval z (pderiv l (disc a b g))| ≤
        2 * A * (q * (q * (C * A))) + q * (C * A) * (q * (C * A)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv0 (by norm_num)) (hv2 k l)
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]
        exact mul_le_mul (hv1 k) (hv1 l) (abs_nonneg _) (by positivity)
    have h2 : 2 * A * (q * (q * (C * A))) + q * (C * A) * (q * (C * A)) =
        8 * ((2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8 * A ^ 2) := by ring
    linarith
  have hqm : |a| * qmass (ec_rowMat a b g z) ≤
      9 * ((2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8 * A ^ 2) := by
    calc |a| * qmass (ec_rowMat a b g z) = ∑ k, ∑ l, |a| * |ec_rowMat a b g z k l| := by
          unfold qmass; rw [Finset.mul_sum]; simp only [Finset.mul_sum]
      _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, (2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8 * A ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hent k l
      _ = 9 * ((2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8 * A ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [ec_eval_clearedRow]
  calc |a| * |qform (ec_rowMat a b g z) e|
      ≤ |a| * (qmass (ec_rowMat a b g z) * (∑ i, |e i|) ^ 2) :=
        mul_le_mul_of_nonneg_left (ec_abs_qform_le _ _) (abs_nonneg _)
    _ = (|a| * qmass (ec_rowMat a b g z)) * (∑ i, |e i|) ^ 2 := by ring
    _ ≤ (9 * ((2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8 * A ^ 2)) * (∑ i, |e i|) ^ 2 :=
        mul_le_mul_of_nonneg_right hqm (sq_nonneg _)
    _ = 9 * ((2 * (q : ℝ) ^ 2 * C + (q : ℝ) ^ 2 * C ^ 2) / 8) * A ^ 2 * (∑ i, |e i|) ^ 2 := by
        ring

set_option maxHeartbeats 4000000 in
/-- **The broad engine, with a row bound `Nb` at the discovery points.** The cleared rows at
the discovery points are bounded by `Nb`; the smallness hypothesis pays for it. -/
theorem em_engine_main_Nb (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W Nb : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W → 0 ≤ Nb →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ ω ∈ S, ∀ e : Fin 3 → ℝ,
        |eval (Z ω) (clearedRow a b (Q₀ - P) e)| ≤ Nb * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + Nb) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Ce, hCe, hdich⟩ := engine_classes_dichotomy q hq
  obtain ⟨Cs, hCs, hsheets⟩ := engine_sheets q hq
  obtain ⟨Ct, hCt, htests⟩ := engine_tests q hq
  obtain ⟨KR, hKR⟩ : ∃ KR : ℝ,
      KR = (64 * (((2 * q + 2 : ℕ) : ℝ) + 1)) ^ (3 * (2 * q + 2)) := ⟨_, rfl⟩
  have hKR1 : 1 ≤ KR := by
    rw [hKR]
    apply one_le_pow₀
    have : (0 : ℝ) ≤ ((2 * q + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = Ce + Cs + Ct + ((9 * (2 * q + 2) : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
  have h9D : (0 : ℝ) ≤ ((9 * (2 * q + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hEt1 : 1 ≤ Et := by rw [hEt]; linarith
  obtain ⟨c4, hc4def⟩ : ∃ c4 : ℝ, c4 = 2 * Ce * (2 * Ce + 1) * Cs * (4608 * KR) ^ 3 :=
    ⟨_, rfl⟩
  have hc4 : 0 ≤ c4 := by rw [hc4def]; positivity
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 1 + 42 * Ce + 2 * Ce + Cs * (1 + 21 * Ce * (2 * Ce + 1)) +
      c4 + Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) + Cs * 16 ^ Cs * (1 + 432 * KR) :=
    ⟨_, rfl⟩
  have hKb1 : 1 ≤ Kb := by
    have h0 : 0 ≤ 42 * Ce + 2 * Ce + Cs * (1 + 21 * Ce * (2 * Ce + 1)) + c4 +
        Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) + Cs * 16 ^ Cs * (1 + 432 * KR) := by
      positivity
    rw [hKb]; linarith
  obtain ⟨Cm, hCmdef⟩ : ∃ Cm : ℝ, Cm = Kb + 8 * Et + 4 + 2 * Ce := ⟨_, rfl⟩
  have hCm1 : 1 ≤ Cm := by rw [hCmdef]; linarith
  refine ⟨Cm, hCm1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W Nb ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hNb hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowsrc hbox hdl hlres hκ hslope hev hsmall

  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hCm0 : 0 < Cm := by linarith
  have hCe0 : 0 < Ce := by linarith
  -- the powers of `A`
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ, Λ₀ = A ^ Et := ⟨_, rfl⟩
  have hpow : ∀ x : ℝ, x ≤ Et → A ^ x ≤ Λ₀ := fun x hx => by
    rw [hΛ₀]; exact Real.rpow_le_rpow_of_exponent_le hA1 hx
  have hΛ₀1 : 1 ≤ Λ₀ := by rw [hΛ₀]; exact Real.one_le_rpow hA1 (by linarith)
  have hΛ₀0 : 0 < Λ₀ := by linarith
  have hACe : A ^ Ce ≤ Λ₀ := hpow Ce (by rw [hEt]; linarith)
  have hACs : A ^ Cs ≤ Λ₀ := hpow Cs (by rw [hEt]; linarith)
  have hACt : A ^ Ct ≤ Λ₀ := hpow Ct (by rw [hEt]; linarith)
  have hAA : A ≤ Λ₀ := by
    have h := hpow 1 (by linarith)
    rwa [Real.rpow_one] at h
  have hA3 : A ^ (3 * (2 * q + 2)) ≤ Λ₀ := by
    rw [← Real.rpow_natCast]
    apply hpow
    rw [hEt]
    have : ((3 * (2 * q + 2) : ℕ) : ℝ) ≤ ((9 * (2 * q + 2) : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * (2 * q + 2) ≤ 9 * (2 * q + 2) by omega)
    linarith
  have hrmz : em_rmz q A ≤ KR * Λ₀ := by
    rw [hKR]
    exact (em_rmz_le q hA1).trans (mul_le_mul_of_nonneg_left hA3 (by positivity))
  have hrmz1 : 1 ≤ em_rmz q A := em_rmz_one_le q hA0.le
  have hACm : Λ₀ ^ 8 ≤ A ^ Cm := by
    rw [hΛ₀, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    apply Real.rpow_le_rpow_of_exponent_le hA1
    rw [hCmdef]; push_cast; linarith
  have hKbCm : Kb ≤ Cm := by rw [hCmdef]; linarith
  have hCmA : Kb * Λ₀ ^ 8 ≤ Cm * A ^ Cm :=
    mul_le_mul hKbCm hACm (by positivity) (by linarith)
  have hL1 : 1 ≤ Kb * Λ₀ ^ 8 := one_le_mul_of_one_le_of_one_le hKb1 (one_le_pow₀ hΛ₀1)
  have hcK : ∀ c : ℝ, 0 ≤ c → c ≤ Kb → ∀ k : ℕ, k ≤ 8 → c * Λ₀ ^ k ≤ Kb * Λ₀ ^ 8 :=
    fun c hc0 hcKb k hk => mul_le_mul hcKb (pow_le_pow_right₀ hΛ₀1 hk) (by positivity)
      (by linarith)
  -- the precision `ε = η^(1/Cm)`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η ^ (1 / Cm) := ⟨_, rfl⟩
  rw [← hεdef] at hsmall
  simp only [← hεdef]
  have hε0 : 0 < ε := by rw [hεdef]; exact Real.rpow_pos_of_pos hη _
  have hmaster : Kb * Λ₀ ^ 8 * (ε * (1 + Nb) + W) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hCmA (by positivity)).trans hsmall
  have hmε : Kb * Λ₀ ^ 8 * ε ≤ 1 := by
    have : ε ≤ ε * (1 + Nb) + W := by nlinarith
    calc Kb * Λ₀ ^ 8 * ε ≤ Kb * Λ₀ ^ 8 * (ε * (1 + Nb) + W) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := hmaster
  have hε1 : ε ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := em_eta_le_one hη hCm1 (by rw [← hεdef]; exact hε1)
  have hηε : η ≤ ε := by rw [hεdef]; exact em_eta_le_root hη hη1 hCm1
  have hη4 : η ^ (1 / 4 : ℝ) ≤ ε := by
    rw [hεdef]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by norm_num) (by rw [hCmdef]; linarith))
  have hηCe : η ^ (1 / (2 * Ce)) ≤ ε := by
    rw [hεdef]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by linarith) (by rw [hCmdef]; linarith))
  -- the source rows
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hpos
  have hZbox : ∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    intro ω hω
    have hAi : 0 < A⁻¹ := by positivity
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (hZ ω hω i).1; simp only [Pi.zero_apply]; linarith
    · have := (hZ ω hω i).2; simp only [Pi.one_apply]; linarith
  have hg : (Q₀ - P).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans (max_le (hQ₀.trans (by omega)) hP)
  have hqm0 : ∀ y, 0 ≤ qmass (ec_rowMat a b (Q₀ - P) y) := fun y => by
    unfold qmass; positivity
  have hfNb : ∀ ω ∈ S, qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ 21 * Nb := fun ω hω =>
    ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b _ _) Nb
      (fun e => by rw [← ec_eval_clearedRow]; exact hrowsrc ω hω e)
  obtain ⟨F, hFdef⟩ : ∃ F : Set ℝ, F = (fun ω => qmass (ec_rowMat a b (Q₀ - P) (Z ω))) '' S :=
    ⟨_, rfl⟩
  have hFbdd : BddAbove F := ⟨21 * Nb, by rw [hFdef]; rintro _ ⟨ω, hω, rfl⟩; exact hfNb ω hω⟩
  have hFne : F.Nonempty := ⟨_, by rw [hFdef]; exact ⟨ω₀, hω₀, rfl⟩⟩
  obtain ⟨Nsup, hNsupdef⟩ : ∃ N : ℝ, N = sSup F := ⟨_, rfl⟩
  have hfle : ∀ ω ∈ S, qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ Nsup := fun ω hω => by
    rw [hNsupdef]; exact le_csSup hFbdd (by rw [hFdef]; exact ⟨ω, hω, rfl⟩)
  have hN0 : 0 ≤ Nsup := (hqm0 _).trans (hfle ω₀ hω₀)
  have hNNb : Nsup ≤ 21 * Nb := by
    rw [hNsupdef]
    exact csSup_le hFne (by rw [hFdef]; rintro _ ⟨ω, hω, rfl⟩; exact hfNb ω hω)
  have hsrc : ∀ ω ∈ S, ∀ e : Fin 3 → ℝ,
      |eval (Z ω) (clearedRow a b (Q₀ - P) e)| ≤ Nsup * (∑ i, |e i|) ^ 2 := by
    intro ω hω e
    rw [ec_eval_clearedRow]
    exact (ec_abs_qform_le _ _).trans (mul_le_mul_of_nonneg_right (hfle ω hω) (sq_nonneg _))
  have hboxrows := em_box_rows q a b (Q₀ - P) hb hg μ S Z A Nsup hA hpos hcap hZbox hN0 hsrc
  have hKbc : ∀ c : ℝ, c = 42 * Ce ∨ c = 2 * Ce ∨ c = Cs * (1 + 21 * Ce * (2 * Ce + 1)) ∨
      c = c4 ∨ c = Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) ∨
      c = Cs * 16 ^ Cs * (1 + 432 * KR) → c ≤ Kb := by
    intro c hc
    have h1 : 0 ≤ 42 * Ce := by positivity
    have h2 : 0 ≤ 2 * Ce := by positivity
    have h3 : 0 ≤ Cs * (1 + 21 * Ce * (2 * Ce + 1)) := by positivity
    have h5 : 0 ≤ Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) := by positivity
    have h6 : 0 ≤ Cs * 16 ^ Cs * (1 + 432 * KR) := by positivity
    rw [hKb]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hCtA : Ct * A ^ Ct ≤ Cm * A ^ Cm := by
    have h1 : Ct ≤ Kb := by
      have h0 : (1 : ℝ) ≤ 2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4 := by
        have : 0 ≤ Ce * (1 + 2 * Ce) + Cs + Cs * c4 := by positivity
        linarith
      exact (le_mul_of_one_le_right (by positivity) h0).trans
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have h3 := hcK Ct (by positivity) h1 1 (by norm_num)
    rw [pow_one] at h3
    have h4 : Ct * A ^ Ct ≤ Ct * Λ₀ := mul_le_mul_of_nonneg_left hACt (by positivity)
    linarith [hCmA]
  have h1C : (1 : ℝ) ≤ Cm * A ^ Cm := hL1.trans hCmA
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ε * (1 + Nb) + W := ⟨_, rfl⟩
  rw [← hYdef] at hmaster
  have hεNb0 : 0 ≤ ε * Nb := mul_nonneg hε0.le hNb
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hεWY : ε + W ≤ Y := by rw [hYdef]; linarith
  have hεNbY : ε * Nb ≤ Y := by rw [hYdef]; linarith
  have hεW0 : 0 ≤ ε + W := by positivity
  have hACs0 : 0 < A ^ Cs := Real.rpow_pos_of_pos hA0 _
  have hACe0 : 0 < A ^ Ce := Real.rpow_pos_of_pos hA0 _
  have hACt0 : 0 < A ^ Ct := Real.rpow_pos_of_pos hA0 _
  have hΛε : Ce * Λ₀ * ε ≤ Ce * Λ₀ ^ 2 * ε := by
    have h3 : Λ₀ ≤ Λ₀ ^ 2 := le_self_pow₀ hΛ₀1 (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCe0.le) hε0.le
  have hfinal : Kb * Λ₀ ^ 8 * (ε + W) ≤ Cm * A ^ Cm * (ε + W) :=
    mul_le_mul_of_nonneg_right hCmA hεW0
  have hfinal1 : Kb * Λ₀ ^ 8 * (ε + W) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hεWY (by positivity)).trans hmaster
  by_cases hcurv : η ^ (1 / 4 : ℝ) < Nsup
  · -- the curved case: a near-maximal source point
    have h4pos : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη _
    have hNpos : 0 < Nsup := h4pos.trans hcurv
    obtain ⟨x, hxF, hxlt⟩ := exists_lt_of_lt_csSup hFne
      (show Nsup / 2 < sSup F by rw [← hNsupdef]; linarith)
    rw [hFdef] at hxF
    obtain ⟨ωs, hωs, rfl⟩ := hxF
    have hxs : Nsup / 2 < qmass (ec_rowMat a b (Q₀ - P) (Z ωs)) := hxlt
    obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η ^ (1 / 4 : ℝ) * Nsup := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 2 * Ce * A * η ^ (1 / (2 * Ce)) := ⟨_, rfl⟩
    have hηCe0 : 0 < η ^ (1 / (2 * Ce)) := Real.rpow_pos_of_pos hη _
    have hθ0 : 0 < θ := by rw [hθdef]; exact mul_pos h4pos hNpos
    have hs0 : 0 < s := by rw [hsdef]; positivity
    have hsε : s ≤ 2 * Ce * Λ₀ * ε := by
      rw [hsdef]
      have h1 : 2 * Ce * A ≤ 2 * Ce * Λ₀ := mul_le_mul_of_nonneg_left hAA (by positivity)
      calc 2 * Ce * A * η ^ (1 / (2 * Ce)) ≤ 2 * Ce * Λ₀ * η ^ (1 / (2 * Ce)) :=
            mul_le_mul_of_nonneg_right h1 hηCe0.le
        _ ≤ 2 * Ce * Λ₀ * ε := mul_le_mul_of_nonneg_left hηCe (by positivity)
    have hs1 : s ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        (hcK (2 * Ce) (by positivity) (hKbc _ (Or.inr (Or.inl rfl))) 1 (by norm_num)) hε0.le
      rw [pow_one] at h
      linarith
    have hdsmall : Ce * (A / s) ^ Ce * (η / θ + η) ≤ 1 := by
      rw [hsdef, hθdef]; exact em_dich_small hCe hA0 hη hη1 hcurv
    rcases hdich a b (Q₀ - P) P Pk μ S Z wit A η θ s Nsup hb hg hP hPk hA ha hη.le hθ0 hs0 hs1
      hN0 hPA hPkc hPk1 hpos hcap hZbox
      (fun ω hω => ⟨(hwit ω hω).1, (hwit ω hω).2.1, (hwit ω hω).2.2.1, (hwit ω hω).2.2.2.1,
        (hwit ω hω).2.2.2.2.1, hsrc ω hω⟩) hdsmall with
      ⟨M, P7, hMs, hMq, hMd, hP7, hP7s, hcls⟩ | hflat
    swap
    · -- the flat branch contradicts the near-maximal source point
      exfalso
      have hq := ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b (Q₀ - P) (Z ωs))
        (Ce * A ^ Ce * θ) (fun e => by
          rw [← ec_eval_clearedRow]; exact hflat _ (hZbox ωs hωs) e)
      have h42 := mul_le_mul_of_nonneg_right
        (hcK (42 * Ce) (by positivity) (hKbc _ (Or.inl rfl)) 1 (by norm_num)) hε0.le
      rw [pow_one] at h42
      have h42' : 42 * Ce * A ^ Ce * η ^ (1 / 4 : ℝ) ≤ 1 := by
        have h1 : 42 * Ce * A ^ Ce ≤ 42 * Ce * Λ₀ :=
          mul_le_mul_of_nonneg_left hACe (by positivity)
        have h2 := mul_le_mul h1 hη4 h4pos.le (by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h42' hNpos.le
      rw [hθdef] at hq
      linarith
    -- the curved branch: one conic class
    obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ℝ, ρ₀ = Ce * A ^ Ce * (s + η ^ (1 / 4 : ℝ)) := ⟨_, rfl⟩
    have hρ₀0 : 0 ≤ ρ₀ := by rw [hρ₀def]; positivity
    have hR₀ : Ce * A ^ Ce * (s * Nsup + θ) = ρ₀ * Nsup := by rw [hρ₀def, hθdef]; ring
    have hR₀0 : 0 ≤ ρ₀ * Nsup := mul_nonneg hρ₀0 hN0
    have hρε : ρ₀ ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε := by
      have h1 : ρ₀ ≤ Ce * Λ₀ * (2 * Ce * Λ₀ * ε + ε) := by
        rw [hρ₀def]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hACe hCe0.le) (add_le_add hsε hη4)
          (by positivity) (by positivity)
      linarith
    -- a direction where the cleared row at the source point is large
    obtain ⟨k, hk⟩ : ∃ k, Nsup / 24 < |qform (ec_rowMat a b (Q₀ - P) (Z ωs)) (ec_sixDir k)| := by
      by_contra hcon
      have := ec_qmass_le_of_six _ (ec_rowMat_isSymm a b (Q₀ - P) (Z ωs)) (Nsup / 24)
        (fun k => le_of_not_gt fun h => hcon ⟨k, h⟩)
      linarith
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∑ i, |ec_sixDir k i| := ⟨_, rfl⟩
    have hσ1 : 1 ≤ σ := by rw [hσdef]; exact em_sixDir_l1_ge k
    have hσ2 : σ ≤ 2 := by rw [hσdef]; exact ec_sixDir_l1 k
    have hσ0 : 0 < σ := by linarith
    have he1 : ∑ i, |σ⁻¹ * ec_sixDir k i| = 1 := by
      simp only [abs_mul, abs_inv, abs_of_pos hσ0]
      rw [← Finset.mul_sum, ← hσdef, inv_mul_cancel₀ hσ0.ne']
    have hrowe : Nsup / 96 ≤
        |eval (Z ωs) (clearedRow a b (Q₀ - P) (fun i => σ⁻¹ * ec_sixDir k i))| := by
      rw [ec_eval_clearedRow, em_qform_smul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hσi : 1 / 4 ≤ σ⁻¹ ^ 2 := by
        rw [inv_pow, one_div]
        have h := pow_le_pow_left₀ hσ0.le hσ2 2
        exact inv_anti₀ (by positivity) (by linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
      have := mul_le_mul hσi hk.le (by positivity) (by positivity)
      linarith
    -- stage III
    obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ, K₀ = 4608 * em_rmz q A := ⟨_, rfl⟩
    obtain ⟨Nc, hNcdef⟩ : ∃ Nc : ℝ, Nc = 48 * em_rmz q A * Nsup := ⟨_, rfl⟩
    have hK₀1 : 1 ≤ K₀ := by rw [hK₀def]; linarith
    have hK₀0 : 0 ≤ K₀ := by linarith
    have hNsNc : Nsup ≤ Nc := by
      rw [hNcdef]
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 48 * em_rmz q A by linarith) hN0
      linarith
    have hNcbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |eval z (clearedRow a b (Q₀ - P) e)| ≤ Nc * (∑ i, |e i|) ^ 2 := by
      rw [hNcdef]; exact hboxrows
    have hNcatt : Nc ≤ K₀ * (|eval (Z ωs) (clearedRow a b (Q₀ - P)
        (fun i => σ⁻¹ * ec_sixDir k i))| + ρ₀ * Nsup) := by
      rw [hNcdef, hK₀def]
      have h1 : 0 ≤ em_rmz q A := by linarith
      have h2 := mul_le_mul_of_nonneg_left hrowe h1
      have h3 := mul_nonneg h1 hR₀0
      linarith
    have hsm3 : Cs * A ^ Cs * (η + ρ₀ * Nsup) ≤ 1 := by
      have h1 : ρ₀ * Nsup ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε * (21 * Nb) :=
        mul_le_mul hρε hNNb hN0 (by positivity)
      have hΛ2 : 1 ≤ Λ₀ ^ 2 := one_le_pow₀ hΛ₀1
      have h2 : ε ≤ Λ₀ ^ 2 * Y := by
        have := mul_le_mul_of_nonneg_right hΛ2 hY0; linarith
      have h3 : Λ₀ ^ 2 * (ε * Nb) ≤ Λ₀ ^ 2 * Y :=
        mul_le_mul_of_nonneg_left hεNbY (by positivity)
      have h4 : Ce * (2 * Ce + 1) * (Λ₀ ^ 2 * (ε * Nb)) ≤ Ce * (2 * Ce + 1) * (Λ₀ ^ 2 * Y) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : η + ρ₀ * Nsup ≤ (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 2 * Y := by linarith
      have h6 : Cs * A ^ Cs * (η + ρ₀ * Nsup) ≤
          Cs * (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 3 * Y := by
        calc Cs * A ^ Cs * (η + ρ₀ * Nsup)
            ≤ Cs * Λ₀ * ((1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 2 * Y) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) h5 (by positivity)
                (by positivity)
          _ = Cs * (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 3 * Y := by ring
      have h7 := mul_le_mul_of_nonneg_right
        (hcK _ (by positivity) (hKbc _ (Or.inr (Or.inr (Or.inl rfl)))) 3 (by norm_num)) hY0
      linarith
    obtain ⟨ℓ, φ₂, μs, hℓ, hφ₂, hNcμ, -, htay, hcl⟩ := hsheets a b (Q₀ - P) M P7 (Z ωs)
      (ξ ωs) A η (ρ₀ * Nsup) Nc W K₀ z₀ d x₀ x₁ κ tev hb hg hA ha hη.le hR₀0 hW hMs hMq hMd
      hP7 hP7s hdisc (fun z hz i => (hcls z hz i).1.trans hR₀.le) (hZ ωs hωs)
      (hwit ωs hωs).2.2.2.2.2.1 (hwit ωs hωs).2.2.2.2.2.2 hK₀1 hNcbox
      ⟨fun i => σ⁻¹ * ec_sixDir k i, he1, hNcatt⟩ hbox hdl hlres hκ hslope hev hsm3
    -- absorbing the row error into the curvature
    obtain ⟨Xs, hXsdef⟩ : ∃ Xs : ℝ, Xs = Cs * A ^ Cs * K₀ ^ 3 := ⟨_, rfl⟩
    have hXs0 : 0 ≤ Xs := by rw [hXsdef]; positivity
    have hXsΛ : Xs ≤ Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4 := by
      have hK₀Λ : K₀ ≤ 4608 * KR * Λ₀ := by rw [hK₀def]; linarith
      rw [hXsdef]
      calc Cs * A ^ Cs * K₀ ^ 3 ≤ Cs * Λ₀ * (4608 * KR * Λ₀) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity))
              (pow_le_pow_left₀ hK₀0 hK₀Λ 3) (by positivity) (by positivity)
        _ = Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4 := by ring
    have hρXc : ρ₀ * Xs ≤ c4 / 2 * Λ₀ ^ 6 * ε := by
      calc ρ₀ * Xs ≤ (Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε) * (Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4) :=
            mul_le_mul hρε hXsΛ hXs0 (by positivity)
        _ = c4 / 2 * Λ₀ ^ 6 * ε := by rw [hc4def]; ring
    have hc4ε : c4 * Λ₀ ^ 6 * ε ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        (hcK c4 hc4 (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 6 (by norm_num)) hε0.le
      linarith
    have hρX : ρ₀ * Xs ≤ 1 / 2 := by linarith
    have hR₀μ : ρ₀ * Nsup ≤ 2 * ρ₀ * Xs * |μs| := by
      have h1 : ρ₀ * Nsup ≤ ρ₀ * Nc := mul_le_mul_of_nonneg_left hNsNc hρ₀0
      have h2 : ρ₀ * Nc ≤ ρ₀ * (Xs * (|μs| + ρ₀ * Nsup)) :=
        mul_le_mul_of_nonneg_left (by rw [hXsdef]; exact hNcμ) hρ₀0
      have h3 : ρ₀ * Xs * (ρ₀ * Nsup) ≤ 1 / 2 * (ρ₀ * Nsup) :=
        mul_le_mul_of_nonneg_right hρX hR₀0
      linarith
    obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = Cs * A ^ Cs * (η + W) := ⟨_, rfl⟩
    obtain ⟨E₁, hE₁def⟩ : ∃ E₁ : ℝ, E₁ = Cs * A ^ Cs * (2 * ρ₀ * Xs) := ⟨_, rfl⟩
    have hE₀0 : 0 ≤ E₀ := by rw [hE₀def]; positivity
    have hE₁0 : 0 ≤ E₁ := by rw [hE₁def]; positivity
    have hErr : Cs * A ^ Cs * (η + ρ₀ * Nsup + W) ≤ E₀ + E₁ * |μs| := by
      rw [hE₀def, hE₁def]
      have := mul_le_mul_of_nonneg_left hR₀μ (by positivity : (0 : ℝ) ≤ Cs * A ^ Cs)
      linarith
    have hErr' : Cs * A ^ Cs * (η + ρ₀ * Nsup) ≤ E₀ + E₁ * |μs| := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Cs * A ^ Cs)
      linarith
    -- stage IV
    obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = Λ₀ ^ 7 * (ε + W) := ⟨_, rfl⟩
    have hUk : ∀ k : ℕ, k ≤ 7 → Λ₀ ^ k * (ε + W) ≤ U := fun k hk => by
      rw [hUdef]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ₀1 hk) hεW0
    have hU0 := hUk 0 (by norm_num)
    have hU1 := hUk 1 (by norm_num)
    have hU2 := hUk 2 (by norm_num)
    have hU7 := hUk 7 le_rfl
    rw [pow_zero, one_mul] at hU0
    rw [pow_one] at hU1
    have hεU : ε ≤ U := by linarith
    have hWU : W ≤ U := by linarith
    have hΛ2U : Λ₀ ^ 2 * ε ≤ U := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Λ₀ ^ 2); linarith
    have hΛ7U : Λ₀ ^ 7 * ε ≤ U := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Λ₀ ^ 7); linarith
    have hJ' : Ce * A ^ Ce * (η + s) ≤ Ce * (1 + 2 * Ce) * U := by
      have h1 : Ce * A ^ Ce * (η + s) ≤ Ce * Λ₀ * (ε + 2 * Ce * Λ₀ * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACe hCe0.le) (add_le_add hηε hsε)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hΛ2U (by positivity : (0 : ℝ) ≤ Ce * (1 + 2 * Ce))
      linarith
    have hE₀U : E₀ ≤ Cs * U := by
      rw [hE₀def]
      have h1 : Cs * A ^ Cs * (η + W) ≤ Cs * Λ₀ * (ε + W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) (by linarith)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hU1 (by positivity : (0 : ℝ) ≤ Cs)
      linarith
    have hE₁U : E₁ ≤ Cs * c4 * U := by
      rw [hE₁def]
      have h1 : Cs * A ^ Cs * (2 * ρ₀ * Xs) ≤ Cs * Λ₀ * (c4 * Λ₀ ^ 6 * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) (by linarith)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hΛ7U (by positivity : (0 : ℝ) ≤ Cs * c4)
      have h3 : Cs * Λ₀ * (c4 * Λ₀ ^ 6 * ε) = Cs * c4 * (Λ₀ ^ 7 * ε) := by ring
      linarith
    have hTst : Ct * A ^ Ct * (η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W) ≤
        Kb * Λ₀ ^ 8 * (ε + W) := by
      have h1 : η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W ≤
          (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U := by
        linarith
      have h2 : Ct * A ^ Ct * (η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W) ≤
          Ct * Λ₀ * ((2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACt (by positivity)) h1 (by positivity)
          (by positivity)
      have h3 : Ct * Λ₀ * ((2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U) =
          Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * Λ₀ ^ 8 * (ε + W) := by
        rw [hUdef]; ring
      have h4 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) 8 le_rfl) hεW0
      linarith
    obtain ⟨T₁, T₂, hT₁, hT₂, hT⟩ := htests a b Q₀ P M P7 (Z ωs) ℓ φ₂ μs A η
      (Ce * A ^ Ce * (η + s)) E₀ E₁ W z₀ d x₀ x₁ κ tev hb hQ₀ hP hℓ hφ₂ hA ha hη.le
      (by positivity) hE₀0 hE₁0 hW hMs hMq hP7 hP7s (hZ ωs hωs) hPA
      (fun z hz i => (hcls z hz i).2) (fun z hz => (htay z hz).trans hErr')
      hbox hlres hκ hslope hev
      (fun l => by
        obtain ⟨h1, h2⟩ := hcl l
        exact ⟨fun h t ht => (h1 h t ht).trans hErr,
          fun h => ⟨(h2 h).1, fun t ht => ((h2 h).2 t ht).trans hErr⟩⟩)
      (hTst.trans hfinal1)
    refine ⟨T₁, T₂, hT₁, hT₂, fun l => ?_⟩
    obtain ⟨T, hTmem, hTb, hTf⟩ := hT l
    exact ⟨T, hTmem, fun t ht => ⟨(hTb t ht).1.trans (hTst.trans hfinal),
      (hTb t ht).2.1.trans hCtA, (hTb t ht).2.2.trans hCtA⟩, hTf⟩
  · -- the flat case: the cleared-row form is small on the whole box
    have hN4 : Nsup ≤ η ^ (1 / 4 : ℝ) := le_of_not_gt hcurv
    have hNε : Nsup ≤ ε := hN4.trans hη4
    obtain ⟨Nc, hNcdef⟩ : ∃ Nc : ℝ, Nc = 48 * em_rmz q A * Nsup := ⟨_, rfl⟩
    have hrmz0 : 0 ≤ em_rmz q A := by linarith
    have hNc0 : 0 ≤ Nc := by rw [hNcdef]; positivity
    have hNcbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |eval z (clearedRow a b (Q₀ - P) e)| ≤ Nc * (∑ i, |e i|) ^ 2 := by
      rw [hNcdef]; exact hboxrows
    have hNcε : Nc ≤ 48 * KR * Λ₀ * ε := by
      rw [hNcdef]
      calc 48 * em_rmz q A * Nsup ≤ 48 * (KR * Λ₀) * ε :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrmz (by norm_num)) hNε hN0 (by positivity)
        _ = 48 * KR * Λ₀ * ε := by ring
    have hA16 : 2 ≤ 16 * A := by linarith
    have hinv : (16 * A)⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 (by linarith)
    have hP7 : ∀ i, em_stdP i 0 = 1 ∧ ‖em_stdP i‖ ≤ 2 * (16 * A) ∧
        qform em_stdM (fun k => em_stdP i k) = 0 := fun i =>
      ⟨em_stdP_zero i, (em_stdP_norm i).trans (by linarith), em_stdP_qform i⟩
    have hP7s : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (2 * (16 * A))⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 =>
          (![em_stdP i, em_stdP j, em_stdP k] r) t)| := fun i j k hij hik hjk => by
      refine le_trans ?_ (em_stdP_det_abs i j k hij hik hjk)
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hMd : ((16 * A) ^ 760)⁻¹ ≤ |em_stdM.det| := by
      rw [em_stdM_det, abs_of_pos (by norm_num), one_div]
      refine inv_anti₀ (by norm_num) ?_
      exact (show (32 : ℝ) ≤ 16 * A by linarith).trans
        (le_self_pow₀ (by linarith) (by norm_num))
    have hrows9 : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
        |eval z (clearedRow a b (Q₀ - P) (fun k => em_stdP i k))| ≤ 9 * Nc := by
      intro z hz i
      have h1 : |eval z (clearedRow a b (Q₀ - P) (fun k => em_stdP i k))| ≤
          Nc * (∑ k, |em_stdP i k|) ^ 2 := hNcbox z hz _
      have h2 := em_stdP_l1 i
      have h3 : 0 ≤ ∑ k, |em_stdP i k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      have h4 : (∑ k, |em_stdP i k|) ^ 2 ≤ 9 := by
        have := pow_le_pow_left₀ h3 h2 2; linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
      have h5 := mul_le_mul_of_nonneg_left h4 hNc0
      linarith
    have hZ' : ∀ i, (16 * A)⁻¹ ≤ Z ω₀ i ∧ Z ω₀ i + (16 * A)⁻¹ ≤ 1 := fun i => by
      have h1 := hZ ω₀ hω₀ i
      exact ⟨hinv.trans h1.1, by linarith [h1.2]⟩
    have h16 : (16 * A) ^ Cs = 16 ^ Cs * A ^ Cs := Real.mul_rpow (by norm_num) hA0.le
    have h16Cs : 0 < (16 : ℝ) ^ Cs := Real.rpow_pos_of_pos (by norm_num) _
    have hErF : Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) ≤ Kb * Λ₀ ^ 8 * (ε + W) := by
      have h1 : η + 9 * Nc + W ≤ (1 + 432 * KR) * Λ₀ * (ε + W) := by
        have h2 : ε + W ≤ Λ₀ * (ε + W) := by
          have := mul_le_mul_of_nonneg_right hΛ₀1 hεW0; linarith
        have h3 : 432 * KR * (Λ₀ * ε) ≤ 432 * KR * (Λ₀ * (ε + W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hΛ₀0.le)
            (by positivity)
        linarith
      have h4 : Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) ≤
          Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) := by
        rw [h16]
        have h5 : Cs * (16 ^ Cs * A ^ Cs) ≤ Cs * (16 ^ Cs * Λ₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hACs h16Cs.le) (by positivity)
        calc Cs * (16 ^ Cs * A ^ Cs) * (η + 9 * Nc + W)
            ≤ Cs * (16 ^ Cs * Λ₀) * ((1 + 432 * KR) * Λ₀ * (ε + W)) :=
              mul_le_mul h5 h1 (by positivity) (by positivity)
          _ = Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) := by ring
      have h6 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) 2 (by norm_num)) hεW0
      have h7 : Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) =
          Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 2 * (ε + W) := by ring
      linarith
    have hsmF : Cs * (16 * A) ^ Cs * (η + 9 * Nc) ≤ 1 := by
      have h1 : Cs * (16 * A) ^ Cs * (η + 9 * Nc) ≤ Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    obtain ⟨ℓ, φ₂, μs, hℓ, hφ₂, -, -, -, hcl⟩ := hsheets a b (Q₀ - P) em_stdM em_stdP (Z ω₀)
      (ξ ω₀) (16 * A) η (9 * Nc) Nc W 1 z₀ d x₀ x₁ κ tev hb hg hA16 (by linarith) hη.le
      (by positivity) hW em_stdM_symm em_stdM_qmass hMd hP7 hP7s
      (fun z hz => (hdisc z hz).trans (by linarith)) hrows9 hZ' (hwit ω₀ hω₀).2.2.2.2.2.1
      (hinv.trans (hwit ω₀ hω₀).2.2.2.2.2.2) le_rfl hNcbox
      ⟨![1, 0, 0], by simp [Fin.sum_univ_three], by
        rw [one_mul]
        linarith [abs_nonneg (eval (Z ω₀) (clearedRow a b (Q₀ - P) ![1, 0, 0]))]⟩
      hbox (fun l i => (hdl l i).trans (by linarith)) hlres hκ
      (fun l t ht => (hslope l t ht).trans (by linarith))
      (fun l => ⟨(hev l).1, hinv.trans (hev l).2⟩) hsmF
    obtain ⟨T₁, T₂, hT₁, hT₂, hT⟩ := em_graph_tests a b ℓ φ₂ hb hℓ hφ₂ A
      (Cs * (16 * A) ^ Cs * (η + 9 * Nc + W)) hA z₀ d x₀ x₁ tev hcl
    have hErC := hErF.trans hfinal
    refine ⟨T₁, T₂, hT₁, hT₂, fun l => ?_⟩
    obtain ⟨T, hTmem, hTb, hTf⟩ := hT l
    exact ⟨T, hTmem, fun t ht => ⟨(hTb t ht).1.trans hErC, (hTb t ht).2.1.trans h1C,
      (hTb t ht).2.2.trans h1C⟩, hTf⟩

/-- **The broad engine, abstract form (box coordinates).** One FINE discovery source `S`
(each point with `2q+2` witnesses whose rows, at the point's base, are at fit precision `η`,
and whose cleared rows are bounded by `A`) and one regular event per discovery point give two
global quadratic tests, one per sheet, valid on every window line (coarse window `W`), with the
hidden-derivative floor at every event time where the line's hidden slope is `≥ A⁻¹`. -/
theorem engine_main (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ ω ∈ S, ∀ e : Fin 3 → ℝ,
        |eval (Z ω) (clearedRow a b (Q₀ - P) e)| ≤ A * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Cm, hCm1, hmain⟩ := em_engine_main_Nb q hq
  obtain ⟨Cm', hCm'⟩ : ∃ x : ℝ, x = 2 * Cm + 1 := ⟨_, rfl⟩
  have hCm'1 : 1 ≤ Cm' := by rw [hCm']; linarith
  refine ⟨Cm', hCm'1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowsrc hbox hdl hlres hκ hslope hev hsmall
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hu' : 1 ≤ A ^ Cm' := Real.one_le_rpow hA1 (by linarith)
  have hu : 1 ≤ A ^ Cm := Real.one_le_rpow hA1 (by linarith)
  have hε'0 : 0 < η ^ (1 / Cm') := Real.rpow_pos_of_pos hη _
  have hε0 : 0 < η ^ (1 / Cm) := Real.rpow_pos_of_pos hη _
  have hε'1 : η ^ (1 / Cm') ≤ 1 := by
    have h1 : η ^ (1 / Cm') ≤ Cm' * A ^ Cm' * η ^ (1 / Cm') :=
      le_mul_of_one_le_left hε'0.le (one_le_mul_of_one_le_of_one_le hCm'1 hu')
    have h2 : Cm' * A ^ Cm' * η ^ (1 / Cm') ≤ Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hη1 : η ≤ 1 := em_eta_le_one hη hCm'1 hε'1
  have hεε' : η ^ (1 / Cm) ≤ η ^ (1 / Cm') :=
    Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by linarith) (by rw [hCm']; linarith))
  have hAA : A ^ Cm * A ≤ A ^ Cm' := by
    rw [← Real.rpow_add_one hA0.ne']
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by rw [hCm']; linarith)
  have hAA' : A ^ Cm ≤ A ^ Cm' := (le_mul_of_one_le_right (by positivity) hA1).trans hAA
  have hsmallNb : Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + A) + W) ≤ 1 := by
    have h1 : η ^ (1 / Cm) * (1 + A) ≤ η ^ (1 / Cm') * (2 * A) :=
      mul_le_mul hεε' (by linarith) (by linarith) hε'0.le
    have h2 : Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + A)) ≤
        Cm * A ^ Cm * (η ^ (1 / Cm') * (2 * A)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : Cm * (A ^ Cm * A) * η ^ (1 / Cm') ≤ Cm * A ^ Cm' * η ^ (1 / Cm') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA (by linarith)) hε'0.le
    have h4 : Cm * A ^ Cm * W ≤ Cm * A ^ Cm' * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA' (by linarith)) hW
    have h5 : 0 ≤ A ^ Cm' * η ^ (1 / Cm') := by positivity
    have h6 : 0 ≤ A ^ Cm' * W := by positivity
    have h7 : 0 ≤ Cm * (A ^ Cm' * W) := mul_nonneg (by linarith) h6
    have hexp : Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) =
        2 * Cm * (A ^ Cm' * η ^ (1 / Cm')) + A ^ Cm' * η ^ (1 / Cm') +
          2 * Cm * (A ^ Cm' * W) + A ^ Cm' * W := by
      rw [hCm']; ring
    linarith
  have hb2 : Cm * A ^ Cm ≤ Cm' * A ^ Cm' :=
    mul_le_mul (by rw [hCm']; linarith) hAA' (by positivity) (by linarith)
  have hb1 : Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) :=
    mul_le_mul hb2 (by linarith) (by positivity) (by positivity)
  obtain ⟨T₁, T₂, h1, h2, hT⟩ := hmain a b Q₀ P Pk μ S Z ξ wit A η W A z₀ d x₀ x₁ κ tev hb hQ₀
    hP hPk hA ha hη hW (by linarith) hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowsrc hbox hdl
    hlres hκ hslope hev hsmallNb
  refine ⟨T₁, T₂, h1, h2, fun l => ?_⟩
  obtain ⟨T, hTm, hTb, hTf⟩ := hT l
  exact ⟨T, hTm, fun t ht => ⟨(hTb t ht).1.trans hb1, (hTb t ht).2.1.trans hb2,
    (hTb t ht).2.2.trans hb2⟩, hTf⟩

set_option maxHeartbeats 4000000 in
/-- **The steep broad engine, with a bound `Na` of the `|a|`-weighted rows.** On the whole box,
`|a|` times the cleared rows is bounded by `Na`; the smallness hypothesis pays for it. The row
size itself is unbounded: stage III is `engine_sheets_steep`. -/
theorem em_engine_main_steep_Na (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W Na : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W → 0 ≤ Na →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |a| * |eval z (clearedRow a b (Q₀ - P) e)| ≤ Na * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + Na) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Ce, hCe, hdich⟩ := engine_classes_dichotomy q hq
  obtain ⟨Cs, hCs, hsheets⟩ := engine_sheets_steep q hq
  obtain ⟨Ct, hCt, htests⟩ := engine_tests q hq
  obtain ⟨KR, hKR⟩ : ∃ KR : ℝ,
      KR = (64 * (((2 * q + 2 : ℕ) : ℝ) + 1)) ^ (3 * (2 * q + 2)) := ⟨_, rfl⟩
  have hKR1 : 1 ≤ KR := by
    rw [hKR]
    apply one_le_pow₀
    have : (0 : ℝ) ≤ ((2 * q + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = Ce + Cs + Ct + ((9 * (2 * q + 2) : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
  have h9D : (0 : ℝ) ≤ ((9 * (2 * q + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hEt1 : 1 ≤ Et := by rw [hEt]; linarith
  obtain ⟨c4, hc4def⟩ : ∃ c4 : ℝ, c4 = 2 * Ce * (2 * Ce + 1) * Cs * (4608 * KR) ^ 3 :=
    ⟨_, rfl⟩
  have hc4 : 0 ≤ c4 := by rw [hc4def]; positivity
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 1 + 42 * Ce + 2 * Ce + Cs * (1 + 21 * Ce * (2 * Ce + 1)) +
      c4 + Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) + Cs * 16 ^ Cs * (1 + 432 * KR) :=
    ⟨_, rfl⟩
  have hKb1 : 1 ≤ Kb := by
    have h0 : 0 ≤ 42 * Ce + 2 * Ce + Cs * (1 + 21 * Ce * (2 * Ce + 1)) + c4 +
        Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) + Cs * 16 ^ Cs * (1 + 432 * KR) := by
      positivity
    rw [hKb]; linarith
  obtain ⟨Cm, hCmdef⟩ : ∃ Cm : ℝ, Cm = Kb + 8 * Et + 4 + 2 * Ce := ⟨_, rfl⟩
  have hCm1 : 1 ≤ Cm := by rw [hCmdef]; linarith
  refine ⟨Cm, hCm1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W Na ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hNa hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowa hbox hdl hlres hκ hslope hev hsmall

  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hCm0 : 0 < Cm := by linarith
  have hCe0 : 0 < Ce := by linarith
  -- the powers of `A`
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ, Λ₀ = A ^ Et := ⟨_, rfl⟩
  have hpow : ∀ x : ℝ, x ≤ Et → A ^ x ≤ Λ₀ := fun x hx => by
    rw [hΛ₀]; exact Real.rpow_le_rpow_of_exponent_le hA1 hx
  have hΛ₀1 : 1 ≤ Λ₀ := by rw [hΛ₀]; exact Real.one_le_rpow hA1 (by linarith)
  have hΛ₀0 : 0 < Λ₀ := by linarith
  have hACe : A ^ Ce ≤ Λ₀ := hpow Ce (by rw [hEt]; linarith)
  have hACs : A ^ Cs ≤ Λ₀ := hpow Cs (by rw [hEt]; linarith)
  have hACt : A ^ Ct ≤ Λ₀ := hpow Ct (by rw [hEt]; linarith)
  have hAA : A ≤ Λ₀ := by
    have h := hpow 1 (by linarith)
    rwa [Real.rpow_one] at h
  have hA3 : A ^ (3 * (2 * q + 2)) ≤ Λ₀ := by
    rw [← Real.rpow_natCast]
    apply hpow
    rw [hEt]
    have : ((3 * (2 * q + 2) : ℕ) : ℝ) ≤ ((9 * (2 * q + 2) : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * (2 * q + 2) ≤ 9 * (2 * q + 2) by omega)
    linarith
  have hrmz : em_rmz q A ≤ KR * Λ₀ := by
    rw [hKR]
    exact (em_rmz_le q hA1).trans (mul_le_mul_of_nonneg_left hA3 (by positivity))
  have hrmz1 : 1 ≤ em_rmz q A := em_rmz_one_le q hA0.le
  have hACm : Λ₀ ^ 8 ≤ A ^ Cm := by
    rw [hΛ₀, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    apply Real.rpow_le_rpow_of_exponent_le hA1
    rw [hCmdef]; push_cast; linarith
  have hKbCm : Kb ≤ Cm := by rw [hCmdef]; linarith
  have hCmA : Kb * Λ₀ ^ 8 ≤ Cm * A ^ Cm :=
    mul_le_mul hKbCm hACm (by positivity) (by linarith)
  have hL1 : 1 ≤ Kb * Λ₀ ^ 8 := one_le_mul_of_one_le_of_one_le hKb1 (one_le_pow₀ hΛ₀1)
  have hcK : ∀ c : ℝ, 0 ≤ c → c ≤ Kb → ∀ k : ℕ, k ≤ 8 → c * Λ₀ ^ k ≤ Kb * Λ₀ ^ 8 :=
    fun c hc0 hcKb k hk => mul_le_mul hcKb (pow_le_pow_right₀ hΛ₀1 hk) (by positivity)
      (by linarith)
  -- the precision `ε = η^(1/Cm)`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η ^ (1 / Cm) := ⟨_, rfl⟩
  rw [← hεdef] at hsmall
  simp only [← hεdef]
  have hε0 : 0 < ε := by rw [hεdef]; exact Real.rpow_pos_of_pos hη _
  have hmaster : Kb * Λ₀ ^ 8 * (ε * (1 + Na) + W) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hCmA (by positivity)).trans hsmall
  have hmε : Kb * Λ₀ ^ 8 * ε ≤ 1 := by
    have : ε ≤ ε * (1 + Na) + W := by nlinarith
    calc Kb * Λ₀ ^ 8 * ε ≤ Kb * Λ₀ ^ 8 * (ε * (1 + Na) + W) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := hmaster
  have hε1 : ε ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := em_eta_le_one hη hCm1 (by rw [← hεdef]; exact hε1)
  have hηε : η ≤ ε := by rw [hεdef]; exact em_eta_le_root hη hη1 hCm1
  have hη4 : η ^ (1 / 4 : ℝ) ≤ ε := by
    rw [hεdef]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by norm_num) (by rw [hCmdef]; linarith))
  have hηCe : η ^ (1 / (2 * Ce)) ≤ ε := by
    rw [hεdef]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by linarith) (by rw [hCmdef]; linarith))
  -- the source rows
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hpos
  have hZbox : ∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    intro ω hω
    have hAi : 0 < A⁻¹ := by positivity
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (hZ ω hω i).1; simp only [Pi.zero_apply]; linarith
    · have := (hZ ω hω i).2; simp only [Pi.one_apply]; linarith
  have hg : (Q₀ - P).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans (max_le (hQ₀.trans (by omega)) hP)
  have hqm0 : ∀ y, 0 ≤ qmass (ec_rowMat a b (Q₀ - P) y) := fun y => by
    unfold qmass; positivity
  obtain ⟨Kf, hKf⟩ : ∃ K : ℝ, ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1,
      qmass (ec_rowMat a b (Q₀ - P) y) ≤ K := by
    refine ⟨12 * ∑ i, Submission.Lib.K4ChartLifting.coeffL1
      (clearedRow a b (Q₀ - P) (ec_sixDir i)),
      fun y hy => ec_qmass_le_of_six _ (ec_rowMat_isSymm a b _ y) _ fun i => ?_⟩
    have hy1 : ∀ k, |y k| ≤ 1 := fun k => abs_le.mpr
      ⟨by have := hy.1 k; simp only [Pi.zero_apply] at this; linarith,
        by have := hy.2 k; simpa using this⟩
    rw [← ec_eval_clearedRow]
    exact (Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 _ y hy1).trans
      (Finset.single_le_sum (f := fun j => Submission.Lib.K4ChartLifting.coeffL1
        (clearedRow a b (Q₀ - P) (ec_sixDir j)))
        (fun j _ => Submission.Lib.K4ChartLifting.coeffL1_nonneg _) (Finset.mem_univ i))
  have hfNa : ∀ ω ∈ S, |a| * qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ 21 * Na := by
    intro ω hω
    rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha0
    · rw [← ha0, zero_mul]; positivity
    · have ha0' : |a| ≠ 0 := ha0.ne'
      have h := ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b _ (Z ω)) (Na / |a|) (fun e => by
        rw [← ec_eval_clearedRow, div_mul_eq_mul_div, le_div_iff₀ ha0]
        have := hrowa (Z ω) (hZbox ω hω) e
        linarith)
      calc |a| * qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ |a| * (21 * (Na / |a|)) :=
            mul_le_mul_of_nonneg_left h ha0.le
        _ = 21 * Na := by field_simp
  obtain ⟨F, hFdef⟩ : ∃ F : Set ℝ, F = (fun ω => qmass (ec_rowMat a b (Q₀ - P) (Z ω))) '' S :=
    ⟨_, rfl⟩
  have hFbdd : BddAbove F :=
    ⟨Kf, by rw [hFdef]; rintro _ ⟨ω, hω, rfl⟩; exact hKf _ (hZbox ω hω)⟩
  have hFne : F.Nonempty := ⟨_, by rw [hFdef]; exact ⟨ω₀, hω₀, rfl⟩⟩
  obtain ⟨Nsup, hNsupdef⟩ : ∃ N : ℝ, N = sSup F := ⟨_, rfl⟩
  have hfle : ∀ ω ∈ S, qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ Nsup := fun ω hω => by
    rw [hNsupdef]; exact le_csSup hFbdd (by rw [hFdef]; exact ⟨ω, hω, rfl⟩)
  have hN0 : 0 ≤ Nsup := (hqm0 _).trans (hfle ω₀ hω₀)
  have haN : |a| * Nsup ≤ 21 * Na := by
    rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha0
    · rw [← ha0, zero_mul]; positivity
    · have ha0' : |a| ≠ 0 := ha0.ne'
      have h : Nsup ≤ 21 * Na / |a| := by
        rw [hNsupdef]
        refine csSup_le hFne ?_
        rw [hFdef]
        rintro _ ⟨ω, hω, rfl⟩
        show qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ 21 * Na / |a|
        rw [le_div_iff₀ ha0]
        have := hfNa ω hω
        linarith
      calc |a| * Nsup ≤ |a| * (21 * Na / |a|) := mul_le_mul_of_nonneg_left h ha0.le
        _ = 21 * Na := by field_simp
  have hsrc : ∀ ω ∈ S, ∀ e : Fin 3 → ℝ,
      |eval (Z ω) (clearedRow a b (Q₀ - P) e)| ≤ Nsup * (∑ i, |e i|) ^ 2 := by
    intro ω hω e
    rw [ec_eval_clearedRow]
    exact (ec_abs_qform_le _ _).trans (mul_le_mul_of_nonneg_right (hfle ω hω) (sq_nonneg _))
  have hboxrows := em_box_rows q a b (Q₀ - P) hb hg μ S Z A Nsup hA hpos hcap hZbox hN0 hsrc
  have hKbc : ∀ c : ℝ, c = 42 * Ce ∨ c = 2 * Ce ∨ c = Cs * (1 + 21 * Ce * (2 * Ce + 1)) ∨
      c = c4 ∨ c = Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) ∨
      c = Cs * 16 ^ Cs * (1 + 432 * KR) → c ≤ Kb := by
    intro c hc
    have h1 : 0 ≤ 42 * Ce := by positivity
    have h2 : 0 ≤ 2 * Ce := by positivity
    have h3 : 0 ≤ Cs * (1 + 21 * Ce * (2 * Ce + 1)) := by positivity
    have h5 : 0 ≤ Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) := by positivity
    have h6 : 0 ≤ Cs * 16 ^ Cs * (1 + 432 * KR) := by positivity
    rw [hKb]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hCtA : Ct * A ^ Ct ≤ Cm * A ^ Cm := by
    have h1 : Ct ≤ Kb := by
      have h0 : (1 : ℝ) ≤ 2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4 := by
        have : 0 ≤ Ce * (1 + 2 * Ce) + Cs + Cs * c4 := by positivity
        linarith
      exact (le_mul_of_one_le_right (by positivity) h0).trans
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have h3 := hcK Ct (by positivity) h1 1 (by norm_num)
    rw [pow_one] at h3
    have h4 : Ct * A ^ Ct ≤ Ct * Λ₀ := mul_le_mul_of_nonneg_left hACt (by positivity)
    linarith [hCmA]
  have h1C : (1 : ℝ) ≤ Cm * A ^ Cm := hL1.trans hCmA
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ε * (1 + Na) + W := ⟨_, rfl⟩
  rw [← hYdef] at hmaster
  have hεNa0 : 0 ≤ ε * Na := mul_nonneg hε0.le hNa
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hεWY : ε + W ≤ Y := by rw [hYdef]; linarith
  have hεNaY : ε * Na ≤ Y := by rw [hYdef]; linarith
  have hεW0 : 0 ≤ ε + W := by positivity
  have hACs0 : 0 < A ^ Cs := Real.rpow_pos_of_pos hA0 _
  have hACe0 : 0 < A ^ Ce := Real.rpow_pos_of_pos hA0 _
  have hACt0 : 0 < A ^ Ct := Real.rpow_pos_of_pos hA0 _
  have hΛε : Ce * Λ₀ * ε ≤ Ce * Λ₀ ^ 2 * ε := by
    have h3 : Λ₀ ≤ Λ₀ ^ 2 := le_self_pow₀ hΛ₀1 (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCe0.le) hε0.le
  have hfinal : Kb * Λ₀ ^ 8 * (ε + W) ≤ Cm * A ^ Cm * (ε + W) :=
    mul_le_mul_of_nonneg_right hCmA hεW0
  have hfinal1 : Kb * Λ₀ ^ 8 * (ε + W) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hεWY (by positivity)).trans hmaster
  by_cases hcurv : η ^ (1 / 4 : ℝ) < Nsup
  · -- the curved case: a near-maximal source point
    have h4pos : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη _
    have hNpos : 0 < Nsup := h4pos.trans hcurv
    obtain ⟨x, hxF, hxlt⟩ := exists_lt_of_lt_csSup hFne
      (show Nsup / 2 < sSup F by rw [← hNsupdef]; linarith)
    rw [hFdef] at hxF
    obtain ⟨ωs, hωs, rfl⟩ := hxF
    have hxs : Nsup / 2 < qmass (ec_rowMat a b (Q₀ - P) (Z ωs)) := hxlt
    obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η ^ (1 / 4 : ℝ) * Nsup := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 2 * Ce * A * η ^ (1 / (2 * Ce)) := ⟨_, rfl⟩
    have hηCe0 : 0 < η ^ (1 / (2 * Ce)) := Real.rpow_pos_of_pos hη _
    have hθ0 : 0 < θ := by rw [hθdef]; exact mul_pos h4pos hNpos
    have hs0 : 0 < s := by rw [hsdef]; positivity
    have hsε : s ≤ 2 * Ce * Λ₀ * ε := by
      rw [hsdef]
      have h1 : 2 * Ce * A ≤ 2 * Ce * Λ₀ := mul_le_mul_of_nonneg_left hAA (by positivity)
      calc 2 * Ce * A * η ^ (1 / (2 * Ce)) ≤ 2 * Ce * Λ₀ * η ^ (1 / (2 * Ce)) :=
            mul_le_mul_of_nonneg_right h1 hηCe0.le
        _ ≤ 2 * Ce * Λ₀ * ε := mul_le_mul_of_nonneg_left hηCe (by positivity)
    have hs1 : s ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        (hcK (2 * Ce) (by positivity) (hKbc _ (Or.inr (Or.inl rfl))) 1 (by norm_num)) hε0.le
      rw [pow_one] at h
      linarith
    have hdsmall : Ce * (A / s) ^ Ce * (η / θ + η) ≤ 1 := by
      rw [hsdef, hθdef]; exact em_dich_small hCe hA0 hη hη1 hcurv
    rcases hdich a b (Q₀ - P) P Pk μ S Z wit A η θ s Nsup hb hg hP hPk hA ha hη.le hθ0 hs0 hs1
      hN0 hPA hPkc hPk1 hpos hcap hZbox
      (fun ω hω => ⟨(hwit ω hω).1, (hwit ω hω).2.1, (hwit ω hω).2.2.1, (hwit ω hω).2.2.2.1,
        (hwit ω hω).2.2.2.2.1, hsrc ω hω⟩) hdsmall with
      ⟨M, P7, hMs, hMq, hMd, hP7, hP7s, hcls⟩ | hflat
    swap
    · -- the flat branch contradicts the near-maximal source point
      exfalso
      have hq := ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b (Q₀ - P) (Z ωs))
        (Ce * A ^ Ce * θ) (fun e => by
          rw [← ec_eval_clearedRow]; exact hflat _ (hZbox ωs hωs) e)
      have h42 := mul_le_mul_of_nonneg_right
        (hcK (42 * Ce) (by positivity) (hKbc _ (Or.inl rfl)) 1 (by norm_num)) hε0.le
      rw [pow_one] at h42
      have h42' : 42 * Ce * A ^ Ce * η ^ (1 / 4 : ℝ) ≤ 1 := by
        have h1 : 42 * Ce * A ^ Ce ≤ 42 * Ce * Λ₀ :=
          mul_le_mul_of_nonneg_left hACe (by positivity)
        have h2 := mul_le_mul h1 hη4 h4pos.le (by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h42' hNpos.le
      rw [hθdef] at hq
      linarith
    -- the curved branch: one conic class
    obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ℝ, ρ₀ = Ce * A ^ Ce * (s + η ^ (1 / 4 : ℝ)) := ⟨_, rfl⟩
    have hρ₀0 : 0 ≤ ρ₀ := by rw [hρ₀def]; positivity
    have hR₀ : Ce * A ^ Ce * (s * Nsup + θ) = ρ₀ * Nsup := by rw [hρ₀def, hθdef]; ring
    have hR₀0 : 0 ≤ ρ₀ * Nsup := mul_nonneg hρ₀0 hN0
    have hρε : ρ₀ ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε := by
      have h1 : ρ₀ ≤ Ce * Λ₀ * (2 * Ce * Λ₀ * ε + ε) := by
        rw [hρ₀def]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hACe hCe0.le) (add_le_add hsε hη4)
          (by positivity) (by positivity)
      linarith
    -- a direction where the cleared row at the source point is large
    obtain ⟨k, hk⟩ : ∃ k, Nsup / 24 < |qform (ec_rowMat a b (Q₀ - P) (Z ωs)) (ec_sixDir k)| := by
      by_contra hcon
      have := ec_qmass_le_of_six _ (ec_rowMat_isSymm a b (Q₀ - P) (Z ωs)) (Nsup / 24)
        (fun k => le_of_not_gt fun h => hcon ⟨k, h⟩)
      linarith
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∑ i, |ec_sixDir k i| := ⟨_, rfl⟩
    have hσ1 : 1 ≤ σ := by rw [hσdef]; exact em_sixDir_l1_ge k
    have hσ2 : σ ≤ 2 := by rw [hσdef]; exact ec_sixDir_l1 k
    have hσ0 : 0 < σ := by linarith
    have he1 : ∑ i, |σ⁻¹ * ec_sixDir k i| = 1 := by
      simp only [abs_mul, abs_inv, abs_of_pos hσ0]
      rw [← Finset.mul_sum, ← hσdef, inv_mul_cancel₀ hσ0.ne']
    have hrowe : Nsup / 96 ≤
        |eval (Z ωs) (clearedRow a b (Q₀ - P) (fun i => σ⁻¹ * ec_sixDir k i))| := by
      rw [ec_eval_clearedRow, em_qform_smul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hσi : 1 / 4 ≤ σ⁻¹ ^ 2 := by
        rw [inv_pow, one_div]
        have h := pow_le_pow_left₀ hσ0.le hσ2 2
        exact inv_anti₀ (by positivity) (by linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
      have := mul_le_mul hσi hk.le (by positivity) (by positivity)
      linarith
    -- stage III
    obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ, K₀ = 4608 * em_rmz q A := ⟨_, rfl⟩
    obtain ⟨Nc, hNcdef⟩ : ∃ Nc : ℝ, Nc = 48 * em_rmz q A * Nsup := ⟨_, rfl⟩
    have hK₀1 : 1 ≤ K₀ := by rw [hK₀def]; linarith
    have hK₀0 : 0 ≤ K₀ := by linarith
    have hNsNc : Nsup ≤ Nc := by
      rw [hNcdef]
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 48 * em_rmz q A by linarith) hN0
      linarith
    have hNcbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |eval z (clearedRow a b (Q₀ - P) e)| ≤ Nc * (∑ i, |e i|) ^ 2 := by
      rw [hNcdef]; exact hboxrows
    have hNcatt : Nc ≤ K₀ * (|eval (Z ωs) (clearedRow a b (Q₀ - P)
        (fun i => σ⁻¹ * ec_sixDir k i))| + ρ₀ * Nsup) := by
      rw [hNcdef, hK₀def]
      have h1 : 0 ≤ em_rmz q A := by linarith
      have h2 := mul_le_mul_of_nonneg_left hrowe h1
      have h3 := mul_nonneg h1 hR₀0
      linarith
    have hsm3 : Cs * A ^ Cs * (η + |a| * (ρ₀ * Nsup)) ≤ 1 := by
      have h1 : |a| * (ρ₀ * Nsup) ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε * (21 * Na) := by
        calc |a| * (ρ₀ * Nsup) = ρ₀ * (|a| * Nsup) := by ring
          _ ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε * (21 * Na) :=
            mul_le_mul hρε haN (by positivity) (by positivity)
      have hΛ2 : 1 ≤ Λ₀ ^ 2 := one_le_pow₀ hΛ₀1
      have h2 : ε ≤ Λ₀ ^ 2 * Y := by
        have := mul_le_mul_of_nonneg_right hΛ2 hY0; linarith
      have h3 : Λ₀ ^ 2 * (ε * Na) ≤ Λ₀ ^ 2 * Y :=
        mul_le_mul_of_nonneg_left hεNaY (by positivity)
      have h4 : Ce * (2 * Ce + 1) * (Λ₀ ^ 2 * (ε * Na)) ≤ Ce * (2 * Ce + 1) * (Λ₀ ^ 2 * Y) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : η + |a| * (ρ₀ * Nsup) ≤ (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 2 * Y := by
        linarith
      have h6 : Cs * A ^ Cs * (η + |a| * (ρ₀ * Nsup)) ≤
          Cs * (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 3 * Y := by
        calc Cs * A ^ Cs * (η + |a| * (ρ₀ * Nsup))
            ≤ Cs * Λ₀ * ((1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 2 * Y) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) h5 (by positivity)
                (by positivity)
          _ = Cs * (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 3 * Y := by ring
      have h7 := mul_le_mul_of_nonneg_right
        (hcK _ (by positivity) (hKbc _ (Or.inr (Or.inr (Or.inl rfl)))) 3 (by norm_num)) hY0
      linarith
    obtain ⟨ℓ, φ₂, μs, hℓ, hφ₂, hNcμ, -, htay, hcl⟩ := hsheets a b (Q₀ - P) M P7 (Z ωs)
      (ξ ωs) A η (ρ₀ * Nsup) Nc W K₀ z₀ d x₀ x₁ κ tev hb hg hA ha hη.le hR₀0 hW hMs hMq hMd
      hP7 hP7s hdisc (fun z hz i => (hcls z hz i).1.trans hR₀.le) (hZ ωs hωs)
      (hwit ωs hωs).2.2.2.2.2.1 (hwit ωs hωs).2.2.2.2.2.2 hK₀1 hNcbox
      ⟨fun i => σ⁻¹ * ec_sixDir k i, he1, hNcatt⟩ hbox hdl hlres hκ hslope hev hsm3
    -- absorbing the row error into the curvature
    obtain ⟨Xs, hXsdef⟩ : ∃ Xs : ℝ, Xs = Cs * A ^ Cs * K₀ ^ 3 := ⟨_, rfl⟩
    have hXs0 : 0 ≤ Xs := by rw [hXsdef]; positivity
    have hXsΛ : Xs ≤ Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4 := by
      have hK₀Λ : K₀ ≤ 4608 * KR * Λ₀ := by rw [hK₀def]; linarith
      rw [hXsdef]
      calc Cs * A ^ Cs * K₀ ^ 3 ≤ Cs * Λ₀ * (4608 * KR * Λ₀) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity))
              (pow_le_pow_left₀ hK₀0 hK₀Λ 3) (by positivity) (by positivity)
        _ = Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4 := by ring
    have hρXc : ρ₀ * Xs ≤ c4 / 2 * Λ₀ ^ 6 * ε := by
      calc ρ₀ * Xs ≤ (Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε) * (Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4) :=
            mul_le_mul hρε hXsΛ hXs0 (by positivity)
        _ = c4 / 2 * Λ₀ ^ 6 * ε := by rw [hc4def]; ring
    have hc4ε : c4 * Λ₀ ^ 6 * ε ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right
        (hcK c4 hc4 (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 6 (by norm_num)) hε0.le
      linarith
    have hρX : ρ₀ * Xs ≤ 1 / 2 := by linarith
    have hR₀μ : ρ₀ * Nsup ≤ 2 * ρ₀ * Xs * |μs| := by
      have h1 : ρ₀ * Nsup ≤ ρ₀ * Nc := mul_le_mul_of_nonneg_left hNsNc hρ₀0
      have h2 : ρ₀ * Nc ≤ ρ₀ * (Xs * (|μs| + ρ₀ * Nsup)) :=
        mul_le_mul_of_nonneg_left (by rw [hXsdef]; exact hNcμ) hρ₀0
      have h3 : ρ₀ * Xs * (ρ₀ * Nsup) ≤ 1 / 2 * (ρ₀ * Nsup) :=
        mul_le_mul_of_nonneg_right hρX hR₀0
      linarith
    obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = Cs * A ^ Cs * (η + W) := ⟨_, rfl⟩
    obtain ⟨E₁, hE₁def⟩ : ∃ E₁ : ℝ, E₁ = Cs * A ^ Cs * (2 * ρ₀ * Xs) := ⟨_, rfl⟩
    have hE₀0 : 0 ≤ E₀ := by rw [hE₀def]; positivity
    have hE₁0 : 0 ≤ E₁ := by rw [hE₁def]; positivity
    have hErr : Cs * A ^ Cs * (η + ρ₀ * Nsup + W) ≤ E₀ + E₁ * |μs| := by
      rw [hE₀def, hE₁def]
      have := mul_le_mul_of_nonneg_left hR₀μ (by positivity : (0 : ℝ) ≤ Cs * A ^ Cs)
      linarith
    have hErr' : Cs * A ^ Cs * (η + ρ₀ * Nsup) ≤ E₀ + E₁ * |μs| := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Cs * A ^ Cs)
      linarith
    -- stage IV
    obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = Λ₀ ^ 7 * (ε + W) := ⟨_, rfl⟩
    have hUk : ∀ k : ℕ, k ≤ 7 → Λ₀ ^ k * (ε + W) ≤ U := fun k hk => by
      rw [hUdef]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ₀1 hk) hεW0
    have hU0 := hUk 0 (by norm_num)
    have hU1 := hUk 1 (by norm_num)
    have hU2 := hUk 2 (by norm_num)
    have hU7 := hUk 7 le_rfl
    rw [pow_zero, one_mul] at hU0
    rw [pow_one] at hU1
    have hεU : ε ≤ U := by linarith
    have hWU : W ≤ U := by linarith
    have hΛ2U : Λ₀ ^ 2 * ε ≤ U := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Λ₀ ^ 2); linarith
    have hΛ7U : Λ₀ ^ 7 * ε ≤ U := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Λ₀ ^ 7); linarith
    have hJ' : Ce * A ^ Ce * (η + s) ≤ Ce * (1 + 2 * Ce) * U := by
      have h1 : Ce * A ^ Ce * (η + s) ≤ Ce * Λ₀ * (ε + 2 * Ce * Λ₀ * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACe hCe0.le) (add_le_add hηε hsε)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hΛ2U (by positivity : (0 : ℝ) ≤ Ce * (1 + 2 * Ce))
      linarith
    have hE₀U : E₀ ≤ Cs * U := by
      rw [hE₀def]
      have h1 : Cs * A ^ Cs * (η + W) ≤ Cs * Λ₀ * (ε + W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) (by linarith)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hU1 (by positivity : (0 : ℝ) ≤ Cs)
      linarith
    have hE₁U : E₁ ≤ Cs * c4 * U := by
      rw [hE₁def]
      have h1 : Cs * A ^ Cs * (2 * ρ₀ * Xs) ≤ Cs * Λ₀ * (c4 * Λ₀ ^ 6 * ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) (by linarith)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hΛ7U (by positivity : (0 : ℝ) ≤ Cs * c4)
      have h3 : Cs * Λ₀ * (c4 * Λ₀ ^ 6 * ε) = Cs * c4 * (Λ₀ ^ 7 * ε) := by ring
      linarith
    have hTst : Ct * A ^ Ct * (η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W) ≤
        Kb * Λ₀ ^ 8 * (ε + W) := by
      have h1 : η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W ≤
          (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U := by
        linarith
      have h2 : Ct * A ^ Ct * (η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W) ≤
          Ct * Λ₀ * ((2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hACt (by positivity)) h1 (by positivity)
          (by positivity)
      have h3 : Ct * Λ₀ * ((2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U) =
          Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * Λ₀ ^ 8 * (ε + W) := by
        rw [hUdef]; ring
      have h4 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) 8 le_rfl) hεW0
      linarith
    obtain ⟨T₁, T₂, hT₁, hT₂, hT⟩ := htests a b Q₀ P M P7 (Z ωs) ℓ φ₂ μs A η
      (Ce * A ^ Ce * (η + s)) E₀ E₁ W z₀ d x₀ x₁ κ tev hb hQ₀ hP hℓ hφ₂ hA ha hη.le
      (by positivity) hE₀0 hE₁0 hW hMs hMq hP7 hP7s (hZ ωs hωs) hPA
      (fun z hz i => (hcls z hz i).2) (fun z hz => (htay z hz).trans hErr')
      hbox hlres hκ hslope hev
      (fun l => by
        obtain ⟨h1, h2⟩ := hcl l
        exact ⟨fun h t ht => (h1 h t ht).trans hErr,
          fun h => ⟨(h2 h).1, fun t ht => ((h2 h).2 t ht).trans hErr⟩⟩)
      (hTst.trans hfinal1)
    refine ⟨T₁, T₂, hT₁, hT₂, fun l => ?_⟩
    obtain ⟨T, hTmem, hTb, hTf⟩ := hT l
    exact ⟨T, hTmem, fun t ht => ⟨(hTb t ht).1.trans (hTst.trans hfinal),
      (hTb t ht).2.1.trans hCtA, (hTb t ht).2.2.trans hCtA⟩, hTf⟩
  · -- the flat case: the cleared-row form is small on the whole box
    have hN4 : Nsup ≤ η ^ (1 / 4 : ℝ) := le_of_not_gt hcurv
    have hNε : Nsup ≤ ε := hN4.trans hη4
    obtain ⟨Nc, hNcdef⟩ : ∃ Nc : ℝ, Nc = 48 * em_rmz q A * Nsup := ⟨_, rfl⟩
    have hrmz0 : 0 ≤ em_rmz q A := by linarith
    have hNc0 : 0 ≤ Nc := by rw [hNcdef]; positivity
    have hNcbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |eval z (clearedRow a b (Q₀ - P) e)| ≤ Nc * (∑ i, |e i|) ^ 2 := by
      rw [hNcdef]; exact hboxrows
    have hNcε : Nc ≤ 48 * KR * Λ₀ * ε := by
      rw [hNcdef]
      calc 48 * em_rmz q A * Nsup ≤ 48 * (KR * Λ₀) * ε :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrmz (by norm_num)) hNε hN0 (by positivity)
        _ = 48 * KR * Λ₀ * ε := by ring
    have hA16 : 2 ≤ 16 * A := by linarith
    have hinv : (16 * A)⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 (by linarith)
    have hP7 : ∀ i, em_stdP i 0 = 1 ∧ ‖em_stdP i‖ ≤ 2 * (16 * A) ∧
        qform em_stdM (fun k => em_stdP i k) = 0 := fun i =>
      ⟨em_stdP_zero i, (em_stdP_norm i).trans (by linarith), em_stdP_qform i⟩
    have hP7s : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (2 * (16 * A))⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 =>
          (![em_stdP i, em_stdP j, em_stdP k] r) t)| := fun i j k hij hik hjk => by
      refine le_trans ?_ (em_stdP_det_abs i j k hij hik hjk)
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hMd : ((16 * A) ^ 760)⁻¹ ≤ |em_stdM.det| := by
      rw [em_stdM_det, abs_of_pos (by norm_num), one_div]
      refine inv_anti₀ (by norm_num) ?_
      exact (show (32 : ℝ) ≤ 16 * A by linarith).trans
        (le_self_pow₀ (by linarith) (by norm_num))
    have hrows9 : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
        |eval z (clearedRow a b (Q₀ - P) (fun k => em_stdP i k))| ≤ 9 * Nc := by
      intro z hz i
      have h1 : |eval z (clearedRow a b (Q₀ - P) (fun k => em_stdP i k))| ≤
          Nc * (∑ k, |em_stdP i k|) ^ 2 := hNcbox z hz _
      have h2 := em_stdP_l1 i
      have h3 : 0 ≤ ∑ k, |em_stdP i k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      have h4 : (∑ k, |em_stdP i k|) ^ 2 ≤ 9 := by
        have := pow_le_pow_left₀ h3 h2 2; linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
      have h5 := mul_le_mul_of_nonneg_left h4 hNc0
      linarith
    have hZ' : ∀ i, (16 * A)⁻¹ ≤ Z ω₀ i ∧ Z ω₀ i + (16 * A)⁻¹ ≤ 1 := fun i => by
      have h1 := hZ ω₀ hω₀ i
      exact ⟨hinv.trans h1.1, by linarith [h1.2]⟩
    have h16 : (16 * A) ^ Cs = 16 ^ Cs * A ^ Cs := Real.mul_rpow (by norm_num) hA0.le
    have h16Cs : 0 < (16 : ℝ) ^ Cs := Real.rpow_pos_of_pos (by norm_num) _
    have hErF : Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) ≤ Kb * Λ₀ ^ 8 * (ε + W) := by
      have h1 : η + 9 * Nc + W ≤ (1 + 432 * KR) * Λ₀ * (ε + W) := by
        have h2 : ε + W ≤ Λ₀ * (ε + W) := by
          have := mul_le_mul_of_nonneg_right hΛ₀1 hεW0; linarith
        have h3 : 432 * KR * (Λ₀ * ε) ≤ 432 * KR * (Λ₀ * (ε + W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hΛ₀0.le)
            (by positivity)
        linarith
      have h4 : Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) ≤
          Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) := by
        rw [h16]
        have h5 : Cs * (16 ^ Cs * A ^ Cs) ≤ Cs * (16 ^ Cs * Λ₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hACs h16Cs.le) (by positivity)
        calc Cs * (16 ^ Cs * A ^ Cs) * (η + 9 * Nc + W)
            ≤ Cs * (16 ^ Cs * Λ₀) * ((1 + 432 * KR) * Λ₀ * (ε + W)) :=
              mul_le_mul h5 h1 (by positivity) (by positivity)
          _ = Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) := by ring
      have h6 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) 2 (by norm_num)) hεW0
      have h7 : Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) =
          Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 2 * (ε + W) := by ring
      linarith
    have hsmF : Cs * (16 * A) ^ Cs * (η + |a| * (9 * Nc)) ≤ 1 := by
      have h2 : |a| * (9 * Nc) ≤ Λ₀ * (432 * KR * Λ₀ * ε) :=
        mul_le_mul (ha.trans hAA) (by linarith) (by positivity) hΛ₀0.le
      have h3 : ε ≤ Λ₀ ^ 2 * ε := le_mul_of_one_le_left hε0.le (one_le_pow₀ hΛ₀1)
      have h1 : η + |a| * (9 * Nc) ≤ (1 + 432 * KR) * Λ₀ ^ 2 * ε := by linarith
      have h5 : Cs * (16 ^ Cs * A ^ Cs) ≤ Cs * (16 ^ Cs * Λ₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hACs h16Cs.le) (by positivity)
      have h4 : Cs * (16 * A) ^ Cs * (η + |a| * (9 * Nc)) ≤
          Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 3 * ε := by
        rw [h16]
        calc Cs * (16 ^ Cs * A ^ Cs) * (η + |a| * (9 * Nc))
            ≤ Cs * (16 ^ Cs * Λ₀) * ((1 + 432 * KR) * Λ₀ ^ 2 * ε) :=
              mul_le_mul h5 h1 (by positivity) (by positivity)
          _ = Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 3 * ε := by ring
      have h6 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) 3 (by norm_num)) hε0.le
      linarith
    obtain ⟨ℓ, φ₂, μs, hℓ, hφ₂, -, -, -, hcl⟩ := hsheets a b (Q₀ - P) em_stdM em_stdP (Z ω₀)
      (ξ ω₀) (16 * A) η (9 * Nc) Nc W 1 z₀ d x₀ x₁ κ tev hb hg hA16 (by linarith) hη.le
      (by positivity) hW em_stdM_symm em_stdM_qmass hMd hP7 hP7s
      (fun z hz => (hdisc z hz).trans (by linarith)) hrows9 hZ' (hwit ω₀ hω₀).2.2.2.2.2.1
      (hinv.trans (hwit ω₀ hω₀).2.2.2.2.2.2) le_rfl hNcbox
      ⟨![1, 0, 0], by simp [Fin.sum_univ_three], by
        rw [one_mul]
        linarith [abs_nonneg (eval (Z ω₀) (clearedRow a b (Q₀ - P) ![1, 0, 0]))]⟩
      hbox (fun l i => (hdl l i).trans (by linarith)) hlres hκ
      (fun l t ht => (hslope l t ht).trans (by linarith))
      (fun l => ⟨(hev l).1, hinv.trans (hev l).2⟩) hsmF
    obtain ⟨T₁, T₂, hT₁, hT₂, hT⟩ := em_graph_tests a b ℓ φ₂ hb hℓ hφ₂ A
      (Cs * (16 * A) ^ Cs * (η + 9 * Nc + W)) hA z₀ d x₀ x₁ tev hcl
    have hErC := hErF.trans hfinal
    refine ⟨T₁, T₂, hT₁, hT₂, fun l => ?_⟩
    obtain ⟨T, hTmem, hTb, hTf⟩ := hT l
    exact ⟨T, hTmem, fun t ht => ⟨(hTb t ht).1.trans hErC, (hTb t ht).2.1.trans h1C,
      (hTb t ht).2.2.trans h1C⟩, hTf⟩

/-- The steep engine with the `|a|`-weighted rows bounded by `K A²` (`K` fixed): the
smallness hypothesis no longer depends on the rows. -/
theorem em_engine_main_K (q : ℕ) (hq : 3 ≤ q) (K : ℝ) (hK : 0 ≤ K) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |a| * |eval z (clearedRow a b (Q₀ - P) e)| ≤ K * A ^ 2 * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Cm, hCm1, hmain⟩ := em_engine_main_steep_Na q hq
  obtain ⟨Cm', hCm'⟩ : ∃ x : ℝ, x = (1 + K) * Cm + 2 := ⟨_, rfl⟩
  have hKCm : 0 ≤ K * Cm := mul_nonneg hK (by linarith)
  have hCm'1 : 1 ≤ Cm' := by rw [hCm']; nlinarith
  refine ⟨Cm', hCm'1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowa hbox hdl hlres hκ hslope hev hsmall
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have hu' : 1 ≤ A ^ Cm' := Real.one_le_rpow hA1 (by linarith)
  have hε'0 : 0 < η ^ (1 / Cm') := Real.rpow_pos_of_pos hη _
  have hε0 : 0 < η ^ (1 / Cm) := Real.rpow_pos_of_pos hη _
  have hε'1 : η ^ (1 / Cm') ≤ 1 := by
    have h1 : η ^ (1 / Cm') ≤ Cm' * A ^ Cm' * η ^ (1 / Cm') :=
      le_mul_of_one_le_left hε'0.le (one_le_mul_of_one_le_of_one_le hCm'1 hu')
    have h2 : Cm' * A ^ Cm' * η ^ (1 / Cm') ≤ Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hη1 : η ≤ 1 := em_eta_le_one hη hCm'1 hε'1
  have hεε' : η ^ (1 / Cm) ≤ η ^ (1 / Cm') :=
    Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by linarith) (by rw [hCm']; nlinarith))
  have hAA : A ^ Cm * A ^ 2 ≤ A ^ Cm' := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA0]
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by rw [hCm']; push_cast; nlinarith)
  have hAA' : A ^ Cm ≤ A ^ Cm' := (le_mul_of_one_le_right (by positivity) hA2).trans hAA
  have hsmallNa : Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + K * A ^ 2) + W) ≤ 1 := by
    have h1 : η ^ (1 / Cm) * (1 + K * A ^ 2) ≤ η ^ (1 / Cm') * ((1 + K) * A ^ 2) :=
      mul_le_mul hεε' (by nlinarith) (by positivity) hε'0.le
    have h2 : Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + K * A ^ 2)) ≤
        Cm * A ^ Cm * (η ^ (1 / Cm') * ((1 + K) * A ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 + K) * Cm * (A ^ Cm * A ^ 2) * η ^ (1 / Cm') ≤
        (1 + K) * Cm * A ^ Cm' * η ^ (1 / Cm') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA (by positivity)) hε'0.le
    have h4 : Cm * A ^ Cm * W ≤ Cm * A ^ Cm' * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA' (by linarith)) hW
    have h5 : 0 ≤ A ^ Cm' * η ^ (1 / Cm') := by positivity
    have h6 : 0 ≤ A ^ Cm' * W := by positivity
    have h7 : 0 ≤ K * Cm * (A ^ Cm' * W) := mul_nonneg hKCm h6
    have hexp : Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) =
        (1 + K) * Cm * A ^ Cm' * η ^ (1 / Cm') + 2 * (A ^ Cm' * η ^ (1 / Cm')) +
          Cm * (A ^ Cm' * W) + K * Cm * (A ^ Cm' * W) + 2 * (A ^ Cm' * W) := by
      rw [hCm']; ring
    nlinarith
  have hb2 : Cm * A ^ Cm ≤ Cm' * A ^ Cm' :=
    mul_le_mul (by rw [hCm']; nlinarith) hAA' (by positivity) (by linarith)
  have hb1 : Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) :=
    mul_le_mul hb2 (by linarith) (by positivity) (by positivity)
  obtain ⟨T₁, T₂, h1, h2, hT⟩ := hmain a b Q₀ P Pk μ S Z ξ wit A η W (K * A ^ 2) z₀ d x₀ x₁
    κ tev hb hQ₀ hP hPk hA ha hη hW (by positivity) hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowa
    hbox hdl hlres hκ hslope hev hsmallNa
  refine ⟨T₁, T₂, h1, h2, fun l => ?_⟩
  obtain ⟨T, hTm, hTb, hTf⟩ := hT l
  exact ⟨T, hTm, fun t ht => ⟨(hTb t ht).1.trans hb1, (hTb t ht).2.1.trans hb2,
    (hTb t ht).2.2.trans hb2⟩, hTf⟩

/-- **The broad engine, steep form.** As `engine_main`, with the cleared rows controlled only
through `|a|` times them on the whole box; the smallness hypothesis does not depend on the size
of the rows. -/
theorem engine_main_steep (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |a| * |eval z (clearedRow a b (Q₀ - P) e)| ≤ A * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Cm, hCm1, hmain⟩ := em_engine_main_K q hq 1 zero_le_one
  refine ⟨Cm, hCm1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowa hbox hdl hlres hκ hslope hev hsmall
  refine hmain a b Q₀ P Pk μ S Z ξ wit A η W z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW hPA
    hdisc hPkc hPk1 hpos hcap hZ hwit (fun z hz e => (hrowa z hz e).trans ?_) hbox hdl hlres hκ
    hslope hev hsmall
  have hAA : A ≤ 1 * A ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hAA (sq_nonneg _)

/-- **The broad engine, without a row hypothesis.** As `engine_main_steep`, the `|a|`-weighted
rows being bounded through the discriminant bound (`em_rows_of_disc`): this is the statement of
`engine_main` without its row hypothesis. -/
theorem engine_main_disc (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Kd, hKd, hrows⟩ := em_rows_of_disc q
  obtain ⟨Cm, hCm1, hmain⟩ := em_engine_main_K q hq Kd hKd
  refine ⟨Cm, hCm1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hPA hdisc hPkc hPk1 hpos hcap hZ hwit hbox hdl hlres hκ hslope hev hsmall
  have hg : (Q₀ - P).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans (max_le (hQ₀.trans (by omega)) hP)
  exact hmain a b Q₀ P Pk μ S Z ξ wit A η W z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW hPA
    hdisc hPkc hPk1 hpos hcap hZ hwit
    (hrows a b (Q₀ - P) A hb (es_disc_degree a (by omega) hb hg) (by linarith) hdisc)
    hbox hdl hlres hκ hslope hev hsmall

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction

