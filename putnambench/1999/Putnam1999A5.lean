import Mathlib

open Filter Topology Metric MeasureTheory Polynomial
open scoped BigOperators

private abbrev Putnam1999A5CoeffSpace := Fin 2000 → ℝ

private noncomputable def putnam_1999_a5_val (v : Putnam1999A5CoeffSpace) (x : ℝ) : ℝ :=
  ∑ i : Fin 2000, v i * x ^ (i : ℕ)

private noncomputable def putnam_1999_a5_polyOfVec
    (v : Putnam1999A5CoeffSpace) : Polynomial ℝ :=
  (((Polynomial.degreeLTEquiv ℝ 2000).symm v : Polynomial.degreeLT ℝ 2000) :
    Polynomial ℝ)

private lemma putnam_1999_a5_polyOfVec_mem (v : Putnam1999A5CoeffSpace) :
    putnam_1999_a5_polyOfVec v ∈ Polynomial.degreeLT ℝ 2000 := by
  dsimp [putnam_1999_a5_polyOfVec]
  exact Subtype.property _

private lemma putnam_1999_a5_polyOfVec_eval (v : Putnam1999A5CoeffSpace) (x : ℝ) :
    (putnam_1999_a5_polyOfVec v).eval x = putnam_1999_a5_val v x := by
  have hmem : putnam_1999_a5_polyOfVec v ∈ Polynomial.degreeLT ℝ 2000 :=
    putnam_1999_a5_polyOfVec_mem v
  have h := Polynomial.eval_eq_sum_degreeLTEquiv hmem x
  simpa [putnam_1999_a5_polyOfVec, putnam_1999_a5_val] using h

private lemma putnam_1999_a5_polyOfVec_eq_zero_iff (v : Putnam1999A5CoeffSpace) :
    putnam_1999_a5_polyOfVec v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsub :
        ((Polynomial.degreeLTEquiv ℝ 2000).symm v : Polynomial.degreeLT ℝ 2000) = 0 := by
      ext n
      simpa [putnam_1999_a5_polyOfVec] using
        congrArg (fun p : Polynomial ℝ => p.coeff n) h
    have := congrArg (Polynomial.degreeLTEquiv ℝ 2000) hsub
    simpa using this
  · intro h
    simp [putnam_1999_a5_polyOfVec, h]

private noncomputable def putnam_1999_a5_grid (i : Fin 2000) : ℝ :=
  ((i : ℕ) : ℝ) / 2000

private lemma putnam_1999_a5_grid_inj : Function.Injective putnam_1999_a5_grid := by
  intro i j h
  apply Fin.ext
  have hreal : (((i : ℕ) : ℝ) = ((j : ℕ) : ℝ)) := by
    dsimp [putnam_1999_a5_grid] at h
    nlinarith
  exact_mod_cast hreal

private lemma putnam_1999_a5_grid_mem_Ioo (i : Fin 2000) :
    putnam_1999_a5_grid i ∈ Set.Ioo (-1 : ℝ) 1 := by
  constructor
  · have hnonneg : (0 : ℝ) ≤ putnam_1999_a5_grid i := by
      dsimp [putnam_1999_a5_grid]
      positivity
    linarith
  · dsimp [putnam_1999_a5_grid]
    have hi_lt : (((i : ℕ) : ℝ) < 2000) := by exact_mod_cast i.2
    nlinarith

private lemma putnam_1999_a5_exists_grid_ne_of_ne {v : Putnam1999A5CoeffSpace}
    (hv : v ≠ 0) : ∃ i : Fin 2000, putnam_1999_a5_val v (putnam_1999_a5_grid i) ≠ 0 := by
  by_contra h
  push_neg at h
  have hpoly_zero : putnam_1999_a5_polyOfVec v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (putnam_1999_a5_polyOfVec v) putnam_1999_a5_grid_inj
    · intro i
      rw [putnam_1999_a5_polyOfVec_eval]
      exact h i
    · rw [Fintype.card_fin]
      have hdeg : (putnam_1999_a5_polyOfVec v).degree < (2000 : WithBot ℕ) :=
        Polynomial.mem_degreeLT.mp (putnam_1999_a5_polyOfVec_mem v)
      by_cases hp : putnam_1999_a5_polyOfVec v = 0
      · simp [hp]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp).2 hdeg
  exact hv ((putnam_1999_a5_polyOfVec_eq_zero_iff v).mp hpoly_zero)

private noncomputable def putnam_1999_a5_B (v : Putnam1999A5CoeffSpace) : ℝ :=
  ∫ x in (-1)..1, ‖putnam_1999_a5_val v x‖

private lemma putnam_1999_a5_val_continuous_uncurry :
    Continuous (fun p : Putnam1999A5CoeffSpace × ℝ => putnam_1999_a5_val p.1 p.2) := by
  unfold putnam_1999_a5_val
  fun_prop

private lemma putnam_1999_a5_val_continuous_right (v : Putnam1999A5CoeffSpace) :
    Continuous fun x : ℝ => putnam_1999_a5_val v x := by
  simpa [Function.comp_def] using
    putnam_1999_a5_val_continuous_uncurry.comp
      (by fun_prop : Continuous fun x : ℝ => (v, x))

private lemma putnam_1999_a5_B_pos_of_ne {v : Putnam1999A5CoeffSpace} (hv : v ≠ 0) :
    0 < putnam_1999_a5_B v := by
  obtain ⟨i, hi⟩ := putnam_1999_a5_exists_grid_ne_of_ne hv
  let f : ℝ → ℝ := fun x => ‖putnam_1999_a5_val v x‖
  have hfcont : Continuous f := (putnam_1999_a5_val_continuous_right v).norm
  have hfx_ne : f (putnam_1999_a5_grid i) ≠ 0 := by
    dsimp [f]
    simpa [norm_eq_zero] using hi
  have hsupp_nhds : Function.support f ∈ 𝓝 (putnam_1999_a5_grid i) := by
    simpa [Function.support] using hfcont.continuousAt.eventually_ne hfx_ne
  have hIoo_nhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (putnam_1999_a5_grid i) :=
    isOpen_Ioo.mem_nhds (putnam_1999_a5_grid_mem_Ioo i)
  have hIoc_nhds : Set.Ioc (-1 : ℝ) 1 ∈ 𝓝 (putnam_1999_a5_grid i) :=
    Filter.mem_of_superset hIoo_nhds Set.Ioo_subset_Ioc_self
  have hsupp_measure :
      0 < MeasureTheory.volume (Function.support f ∩ Set.Ioc (-1 : ℝ) 1) :=
    MeasureTheory.Measure.measure_pos_of_mem_nhds MeasureTheory.volume
      (Filter.inter_mem hsupp_nhds hIoc_nhds)
  have hf_nonneg : 0 ≤ᵐ[MeasureTheory.volume] f :=
    Filter.Eventually.of_forall fun x => norm_nonneg _
  have hf_int : IntervalIntegrable f MeasureTheory.volume (-1 : ℝ) 1 :=
    hfcont.intervalIntegrable _ _
  dsimp [putnam_1999_a5_B, f]
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae hf_nonneg hf_int).2
    ⟨by norm_num, hsupp_measure⟩

private lemma putnam_1999_a5_val_smul (a : ℝ) (v : Putnam1999A5CoeffSpace) (x : ℝ) :
    putnam_1999_a5_val (a • v) x = a * putnam_1999_a5_val v x := by
  simp [putnam_1999_a5_val, Finset.mul_sum, mul_assoc]

private lemma putnam_1999_a5_B_continuous : Continuous putnam_1999_a5_B := by
  simpa [putnam_1999_a5_B] using
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun v : Putnam1999A5CoeffSpace => fun x : ℝ => ‖putnam_1999_a5_val v x‖)
      (by
        simpa [Function.uncurry] using putnam_1999_a5_val_continuous_uncurry.norm)
      (-1 : ℝ) (1 : ℝ))

private noncomputable def putnam_1999_a5_A (v : Putnam1999A5CoeffSpace) : ℝ :=
  ‖putnam_1999_a5_val v 0‖

private lemma putnam_1999_a5_A_continuous : Continuous putnam_1999_a5_A := by
  unfold putnam_1999_a5_A putnam_1999_a5_val
  fun_prop

private lemma putnam_1999_a5_A_zero : putnam_1999_a5_A (0 : Putnam1999A5CoeffSpace) = 0 := by
  simp [putnam_1999_a5_A, putnam_1999_a5_val]

private lemma putnam_1999_a5_B_zero : putnam_1999_a5_B (0 : Putnam1999A5CoeffSpace) = 0 := by
  simp [putnam_1999_a5_B, putnam_1999_a5_val]

private lemma putnam_1999_a5_B_smul (a : ℝ) (v : Putnam1999A5CoeffSpace) :
    putnam_1999_a5_B (a • v) = ‖a‖ * putnam_1999_a5_B v := by
  simp only [putnam_1999_a5_B, putnam_1999_a5_val_smul, norm_mul]
  rw [intervalIntegral.integral_const_mul]

private lemma putnam_1999_a5_A_smul (a : ℝ) (v : Putnam1999A5CoeffSpace) :
    putnam_1999_a5_A (a • v) = ‖a‖ * putnam_1999_a5_A v := by
  simp [putnam_1999_a5_A, putnam_1999_a5_val_smul, norm_mul]

private lemma putnam_1999_a5_sphere_ne_zero {v : Putnam1999A5CoeffSpace}
    (hv : v ∈ Metric.sphere (0 : Putnam1999A5CoeffSpace) 1) : v ≠ 0 := by
  have hvnorm : ‖v‖ = 1 := (mem_sphere_zero_iff_norm).mp hv
  intro hzero
  rw [hzero, norm_zero] at hvnorm
  norm_num at hvnorm

private theorem putnam_1999_a5_exists_coeff_bound :
    ∃ C : ℝ, ∀ v : Putnam1999A5CoeffSpace,
      putnam_1999_a5_A v ≤ C * putnam_1999_a5_B v := by
  let S : Set Putnam1999A5CoeffSpace := Metric.sphere (0 : Putnam1999A5CoeffSpace) 1
  have hScompact : IsCompact S := isCompact_sphere (0 : Putnam1999A5CoeffSpace) 1
  have hratio_cont :
      ContinuousOn (fun v : Putnam1999A5CoeffSpace =>
        putnam_1999_a5_A v / putnam_1999_a5_B v) S := by
    exact putnam_1999_a5_A_continuous.continuousOn.div
      putnam_1999_a5_B_continuous.continuousOn
      (fun v hv => (putnam_1999_a5_B_pos_of_ne (putnam_1999_a5_sphere_ne_zero hv)).ne')
  rcases bddAbove_def.mp (hScompact.bddAbove_image hratio_cont) with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro v
  by_cases hvzero : v = 0
  · subst v
    rw [putnam_1999_a5_A_zero, putnam_1999_a5_B_zero, mul_zero]
  · let r : ℝ := ‖v‖
    have hrpos : 0 < r := by
      dsimp [r]
      exact norm_pos_iff.mpr hvzero
    let u : Putnam1999A5CoeffSpace := r⁻¹ • v
    have hunorm : ‖u‖ = 1 := by
      dsimp [u, r]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v)]
      field_simp [ne_of_gt hrpos]
    have huS : u ∈ S := by
      dsimp [S]
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
      exact hunorm
    have hBu_pos : 0 < putnam_1999_a5_B u :=
      putnam_1999_a5_B_pos_of_ne (putnam_1999_a5_sphere_ne_zero huS)
    have hratio_le : putnam_1999_a5_A u / putnam_1999_a5_B u ≤ C :=
      hC (putnam_1999_a5_A u / putnam_1999_a5_B u) ⟨u, huS, rfl⟩
    have hu_bound : putnam_1999_a5_A u ≤ C * putnam_1999_a5_B u :=
      (div_le_iff₀ hBu_pos).mp hratio_le
    have hv_eq : v = r • u := by
      dsimp [u, r]
      rw [smul_inv_smul₀]
      exact ne_of_gt hrpos
    calc
      putnam_1999_a5_A v = r * putnam_1999_a5_A u := by
        rw [hv_eq, putnam_1999_a5_A_smul, Real.norm_of_nonneg (le_of_lt hrpos)]
      _ ≤ r * (C * putnam_1999_a5_B u) :=
        mul_le_mul_of_nonneg_left hu_bound (le_of_lt hrpos)
      _ = C * (r * putnam_1999_a5_B u) := by ring
      _ = C * putnam_1999_a5_B v := by
        have hBv : putnam_1999_a5_B v = r * putnam_1999_a5_B u := by
          rw [hv_eq, putnam_1999_a5_B_smul, Real.norm_of_nonneg (le_of_lt hrpos)]
        rw [hBv]

/--
Prove that there is a constant $C$ such that, if $p(x)$ is a polynomial of degree 1999, then \[|p(0)|\leq C \int_{-1}^1 |p(x)|\,dx.\]
-/
theorem putnam_1999_a5
: ∃ C : ℝ, ∀ p : Polynomial ℝ, p.degree = 1999 → ‖p.eval 0‖ ≤ C * ∫ x in (-1)..1, ‖p.eval x‖ :=
by
  rcases putnam_1999_a5_exists_coeff_bound with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro p hpdeg
  have hp_mem : p ∈ Polynomial.degreeLT ℝ 2000 := by
    rw [Polynomial.mem_degreeLT, hpdeg]
    norm_num
  let v : Putnam1999A5CoeffSpace := Polynomial.degreeLTEquiv ℝ 2000 ⟨p, hp_mem⟩
  have hp_eval (x : ℝ) : p.eval x = putnam_1999_a5_val v x := by
    simpa [v, putnam_1999_a5_val] using Polynomial.eval_eq_sum_degreeLTEquiv hp_mem x
  have hAeq : putnam_1999_a5_A v = ‖p.eval 0‖ := by
    rw [putnam_1999_a5_A, ← hp_eval 0]
  have hBeq : putnam_1999_a5_B v = ∫ x in (-1)..1, ‖p.eval x‖ := by
    dsimp [putnam_1999_a5_B]
    apply intervalIntegral.integral_congr
    intro x hx
    change ‖putnam_1999_a5_val v x‖ = ‖p.eval x‖
    rw [← hp_eval x]
  calc
    ‖p.eval 0‖ = putnam_1999_a5_A v := hAeq.symm
    _ ≤ C * putnam_1999_a5_B v := hC v
    _ = C * ∫ x in (-1)..1, ‖p.eval x‖ := by rw [hBeq]
