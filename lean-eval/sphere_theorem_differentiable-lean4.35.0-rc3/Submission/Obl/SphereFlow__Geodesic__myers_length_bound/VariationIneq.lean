import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Variation

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

set_option synthInstance.maxHeartbeats 400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {A : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative A ∞]

/-- The straight connector in the chart at `q`. -/
noncomputable def connCurve (I : ModelWithCorners ℝ E H) (q : M) (a b : E) : ℝ → M :=
  (extChartAt I q).symm ∘ fun u : ℝ ↦ a + u • (b - a)

theorem two_mul_mod_two (i : ℕ) : (2 * i) % 2 = 0 := by omega
theorem two_mul_div_two' (i : ℕ) : (2 * i) / 2 = i := by omega
theorem two_mul_add_one_mod_two (i : ℕ) : (2 * i + 1) % 2 = 1 := by omega
theorem two_mul_add_one_div_two (i : ℕ) : (2 * i + 1) / 2 = i := by omega

theorem varCurve_zero_field (Γ : E → E →L[ℝ] E →L[ℝ] E) (z : E) (s : ℝ) :
    varCurve Γ z 0 s = z := by
  simp [varCurve]

/-- **First and second variation inequalities** for a minimizing curve, in a chain of charts:
for every admissible piecewise coordinate field `V` vanishing at the ends, the first variation
vanishes and the second variation is nonnegative. -/
theorem variation_ineq (htor : A.torsion = 0) (hmet : IsMetricCompatible A)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {L : ℝ}
    (hmin : ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn 𝓘(ℝ) I 1 σ (Icc a b) →
      σ a = γ 0 → σ b = γ L → L ≤ ∫ u in a..b, speed (RiemannianBundle.g :
        Bundle.RiemannianMetric (TangentSpace I : M → Type _)) σ u)
    {N : ℕ} (hN : 0 < N) {tt : ℕ → ℝ} (ht0 : tt 0 = 0) (htN : tt N = L)
    (htmono : ∀ i < N, tt i < tt (i + 1)) {pp : ℕ → M} {η : ℝ} (hη : 0 < η)
    (hchart : ∀ i < N, ∀ τ ∈ Icc (tt i - η) (tt (i + 1) + η), γ τ ∈ (chartAt H (pp i)).source)
    (hunit : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), metricInChart (I := I) (pp i)
      (xcoord I (pp i) γ τ) (xvel I (pp i) γ τ) (xvel I (pp i) γ τ) = 1)
    {V V' : ℕ → ℝ → E}
    (hV : ∀ i < N, ∀ τ ∈ Ioo (tt i - η) (tt (i + 1) + η), HasDerivAt (V i) (V' i τ) τ)
    (hV' : ∀ i < N, ContinuousOn (V' i) (Ioo (tt i - η) (tt (i + 1) + η)))
    (hVa : V 0 0 = 0) (hVb : V (N - 1) L = 0)
    (hVm : ∀ i, i + 1 < N → V (i + 1) (tt (i + 1)) =
      fderiv ℝ (chartTrans I (pp i) (pp (i + 1))) (xcoord I (pp i) γ (tt (i + 1)))
        (V i (tt (i + 1)))) :
    (∑ i ∈ Finset.range N, ∫ τ in tt i..tt (i + 1), firstVar A (pp i) γ (V i) (V' i) τ) = 0 ∧
    0 ≤ ∑ i ∈ Finset.range N, ∫ τ in tt i..tt (i + 1), secondVar A (pp i) γ (V i) (V' i) τ := by
  set g := (RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) with hg
  set S₁ := ∑ i ∈ Finset.range N, ∫ τ in tt i..tt (i + 1), firstVar A (pp i) γ (V i) (V' i) τ
  set S₂ := ∑ i ∈ Finset.range N, ∫ τ in tt i..tt (i + 1), secondVar A (pp i) γ (V i) (V' i) τ
  -- monotonicity of the junction times
  have htle : ∀ i j, i ≤ j → j ≤ N → tt i ≤ tt j := by
    intro i j hij hjN
    induction j with
    | zero => rw [Nat.le_zero.mp hij]
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hij) with h | h
      · exact (ih (Nat.lt_succ_iff.mp h) (by omega)).trans (htmono j (by omega)).le
      · rw [h]
  have hL : 0 ≤ L := by rw [← htN, ← ht0]; exact htle 0 N (Nat.zero_le _) le_rfl
  -- junction data
  set z : ℕ → E := fun j ↦ xcoord I (pp j) γ (tt (j + 1)) with hz
  set c : ℕ → E := fun j ↦ xcoord I (pp (j + 1)) γ (tt (j + 1)) with hc
  have hmemI : ∀ i < N, ∀ τ ∈ Icc (tt i) (tt (i + 1)), τ ∈ Icc (tt i - η) (tt (i + 1) + η) :=
    fun i _ τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hjz : ∀ j, j + 1 < N → z j ∈ transDom I (pp j) (pp (j + 1)) := by
    intro j hj
    refine ⟨xcoord_mem_target (hchart j (by omega) _ (hmemI j (by omega) _
      ⟨(htmono j (by omega)).le, le_rfl⟩)), ?_⟩
    show (extChartAt I (pp j)).symm (extChartAt I (pp j) (γ (tt (j + 1)))) ∈
      (chartAt H (pp (j + 1))).source
    rw [(extChartAt I (pp j)).left_inv (by
      simpa only [extChartAt_source] using hchart j (by omega) _ (hmemI j (by omega) _
        ⟨(htmono j (by omega)).le, le_rfl⟩))]
    exact hchart (j + 1) hj _ (hmemI (j + 1) hj _ ⟨le_rfl, (htmono (j + 1) hj).le⟩)
  have hjc : ∀ j, j + 1 < N → chartTrans I (pp j) (pp (j + 1)) (z j) = c j := by
    intro j hj
    exact chartTrans_apply (hchart j (by omega) _ (hmemI j (by omega) _
      ⟨(htmono j (by omega)).le, le_rfl⟩))
  have hcen : ∀ j, j + 1 < N → c j ∈ (extChartAt I (pp (j + 1))).target := fun j hj ↦
    xcoord_mem_target (hchart (j + 1) hj _ (hmemI (j + 1) hj _ ⟨le_rfl, (htmono (j + 1) hj).le⟩))
  -- connector constants, independent of `ε`
  have hconn : ∀ j, j + 1 < N → ∃ r, r > 0 ∧ ∃ C, C ≥ 0 ∧ ∀ a b : E, ‖a - c j‖ < r / 4 →
      ‖b - c j‖ < r / 4 →
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) I 1 (connCurve I (pp (j + 1)) a b) u) ∧
      ContinuousOn (speed g (connCurve I (pp (j + 1)) a b)) (Icc 0 1) ∧
      ∫ u in (0 : ℝ)..1, speed g (connCurve I (pp (j + 1)) a b) u ≤ C * ‖b - a‖ := by
    intro j hj
    obtain ⟨r, hr, C, hC, h⟩ := connector_piece (I := I) (pp (j + 1)) (hcen j hj)
    exact ⟨r, hr, C, hC, h⟩
  choose! rr hrr CC hCC hconnP using hconn
  set Ctot := ∑ j ∈ Finset.range (N - 1), CC j with hCtot
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg (fun j hj ↦ hCC j (by
    have := Finset.mem_range.mp hj; omega))
  suffices hq : ∀ ε₀ > 0, ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → 0 ≤ s * (S₁ / 2) + s ^ 2 * (S₂ / 4 + ε₀) by
    obtain ⟨h1, h2⟩ := quad_nonneg hq
    exact ⟨by linarith, by linarith⟩
  intro ε₀ hε₀
  set ε := ε₀ / (L / 2 + Ctot + 1) with hε
  have hε0 : 0 < ε := div_pos hε₀ (by positivity)
  have hεb : ε * (L / 2 + Ctot) ≤ ε₀ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the main pieces
  obtain ⟨δM, hδM, hM⟩ := exists_common_delta (N := N) (fun i hi ↦
    main_piece htor hmet hγ (htmono i hi).le hη (hchart i hi) (hV i hi) (hV' i hi) (hunit i hi)
      hε0)
  -- the junctions
  have hjun : ∀ j < N - 1, ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ →
      varCurve (gammaInChart A (pp j)) (z j) (V j (tt (j + 1))) s ∈
        transDom I (pp j) (pp (j + 1)) ∧
      ‖chartTrans I (pp j) (pp (j + 1)) (varCurve (gammaInChart A (pp j)) (z j)
          (V j (tt (j + 1))) s) -
        varCurve (gammaInChart A (pp (j + 1))) (c j) (V (j + 1) (tt (j + 1))) s‖ ≤ ε * s ^ 2 ∧
      ‖chartTrans I (pp j) (pp (j + 1)) (varCurve (gammaInChart A (pp j)) (z j)
          (V j (tt (j + 1))) s) - c j‖ < rr j / 4 ∧
      ‖varCurve (gammaInChart A (pp (j + 1))) (c j) (V (j + 1) (tt (j + 1))) s - c j‖ <
        rr j / 4 := by
    intro j hj'
    have hj : j + 1 < N := by omega
    obtain ⟨δ₁, hδ₁, h₁⟩ := junction_gap A (hjz j hj) (V j (tt (j + 1))) hε0
    have hA : ContinuousAt (fun s ↦ chartTrans I (pp j) (pp (j + 1))
        (varCurve (gammaInChart A (pp j)) (z j) (V j (tt (j + 1))) s)) 0 := by
      apply ContinuousAt.comp_of_eq (contDiffAt_chartTrans (hjz j hj)).continuousAt
        (continuous_varCurve _ _ _).continuousAt
      exact varCurve_zero _ _ _
    have hB : Continuous (fun s ↦ varCurve (gammaInChart A (pp (j + 1))) (c j)
        (V (j + 1) (tt (j + 1))) s) := continuous_varCurve _ _ _
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hA (rr j / 4) (by linarith [hrr j hj])
    obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.continuousAt_iff.mp hB.continuousAt (rr j / 4)
      (by linarith [hrr j hj])
    refine ⟨min δ₁ (min (δ₂ / 2) (δ₃ / 2)), by positivity, fun s hs ↦ ?_⟩
    have hs1 : |s| ≤ δ₁ := hs.trans (min_le_left _ _)
    have hs2 : |s| < δ₂ := by
      have := hs.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    have hs3 : |s| < δ₃ := by
      have := hs.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
    obtain ⟨hm, hgap⟩ := h₁ s hs1
    rw [hjc j hj, ← hVm j hj] at hgap
    refine ⟨hm, hgap, ?_, ?_⟩
    · have := h₂ (show dist s 0 < δ₂ by simpa [Real.dist_eq] using hs2)
      rw [dist_eq_norm] at this
      simpa only [varCurve_zero, hjc j hj] using this
    · have := h₃ (show dist s 0 < δ₃ by simpa [Real.dist_eq] using hs3)
      rw [dist_eq_norm] at this
      simpa only [varCurve_zero] using this
  obtain ⟨δJ, hδJ, hJ⟩ := exists_common_delta hjun
  refine ⟨min δM δJ, lt_min hδM hδJ, fun s hs ↦ ?_⟩
  have hsM : |s| ≤ δM := hs.trans (min_le_left _ _)
  have hsJ : |s| ≤ δJ := hs.trans (min_le_right _ _)
  -- the pieces of the competitor
  set mc : ℕ → ℝ → M := fun i ↦ mainCurve A (pp i) γ (V i) s with hmc
  set Aj : ℕ → E := fun j ↦ chartTrans I (pp j) (pp (j + 1))
    (varCurve (gammaInChart A (pp j)) (z j) (V j (tt (j + 1))) s) with hAj
  set Bj : ℕ → E := fun j ↦
    varCurve (gammaInChart A (pp (j + 1))) (c j) (V (j + 1) (tt (j + 1))) s with hBj
  set cc : ℕ → ℝ → M := fun j ↦ connCurve I (pp (j + 1)) (Aj j) (Bj j) with hcc
  set cv : ℕ → ℝ → M := fun k ↦ if k % 2 = 0 then mc (k / 2) else cc (k / 2) with hcv
  set av : ℕ → ℝ := fun k ↦ if k % 2 = 0 then tt (k / 2) else 0 with hav
  set bv : ℕ → ℝ := fun k ↦ if k % 2 = 0 then tt (k / 2 + 1) else 1 with hbv
  have cv_e : ∀ i, cv (2 * i) = mc i := fun i ↦ by
    simp only [hcv, two_mul_mod_two, two_mul_div_two', ite_true]
  have cv_o : ∀ i, cv (2 * i + 1) = cc i := fun i ↦ by
    simp only [hcv, two_mul_add_one_mod_two, two_mul_add_one_div_two]; simp
  have av_e : ∀ i, av (2 * i) = tt i := fun i ↦ by
    simp only [hav, two_mul_mod_two, two_mul_div_two', ite_true]
  have av_o : ∀ i, av (2 * i + 1) = 0 := fun i ↦ by
    simp only [hav, two_mul_add_one_mod_two]; simp
  have bv_e : ∀ i, bv (2 * i) = tt (i + 1) := fun i ↦ by
    simp only [hbv, two_mul_mod_two, two_mul_div_two', ite_true]
  have bv_o : ∀ i, bv (2 * i + 1) = 1 := fun i ↦ by
    simp only [hbv, two_mul_add_one_mod_two]; simp
  have hcases : ∀ k < 2 * N - 1, (∃ i < N, k = 2 * i) ∨ (∃ j, j + 1 < N ∧ k = 2 * j + 1) := by
    intro k hk
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact Or.inl ⟨i, by omega, rfl⟩
    · exact Or.inr ⟨i, by omega, rfl⟩
  have hn : 0 < 2 * N - 1 := by omega
  have hab' : ∀ k < 2 * N - 1, av k ≤ bv k := by
    intro k hk
    rcases hcases k hk with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [av_e, bv_e]; exact (htmono i hi).le
    · rw [av_o, bv_o]; norm_num
  have hconnj : ∀ j, j + 1 < N →
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) I 1 (cc j) u) ∧
      ContinuousOn (speed g (cc j)) (Icc 0 1) ∧
      ∫ u in (0 : ℝ)..1, speed g (cc j) u ≤ CC j * ‖Bj j - Aj j‖ := fun j hj ↦
    hconnP j hj (Aj j) (Bj j) (hJ j (by omega) s hsJ).2.2.1 (hJ j (by omega) s hsJ).2.2.2
  have hcv' : ∀ k < 2 * N - 1, ∀ t ∈ Icc (av k) (bv k), ContMDiffAt 𝓘(ℝ) I 1 (cv k) t := by
    intro k hk t ht
    rcases hcases k hk with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [cv_e]; rw [av_e, bv_e] at ht; exact (hM i hi s hsM).2.1 t ht
    · rw [cv_o]; rw [av_o, bv_o] at ht; exact (hconnj j hj).1 t ht
  have hS' : ∀ k < 2 * N - 1, ContinuousOn (speed g (cv k)) (Icc (av k) (bv k)) := by
    intro k hk
    rcases hcases k hk with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [cv_e, av_e, bv_e]; exact (hM i hi s hsM).2.2.1
    · rw [cv_o, av_o, bv_o]; exact (hconnj j hj).2.1
  have hmatch' : ∀ k, k + 1 < 2 * N - 1 → cv k (bv k) = cv (k + 1) (av (k + 1)) := by
    intro k hk
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : i + 1 < N := by omega
      rw [cv_e, bv_e, cv_o, av_o]
      have hmem := (hJ i (by omega) s hsJ).1
      simp only [hmc, hcc, connCurve, mainCurve, Function.comp_apply, zero_smul, add_zero, hAj,
        chartTrans]
      have hm2 : (extChartAt I (pp i)).symm
          (varCurve (gammaInChart A (pp i)) (z i) (V i (tt (i + 1))) s) ∈
          (extChartAt I (pp (i + 1))).source := by
        rw [extChartAt_source]; exact hmem.2
      rw [(extChartAt I (pp (i + 1))).left_inv hm2]
    · have hi : i + 1 < N := by omega
      rw [cv_o, bv_o, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, cv_e, av_e]
      simp only [hmc, hcc, connCurve, mainCurve, Function.comp_apply, one_smul, hBj]
      congr 1
      abel
  obtain ⟨hσC, hσ0, hσn, hlen⟩ := concat_length g hn cv av bv hab' hcv' hmatch' hS'
  have hγ0 : γ 0 ∈ (chartAt H (pp 0)).source :=
    hchart 0 hN 0 ⟨by rw [ht0]; linarith, by linarith [ht0, htmono 0 hN]⟩
  have hγL : γ L ∈ (chartAt H (pp (N - 1))).source := by
    have h1 := hchart (N - 1) (by omega) L
    have h2 := htmono (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega, htN] at h1 h2
    exact h1 ⟨by linarith, by linarith⟩
  have hσ0' : concatCurve (2 * N - 1) cv av bv 0 = γ 0 := by
    rw [hσ0, show (0 : ℕ) = 2 * 0 by rfl, cv_e, av_e, ht0]
    simp only [hmc, mainCurve, Function.comp_apply, hVa, varCurve_zero_field]
    exact (extChartAt I (pp 0)).left_inv (by simpa only [extChartAt_source] using hγ0)
  have hσn' : concatCurve (2 * N - 1) cv av bv ((2 * N - 1 : ℕ) : ℝ) = γ L := by
    rw [hσn, show 2 * N - 1 - 1 = 2 * (N - 1) by omega, cv_e, bv_e,
      show N - 1 + 1 = N by omega, htN]
    simp only [hmc, mainCurve, Function.comp_apply, hVb, varCurve_zero_field]
    exact (extChartAt I (pp (N - 1))).left_inv (by simpa only [extChartAt_source] using hγL)
  have hLle := hmin _ 0 _ (Nat.cast_nonneg _) hσC hσ0' hσn'
  rw [hlen, sum_range_interleave hN] at hLle
  -- bound the pieces
  have hmainb : ∑ i ∈ Finset.range N, (∫ t in av (2 * i)..bv (2 * i), speed g (cv (2 * i)) t) ≤
      ∑ i ∈ Finset.range N, ((tt (i + 1) - tt i) * (1 + ε * s ^ 2 / 2) +
        s / 2 * (∫ τ in tt i..tt (i + 1), firstVar A (pp i) γ (V i) (V' i) τ) +
        s ^ 2 / 4 * ∫ τ in tt i..tt (i + 1), secondVar A (pp i) γ (V i) (V' i) τ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [cv_e, av_e, bv_e]
    exact (hM i hi' s hsM).2.2.2
  have hconnb : ∑ j ∈ Finset.range (N - 1),
      (∫ t in av (2 * j + 1)..bv (2 * j + 1), speed g (cv (2 * j + 1)) t) ≤ Ctot * (ε * s ^ 2) := by
    rw [hCtot, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j + 1 < N := by have := Finset.mem_range.mp hj; omega
    rw [cv_o, av_o, bv_o]
    refine (hconnj j hj').2.2.trans ?_
    have hgap := (hJ j (by omega) s hsJ).2.1
    rw [norm_sub_rev] at hgap
    exact mul_le_mul_of_nonneg_left hgap (hCC j hj')
  have htel : ∑ i ∈ Finset.range N, (tt (i + 1) - tt i) = L := by
    rw [Finset.sum_range_sub, htN, ht0, sub_zero]
  have hsum : ∑ i ∈ Finset.range N, ((tt (i + 1) - tt i) * (1 + ε * s ^ 2 / 2) +
        s / 2 * (∫ τ in tt i..tt (i + 1), firstVar A (pp i) γ (V i) (V' i) τ) +
        s ^ 2 / 4 * ∫ τ in tt i..tt (i + 1), secondVar A (pp i) γ (V i) (V' i) τ) =
      L * (1 + ε * s ^ 2 / 2) + s / 2 * S₁ + s ^ 2 / 4 * S₂ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, htel,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum] at hmainb
  have hεs : 0 ≤ s ^ 2 * (ε₀ - ε * (L / 2 + Ctot)) := mul_nonneg (sq_nonneg s) (by linarith)
  nlinarith

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
