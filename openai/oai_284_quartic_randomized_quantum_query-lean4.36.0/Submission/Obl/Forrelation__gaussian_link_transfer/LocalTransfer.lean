/-
Original workspace proof by session x0041 on o012. The multilinear calculus
is adapted from x0077/bd0bc97 and 160bc13; the frozen comparison definitions
are from x0052. Shared accepted Gaussian results are imported directly.
-/

import Submission.Obl.Forrelation__gaussian_link_transfer.SourceDerivative

namespace Submission.Obl.Forrelation__gaussian_link_transfer

open MeasureTheory ProbabilityTheory Submission.Lib.GaussianStein

noncomputable section

def comparisonNextTerm (k t : ℕ)
    (f : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ) (s : ℝ)
    (h : Fin (k + 1)) (S : Finset (Fin ((k + 2) * 4 ^ t))) (b : Fin (4 ^ t))
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  gaussianPDFReal 0 1 (chainRow (comparisonWalsh t) G h b) *
    (if h.val = k then 1 else comparisonCDF (G (Fin.ofNat (k + 1) (h.val + 1), b))) *
    comparisonDerivative k t f (comparisonBias k t s G)
      (insert (finProdFinEquiv (h.succ, b)) S)

def comparisonSourceDerivative (k t : ℕ)
    (f : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ) (s : ℝ)
    (h : Fin (k + 1)) (a : Fin (4 ^ t)) (S : Finset (Fin ((k + 2) * 4 ^ t)))
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  ∑ b ∈ (Finset.univ : Finset (Fin (4 ^ t))).filter
      (fun b => finProdFinEquiv (h.succ, b) ∉ S),
    comparisonWalsh t a b * comparisonNextTerm k t f s h S b G

theorem measurable_comparisonNextTerm (k t : ℕ)
    (f : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ) (s : ℝ)
    (h : Fin (k + 1)) (S : Finset (Fin ((k + 2) * 4 ^ t))) (b : Fin (4 ^ t)) :
    Measurable (comparisonNextTerm k t f s h S b) := (by
  have hm : Measurable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
      if h.val = k then (1 : ℝ) else
        comparisonCDF (G (Fin.ofNat (k + 1) (h.val + 1), b))) := by
    by_cases hh : h.val = k
    · simp only [if_pos hh]
      exact measurable_const
    · simp only [if_neg hh]
      exact measurable_comparisonCDF.comp (measurable_pi_apply _)
  unfold comparisonNextTerm
  apply Measurable.mul
  · apply Measurable.mul
    · exact (measurable_gaussianPDFReal 0 1).comp (by unfold chainRow; fun_prop)
    · exact hm
  · exact (continuous_comparisonDerivative f _).measurable.comp (measurable_comparisonBias k t s)
  )

theorem measurable_comparisonSourceDerivative (k t : ℕ)
    (f : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ) (s : ℝ)
    (h : Fin (k + 1)) (a : Fin (4 ^ t)) (S : Finset (Fin ((k + 2) * 4 ^ t))) :
    Measurable (comparisonSourceDerivative k t f s h a S) := by
  unfold comparisonSourceDerivative
  apply Finset.measurable_sum
  intro b _
  exact measurable_const.mul (measurable_comparisonNextTerm k t f s h S b)

theorem abs_comparisonNextTerm_le (k t : ℕ)
    (f : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ) (s : ℝ)
    (h : Fin (k + 1)) (S : Finset (Fin ((k + 2) * 4 ^ t))) (b : Fin (4 ^ t))
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
    |comparisonNextTerm k t f s h S b G| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((∑ x, |f x|) * (1 + (|s| + 1)) ^ ((k + 2) * 4 ^ t)) := by
  have ht : |if h.val = k then (1 : ℝ) else
      comparisonCDF (G (Fin.ofNat (k + 1) (h.val + 1), b))| ≤ 1 := by
    split_ifs
    · norm_num
    · exact (abs_comparisonCDF_le_half _).trans (by norm_num)
  have hp : gaussianPDFReal 0 1 (chainRow (comparisonWalsh t) G h b) ≥ 0 :=
    gaussianPDFReal_nonneg _ _ _
  have hc : gaussianPDFReal 0 1 (chainRow (comparisonWalsh t) G h b) *
      |if h.val = k then (1 : ℝ) else
        comparisonCDF (G (Fin.ofNat (k + 1) (h.val + 1), b))| ≤
        (Real.sqrt (2 * Real.pi))⁻¹ := by
    simpa only [mul_one] using mul_le_mul (standardGaussianPDF_le _) ht
      (abs_nonneg _) (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹)
  unfold comparisonNextTerm
  rw [abs_mul, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul hc
    (abs_comparisonDerivative_le f _ _ (by positivity) (abs_comparisonBias_le k t s G))
    (abs_nonneg _) (by positivity)

/-- Nonlinear Stein applied to the exact source derivative proves the local link identity. -/
theorem comparison_local_transfer (k t : ℕ)
    (f : (Fin ((k + 2) * 4 ^ t) → Bool) → ℝ) : LocalTransfer k t f := by
  classical
  intro s hs₀ hs₁ h a S hS A hA hAb hAI
  obtain ⟨M, hM⟩ := hAb
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hAb' (G) : |A G| ≤ M' := (hM G).trans (le_max_left _ _)
  let U := (∑ x, |f x|) * (1 + (|s| + 1)) ^ ((k + 2) * 4 ^ t)
  let V := (Real.sqrt (2 * Real.pi))⁻¹ * U
  let P := (Finset.univ : Finset (Fin (4 ^ t))).filter
    (fun b => finProdFinEquiv (h.succ, b) ∉ S)
  let W := ∑ b ∈ P, |comparisonWalsh t a b| * V
  let μ := Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => gaussianReal 0 1)
  let F := fun G => A G * comparisonDerivative k t f (comparisonBias k t s G) S
  let D := fun G => A G * comparisonSourceDerivative k t f s h a S G
  have hbase (G) : |comparisonDerivative k t f (comparisonBias k t s G) S| ≤ U :=
    abs_comparisonDerivative_le f S _ (by positivity) (abs_comparisonBias_le k t s G)
  have hnxt (b) (G) : |comparisonNextTerm k t f s h S b G| ≤ V :=
    abs_comparisonNextTerm_le k t f s h S b G
  have hsrc (G) : |comparisonSourceDerivative k t f s h a S G| ≤ W := by
    unfold comparisonSourceDerivative
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro b _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hnxt b G) (abs_nonneg _)
  have hFmeas : AEStronglyMeasurable F μ :=
    (hA.measurable.mul ((continuous_comparisonDerivative f S).measurable.comp
      (measurable_comparisonBias k t s))).aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable D μ :=
    (hA.measurable.mul (measurable_comparisonSourceDerivative k t f s h a S)).aestronglyMeasurable
  have hFbound (G) : |F G| ≤ M' * U := by
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul (hAb' G) (hbase G) (abs_nonneg _) hM'
  have hDbound (G) : |D G| ≤ M' * W := by
    dsimp [D]
    rw [abs_mul]
    exact mul_le_mul (hAb' G) (hsrc G) (abs_nonneg _) hM'
  have hcurve (G) : HasDerivAt (fun u => F (Function.update G (h, a) u)) (D G) (G (h, a)) := by
    have hd := (hasDerivAt_comparisonDerivative_source f s G h a S hS).const_mul (A G)
    convert! hd using 1
    · funext u
      simp only [F, hAI]
    · simp only [D, comparisonSourceDerivative, comparisonNextTerm, mul_assoc]
  have H := gaussian_cdf_product_stein_of_bounded (h, a) hcurve hFmeas hDmeas hFbound hDbound
  have hqcont : Continuous cdfSteinKernel := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_cdfSteinKernel x).continuousAt)
  have hqmeas : AEStronglyMeasurable
      (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => cdfSteinKernel (G (h, a))) μ :=
    (hqcont.measurable.comp (measurable_pi_apply (h, a))).aestronglyMeasurable
  have hqbound (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
      |cdfSteinKernel (G (h, a))| ≤ Real.sqrt (2 * Real.pi) / 2 := by
    rw [abs_of_nonneg (cdfSteinKernel_mem_Icc _).1]
    exact (cdfSteinKernel_mem_Icc _).2
  have hint (b : Fin (4 ^ t)) : Integrable
      (fun G => A G * cdfSteinKernel (G (h, a)) * comparisonNextTerm k t f s h S b G) μ := by
    have hbint : Integrable (comparisonNextTerm k t f s h S b) μ :=
      Integrable.of_bound (measurable_comparisonNextTerm k t f s h S b).aestronglyMeasurable V
        (Filter.Eventually.of_forall (fun G => by simpa only [Real.norm_eq_abs] using hnxt b G))
    have hqi := hbint.bdd_mul hqmeas
      (Filter.Eventually.of_forall (fun G => by simpa only [Real.norm_eq_abs] using hqbound G))
    have hai := hqi.bdd_mul hA.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun G => by simpa only [Real.norm_eq_abs] using hAb' G))
    simpa only [mul_assoc] using hai
  change (∫ G, A G * comparisonCDF (G (h, a)) *
      comparisonDerivative k t f (comparisonBias k t s G) S ∂μ) = _
  calc
    _ = ∫ G, (cdf (gaussianReal 0 1) (G (h, a)) - 1 / 2) * F G ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun G => by dsimp [F, comparisonCDF]; ring)
    _ = ∫ G, cdfSteinKernel (G (h, a)) * D G ∂μ := H
    _ = ∑ b ∈ P, comparisonWalsh t a b *
        ∫ G, A G * cdfSteinKernel (G (h, a)) * comparisonNextTerm k t f s h S b G ∂μ := by
      simp only [D, comparisonSourceDerivative, Finset.mul_sum]
      rw [integral_finsetSum _ (fun b hb => ?_)]
      · apply Finset.sum_congr rfl
        intro b hb
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun G => by ring)
      · convert! (hint b).const_mul (comparisonWalsh t a b) using 1
        funext G
        ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun G => by
        dsimp [comparisonNextTerm, comparisonKernel, cdfSteinKernel, chainRow]
        ring)

end

end Submission.Obl.Forrelation__gaussian_link_transfer
