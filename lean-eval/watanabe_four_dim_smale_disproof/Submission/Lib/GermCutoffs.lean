import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Submission.Lib.SmoothPerturbations

open scoped ContDiff Topology NNReal
open Set Metric Filter

namespace Submission.Lib.GermCutoffs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth map supported in the ball of radius `ε`, equal to the identity
on a smaller ball, with a Lipschitz bound independent of `ε`. -/
private theorem exists_scaledCutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ K : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ c : E → E,
      ContDiff ℝ ∞ c ∧ LipschitzWith K c ∧ (∀ v, ‖c v‖ < ε) ∧
      (∀ v, ‖v‖ ≤ r → c v = v) ∧ (∀ v, ε ≤ ‖v‖ → c v = 0) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f (v : E) := b v • v
  have hf : ContDiff ℝ ∞ f := b.contDiff.smul contDiff_id
  have hfcompact : HasCompactSupport f := b.hasCompactSupport.smul_right (f' := id)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfcompact hf (by simp)
  have hout (v : E) (h : 2 ≤ ‖v‖) : f v = 0 := by
    have hb : b v = 0 := b.zero_of_le_dist (by simpa using h)
    change b v • v = 0
    rw [hb, zero_smul]
  have hbound (v : E) : ‖f v‖ ≤ 2 := by
    by_cases h : 2 ≤ ‖v‖
    · rw [hout v h, norm_zero]; norm_num
    · change ‖b v • v‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (le_of_not_ge h)
  refine ⟨K, fun ε hε ↦ ?_⟩
  let r := ε/3
  have hr : 0 < r := by dsimp [r]; positivity
  let c (v : E) := r • f (r⁻¹ • v)
  refine ⟨r, hr, c, contDiff_const.smul (hf.comp (contDiff_const.smul contDiff_id)), ?_, ?_, ?_, ?_⟩
  · apply lipschitzWith_iff_norm_sub_le.mpr
    intro v w
    change ‖r • f (r⁻¹ • v) - r • f (r⁻¹ • w)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    calc
      _ ≤ r * (K * ‖r⁻¹ • v - r⁻¹ • w‖) :=
        mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hK _ _) hr.le
      _ = _ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]; field_simp
  · intro v
    change ‖r • _‖ < ε
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (hbound _) hr.le).trans_lt (by dsimp [r]; linarith)
  · intro v hv
    have hin : r⁻¹ • v ∈ closedBall (0 : E) b.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      change r⁻¹ * ‖v‖ ≤ 1
      rw [← div_eq_inv_mul, div_le_one hr]
      exact hv
    change r • (b (r⁻¹ • v) • (r⁻¹ • v)) = v
    simp [b.one_of_mem_closedBall hin, smul_smul, hr.ne']
  · intro v hv
    have hh : 2 ≤ ‖r⁻¹ • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul, le_div_iff₀ hr]
      dsimp [r]; linarith
    change r • f _ = 0
    rw [hout _ hh, smul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ P] in
private theorem uniform_bound_near_zero {s : Set P} (hs : IsCompact s) {R : ℝ} (hR : 0 < R)
    {D : P × E → ℝ} (hd : ContinuousOn D (s ×ˢ ball 0 R)) (hzero : ∀ b ∈ s, D (b, 0) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ R ∧ ∀ b ∈ s, ∀ v, ‖v‖ < ε → D (b, v) < δ := by
  have ht : D ⁻¹' Iio δ ∈ 𝓝ˢ[s ×ˢ ball (0 : E) R] (s ×ˢ ({0} : Set E)) := by
    rw [mem_nhdsSetWithin_iff_forall]
    rintro ⟨b, v⟩ ⟨hb, hv : v = 0⟩
    subst v
    apply (hd (b, 0) ⟨hb, mem_ball_self hR⟩).preimage_mem_nhdsWithin
    exact Iio_mem_nhds (by simpa only [hzero _ hb] using hδ)
  obtain ⟨V, hV, hsub⟩ := generalized_tube_lemma_right hs isCompact_singleton ht
  rw [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ hR)] at hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨min r R, lt_min hr hR, min_le_right _ _, fun b hb v hv ↦
    hsub ⟨hb, hrV (mem_ball_zero_iff.mpr (lt_of_lt_of_le hv (min_le_left ..)))⟩⟩

/-- Extend the germ of a family `v ↦ v + d(b,v)` at zero to a family of
diffeomorphisms of the entire space. The cutoff `c` is the identity on a fixed
ball around zero and vanishes outside the input ball. The formula involving `c`
preserves every slice whose displacement is zero on that ball. -/
theorem extendDisplacement [CompleteSpace P] [Nontrivial E] {s : Set P}
    (hs : IsCompact s) (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    {R : ℝ} (hR : 0 < R) (d : P × E → E) (hd : ContDiffOn ℝ ∞ d (s ×ˢ ball 0 R))
    (hzero : ∀ b ∈ s, d (b, 0) = 0) (hvert : ∀ b ∈ s, HasFDerivAt (fun v ↦ d (b, v)) (0 : E →L[ℝ] E) 0) :
    ∃ r > 0, ∃ (c : E → E) (e : P → Equiv.Perm E),
      (∀ v, ‖c v‖ < R) ∧ (∀ v, ‖v‖ ≤ r → c v = v) ∧ (∀ v, R ≤ ‖v‖ → c v = 0) ∧
      (∀ b ∈ s, ∀ v, e b v = v + d (b, c v)) ∧
      ContDiffOn ℝ ∞ (fun z : P × E ↦ e z.1 z.2) (s ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2) (s ×ˢ univ) := by
  let S := s ×ˢ (ball (0 : E) R)
  let T := s ×ˢ (univ : Set E)
  have hS : UniqueDiffOn ℝ S := hu.prod isOpen_ball.uniqueDiffOn
  have hT : UniqueDiffOn ℝ T := hu.prod uniqueDiffOn_univ
  let D := fderivWithin ℝ d S
  have hD (b : P) (hb : b ∈ s) : D (b, 0) = 0 := by
    have h0 : (0 : E) ∈ ball 0 R := mem_ball_self hR
    have hd' := (hd.differentiableOn (by simp) (b, 0) ⟨hb, h0⟩).hasFDerivWithinAt
    have h₁ := hd'.comp b (hasFDerivAt_prodMk_left b (0 : E)).hasFDerivWithinAt
      (show MapsTo (fun x ↦ (x, (0 : E))) s S from fun _ hx ↦ ⟨hx, h0⟩)
    have h₂ := hd'.comp (0 : E) (hasFDerivAt_prodMk_right b (0 : E)).hasFDerivWithinAt
      (show MapsTo (fun v ↦ (b, v)) (ball 0 R) S from fun _ hv ↦ ⟨hb, hv⟩)
    have hbder : HasFDerivWithinAt (fun x ↦ d (x, 0)) (0 : P →L[ℝ] E) s b :=
      (hasFDerivWithinAt_const 0 b s).congr' (fun x hx ↦ hzero x hx) hb
    have h₁' : (D (b, 0)).comp (ContinuousLinearMap.inl ℝ P E) = 0 :=
      (h₁.fderivWithin (hu b hb)).symm.trans (hbder.fderivWithin (hu b hb))
    have h₂' : (D (b, 0)).comp (ContinuousLinearMap.inr ℝ P E) = 0 :=
      (h₂.hasFDerivAt (ball_mem_nhds _ hR)).unique (hvert b hb)
    apply ContinuousLinearMap.ext
    intro z
    have hleft : D (b, 0) (z.1, 0) = 0 := DFunLike.congr_fun h₁' z.1
    have hright : D (b, 0) (0, z.2) = 0 := DFunLike.congr_fun h₂' z.2
    have heq : (z.1, (0 : E)) + (0, z.2) = z := by simp
    rw [← heq, map_add, hleft, hright, add_zero]
    rfl
  have hDC : ContinuousOn (fun z ↦ ‖D z‖) S :=
    ((contDiffOn_infty_iff_fderivWithin hS).mp hd).2.continuousOn.norm
  obtain ⟨K, hK⟩ := exists_scaledCutoff E
  let L : ℝ≥0 := max 1 K
  have hL : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 K)
  let δ := (1/2 : ℝ) / L
  have hδ : 0 < δ := div_pos (by norm_num) hL
  obtain ⟨ε, hε, hεR, hbnd⟩ := uniform_bound_near_zero hs hR hDC
    (fun b hb ↦ by rw [show D (b, 0) = 0 from hD b hb]; exact @norm_zero (P × E →L[ℝ] E) _) hδ
  obtain ⟨r, hr, c, hcs, hcl, hcm, hci, hcz⟩ := hK ε hε
  let C (z : P × E) := (z.1, c z.2)
  have hC : ContDiff ℝ ∞ C := contDiff_fst.prodMk (hcs.comp contDiff_snd)
  have hCL : LipschitzWith L C :=
    LipschitzWith.prod_fst.prodMk (by simpa only [mul_one, Function.comp_def] using hcl.comp (LipschitzWith.prod_snd (α := P)))
  have hm : MapsTo C T S := fun z hz ↦ ⟨hz.1, mem_ball_zero_iff.mpr ((hcm _).trans_le hεR)⟩
  have hdc := hd.comp hC.contDiffOn hm
  have hsmall (z) (hz : z ∈ T) : ‖fderivWithin ℝ (d ∘ C) T z‖ ≤ 1/2 := by
    rw [fderivWithin_comp z ((hd.differentiableOn (by simp)) _ (hm hz))
      (hC.differentiable (by simp) _).differentiableWithinAt hm (hT z hz),
      (hC.differentiable (by simp) z).fderivWithin (hT z hz)]
    calc
      _ ≤ ‖D (C z)‖ * ‖fderiv ℝ C z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ δ * (L : ℝ) := mul_le_mul (hbnd _ hz.1 _ (hcm z.2)).le
        (norm_fderiv_le_of_lipschitz ℝ hCL) (norm_nonneg (fderiv ℝ C z)) hδ.le
      _ = 1/2 := div_mul_cancel₀ _ hL.ne'
  obtain ⟨e, he, hi⟩ := SmoothPerturbations.exists_smoothPerturbation hc hu (d ∘ C) hdc hsmall
  refine ⟨r, hr, c, e, fun v ↦ (hcm v).trans_le hεR, hci, fun v hv ↦ hcz v (hεR.trans hv),
    he, ?_, hi⟩
  exact (contDiffOn_snd.add hdc).congr (fun z hz ↦ he _ hz.1 _)

end Submission.Lib.GermCutoffs
