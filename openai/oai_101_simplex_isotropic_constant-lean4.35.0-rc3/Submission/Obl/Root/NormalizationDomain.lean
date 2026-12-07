import Submission.Obl.Root.NormalizationBounds
import Submission.Lib.GaussianTransport.ScalarMatrixDerivative

/-! The bounded open domain for the normalization homotopy in Proposition 2.3. -/

open Set
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.NormalizationBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A self-adjoint matrix is bounded below by minus its operator norm. -/
lemma neg_norm_le_matrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (-‖A‖) • (1 : Matrix ι ι ℝ) ≤ A := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine algebraMap_le_of_le_spectrum ?_ hA.isSelfAdjoint
  intro a ha
  have hn := IsometricContinuousFunctionalCalculus.norm_spectrum_le A ha hA.isSelfAdjoint
  exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hn)).1

/-- A norm perturbation preserves a quantitative positive lower bound. -/
theorem scalar_floor_perturb {P Q : Matrix ι ι ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    {l r : ℝ} (hfloor : l • (1 : Matrix ι ι ℝ) ≤ P) (hd : ‖Q - P‖ ≤ r) :
    (l-r) • (1 : Matrix ι ι ℝ) ≤ Q := by
  have hn := neg_norm_le_matrix (hQ.sub hP)
  have hr : (-r) • (1 : Matrix ι ι ℝ) ≤ (-‖Q-P‖) • (1 : Matrix ι ι ℝ) :=
    smul_le_smul_of_nonneg_right (neg_le_neg hd) Matrix.PosSemidef.one.nonneg
  calc
    (l-r) • (1 : Matrix ι ι ℝ) = l • 1 + (-r) • 1 := by rw [← add_smul]; rfl
    _ ≤ P + (Q-P) := add_le_add hfloor (hr.trans hn)
    _ = Q := by abel

/-- The ambient space is the real vector space of symmetric matrices. -/
def normalizationRegion (l u : ℝ) : Set (selfAdjoint (Matrix ι ι ℝ)) :=
  {P | l • (1 : Matrix ι ι ℝ) ≤ (P : Matrix ι ι ℝ) ∧ ‖P‖ ≤ u}

lemma normalizationRegion_isClosed (l u : ℝ) :
    IsClosed (normalizationRegion (ι := ι) l u) :=
  (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_norm continuous_const)

lemma normalizationRegion_isCompact (l u : ℝ) :
    IsCompact (normalizationRegion (ι := ι) l u) := by
  let := Submission.Lib.GaussianTransport.finiteDimensional_selfAdjointMatrix (ι := ι)
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨normalizationRegion_isClosed l u,
    (Metric.isBounded_iff_subset_closedBall (0 : selfAdjoint (Matrix ι ι ℝ))).mpr ?_⟩
  refine ⟨u, fun P hP => ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hP.2

/-- Widening the spectral bounds puts the original region in the relative interior. -/
theorem normalizationRegion_subset_interior {l u : ℝ} (hl : 0 < l) :
    normalizationRegion (ι := ι) l u ⊆ interior (normalizationRegion (l/2) (u+1)) := by
  intro P hP
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨min (l/2) 1, lt_min (half_pos hl) zero_lt_one, ?_⟩
  intro Q hQ
  have hd : ‖(Q : Matrix ι ι ℝ) - (P : Matrix ι ι ℝ)‖ < min (l/2) 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm, AddSubgroup.coe_norm, AddSubgroup.coe_sub] using hQ
  have hdhalf : ‖(Q : Matrix ι ι ℝ) - (P : Matrix ι ι ℝ)‖ ≤ l/2 :=
    hd.le.trans (min_le_left _ _)
  have hdone : ‖Q-P‖ < 1 := hd.trans_le (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · simpa only [sub_half] using scalar_floor_perturb P.property.isHermitian Q.property.isHermitian
      hP.1 hdhalf
  · have hn : ‖Q‖ ≤ ‖Q-P‖ + ‖P‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Q-P) P
    exact (hn.trans_lt (add_lt_add_of_lt_of_le hdone hP.2)).le.trans_eq (add_comm _ _)

/-- Uniform zero bounds produce a bounded open domain with compact closure inside
 the positive cone, with every zero in its interior. -/
theorem exists_normalization_domain {Z : Set (selfAdjoint (Matrix ι ι ℝ))}
    {l u : ℝ} (hl : 0 < l) (hZ : Z ⊆ normalizationRegion l u) :
    ∃ Ω : Set (selfAdjoint (Matrix ι ι ℝ)), IsOpen Ω ∧ Z ⊆ Ω ∧
      IsCompact (closure Ω) ∧
      closure Ω ⊆ {P | (P : Matrix ι ι ℝ).PosDef} := by
  let Ω := interior (normalizationRegion (ι := ι) (l/2) (u+1))
  have hclosure : closure Ω ⊆ normalizationRegion (l/2) (u+1) :=
    closure_minimal interior_subset (normalizationRegion_isClosed _ _)
  refine ⟨Ω, isOpen_interior, hZ.trans (normalizationRegion_subset_interior hl),
    (normalizationRegion_isCompact (l/2) (u+1)).of_isClosed_subset isClosed_closure hclosure, ?_⟩
  intro P hP
  exact Submission.Lib.GaussianTransport.posDef_of_pos_scalar_le (half_pos hl)
    (hclosure hP).1

/-- Uniform bounds on the positive zeros of a homotopy give a common domain on
 whose boundary the homotopy never vanishes. -/
theorem exists_zero_free_homotopy_domain
    (F : ℝ → selfAdjoint (Matrix ι ι ℝ) → selfAdjoint (Matrix ι ι ℝ))
    {l u : ℝ} (hl : 0 < l)
    (hbounds : ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : selfAdjoint (Matrix ι ι ℝ),
      (P : Matrix ι ι ℝ).PosDef → F t P = 0 → P ∈ normalizationRegion l u) :
    ∃ Ω : Set (selfAdjoint (Matrix ι ι ℝ)), IsOpen Ω ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ {P | (P : Matrix ι ι ℝ).PosDef} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ P : selfAdjoint (Matrix ι ι ℝ),
        (P : Matrix ι ι ℝ).PosDef → F t P = 0 → P ∈ Ω) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ P ∈ frontier Ω, F t P ≠ 0) := by
  let Z := {P : selfAdjoint (Matrix ι ι ℝ) |
    (P : Matrix ι ι ℝ).PosDef ∧ ∃ t ∈ Icc (0 : ℝ) 1, F t P = 0}
  have hZ : Z ⊆ normalizationRegion l u := by
    rintro P ⟨hP, t, ht, hz⟩
    exact hbounds t ht P hP hz
  obtain ⟨Ω, ho, hz, hc, hp⟩ := exists_normalization_domain hl hZ
  refine ⟨Ω, ho, hc, hp, ?_, ?_⟩
  · intro t ht P hP he
    exact hz ⟨hP, t, ht, he⟩
  · intro t ht P hP he
    have hin : P ∈ Ω := hz ⟨hp (frontier_subset_closure hP), t, ht, he⟩
    have hout : P ∉ Ω := by simpa only [frontier, ho.interior_eq, mem_sdiff] using hP |>.2
    exact hout hin

end Submission.Obl.Root.NormalizationBounds
