import Mathlib

/-!
Compactness and uniform strictness for the algebraic PIC2 inequalities. These are
properties of the cone of four-linear forms; no Ricci-flow preservation or convergence
is asserted here.
-/

namespace Submission.Obl.SphereFlow__pic2_rounding

open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Four-linear forms, with the operator norm topology. -/
abbrev CurvatureForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ

/-- The PIC2 expression in the convention `R(X,Y,Z,W) = g(curv X Y Z,W)`. -/
def pic2Value (R : CurvatureForm V) (X : Fin 4 → V) (a b : ℝ) : ℝ :=
  R ![X 0, X 2, X 2, X 0] + a ^ 2 * R ![X 0, X 3, X 3, X 0] +
    b ^ 2 * R ![X 1, X 2, X 2, X 1] +
    a ^ 2 * b ^ 2 * R ![X 1, X 3, X 3, X 1] -
    2 * a * b * R ![X 0, X 1, X 3, X 2]

/-- The compact set of orthonormal frames and parameters used in testing PIC2. -/
def pic2Tests (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Set ((Fin 4 → V) × ℝ × ℝ) :=
  {X | Orthonormal ℝ X} ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The closed PIC2 condition on a four-linear form. -/
def AlgebraicPIC2 (R : CurvatureForm V) : Prop :=
  ∀ p ∈ pic2Tests V, 0 ≤ pic2Value R p.1 p.2.1 p.2.2

/-- The strict PIC2 condition on a four-linear form. -/
def StrictAlgebraicPIC2 (R : CurvatureForm V) : Prop :=
  ∀ p ∈ pic2Tests V, 0 < pic2Value R p.1 p.2.1 p.2.2

theorem isClosed_orthonormal_frames :
    IsClosed {X : Fin 4 → V | Orthonormal ℝ X} := by
  simp only [orthonormal_iff_ite, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const

theorem isCompact_orthonormal_frames [FiniteDimensional ℝ V] :
    IsCompact {X : Fin 4 → V | Orthonormal ℝ X} := by
  apply (isCompact_univ_pi (fun _ : Fin 4 ↦ isCompact_sphere (0 : V) 1)).of_isClosed_subset
    isClosed_orthonormal_frames
  intro X hX i _
  simpa only [Metric.mem_sphere, dist_zero_right] using hX.norm_eq_one i

theorem isCompact_pic2Tests [FiniteDimensional ℝ V] : IsCompact (pic2Tests V) :=
  isCompact_orthonormal_frames.prod (isCompact_Icc.prod isCompact_Icc)

theorem continuous_pic2Value (R : CurvatureForm V) :
    Continuous (fun p : (Fin 4 → V) × ℝ × ℝ ↦ pic2Value R p.1 p.2.1 p.2.2) := by
  unfold pic2Value
  fun_prop

/-- Strict PIC2 has a positive margin simultaneously for every frame and parameter. -/
theorem StrictAlgebraicPIC2.exists_uniform_margin [FiniteDimensional ℝ V]
    {R : CurvatureForm V} (hR : StrictAlgebraicPIC2 R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ pic2Tests V, δ ≤ pic2Value R p.1 p.2.1 p.2.2 :=
  isCompact_pic2Tests.exists_forall_le' (continuous_pic2Value R).continuousOn hR

theorem pic2Value_add (R S : CurvatureForm V) (X : Fin 4 → V) (a b : ℝ) :
    pic2Value (R + S) X a b = pic2Value R X a b + pic2Value S X a b := by
  simp only [pic2Value, add_apply]
  ring

theorem pic2Value_sub (R S : CurvatureForm V) (X : Fin 4 → V) (a b : ℝ) :
    pic2Value (R - S) X a b = pic2Value R X a b - pic2Value S X a b := by
  simp only [pic2Value, sub_apply]
  ring

theorem pic2Value_smul (c : ℝ) (R : CurvatureForm V) (X : Fin 4 → V) (a b : ℝ) :
    pic2Value (c • R) X a b = c * pic2Value R X a b := by
  simp only [pic2Value, smul_apply, smul_eq_mul]
  ring

theorem continuous_pic2Value_joint :
    Continuous (fun p : CurvatureForm V × ((Fin 4 → V) × ℝ × ℝ) ↦
      pic2Value p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold pic2Value
  fun_prop

theorem isClosed_algebraicPIC2 : IsClosed {R : CurvatureForm V | AlgebraicPIC2 R} := by
  simp only [AlgebraicPIC2, Set.ofPred_forall]
  refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
  exact continuous_pic2Value_joint.comp (continuous_id.prodMk continuous_const)

theorem isOpen_strictAlgebraicPIC2 [FiniteDimensional ℝ V] :
    IsOpen {R : CurvatureForm V | StrictAlgebraicPIC2 R} := by
  rw [isOpen_iff_mem_nhds]
  intro R hR
  exact isCompact_pic2Tests.eventually_forall_of_forall_eventually fun p hp ↦
    (isOpen_lt continuous_const continuous_pic2Value_joint).mem_nhds (hR p hp)

theorem convex_algebraicPIC2 : Convex ℝ {R : CurvatureForm V | AlgebraicPIC2 R} := by
  intro R hR S hS a b ha hb _ p hp
  rw [pic2Value_add, pic2Value_smul, pic2Value_smul]
  exact add_nonneg (mul_nonneg ha (hR p hp)) (mul_nonneg hb (hS p hp))

theorem convex_strictAlgebraicPIC2 :
    Convex ℝ {R : CurvatureForm V | StrictAlgebraicPIC2 R} := by
  intro R hR S hS a b ha hb hab p hp
  rw [pic2Value_add, pic2Value_smul, pic2Value_smul]
  rcases lt_or_eq_of_le ha with ha | ha
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hR p hp))
      (mul_nonneg hb (hS p hp).le)
  · have hb' : b = 1 := by linarith
    simpa [← ha, hb'] using hS p hp

/-- The algebraic curvature tensor of a round metric of sectional curvature one. -/
noncomputable def roundForm : CurvatureForm V where
  toFun X := inner ℝ (X 1) (X 2) * inner ℝ (X 0) (X 3) -
    inner ℝ (X 0) (X 2) * inner ℝ (X 1) (X 3)
  map_update_add' := by
    intro d X i u v
    cases Subsingleton.elim d (instDecidableEqFin 4)
    fin_cases i <;>
      simp [Function.update, inner_add_left, inner_add_right] <;> ring
  map_update_smul' := by
    intro d X i c u
    cases Subsingleton.elim d (instDecidableEqFin 4)
    fin_cases i <;>
      simp [Function.update, inner_smul_left, inner_smul_right] <;> ring
  cont := by fun_prop

theorem roundForm_apply (X : Fin 4 → V) :
    roundForm X = inner ℝ (X 1) (X 2) * inner ℝ (X 0) (X 3) -
      inner ℝ (X 0) (X 2) * inner ℝ (X 1) (X 3) := rfl

theorem pic2Value_roundForm (X : Fin 4 → V) (hX : Orthonormal ℝ X) (a b : ℝ) :
    pic2Value roundForm X a b = (1 + a ^ 2) * (1 + b ^ 2) := by
  have h := orthonormal_iff_ite.mp hX
  norm_num [pic2Value, roundForm_apply, h, hX.norm_eq_one]
  ring

/-- A positive multiple of the round curvature tensor is strictly PIC2. -/
theorem strictAlgebraicPIC2_smul_roundForm {c : ℝ} (hc : 0 < c) :
    StrictAlgebraicPIC2 (c • (roundForm : CurvatureForm V)) := by
  intro p hp
  rw [pic2Value_smul, pic2Value_roundForm p.1 hp.1]
  positivity

/-- Strict PIC2 is equivalent to leaving a positive round-curvature margin in the closed cone. -/
theorem strictAlgebraicPIC2_iff_sub_round [FiniteDimensional ℝ V] (R : CurvatureForm V) :
    StrictAlgebraicPIC2 R ↔
      ∃ ε : ℝ, 0 < ε ∧ AlgebraicPIC2 (R - ε • roundForm) := by
  constructor
  · intro hR
    obtain ⟨δ, hδ, hmargin⟩ := hR.exists_uniform_margin
    refine ⟨δ / 4, by positivity, ?_⟩
    intro p hp
    rw [pic2Value_sub, pic2Value_smul, pic2Value_roundForm p.1 hp.1]
    have ha : p.2.1 ^ 2 ≤ 1 := by nlinarith [hp.2.1.1, hp.2.1.2]
    have hb : p.2.2 ^ 2 ≤ 1 := by nlinarith [hp.2.2.1, hp.2.2.2]
    have hab : (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2) ≤ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
        mul_nonneg (sq_nonneg p.2.1) (sub_nonneg.mpr hb)]
    have hprod := mul_le_mul_of_nonneg_left hab (show 0 ≤ δ / 4 by positivity)
    linarith [hmargin p hp]
  · rintro ⟨ε, hε, hR⟩ p hp
    have hnonneg := hR p hp
    rw [pic2Value_sub, pic2Value_smul, pic2Value_roundForm p.1 hp.1] at hnonneg
    have hpos : 0 < ε * ((1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2)) := by positivity
    linarith

end Submission.Obl.SphereFlow__pic2_rounding
