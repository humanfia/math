import Mathlib
import Submission.Lib.BR3Phase

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.br3_projective_slice_estimate

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Output := ℝ × E2
abbrev Parameters := ℝ × E2 × E2

/-- The reciprocal height, affinely parametrized on the unit interval. -/
def reciprocalHeight (c : ℝ) : ℝ := 1 / 4 + 8 * c

lemma reciprocalHeight_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < reciprocalHeight c := by
  dsimp [reciprocalHeight]
  linarith [hc.1]

/-- The extended distance phase in projective coordinates. -/
def projectivePhase (h : E2 → ℝ) (c : ℝ) (x v : E2) : ℝ :=
  (2 * Real.pi / reciprocalHeight c) * h ((8 : ℝ) • x - reciprocalHeight c • v)

/-- Its transport field. -/
def projectiveField (G : E2 → E2) (v p : E2) : E2 :=
  (-2 * Real.pi) • G ((8 : ℝ) • p - (1 / 4 : ℝ) • v)

lemma measurable_projectivePhase_of_gradient {h : E2 → ℝ} {G : E2 → E2}
    (hh : ∀ q, HasGradientAt h (G q) q) :
    Measurable (fun q : Parameters => projectivePhase h q.1 q.2.1 q.2.2) := by
  have hhcont : Continuous h := continuous_iff_continuousAt.mpr fun q =>
    (hh q).differentiableAt.continuousAt
  unfold projectivePhase reciprocalHeight
  fun_prop

lemma contDiff_projectiveField {G : E2 → E2} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun q : E2 × E2 => projectiveField G q.1 q.2) := by
  unfold projectiveField
  exact (hG.comp
    ((contDiff_snd.const_smul (8 : ℝ)).sub
      (contDiff_fst.const_smul (1 / 4 : ℝ)))).const_smul (-2 * Real.pi)

lemma hasGradientAt_projectivePhase {h : E2 → ℝ} {G : E2 → E2}
    (hh : ∀ q, HasGradientAt h (G q) q) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (x v : E2) :
    HasGradientAt (projectivePhase h c x) (projectiveField G v (x - c • v)) v := by
  have hs : reciprocalHeight c ≠ 0 := (reciprocalHeight_pos hc).ne'
  have ha : HasFDerivAt (fun w : E2 => (8 : ℝ) • x - reciprocalHeight c • w)
      (-(reciprocalHeight c • ContinuousLinearMap.id ℝ E2)) v := by
    simpa using ((hasFDerivAt_id v).const_smul (reciprocalHeight c)).const_sub
      ((8 : ℝ) • x)
  have he : (8 : ℝ) • (x - c • v) - (1 / 4 : ℝ) • v =
      (8 : ℝ) • x - reciprocalHeight c • v := by
    simp only [reciprocalHeight, smul_sub, smul_smul, add_smul]
    module
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! ((hh _).hasFDerivAt.comp v ha).const_mul (2 * Real.pi / reciprocalHeight c) using 1
  ext u
  simp only [projectiveField, he, InnerProductSpace.toDual_apply_apply,
    neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul,
    inner_neg_right, inner_smul_right, real_inner_comm]
  field_simp

lemma fderiv_projectiveField {G : E2 → E2} (hG : ContDiff ℝ ∞ G) (v p : E2) :
    fderiv ℝ (projectiveField G v) p =
      (-16 * Real.pi) • fderiv ℝ G ((8 : ℝ) • p - (1 / 4 : ℝ) • v) := by
  have hd := hG.differentiable (by simp)
  have ha : HasFDerivAt (fun q : E2 => (8 : ℝ) • q - (1 / 4 : ℝ) • v)
      ((8 : ℝ) • ContinuousLinearMap.id ℝ E2) p := by
    exact ((hasFDerivAt_id p).const_smul (8 : ℝ)).sub_const _
  have hh := ((hd _).hasFDerivAt.comp p ha).const_smul (-2 * Real.pi)
  change fderiv ℝ ((-2 * Real.pi) • G ∘
    (fun q => (8 : ℝ) • q - (1 / 4 : ℝ) • v)) p = _
  rw [hh.fderiv]
  ext1 u
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]
  module

lemma symmetric_projectiveField {G : E2 → E2} (hG : ContDiff ℝ ∞ G)
    (hsym : ∀ q u w, inner ℝ (fderiv ℝ G q u) w = inner ℝ u (fderiv ℝ G q w)) :
    ∀ v p u w, inner ℝ (fderiv ℝ (projectiveField G v) p u) w =
      inner ℝ u (fderiv ℝ (projectiveField G v) p w) := by
  intro v p u w
  rw [fderiv_projectiveField hG, smul_apply,
    smul_apply, real_inner_smul_left, inner_smul_right, hsym]

lemma definite_projectiveField {G : E2 → E2} (hG : ContDiff ℝ ∞ G)
    {a₀ a₁ : ℝ}
    (hdef : ∀ q u, a₀ * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ G q u) u ∧
      inner ℝ (fderiv ℝ G q u) u ≤ a₁ * ‖u‖ ^ 2) :
    ∀ v p u, (16 * Real.pi * a₀) * ‖u‖ ^ 2 ≤
      (-1 : ℝ) * inner ℝ (fderiv ℝ (projectiveField G v) p u) u ∧
      (-1 : ℝ) * inner ℝ (fderiv ℝ (projectiveField G v) p u) u ≤
        (16 * Real.pi * a₁) * ‖u‖ ^ 2 := by
  intro v p u
  rw [fderiv_projectiveField hG, smul_apply, real_inner_smul_left]
  have hp : 0 ≤ 16 * Real.pi := by positivity
  constructor
  · nlinarith [(mul_le_mul_of_nonneg_left (hdef ((8 : ℝ) • p - (1 / 4 : ℝ) • v) u).1 hp)]
  · nlinarith [(mul_le_mul_of_nonneg_left (hdef ((8 : ℝ) • p - (1 / 4 : ℝ) • v) u).2 hp)]

/-- The fixed linear map in the argument of the transport field. -/
def fieldArgument : E2 × E2 →L[ℝ] E2 :=
  (8 : ℝ) • ContinuousLinearMap.snd ℝ E2 E2 -
    (1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ E2 E2

lemma fieldArgument_apply (q : E2 × E2) :
    fieldArgument q = (8 : ℝ) • q.2 - (1 / 4 : ℝ) • q.1 := rfl

/-- A single Gevrey constant still works after the fixed linear changes. -/
lemma gevrey_projectiveField {G : E2 → E2} (hG : ContDiff ℝ ∞ G)
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hb : ∀ j q, ‖iteratedFDeriv ℝ j (fderiv ℝ G) q‖ ≤
      A₀ ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j q,
      ‖iteratedFDeriv ℝ j
        (fun r : E2 × E2 => fderiv ℝ (projectiveField G r.1) r.2) q‖ ≤
      A ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3 := by
  let K : ℝ := max 1 |(-16 : ℝ) * Real.pi|
  let D : ℝ := max 1 ‖fieldArgument‖
  have hK : 1 ≤ K := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  refine ⟨K * A₀ * D, by nlinarith [mul_le_mul_of_nonneg_left hA₀ hK0, mul_le_mul_of_nonneg_left hD (mul_nonneg hK0 hA0)], ?_⟩
  intro j q
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have he : (fun r : E2 × E2 => fderiv ℝ (projectiveField G r.1) r.2) =
      (-16 * Real.pi) • ((fderiv ℝ G) ∘ fieldArgument) := by
    funext r
    exact fderiv_projectiveField hG r.1 r.2
  rw [he, iteratedFDeriv_const_smul_apply
    ((hd.comp fieldArgument.contDiff).contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs,
    fieldArgument.iteratedFDeriv_comp_right hd q (by simp)]
  have hh := (iteratedFDeriv ℝ j (fderiv ℝ G) (fieldArgument q)).norm_compContinuousLinearMap_le
    (fun _ : Fin j => fieldArgument)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  calc
    |(-16 : ℝ) * Real.pi| *
        ‖(iteratedFDeriv ℝ j (fderiv ℝ G) (fieldArgument q)).compContinuousLinearMap
          (fun _ => fieldArgument)‖
      ≤ |(-16 : ℝ) * Real.pi| *
          (A₀ ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3 * ‖fieldArgument‖ ^ j) := by
        gcongr
        exact hh.trans (mul_le_mul_of_nonneg_right (hb j _) (by positivity))
    _ ≤ K ^ (j + 1) *
          (A₀ ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3 * D ^ (j + 1)) := by
        gcongr
        · exact (le_max_right 1 _).trans (le_self_pow₀ hK (by omega))
        · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) j).trans
            (pow_le_pow_right₀ hD (Nat.le_succ j))
    _ = (K * A₀ * D) ^ (j + 1) * (Nat.factorial j : ℝ) ^ 3 := by
        simp only [mul_pow]
        ring

end Submission.Obl.br3_projective_slice_estimate
