import Submission.Lib.GaussianTransport.GaussianMatrixMean

open MeasureTheory Filter Topology InnerProductSpace
namespace Submission.Obl.Root
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma convex_gradient_tangent {φ : E → ℝ} (hc : ConvexOn ℝ Set.univ φ)
    {x : E} (hd : DifferentiableAt ℝ φ x) (y : E) :
    φ x + inner ℝ (gradient φ x) (y - x) ≤ φ y := by
  have hline : ConvexOn ℝ Set.univ (φ ∘ AffineMap.lineMap (k := ℝ) x y) := by
    simpa only [Set.preimage_univ] using hc.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
  have hderiv : HasDerivAt (φ ∘ AffineMap.lineMap (k := ℝ) x y) (fderiv ℝ φ x (y - x)) 0 := by
    have hd' : HasFDerivAt φ (fderiv ℝ φ x) (AffineMap.lineMap (k := ℝ) x y 0) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := (0 : ℝ)))
  have h := Submission.Lib.GaussianTransport.convex_tangent_le hline hderiv 1
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, mul_one, inner_gradient_left] using h

noncomputable def fenchelConjugate (φ : E → ℝ) (y : E) : EReal :=
  ⨆ x : E, ((inner ℝ x y - φ x : ℝ) : EReal)

omit [CompleteSpace E] in
lemma fenchelConjugate_ne_bot (φ : E → ℝ) (y : E) : fenchelConjugate φ y ≠ ⊥ := by
  intro hb
  have h := le_iSup (fun z : E => ((inner ℝ z y - φ z : ℝ) : EReal)) (0 : E)
  change ((inner ℝ (0 : E) y - φ 0 : ℝ) : EReal) ≤ fenchelConjugate φ y at h
  rw [hb] at h
  exact EReal.coe_ne_bot _ (le_bot_iff.1 h)

omit [CompleteSpace E] in
lemma lowerSemicontinuous_fenchelConjugate (φ : E → ℝ) :
    LowerSemicontinuous (fenchelConjugate φ) := by
  apply lowerSemicontinuous_iSup
  intro x
  exact (continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).sub continuous_const)).lowerSemicontinuous

lemma fenchelConjugate_gradient {φ : E → ℝ} (hc : ConvexOn ℝ Set.univ φ)
    {x : E} (hd : DifferentiableAt ℝ φ x) :
    fenchelConjugate φ (gradient φ x) = ((inner ℝ x (gradient φ x) - φ x : ℝ) : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro z
    apply EReal.coe_le_coe
    have h := convex_gradient_tangent hc hd z
    rw [inner_sub_right] at h
    linarith [real_inner_comm z (gradient φ x), real_inner_comm x (gradient φ x)]
  · exact le_iSup (fun z : E => ((inner ℝ z (gradient φ x) - φ z : ℝ) : EReal)) x

omit [CompleteSpace E] in
lemma fenchelConjugate_finite_support {φ : E → ℝ} {x y : E}
    (he : fenchelConjugate φ y = ((inner ℝ x y - φ x : ℝ) : EReal)) (z : E) :
    φ x + inner ℝ y (z - x) ≤ φ z := by
  have h := le_iSup (fun z : E => ((inner ℝ z y - φ z : ℝ) : EReal)) z
  change ((inner ℝ z y - φ z : ℝ) : EReal) ≤ fenchelConjugate φ y at h
  rw [he, EReal.coe_le_coe_iff] at h
  rw [inner_sub_right]
  linarith [real_inner_comm z y, real_inner_comm x y]

lemma gradient_eq_of_fenchel_equality {φ : E → ℝ} {x y : E}
    (hd : DifferentiableAt ℝ φ x)
    (he : fenchelConjugate φ y = ((inner ℝ x y - φ x : ℝ) : EReal)) :
    gradient φ x = y := by
  have hmin : IsLocalMin (fun z => φ z - inner ℝ y z) x := by
    apply Filter.Eventually.of_forall
    intro z
    have h := fenchelConjugate_finite_support he z
    rw [inner_sub_right] at h
    linarith
  have hzero := hmin.hasFDerivAt_eq_zero
    (hd.hasFDerivAt.sub ((toDual ℝ E) y).hasFDerivAt)
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  exact sub_eq_zero.1 hzero

omit [CompleteSpace E] in
lemma fenchel_inequality_of_ne_top (φ : E → ℝ) (x y : E)
    (ht : fenchelConjugate φ y ≠ ⊤) :
    inner ℝ x y ≤ φ x + (fenchelConjugate φ y).toReal := by
  have h := EReal.toReal_le_toReal
    (le_iSup (fun z : E => ((inner ℝ z y - φ z : ℝ) : EReal)) x)
    (EReal.coe_ne_bot _) ht
  simp only [EReal.toReal_coe] at h
  change inner ℝ x y - φ x ≤ (fenchelConjugate φ y).toReal at h
  linarith

end Submission.Obl.Root
