import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertRoots
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartStalk
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open scoped TensorProduct Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {R A k : Type u} [CommRing R] [CommRing A] [Field k] [IsAlgClosed k]
variable [Algebra R A] [Algebra R k] {a : A} {n : ℕ}
variable (p : Point R (powers a n) k) {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
variable (j : Spec (.of (k ⊗[R] A)) ⟶ Y) [IsOpenImmersion j]
variable (w : j ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] A))))
def Point.rootSection (z : p.Root) : Spec (.of k) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (p.rootEval z).toRingHom) ≫ j
omit [IsAlgClosed k] [IsOpenImmersion j] in
include w in
theorem Point.rootSection_over (z : p.Root) : p.rootSection j z ≫ s = 𝟙 _ := by
  rw [Point.rootSection, Category.assoc, w, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (p.rootEval z).comp_algebraMap)
omit [IsAlgClosed k] [IsOpenImmersion j] in
theorem Point.rootSection_apply (z : p.Root) :
    p.rootSection j z (IsLocalRing.closedPoint k) = j (p.rootPrime z) := by
  rw [p.rootPrime_eq_map]
  rfl
variable [IsIntegral Y] [SmoothOfRelativeDimension 1 s]
def Point.curvePoint (z : p.Root) : CurveDivisors.Point Y :=
  geometricCurvePoints s ⟨p.rootSection j z, p.rootSection_over s j w z⟩
omit [IsOpenImmersion j] in
theorem Point.curvePoint_val (z : p.Root) : (p.curvePoint s j w z).val = j (p.rootPrime z) :=
  p.rootSection_apply j z
theorem Point.curvePoint_injective : Function.Injective (p.curvePoint s j w) := by
  intro z v h
  have e := congrArg Subtype.val h
  rw [p.curvePoint_val, p.curvePoint_val] at e
  exact p.rootPrime_injective (j.isOpenEmbedding.injective e)
def Point.germPolynomial (z : p.Root) : k[X] →+* (Y.presheaf.stalk (j (p.rootPrime z))) :=
  (ChartStalk.germ j (p.rootPrime z)).comp (coordinate (R := R) (T := k) a).toRingHom
include w in
theorem Point.irreducible_factor [Algebra.FiniteType R A]
    (hu : (aeval (R := R) a).toRingHom.FormallyUnramified) (z : p.Root) :
    Irreducible (p.germPolynomial j z (X - C z.val)) := by
  have := SmoothOfRelativeDimension.smooth 1 s
  have : IsDiscreteValuationRing (Y.presheaf.stalk (j (p.rootPrime z))) :=
    p.curvePoint_val s j w z ▸ dvr_curve_point s (p.curvePoint s j w z)
  have : IsClosedImmersion (p.rootSection j z) := isClosedImmersion_of_comp_eq_id s _
    (p.rootSection_over s j w z)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (p.rootEval z).toRingHom) ≫ j) :=
    ‹IsClosedImmersion (p.rootSection j z)›
  obtain ⟨hg,r,hr,hle⟩ := p.local_root_equation z hu
  have H := stalkIdeal_ker_point (p.rootSection j z)
  rw [p.rootSection_apply] at H
  change stalkIdeal (Spec.map _ ≫ j).ker _ = _ at H
  rw [ChartStalk.stalk_ker] at H
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (H.symm.trans (ChartStalk.span_of_local_equation j hg hr hle (p.rootPrime z) le_rfl))
omit [IsAlgClosed k] [IsIntegral Y] in
theorem Point.unit_factor (z : p.Root) {t : k} (h : z.val ≠ t) :
    IsUnit (p.germPolynomial j z (X - C t)) := by
  apply ChartStalk.unit_germ j
  change ¬ p.rootEval z (coordinate a (X - C t)) = 0
  rwa [p.rootEval_coordinate, eval_sub, eval_X, eval_C, sub_eq_zero]
include w in
open Classical in
theorem Point.order_at_root [Algebra.FiniteType R A] [IsLocallyNoetherian Y]
    (hu : (aeval (R := R) a).toRingHom.FormallyUnramified) (z : p.Root) :
    Y.ord (algebraMap (Y.presheaf.stalk (j (p.rootPrime z))) Y.functionField
      (p.germPolynomial j z p.equation)) (j (p.rootPrime z)) = p.equation.roots.count z.val := by
  classical
  let y := j (p.rootPrime z)
  have := SmoothOfRelativeDimension.smooth 1 s
  have : IsDiscreteValuationRing (Y.presheaf.stalk y) :=
    (congrArg (fun v : Y => IsDiscreteValuationRing (Y.presheaf.stalk v)) (p.curvePoint_val s j w z)).mp
      (dvr_curve_point s (p.curvePoint s j w z))
  let φ : k[X] →+* Y.functionField :=
    (algebraMap (Y.presheaf.stalk y) Y.functionField).comp (p.germPolynomial j z)
  have hφ (t : k) : φ (X - C t) ≠ 0 ∧
      Y.ord (φ (X - C t)) y = if z.val = t then 1 else 0 := by
    by_cases h : z.val = t
    · subst t
      have h₁ := p.irreducible_factor s j w hu z
      exact ⟨Scheme.algebraMap_functionField_ne_zero h₁.ne_zero, by
        rw [ite_eq_left rfl]; exact Scheme.ord_algebraMap_irreducible h₁⟩
    · have h₀ := p.unit_factor j z h
      exact ⟨Scheme.algebraMap_functionField_ne_zero h₀.ne_zero, by
        rw [ite_eq_right h]; exact Scheme.ord_algebraMap_eq_zero_of_isUnit h₀⟩
  let factors (l : Multiset k) := (l.map fun t => X - C t).prod
  have order (l : Multiset k) : φ (factors l) ≠ 0 ∧ Y.ord (φ (factors l)) y = l.count z.val := by
    induction l using Multiset.induction_on with
    | empty => simp [factors]
    | cons t l ih =>
      rw [show factors (t ::ₘ l) = (X - C t) * factors l by simp [factors], map_mul]
      refine ⟨mul_ne_zero (hφ t).1 ih.1, ?_⟩
      rw [Scheme.ord_mul (hφ t).1 ih.1, (hφ t).2, ih.2]
      by_cases h : z.val = t
      · subst t; simp [add_comm]
      · simp [h]
  change Y.ord (φ p.equation) y = _
  conv_lhs => rw [(IsAlgClosed.splits p.equation).eq_prod_roots_of_monic p.equation_monic]
  exact (order p.equation.roots).2
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
