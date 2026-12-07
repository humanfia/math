import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LaurentChart
import Submission.Lib.TwoChartSections
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Algebra.Polynomial.Module.Basic
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
open LaurentPolynomial Polynomial
open scoped LaurentPolynomial Polynomial
noncomputable section
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W]
theorem augment (d : V →ₗ[R] W) [Module.Finite R (W ⧸ d.range)] :
    ∃ (n : ℕ) (k : (Fin n → R) →ₗ[R] W), Function.Surjective (d.coprod k) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R (W ⧸ d.range)
  obtain ⟨k,hk⟩ := Module.projective_lifting_property d.range.mkQ p d.range.mkQ_surjective
  refine ⟨n,k,fun w => ?_⟩
  obtain ⟨u,hu⟩ := hp (d.range.mkQ w)
  have he : d.range.mkQ (w - k u) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply, hk, hu, sub_self]
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero d.range).mp he
  exact ⟨(v,u),by change d v + k u = w; rw [hv, sub_add_cancel]⟩
/-- Projection onto the kernel along a specified splitting. -/
def retract (d : V →ₗ[R] W) (s : W →ₗ[R] V) (hs : d.comp s = .id) : V →ₗ[R] d.ker :=
  (LinearMap.id - s.comp d).codRestrict _ fun v => by
    change d (v - s (d v)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
@[simp] theorem retract_subtype (d : V →ₗ[R] W) (s : W →ₗ[R] V) (hs : d.comp s = .id)
    (x : d.ker) : retract d s hs x = x := by
  apply Subtype.ext
  change (x : V) - s (d x) = x
  rw [LinearMap.mem_ker.mp x.prop, map_zero, sub_zero]
theorem projective_kernel [Module.Projective R V] (d : V →ₗ[R] W)
    (s : W →ₗ[R] V) (hs : d.comp s = .id) : Module.Projective R d.ker :=
  Module.Projective.of_split d.ker.subtype (retract d s hs) (by ext x; simp)
theorem finite_kernel (d : V →ₗ[R] W) (s : W →ₗ[R] V) (hs : d.comp s = .id)
    (G : Submodule R V) (hG : G.FG) (hle : d.ker ≤ G) : Module.Finite R d.ker := by
  have : Module.Finite R G := Module.Finite.iff_fg.mpr hG
  exact Module.Finite.of_surjective ((retract d s hs).comp G.subtype)
    (fun x => ⟨⟨x, hle x.prop⟩, retract_subtype d s hs x⟩)
/-- Finiteness data for a differential of two projective base modules. -/
structure FiniteModel (d : V →ₗ[R] W) : Prop where
  source_projective : Module.Projective R V
  target_projective : Module.Projective R W
  cokernel_finite : Module.Finite R (W ⧸ d.range)
  augmentation : ∃ (n : ℕ) (k : (Fin n → R) →ₗ[R] W) (s : W →ₗ[R] V × (Fin n → R)),
    (d.coprod k).comp s = LinearMap.id ∧ Module.Finite R (d.coprod k).ker ∧
    Module.Projective R (d.coprod k).ker
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B] [Module R[X] A] [Module R[X] B]
  [IsScalarTower R R[X] A] [IsScalarTower R R[X] B]
  [Module.Finite R[X] A] [Module.Finite R[X] B]
  [Module.Projective R[X] A] [Module.Projective R[X] B]
  [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
  {i : A →ₗ[R] W} {j : B →ₗ[R] W}
omit [IsScalarTower R R[X] A] [IsScalarTower R R[X] B] [Module.Finite R[X] B] [Module.Projective R[X] B] in
theorem finite_cokernel
    (hi : LaurentChart.IsChart (AlgEquiv.refl : R[T;T⁻¹] ≃ₐ[R] _) i)
    (hj : LaurentChart.IsChart LaurentPolynomial.invert j) :
    Module.Finite R (W ⧸ (i.coprod j).range) := by
  have := hi.finite_projective.1
  rw [LinearMap.range_coprod]
  apply Submission.Lib.TwoChartSections.finite_overlap_quotient
  · exact hi.tail
  · intro w
    obtain ⟨n,hn⟩ := hj.tail w
    exact ⟨-n, fun m hm => by simpa only [invert_T, neg_neg] using hn (-m) (by omega)⟩
/-- For the two polynomial chart restrictions there is a finite free
augmentation making a split surjection with finite projective kernel.
Projection of this kernel to the augmentation is the finite complex. -/
theorem finite_complex
    (hi : LaurentChart.IsChart (AlgEquiv.refl : R[T;T⁻¹] ≃ₐ[R] _) i)
    (hj : LaurentChart.IsChart LaurentPolynomial.invert j) :
    ∃ (n : ℕ) (k : (Fin n → R) →ₗ[R] W)
      (s : W →ₗ[R] (A × B) × (Fin n → R)),
      ((i.coprod j).coprod k).comp s = LinearMap.id ∧
      Module.Finite R ((i.coprod j).coprod k).ker ∧
      Module.Projective R ((i.coprod j).coprod k).ker := by
  let d := i.coprod j
  have : Module.Finite R (W ⧸ d.range) := finite_cokernel hi hj
  have := hi.finite_projective.2
  obtain ⟨n,k,hk⟩ := augment d
  let a := d.coprod k
  have : Module.Projective R W := Module.Projective.trans R R[T;T⁻¹] W
  have : Module.Projective R A := Module.Projective.trans R R[X] A
  have : Module.Projective R B := Module.Projective.trans R R[X] B
  obtain ⟨s,hs⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hk)
  refine ⟨n,k,s,hs,?_,projective_kernel a s hs⟩
  obtain ⟨P,hP,hA⟩ := LaurentBounds.finite_chart_bound i j k (hi.extend_opposite hj)
  have him : LaurentChart.IsChart (LaurentPolynomial.invert.trans (R := R) LaurentPolynomial.invert) i := by
    convert hi using 1
    ext p m
    simp
  obtain ⟨Q,hQ,hB⟩ := LaurentBounds.finite_chart_bound j i k (hj.extend_opposite him)
  apply finite_kernel a s hs ((P.prod Q).prod ⊤) ((hP.prod hQ).prod (Module.finite_def.mp inferInstance))
  intro x hx
  change i x.1.1 + j x.1.2 + k x.2 = 0 at hx
  exact ⟨⟨hA _ _ _ hx, hB _ _ _ (by rwa [add_comm (j _)])⟩, Submodule.mem_top⟩
theorem finite_model
    (hi : LaurentChart.IsChart (AlgEquiv.refl : R[T;T⁻¹] ≃ₐ[R] _) i)
    (hj : LaurentChart.IsChart LaurentPolynomial.invert j) : FiniteModel (i.coprod j) := by
  have := hi.finite_projective.2
  have := Module.Projective.trans R R[X] A
  have := Module.Projective.trans R R[X] B
  exact ⟨inferInstance,Module.Projective.trans R R[T;T⁻¹] W,finite_cokernel hi hj,finite_complex hi hj⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
