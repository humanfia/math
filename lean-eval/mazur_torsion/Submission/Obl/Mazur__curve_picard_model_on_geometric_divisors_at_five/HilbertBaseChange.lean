import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertIdeals
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open scoped TensorProduct
open MvPolynomial
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → A)
theorem finiteType [Algebra.FiniteType R A] : Algebra.FiniteType R (CoordinateRing R b) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  let p : Point R b (CoordinateRing R b) := universal b
  let gen : ι ⊕ (s × ι × ι) → CoordinateRing R b
    | .inl i => p.coeff 1 i
    | .inr (a,j,i) => p.coeff (a.val * b j) i
  let L := Algebra.adjoin R (Set.range gen)
  have hc (a : A) (ha : a ∈ Algebra.adjoin R (s : Set A)) :
      ∀ j i, p.coeff (a * b j) i ∈ L := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      intro j i
      exact Algebra.subset_adjoin (s := Set.range gen) ⟨.inr (⟨a,ha⟩,j,i), rfl⟩
    | algebraMap r =>
      intro j i
      rw [← Algebra.smul_def, map_smul, Pi.smul_apply, p.basis]
      split <;> first | exact L.smul_mem L.one_mem r | exact L.smul_mem L.zero_mem r
    | add a d _ _ ha hd =>
      intro j i
      rw [add_mul, map_add, Pi.add_apply]
      exact L.add_mem (ha j i) (hd j i)
    | mul a d _ _ ha hd =>
      intro j i
      rw [mul_assoc, p.product]
      exact L.sum_mem fun k _ => L.mul_mem (hd j k) (ha k i)
  have hcoeff (a : A) (i : ι) : p.coeff a i ∈ L := by
    have hm : a ∈ Algebra.adjoin R (s : Set A) := hs.symm ▸ Algebra.mem_top
    rw [← mul_one a, p.product]
    exact L.sum_mem fun j _ => L.mul_mem (Algebra.subset_adjoin (s := Set.range gen) ⟨.inl j,rfl⟩)
      (hc a hm j i)
  refine ⟨Finset.univ.image gen, ?_⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction f using MvPolynomial.induction_on with
  | C r => exact L.algebraMap_mem r
  | add f g hf hg => rw [map_add]; exact L.add_mem hf hg
  | mul_X f x hf => rw [map_mul]; exact L.mul_mem hf (hcoeff x.1 x.2)
variable {b} {T U : Type*} [CommRing T] [CommRing U] [Algebra R T] [Algebra R U]
abbrev scalarMap (h : T →ₐ[R] U) : T ⊗[R] A →ₐ[R] U ⊗[R] A :=
  Algebra.TensorProduct.map h (AlgHom.id R A)
variable (p : Point R b T) (h : T →ₐ[R] U)
/-- An element belongs to the ideal if and only if subtracting its basis
expansion leaves no coefficient. In particular the differences for the
individual elements of the original algebra generate the ideal. -/
theorem ideal_eq_span : p.ideal = Ideal.span (Set.range fun a =>
    (1 ⊗ₜ[R] a : T ⊗[R] A) - expand b (p.coeff a)) := by
  let J := Ideal.span (Set.range fun a => (1 ⊗ₜ[R] a : T ⊗[R] A) - expand b (p.coeff a))
  have add_expand (v w : ι → T) : expand (R := R) b (v + w) = expand b v + expand b w := by
    simp [expand, TensorProduct.add_tmul, Finset.sum_add_distrib]
  have scale_expand (s : T) (v : ι → T) : expand (R := R) b (s • v) = s • expand b v := by
    simp [expand, Finset.smul_sum, TensorProduct.smul_tmul']
  have hmem (z : T ⊗[R] A) : z - expand b (p.project z) ∈ J := by
    induction z using TensorProduct.inductionOn with
    | tmul t a =>
      have hg : 1 ⊗ₜ[R] a - expand b (p.coeff a) ∈ J := Ideal.subset_span ⟨_,rfl⟩
      have hh := (J.restrictScalars T).smul_mem t hg
      change t • (1 ⊗ₜ[R] a - expand b (p.coeff a)) ∈ J at hh
      simpa [smul_sub, TensorProduct.smul_tmul', Point.project, scale_expand] using hh
    | add z w hz hw =>
      rw [map_add, add_expand, add_sub_add_comm]
      exact J.add_mem hz hw
  apply le_antisymm
  · intro z hz
    change p.project z = 0 at hz
    change z ∈ J
    simpa [hz, expand] using hmem z
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change p.project _ = 0
    rw [map_sub, p.project_expand, LinearMap.liftBaseChange_one_tmul, sub_self]
/-- Base change of a chart point extends its ideal along the scalar map. -/
theorem ideal_map : (p.map b h).ideal = p.ideal.map (scalarMap h).toRingHom := by
  rw [ideal_eq_span, ideal_eq_span, Ideal.map_span]
  congr 1
  rw [← Set.range_comp]
  congr 1
  funext a
  simp [expand, Point.map, scalarMap]
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
