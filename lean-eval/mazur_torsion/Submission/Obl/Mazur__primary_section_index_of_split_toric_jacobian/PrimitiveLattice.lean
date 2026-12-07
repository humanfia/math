import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open scoped TensorProduct
open TensorProduct Module
noncomputable section
variable {K : Type*} [Field K] (V : ValuationSubring K)
variable {M : Type*} [AddCommGroup M] [Module V M]
/-- Normalize a nonzero vector in a finite free generic fiber. One integral
linear functional then takes its normalized vector to one. -/
theorem exists_primitive_tmul [Module.Free V M] [Module.Finite V M]
    (x : K ⊗[V] M) (hx : x ≠ 0) :
    ∃ (s : Kˣ) (y : M) (f : M →ₗ[V] V), x = s.val ⊗ₜ[V] y ∧ f y = 1 := by
  classical
  let I := Module.Free.ChooseBasisIndex V M
  let b := Module.Free.chooseBasis V M
  let c : I → K := (b.baseChange K).repr x
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! H
    exact hx ((b.baseChange K).repr.injective (by ext j; exact (H j).trans (by simp)))
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset I) (fun i ↦ V.valuation (c i))
    ⟨i, Finset.mem_univ _⟩
  have pos : 0 < V.valuation (c j) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hi))
      (hj i (Finset.mem_univ _))
  have hne : c j ≠ 0 := by
    intro hz
    rw [hz, map_zero] at pos
    exact lt_irrefl _ pos
  let d (i : I) : V := ⟨c i / c j, (V.valuation_le_one_iff _).mp (by
    rw [map_div₀, div_le_one₀ pos]
    exact hj _ (Finset.mem_univ _))⟩
  let y := b.equivFun.symm d
  have hy (i : I) : b.repr y i = d i := congrFun (b.equivFun.apply_symm_apply d) i
  refine ⟨Units.mk0 _ hne, y, b.coord j, ?_, ?_⟩
  · apply (b.baseChange K).repr.injective
    ext i
    rw [Basis.baseChange_repr_tmul, hy, Algebra.smul_def]
    change c i = (c i / c j) * c j
    rw [div_mul_cancel₀ _ hne]
  · change b.repr y j = 1
    rw [hy]
    exact Subtype.ext (div_self hne)
/-- A primitive vector cannot vanish after passing to the fraction field. -/
theorem tmul_one_injective [Module.Free V M] :
    Function.Injective (fun y : M ↦ (1 : K) ⊗ₜ[V] y) := by
  let b := Module.Free.chooseBasis V M
  intro y z eq
  apply b.repr.injective
  ext i
  change algebraMap V K (b.repr y i) = algebraMap V K (b.repr z i)
  simpa only [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] using
    congrArg (fun t ↦ (b.baseChange K).repr t i) eq
variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
/-- Evaluating a primitive tensor factor detects a unit. On a torsor this
is applied to the equation relating the two evaluations of an eigenfunction. -/
theorem isUnit_of_primitive_translate (w : C) (f : C →ₗ[R] R) (h : f w = 1)
    (d : C ⊗[R] C) (eq : (1 : C) ⊗ₜ[R] w = (w ⊗ₜ[R] 1) * d) : IsUnit w := by
  let l := (TensorProduct.AlgebraTensorModule.rid R C C).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor C C f)
  have H := congrArg l eq
  have lhs : l ((1 : C) ⊗ₜ[R] w) = 1 := by
    simp [l, h]
  have rhs : l ((w ⊗ₜ[R] 1) * d) = w * l d := by
    change l (algebraMap C (C ⊗[R] C) w * d) = w * l d
    rw [← Algebra.smul_def, l.map_smul]
    rfl
  rw [lhs, rhs] at H
  exact isUnit_of_mul_isUnit_left (H ▸ isUnit_one)
variable {H A B : Type*} [CommRing H] [Algebra V H]
  [CommRing A] [Algebra V A] [CommRing B] [Algebra V B]
abbrev genericHom (f : A →ₐ[V] B) : K ⊗[V] A →ₐ[K] K ⊗[V] B :=
  Algebra.TensorProduct.map (AlgHom.id K K) f
private def genericLinear (f : M →ₗ[V] V) : K ⊗[V] M →ₗ[K] K :=
  (TensorProduct.AlgebraTensorModule.rid V K K).toLinearMap.comp (f.baseChange K)
private theorem genericLinear_tmul (f : M →ₗ[V] V) (s : K) (y : M) :
    genericLinear V f (s ⊗ₜ[V] y) = algebraMap V K (f y) * s := by
  simp [genericLinear, Algebra.smul_def]
private def productLinear (f : M →ₗ[V] V) : M ⊗[V] M →ₗ[V] V :=
  (TensorProduct.lid V V).toLinearMap.comp (TensorProduct.map f f)
/-- Every group-like generic function on a finite free group scheme over a
valuation ring is integral. A normalized function has a coefficient equal
to one. Its comultiplication evaluated on that coefficient twice supplies
the scalar needed to express the original function in the integral lattice. -/
theorem integral_of_groupLike [Module.Free V H] [Module.Finite V H]
    (Δ : H →ₐ[V] H ⊗[V] H) (g : K ⊗[V] H)
    (hg : genericHom V Δ g =
      genericHom V Algebra.TensorProduct.includeLeft g * genericHom V Algebra.TensorProduct.includeRight g) :
    ∃ z : H, g = (1 : K) ⊗ₜ[V] z := by
  by_cases hzero : g = 0
  · exact ⟨0, by simp [hzero]⟩
  obtain ⟨s, y, f, rfl, hf⟩ := exists_primitive_tmul V g hzero
  let q := productLinear V f
  have he : q (y ⊗ₜ[V] y) = 1 := by simp [q, productLinear, hf]
  have h : s.val ⊗ₜ[V] Δ y = (s.val * s.val) ⊗ₜ[V] (y ⊗ₜ[V] y) := by
    simpa only [genericHom, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, mul_one, one_mul] using hg
  have eval := congrArg (genericLinear V q) h
  rw [genericLinear_tmul, genericLinear_tmul, he, map_one, one_mul] at eval
  have eq := mul_right_cancel₀ s.ne_zero eval
  refine ⟨q (Δ y) • y, ?_⟩
  rw [← smul_tmul, Algebra.smul_def, mul_one, eq]
/-- A generic invertible eigenfunction whose ratios extend over the integral
fiber can be scaled to an integral unit. -/
theorem eigenfunction_unit [Module.Free V A] [Module.Finite V A] (z : K ⊗[V] A) (hz : z ≠ 0)
    (d : A ⊗[V] A)
    (eq : genericHom V Algebra.TensorProduct.includeRight z =
      genericHom V Algebra.TensorProduct.includeLeft z * ((1 : K) ⊗ₜ[V] d)) :
    ∃ (s : Kˣ) (w : Aˣ), z = s.val ⊗ₜ[V] w.val := by
  obtain ⟨s, y, f, rfl, hf⟩ := exists_primitive_tmul V z hz
  have h : s.val ⊗ₜ[V] ((1 : A) ⊗ₜ[V] y) = s.val ⊗ₜ[V] ((y ⊗ₜ[V] 1) * d) := by
    simpa only [genericHom, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, mul_one] using eq
  have H := congrArg (fun t : K ⊗[V] (A ⊗[V] A) ↦ (s.val)⁻¹ • t) h
  simp only [smul_tmul', smul_eq_mul, inv_mul_cancel₀ s.ne_zero] at H
  have u := isUnit_of_primitive_translate y f hf d (tmul_one_injective V H)
  exact ⟨s, u.unit, rfl⟩
private theorem integral_scalar [Module.Finite V A] [Nontrivial (K ⊗[V] A)]
    {d : K} {w : A} (h : d ⊗ₜ[V] (1 : A) = (1 : K) ⊗ₜ[V] w) :
    ∃ r : V, algebraMap V K r = d := by
  let l : K →ₐ[V] K ⊗[V] A := Algebra.TensorProduct.includeLeft
  let j : A →ₐ[V] K ⊗[V] A := Algebra.TensorProduct.includeRight
  have hl : Function.Injective l := l.toRingHom.injective
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply (isIntegral_algHom_iff l hl).mp
  change IsIntegral V (d ⊗ₜ[V] (1 : A))
  rw [h]
  exact (IsIntegral.of_finite V w).map j
/-- A scalar that becomes an integral unit on a finite flat cover of a
valuation ring is already an integral unit. -/
theorem scalar_unit [Module.Finite V A] [Nontrivial (K ⊗[V] A)]
    (d : Kˣ) (w : Aˣ) (h : d.val ⊗ₜ[V] (1 : A) = (1 : K) ⊗ₜ[V] w.val) :
    ∃ u : Vˣ, Units.map (algebraMap V K).toMonoidHom u = d := by
  let l : K →ₐ[V] K ⊗[V] A := Algebra.TensorProduct.includeLeft
  let j : A →ₐ[V] K ⊗[V] A := Algebra.TensorProduct.includeRight
  have eq : Units.map l.toMonoidHom d = Units.map j.toMonoidHom w := Units.ext h
  obtain ⟨r, hr⟩ := integral_scalar V h
  obtain ⟨s, hs⟩ := integral_scalar V (w := (w⁻¹).val) (d := (d⁻¹).val)
    (congrArg Units.val (show Units.map l.toMonoidHom d⁻¹ = Units.map j.toMonoidHom w⁻¹ by
      rw [map_inv, map_inv, eq]))
  have hunit : r*s = 1 := by
    apply (IsFractionRing.injective V K)
    rw [map_mul, hr, hs, map_one, Units.mul_inv]
  exact ⟨⟨r, s, hunit, (mul_comm _ _).trans hunit⟩, Units.ext hr⟩
/-- The scalar nth power of a generic eigenfunction represents a local unit
class as soon as its transformation law comes from the integral fiber. -/
theorem scalar_power_unit_class [Module.Free V A] [Module.Finite V A] [Nontrivial (K ⊗[V] A)]
    (z : (K ⊗[V] A)ˣ) (n : ℕ) (a : Kˣ)
    (power : z.val^n = a.val ⊗ₜ[V] (1 : A)) (d : A ⊗[V] A)
    (eq : genericHom V Algebra.TensorProduct.includeRight z.val =
      genericHom V Algebra.TensorProduct.includeLeft z.val * ((1 : K) ⊗ₜ[V] d)) :
    ∃ (s : Kˣ) (u : Vˣ), a = s^n * Units.map (algebraMap V K).toMonoidHom u := by
  obtain ⟨s, w, hw⟩ := eigenfunction_unit V z.val z.ne_zero d eq
  rw [hw, Algebra.TensorProduct.tmul_pow] at power
  let t := a / s^n
  have h : t.val ⊗ₜ[V] (1 : A) = (1 : K) ⊗ₜ[V] (w^n).val := by
    have H := congrArg (fun v : K ⊗[V] A ↦ (s.val^n)⁻¹ • v) power
    simp only [smul_tmul', smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero _ s.ne_zero)] at H
    simpa only [t, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, div_eq_inv_mul, Units.val_mul, Units.val_inv_eq_inv_val] using H.symm
  obtain ⟨u, hu⟩ := scalar_unit V t (w^n) h
  refine ⟨s, u, ?_⟩
  rw [hu]
  exact (mul_div_cancel _ _).symm
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
