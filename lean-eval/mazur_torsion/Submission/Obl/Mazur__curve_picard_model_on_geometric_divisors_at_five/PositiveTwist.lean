import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology Polynomial LaurentPolynomial
open scoped Polynomial LaurentPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace LaurentChart
variable {R A B W : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]
  [Module R A] [Module R B] [Module R W] [Module R[X] B]
  [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
theorem eventually_surjective_twist (i : A →ₗ[R] W) (j : B →ₗ[R] W)
    (hj : IsChart LaurentPolynomial.invert j) [Module.Finite R (W ⧸ (i.coprod j).range)] :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (i.coprod ((T n : R[T;T⁻¹]) • j)) := by
  classical
  obtain ⟨m,k,hk⟩ := ChartComplex.augment (i.coprod j)
  let b := Pi.basisFun R (Fin m)
  have ev (w : W) : ∀ᶠ n : ℕ in atTop, w ∈ ((T n : R[T;T⁻¹]) • j).range := by
    obtain ⟨l,hl⟩ := hj.tail w
    filter_upwards [eventually_ge_atTop l.toNat] with n hn
    obtain ⟨z,hz⟩ := hl n (by omega)
    refine ⟨z,?_⟩
    change (T n : R[T;T⁻¹]) • j z = _
    rw [hz,invert_T,← mul_smul,← T_add,add_neg_cancel,T_zero,one_smul]
  filter_upwards [eventually_all.mpr (fun a : Fin m => ev (k (b a)))] with n hn
  let f := (T n : R[T;T⁻¹]) • j
  have hjle : j.range ≤ f.range := by
    rintro _ ⟨z,rfl⟩
    refine ⟨(X^n : R[X]) • z,?_⟩
    change (T n : R[T;T⁻¹]) • j ((X^n : R[X]) • z) = _
    rw [hj.polynomial_smul,toLaurent_X_pow,invert_T,← mul_smul,← T_add,add_neg_cancel,T_zero,one_smul]
  have hk' (v : Fin m → R) : k v ∈ f.range := by
    rw [← b.sum_repr v,map_sum]
    exact Submodule.sum_mem _ fun a _ => map_smul k _ _ ▸ f.range.smul_mem _ (hn a)
  intro w
  obtain ⟨⟨⟨a,z⟩,v⟩,hv⟩ := hk w
  have hz := f.range.add_mem (hjle (LinearMap.mem_range_self j z)) (hk' v)
  obtain ⟨z',hz'⟩ := hz
  exact ⟨(a,z'),(show i a + f z' = w by rw [hz',← add_assoc]; exact hv)⟩
end LaurentChart
namespace FrameSections
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.CurvePicard
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {p : X ⟶ Spec (.of R)} (C : PencilCover p)
  (e : Frames X)
def pencilTwist (n : ℕ) : Frames X := e * clutch C.cover ((overlapUnit C)^n)
set_option maxHeartbeats 1200000 in
theorem eventually_surjective_pencilTwist :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (differential C (pencilTwist C e n)) := by
  let U := C.l.U
  let V := C.r.U
  let Z := U ⊓ V
  let := openScalars p Z
  let := sectionScalars p e U
  let := sectionScalars p e V
  let := sectionScalars p e Z
  let := polynomialScalars p e C.r
  let := Module.compHom (sections e Z) (laurentMap C)
  have : IsScalarTower R R[T;T⁻¹] (sections e Z) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r s
    change laurentMap C (algebraMap R R[T;T⁻¹] r) • s = (algebraMap R Γ(X,Z) r) • s
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact congrArg (· • s) (eval₂_C _ _ r)
  let i := restrictSections p e (inf_le_left : Z ≤ U)
  let j := -restrictSections p e (inf_le_right : Z ≤ V)
  have hj := isChart_of_localization e C.r (laurentMap C) inf_le_right LaurentPolynomial.invert
    C.right_basic (laurent_right C)
  have : Module.Finite R (sections e Z ⧸ (i.coprod j).range) := (differential_finiteModel C e).cokernel_finite
  filter_upwards [LaurentChart.eventually_surjective_twist i j hj.neg] with n hn
  let a := (overlapUnit C)^n
  have hL := clutch_left C.cover a e
  have hZ : ChangeOn e (pencilTwist C e n) 1 Z := fun x => hL ⟨x.val,x.prop.1⟩
  let l := changeEquiv p hL
  let r := changeEquiv p (clutch_right C.cover a e)
  let w := changeEquiv p hZ
  intro s
  obtain ⟨⟨x,y⟩,hxy⟩ := hn (w.symm s)
  refine ⟨(l x,r y),?_⟩
  rw [← w.apply_symm_apply s,← hxy]
  apply Subtype.ext
  funext z
  let t := (X.presheaf.germ Z z.val z.prop).hom a.val
  have ht : (extendUnit Z a z.val).val = t := congrArg Units.val (dite_eq_left z.prop)
  have hg : laurentMap C (T n) = a.val := eval₂_T_n _ _ n
  change x.val ⟨z.val,z.prop.1⟩ * 1 + -(y.val ⟨z.val,z.prop.2⟩ * (extendUnit Z a z.val).val) =
    (x.val ⟨z.val,z.prop.1⟩ + (germs Z (laurentMap C (T n)) z) * (-y.val ⟨z.val,z.prop.2⟩)) * 1
  rw [ht,hg]
  simp [t, germs, mul_comm]
theorem PencilChart.parameter_ne_zero (c : PencilChart p) [Nonempty c.U] : c.a ≠ 0 := by
  let := openScalars p c.U
  let := parameterAlgebra p c.a
  have := c.projective
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := Γ(X,c.U)) (Polynomial.isRegular_X (R := R))
  intro ha
  apply one_ne_zero (α := Γ(X,c.U))
  apply hi
  change Polynomial.aeval (R := R) c.a Polynomial.X * 1 = Polynomial.aeval (R := R) c.a Polynomial.X * 0
  simp [ha]
theorem overlap_nonempty [IsIntegral X] : Nonempty (C.l.U ⊓ C.r.U : X.Opens) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rcases (show x ∈ C.l.U ∨ x ∈ C.r.U from C.cover.ge (Set.mem_univ x)) with hl | hr
  · have : Nonempty C.l.U := ⟨x,hl⟩
    rw [C.left_basic]
    exact Set.nonempty_coe_sort.mpr (not_not.mp fun h => C.l.parameter_ne_zero
      ((basicOpen_eq_bot_iff _).mp ((Opens.not_nonempty_iff_eq_bot _).mp h)))
  · have : Nonempty C.r.U := ⟨x,hr⟩
    rw [C.right_basic]
    exact Set.nonempty_coe_sort.mpr (not_not.mp fun h => C.r.parameter_ne_zero
      ((basicOpen_eq_bot_iff _).mp ((Opens.not_nonempty_iff_eq_bot _).mp h)))
theorem pencilTwist_nontrivial [IsIntegral X] (n : ℕ) :
    Nontrivial (overSections p (pencilTwist C 1 n) ⊤) := by
  let e := pencilTwist C 1 n
  let a := (overlapUnit C)^n
  let t := C.r.a^n
  let l := changeEquiv p (clutch_left C.cover a (1 : Frames X))
  let r := changeEquiv p (clutch_right C.cover a (1 : Frames X))
  let oneFrame (U : X.Opens) := frameEquiv (1 : Frames X) U 1 (fun x => by change (1 : Picard.Families X) / 1 ∈ Picard.regularAt X x.val; simp)
  let s := l (oneFrame C.l.U 1)
  let v := r (oneFrame C.r.U t)
  have hv : (s,v) ∈ (differential C e).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext z
    let A := X.presheaf.map (homOfLE (inf_le_left : C.l.U ⊓ C.r.U ≤ C.l.U)).op C.l.a
    let B := X.presheaf.map (homOfLE (inf_le_right : C.l.U ⊓ C.r.U ≤ C.r.U)).op C.r.a
    have hB : (germs C.r.U t ⟨z.val,z.prop.2⟩) = (germs (C.l.U ⊓ C.r.U) (B^n) z) := by
      rw [← map_pow]
      exact (X.presheaf.germ_res_apply inf_le_right.hom z.val z.prop t).symm
    have ht : (extendUnit (C.l.U ⊓ C.r.U) a z.val).val = germs _ (A^n) z :=
      congrArg Units.val (dite_eq_left z.prop)
    change germs C.l.U 1 ⟨z.val,z.prop.1⟩ * 1 * 1 +
      -(germs C.r.U t ⟨z.val,z.prop.2⟩ * 1 * (extendUnit (C.l.U ⊓ C.r.U) a z.val).val) = 0
    rw [ht,hB]
    simp only [map_one,Pi.one_apply,mul_one]
    have hBA : B*A=1 := (mul_comm ..).trans C.reciprocal
    have hm := congrArg (fun x => germs (C.l.U ⊓ C.r.U) x z)
      (show B^n * A^n = 1 by rw [← mul_pow,hBA,one_pow])
    rw [map_mul,Pi.mul_apply,map_one,Pi.one_apply] at hm
    rw [hm,add_neg_cancel]
  let z : (differential C e).ker := ⟨(s,v),hv⟩
  have hz : z ≠ 0 := by
    obtain ⟨y⟩ := overlap_nonempty C
    intro h
    have h0 := congrArg (fun k : (differential C e).ker => k.val.1.val ⟨y.val,y.prop.1⟩) h
    change germs C.l.U 1 ⟨y.val,y.prop.1⟩ * 1 * 1 = 0 at h0
    simp at h0
  exact ⟨⟨(kernelEquiv C e).symm z,0,fun h => hz ((kernelEquiv C e).symm.injective (h.trans (map_zero _).symm))⟩⟩
end FrameSections
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
