import Mathlib
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped TensorProduct
section
variable (R G A B : Type*) [CommRing R] [Group G] [Fintype G] [CommRing A] [Algebra R A]
  [MulSemiringAction G A] [SMulCommClass G R A] [CommRing B] [Algebra R B]
  [Invertible (Fintype.card G : R)]
/-- Scalar extension of the inclusion of invariant elements. -/
noncomputable def invariantBaseChange : B ⊗[R] (FixedPoints.subalgebra R A G) →ₐ[B] B ⊗[R] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) (FixedPoints.subalgebra R A G).val
/-- The action on the second factor after scalar extension. -/
noncomputable def tensorAction (g : G) : B ⊗[R] A →ₐ[B] B ⊗[R] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) (MulSemiringAction.toAlgHom R A g)
private noncomputable def reynolds : A →ₗ[R] (FixedPoints.subalgebra R A G) :=
  let ρ := Representation.ofDistribMulAction R G A
  ρ.averageMap.codRestrict (FixedPoints.subalgebra R A G).toSubmodule
    (fun a ↦ ρ.averageMap_invariant a)
/-- The inclusion of invariants remains injective under arbitrary base change. -/
theorem invariantBaseChange_injective : Function.Injective (invariantBaseChange R G A B) := by
  let π := reynolds R G A
  let i := (FixedPoints.subalgebra R A G).val.toLinearMap
  have h : π ∘ₗ i = LinearMap.id := by
    ext x
    exact (Representation.ofDistribMulAction R G A).averageMap_id x x.property
  have hb := congrArg (LinearMap.baseChange B) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hb
  exact (show Function.LeftInverse (π.baseChange B) (invariantBaseChange R G A B) from
    fun x ↦ DFunLike.congr_fun hb x).injective
/-- The image after scalar extension is exactly the algebra fixed by the extended action. -/
theorem mem_range_invariantBaseChange_iff (x : B ⊗[R] A) :
    x ∈ (invariantBaseChange R G A B).range ↔ ∀ g : G, tensorAction R G A B g x = x := by
  constructor
  · rintro ⟨y, rfl⟩ g
    induction y using TensorProduct.inductionOn with
    | tmul b a =>
      change b ⊗ₜ[R] (g • (a : A)) = b ⊗ₜ[R] (a : A)
      rw [a.property g]
    | add y z hy hz => simpa only [map_add] using congrArg₂ (· + ·) hy hz
  · intro hx
    classical
    let π := reynolds R G A
    let i := (FixedPoints.subalgebra R A G).val.toLinearMap
    let ρ := Representation.ofDistribMulAction R G A
    have hi : i ∘ₗ π = ρ.averageMap := rfl
    have havg : ρ.averageMap = ⅟(Fintype.card G : R) • ∑ g : G, ρ g := by
      simp [Representation.averageMap, GroupAlgebra.average]
    have hb := congrArg (LinearMap.baseChange B) (hi.trans havg)
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_smul] at hb
    have hs : (∑ g : G, ρ g).baseChange B = ∑ g : G, (ρ g).baseChange B :=
      map_sum (LinearMap.baseChangeHom R B A A) _ _
    rw [hs] at hb
    refine ⟨π.baseChange B x, ?_⟩
    change (i.baseChange B ∘ₗ π.baseChange B) x = x
    rw [hb, LinearMap.smul_apply, LinearMap.sum_apply]
    change ⅟(Fintype.card G : R) • ∑ g : G, tensorAction R G A B g x = x
    simp [hx, ← Nat.cast_smul_eq_nsmul R, smul_smul]
end
open scoped nonZeroDivisors
/-- An invariant subring of a normal ring is integrally closed whenever its regular
denominators remain regular upstairs. -/
theorem isIntegrallyClosed_of_range_fixed {S A ι : Type*} [CommRing S] [CommRing A]
    [IsIntegrallyClosed A] (f : S →+* A) (hf : Function.Injective f)
    (hd : S⁰ ≤ A⁰.comap f) (σ : ι → A →+* A)
    (hfix : ∀ a, a ∈ f.range ↔ ∀ i, σ i a = a) : IsIntegrallyClosed S := by
  refine (isIntegrallyClosed_iff (FractionRing S)).2 fun {x} hx ↦ ?_
  let F : FractionRing S →+* FractionRing A := IsLocalization.map _ f hd
  have hF (s : S) : F (algebraMap S (FractionRing S) s) = algebraMap A (FractionRing A) (f s) :=
    IsLocalization.map_eq hd s
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing A)).1 ‹IsIntegrallyClosed A›
    (IsIntegral.map_of_comp_eq f F (RingHom.ext fun s ↦ (hF s).symm) hx)
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj S⁰ x
  have had : a * f d = f n := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, ha, ← hF, ← map_mul, hnd, hF]
  have hfixed (s : S) (i : ι) : σ i (f s) = f s := (hfix _).1 ⟨s, rfl⟩ i
  have hreg := (isRegular_iff_mem_nonZeroDivisors.2 (show f d ∈ A⁰ from hd d.property)).right
  obtain ⟨z, rfl⟩ := (hfix a).2 fun i ↦ hreg (by
    change σ i a * f d = a * f d
    rw [← hfixed (d : S) i, ← map_mul, had, hfixed, hfixed, had])
  refine ⟨z, ?_⟩
  apply (IsLocalization.map_units (FractionRing S) d).mul_left_inj.mp
  rw [← map_mul, hnd]
  exact congrArg _ (hf (by simpa only [map_mul] using had))
/-- A non-zero-divisor in the invariant ring remains regular in the reduced ring upstairs. -/
theorem map_nonZeroDivisors_of_fixed {S A G : Type*} [CommRing S] [CommRing A] [IsReduced A]
    [Group G] [Fintype G] [MulSemiringAction G A] (f : S →+* A) (hf : Function.Injective f)
    (hfix : ∀ a, a ∈ f.range ↔ ∀ g : G, g • a = a) : S⁰ ≤ A⁰.comap f := by
  classical
  intro s hs
  refine mem_nonZeroDivisors_iff_left.2 fun a ha ↦ ?_
  have horbit (g : G) : f s * (g • a) = 0 := by
    have h := congrArg (g • ·) ha
    simpa only [smul_mul', (hfix _).1 ⟨s, rfl⟩ g, smul_zero] using h
  have hprod (U : Finset G) : Polynomial.C (f s) * (∏ g ∈ U, (Polynomial.X - Polynomial.C (g • a))) =
      Polynomial.C (f s) * Polynomial.X ^ U.card := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert g V hg ih =>
      rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, ← mul_assoc, mul_sub,
        ← Polynomial.C_mul, horbit, map_zero, sub_zero, pow_succ,
        mul_right_comm (Polynomial.C _) Polynomial.X, ih, mul_assoc]
  have hchar : MulSemiringAction.charpoly G a = Polynomial.X ^ Fintype.card G := by
    ext n
    have heq := congrArg (fun P : Polynomial A ↦ P.coeff n) (hprod Finset.univ)
    change (MulSemiringAction.charpoly G a).coeff n = _
    obtain ⟨v, hv⟩ := (hfix _).2 (MulSemiringAction.smul_coeff_charpoly a n)
    have hX : ((Polynomial.X : Polynomial A) ^ Fintype.card G).coeff n =
        f (((Polynomial.X : Polynomial S) ^ Fintype.card G).coeff n) := by simp [Polynomial.coeff_X_pow]
    rw [← hv, hX]
    congr 1
    apply (isRegular_iff_mem_nonZeroDivisors.2 hs).left
    apply hf
    rw [map_mul, map_mul, hv, ← hX]
    simpa only [Polynomial.coeff_C_mul, Finset.card_univ, MulSemiringAction.charpoly_eq] using heq
  apply isNilpotent_iff_eq_zero.mp
  refine ⟨Fintype.card G, ?_⟩
  simpa [hchar] using MulSemiringAction.eval_charpoly G a
/-- The extended action as a monoid homomorphism to ring endomorphisms. -/
private noncomputable def tensorActionHom (R G A B : Type*) [CommRing R] [Group G] [CommRing A]
    [Algebra R A] [MulSemiringAction G A] [SMulCommClass G R A] [CommRing B] [Algebra R B] :
    G →* ((B ⊗[R] A) →+* (B ⊗[R] A)) where
  toFun g := (tensorAction R G A B g).toRingHom
  map_one' := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b a =>
      change b ⊗ₜ[R] ((1 : G) • a) = b ⊗ₜ[R] a
      rw [one_smul]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  map_mul' g h := by
    apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b a =>
      change b ⊗ₜ[R] ((g * h) • a) = b ⊗ₜ[R] (g • h • a)
      rw [mul_smul]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
/-- Reduced integrally closed geometric fibers upstairs give integrally closed fibers
for the tame quotient, including when the cover has several components. -/
theorem isIntegrallyClosed_invariantBaseChange (R G A B : Type*) [CommRing R] [Group G]
    [Fintype G] [CommRing A] [Algebra R A] [MulSemiringAction G A] [SMulCommClass G R A]
    [CommRing B] [Algebra R B] [Invertible (Fintype.card G : R)]
    [IsReduced (B ⊗[R] A)] [IsIntegrallyClosed (B ⊗[R] A)] :
    IsIntegrallyClosed (B ⊗[R] (FixedPoints.subalgebra R A G)) := by
  let f := invariantBaseChange R G A B
  have hf := invariantBaseChange_injective R G A B
  let := MulSemiringAction.compHom (B ⊗[R] A) (tensorActionHom R G A B)
  have hfix (a : B ⊗[R] A) : a ∈ f.toRingHom.range ↔ ∀ g : G, g • a = a :=
    mem_range_invariantBaseChange_iff R G A B a
  exact isIntegrallyClosed_of_range_fixed f.toRingHom hf (map_nonZeroDivisors_of_fixed _ hf hfix)
    (fun g ↦ (tensorAction R G A B g).toRingHom) hfix
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
