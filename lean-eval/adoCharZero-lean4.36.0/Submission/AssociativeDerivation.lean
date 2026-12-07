import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NoncommRing

noncomputable section

namespace Submission

universe u

variable (K A : Type u) [Field K] [Ring A] [Algebra K A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie subalgebra of linear endomorphisms satisfying the associative Leibniz law. -/
def associativeDerivations : LieSubalgebra K (Module.End K A) where
  carrier := {D | ∀ a b, D (a * b) = D a * b + a * D b}
  zero_mem' := by simp
  add_mem' := by
    intro D E hD hE a b
    change D (a * b) + E (a * b) =
      (D a + E a) * b + a * (D b + E b)
    rw [hD a b, hE a b]
    noncomm_ring
  smul_mem' := by
    intro c D hD a b
    change c • D (a * b) = (c • D a) * b + a * (c • D b)
    rw [hD a b, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' := by
    intro D E hD hE a b
    change D (E (a * b)) - E (D (a * b)) =
      (D (E a) - E (D a)) * b + a * (D (E b) - E (D b))
    rw [hD a b, hE a b, map_add, map_add, hD, hD, hE, hE]
    noncomm_ring

/-- A `K`-linear derivation of a possibly noncommutative associative algebra. -/
abbrev AssociativeDerivation := associativeDerivations K A

namespace AssociativeDerivation

variable {K A}

@[simp]
theorem leibniz (D : AssociativeDerivation K A) (a b : A) :
    D.1 (a * b) = D.1 a * b + a * D.1 b :=
  D.2 a b

/-- Forget the Leibniz law and retain the underlying linear endomorphism. -/
def toEnd : AssociativeDerivation K A →ₗ⁅K⁆ Module.End K A :=
  { toLinearMap :=
      { toFun := fun D ↦ D.1
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    map_lie' := by intros; rfl }

/-- A submodule is stable under an associative derivation. -/
def Stable (J : Submodule K A) (D : AssociativeDerivation K A) : Prop :=
  ∀ ⦃a⦄, a ∈ J → D.1 a ∈ J

/-- Associative derivations preserving a fixed submodule form a Lie subalgebra. -/
def preserving (J : Submodule K A) : LieSubalgebra K (AssociativeDerivation K A) where
  carrier := {D | Stable J D}
  zero_mem' := by
    intro a _
    change (0 : A) ∈ J
    exact J.zero_mem
  add_mem' := by
    intro D E hD hE a ha
    change D.1 a + E.1 a ∈ J
    exact J.add_mem (hD ha) (hE ha)
  smul_mem' := by
    intro c D hD a ha
    change c • D.1 a ∈ J
    exact J.smul_mem c (hD ha)
  lie_mem' := by
    intro D E hD hE a ha
    change D.1 (E.1 a) - E.1 (D.1 a) ∈ J
    exact J.sub_mem (hD (hE ha)) (hE (hD ha))

/-- A stable derivation descends to the quotient by the stable submodule. -/
def descend (J : Submodule K A) (D : AssociativeDerivation K A) (hD : Stable J D) :
    Module.End K (A ⧸ J) :=
  J.mapQ J D.1 (by
    intro a ha
    exact hD ha)

@[simp]
theorem descend_mk (J : Submodule K A) (D : AssociativeDerivation K A)
    (hD : Stable J D) (a : A) :
    descend J D hD (Submodule.Quotient.mk a) = Submodule.Quotient.mk (D.1 a) :=
  rfl

/-- The preserving derivations act linearly and Lie-compatibly on the quotient. -/
def descendedLieHom (J : Submodule K A) :
    preserving J →ₗ⁅K⁆ Module.End K (A ⧸ J) where
  toLinearMap :=
    { toFun := fun D ↦ descend J D.1 D.2
      map_add' := by
        intro D E
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ a => rfl
      map_smul' := by
        intro c D
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ a => rfl }
  map_lie' := by
    intro D E
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
        rfl

/-- A submodule of an algebra is a left ideal when it is stable under left multiplication. -/
def IsLeftIdeal (J : Submodule K A) : Prop :=
  ∀ a ⦃x⦄, x ∈ J → a * x ∈ J

/-- A submodule of an algebra is a right ideal when it is stable under right multiplication. -/
def IsRightIdeal (J : Submodule K A) : Prop :=
  ∀ ⦃x⦄, x ∈ J → ∀ a, x * a ∈ J

/-- The supremum of two two-sided ideals is two-sided. -/
instance (priority := low) idealSupIsTwoSided (I J : Ideal A)
    [I.IsTwoSided] [J.IsTwoSided] : (I ⊔ J).IsTwoSided where
  mul_mem_of_left a hx := by
    rcases Submodule.mem_sup.mp hx with ⟨i, hi, j, hj, rfl⟩
    simpa [add_mul] using (I ⊔ J).add_mem
      (Submodule.mem_sup_left (I.mul_mem_right a hi))
      (Submodule.mem_sup_right (J.mul_mem_right a hj))

/-- Regard an ideal of a `K`-algebra as the `K`-submodule used for linear quotients. -/
def idealSubmodule (I : Ideal A) : Submodule K A :=
  I.restrictScalars K

@[simp]
theorem mem_idealSubmodule (I : Ideal A) (a : A) : a ∈ idealSubmodule (K := K) I ↔ a ∈ I :=
  Iff.rfl

/-- Scalar restriction of every ideal is a left ideal for the quotient action. -/
theorem idealSubmodule_isLeftIdeal (I : Ideal A) :
    IsLeftIdeal (idealSubmodule (K := K) I) := by
  intro a x hx
  exact I.mul_mem_left a hx

/-- Scalar restriction of a two-sided ideal is a right ideal as well. -/
theorem idealSubmodule_isRightIdeal (I : Ideal A) [I.IsTwoSided] :
    IsRightIdeal (idealSubmodule (K := K) I) := by
  intro x hx a
  exact I.mul_mem_right a hx

/-- A derivation preserving a two-sided ideal preserves every ideal power. -/
theorem stable_idealSubmodule_pow (D : AssociativeDerivation K A) (I : Ideal A)
    [I.IsTwoSided] (hI : Stable (idealSubmodule (K := K) I) D) (n : ℕ) :
    Stable (idealSubmodule (K := K) (I ^ n)) D := by
  induction n with
  | zero =>
      intro a _
      simp [idealSubmodule, Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
      intro a ha
      rw [show n + 1 = n.succ by rfl, Ideal.IsTwoSided.pow_succ] at ha ⊢
      change a ∈ I * I ^ n at ha
      change D.1 a ∈ I * I ^ n
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        rw [leibniz]
        exact (I * I ^ n).add_mem
          (Ideal.mul_mem_mul (hI hx) hy)
          (Ideal.mul_mem_mul hx (ih hy))
      · intro x y hx hy
        rw [map_add]
        exact (I * I ^ n).add_mem hx hy

/-- Modulo a two-sided ideal `I`, the `n`th power of `I ⊔ J` is controlled by `J ^ n`. -/
theorem idealSup_pow_le_sup_pow (I J : Ideal A) [I.IsTwoSided] [J.IsTwoSided]
    (n : ℕ) : (I ⊔ J) ^ n ≤ I ⊔ J ^ n := by
  induction n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro x hx y hy
      rcases Submodule.mem_sup.mp (ih hx) with ⟨i, hi, q, hq, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨j, hj, r, hr, rfl⟩
      have hij : i * j ∈ I := I.mul_mem_right j hi
      have hir : i * r ∈ I := I.mul_mem_right r hi
      have hqj : q * j ∈ I := I.mul_mem_left q hj
      have hqr : q * r ∈ J ^ n * J := Ideal.mul_mem_mul hq hr
      exact Submodule.mem_sup.mpr ⟨i * j + i * r + q * j,
        I.add_mem (I.add_mem hij hir) hqj, q * r, hqr, by noncomm_ring⟩

private def leftMulLinear (a : A) : Module.End K A where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' := by
    intro c x
    exact Algebra.mul_smul_comm c a x

/-- Left multiplication descends through a left ideal. -/
def quotientLeftMul (J : Submodule K A) (hJ : IsLeftIdeal J) (a : A) :
    Module.End K (A ⧸ J) :=
  J.mapQ J (leftMulLinear a) (by
    intro x hx
    exact hJ a hx)

@[simp]
theorem quotientLeftMul_mk (J : Submodule K A) (hJ : IsLeftIdeal J) (a x : A) :
    quotientLeftMul J hJ a (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (a * x) :=
  rfl

/-- The quotient by a left ideal carries the left regular algebra action. -/
def quotientLeftAction (J : Submodule K A) (hJ : IsLeftIdeal J) :
    A →ₐ[K] Module.End K (A ⧸ J) where
  toFun := quotientLeftMul J hJ
  map_one' := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => simp
  map_mul' a b := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => simp [Module.End.mul_eq_comp, mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => simp
  map_add' a b := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => simp [add_mul]
  commutes' c := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
        change Submodule.Quotient.mk ((algebraMap K A c) * x) =
          (algebraMap K (Module.End K (A ⧸ J)) c) (Submodule.Quotient.mk x)
        rw [← Algebra.smul_def, Submodule.Quotient.mk_smul]
        rfl

/-- The mixed commutator is left multiplication by the derivative of the multiplier. -/
theorem descend_commutator_quotientLeftMul (J : Submodule K A) (hJ : IsLeftIdeal J)
    (D : AssociativeDerivation K A) (hD : Stable J D) (a : A) :
    ⁅descend J D hD, quotientLeftMul J hJ a⁆ = quotientLeftMul J hJ (D.1 a) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
      simp [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp, leibniz]

end AssociativeDerivation

end Submission
