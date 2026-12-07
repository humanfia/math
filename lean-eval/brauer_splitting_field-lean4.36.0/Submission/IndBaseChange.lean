import Submission.Helpers

open Finsupp TensorProduct
open scoped MonoidAlgebra

namespace Submission.Helpers

section IndBaseChange

variable {K L S H A : Type}
variable [fieldK : Field K] [fieldL : Field L] [algebraKL : Algebra K L]
variable [groupS : Group S] [groupH : Group H]
variable [addA : AddCommGroup A] [moduleA : Module K A]

/-- The tensor-product representation used in the definition of induction,
with its scalar instances fixed explicitly. -/
noncomputable abbrev indTensorRepresentation
    (phi : S →* H) (rho : Representation K S A) :
    Representation K S (K[H] ⊗[K] A) :=
  @Representation.tprod K S K[H] A
    fieldK.toCommRing.toCommSemiring groupS.toMonoid inferInstance inferInstance
    addA.toAddCommMonoid moduleA
    ((Representation.leftRegular K H).comp phi) rho

/-- The induced coinvariant carrier with the same explicit scalar instances as
`indTensorRepresentation`. -/
abbrev ExplicitIndV (phi : S →* H) (rho : Representation K S A) :=
  @Representation.Coinvariants K S (K[H] ⊗[K] A)
    fieldK.toCommRing groupS.toMonoid inferInstance inferInstance
    (indTensorRepresentation phi rho)

/-- A dedicated carrier for an induced representation.  Its specialized,
opaque algebraic instances prevent typeclass synthesis from normalizing the
coinvariant quotient every time the carrier occurs in another type. -/
structure InducedCarrier (phi : S →* H) (rho : Representation K S A) where
  down : Representation.IndV phi rho

namespace InducedCarrier

def equiv (phi : S →* H) (rho : Representation K S A) :
    InducedCarrier phi rho ≃ Representation.IndV phi rho where
  toFun := down
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

noncomputable instance instAddCommGroup
    (phi : S →* H) (rho : Representation K S A) :
    AddCommGroup (InducedCarrier phi rho) :=
  (equiv phi rho).addCommGroup

noncomputable instance instModule
    (phi : S →* H) (rho : Representation K S A) :
    Module K (InducedCarrier phi rho) :=
  (equiv phi rho).addEquiv.module K

noncomputable def linearEquiv
    (phi : S →* H) (rho : Representation K S A) :
    InducedCarrier phi rho ≃ₗ[K] Representation.IndV phi rho where
  __ := equiv phi rho
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- The same carrier equivalence with the induced quotient written in the
instance-aligned form used by the base-change maps. -/
set_option maxHeartbeats 800000 in
noncomputable def explicitLinearEquiv
    (phi : S →* H) (rho : Representation K S A) :
    InducedCarrier phi rho ≃ₗ[K] ExplicitIndV phi rho where
  toFun := down
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem explicitLinearEquiv_apply
    (phi : S →* H) (rho : Representation K S A)
    (x : InducedCarrier phi rho) :
    explicitLinearEquiv phi rho x = x.down :=
  rfl

theorem explicitLinearEquiv_symm_apply
    (phi : S →* H) (rho : Representation K S A)
    (x : ExplicitIndV phi rho) :
    (explicitLinearEquiv phi rho).symm x = InducedCarrier.mk x :=
  rfl

@[simp] theorem linearEquiv_apply
    (phi : S →* H) (rho : Representation K S A)
    (x : InducedCarrier phi rho) :
    linearEquiv phi rho x = x.down :=
  rfl

@[simp] theorem linearEquiv_symm_apply
    (phi : S →* H) (rho : Representation K S A)
    (x : Representation.IndV phi rho) :
    (linearEquiv phi rho).symm x = InducedCarrier.mk x :=
  rfl

@[simp] theorem down_zero (phi : S →* H) (rho : Representation K S A) :
    (0 : InducedCarrier phi rho).down = 0 := by
  have h := map_zero (linearEquiv phi rho)
  simpa only [linearEquiv_apply] using h

@[simp] theorem down_add (phi : S →* H) (rho : Representation K S A)
    (x y : InducedCarrier phi rho) :
    (x + y).down = x.down + y.down := by
  have h := map_add (linearEquiv phi rho) x y
  simpa only [linearEquiv_apply] using h

@[simp] theorem down_smul (phi : S →* H) (rho : Representation K S A)
    (k : K) (x : InducedCarrier phi rho) :
    (k • x).down = k • x.down := by
  have h := map_smul (linearEquiv phi rho) k x
  simpa only [linearEquiv_apply] using h

@[simp] theorem mk_zero (phi : S →* H) (rho : Representation K S A) :
    InducedCarrier.mk (0 : Representation.IndV phi rho) =
      (0 : InducedCarrier phi rho) := by
  apply (linearEquiv phi rho).injective
  rfl

@[simp] theorem mk_add (phi : S →* H) (rho : Representation K S A)
    (x y : Representation.IndV phi rho) :
    InducedCarrier.mk (x + y) =
      InducedCarrier.mk x + InducedCarrier.mk y := by
  apply (linearEquiv phi rho).injective
  rfl

@[simp] theorem mk_smul (phi : S →* H) (rho : Representation K S A)
    (k : K) (x : Representation.IndV phi rho) :
    InducedCarrier.mk (k • x) =
      k • InducedCarrier.mk x := by
  apply (linearEquiv phi rho).injective
  rfl

end InducedCarrier

/-- A wrapped copy of an induced representation whose specialized instances
keep the quotient carrier opaque during elaboration. -/
abbrev IndBaseChangeSource
    (phi : S →* H) (rho : Representation K S A) :=
  InducedCarrier phi rho

/-- The original induced representation transported to the lifted source
carrier. -/
noncomputable def indBaseChangeSourceRepresentation
    (phi : S →* H) (rho : Representation K S A) :
    Representation K H (IndBaseChangeSource phi rho) :=
  ((InducedCarrier.linearEquiv phi rho).conjRingEquiv.symm).toMonoidHom.comp
    (Representation.ind phi rho)

@[simp] theorem indBaseChangeSourceRepresentation_apply
    (phi : S →* H) (rho : Representation K S A)
    (h : H) (x : IndBaseChangeSource phi rho) :
    indBaseChangeSourceRepresentation phi rho h x =
      InducedCarrier.mk (Representation.ind phi rho h x.down) := by
  apply (InducedCarrier.linearEquiv phi rho).injective
  rfl

@[simp] theorem indBaseChangeSourceRepresentation_apply_down
    (phi : S →* H) (rho : Representation K S A)
    (h : H) (x : IndBaseChangeSource phi rho) :
    (indBaseChangeSourceRepresentation phi rho h x).down =
      Representation.ind phi rho h x.down :=
  rfl

abbrev IndBaseChangeTarget
    (phi : S →* H) (rho : Representation K S A) :=
  InducedCarrier phi (baseChangeRepresentation (L := L) rho)

/-- The induced representation transported to `IndBaseChangeTarget`. -/
noncomputable def indBaseChangeTargetRepresentation
    (phi : S →* H) (rho : Representation K S A) :
    Representation L H (IndBaseChangeTarget (L := L) phi rho) :=
  ((InducedCarrier.linearEquiv phi
      (baseChangeRepresentation (L := L) rho)).conjRingEquiv.symm).toMonoidHom.comp
    (Representation.ind phi (baseChangeRepresentation (L := L) rho))

@[simp] theorem indBaseChangeTargetRepresentation_apply_down
    (phi : S →* H) (rho : Representation K S A)
    (h : H) (x : IndBaseChangeTarget (L := L) phi rho) :
    (indBaseChangeTargetRepresentation (L := L) phi rho h x).down =
      Representation.ind phi (baseChangeRepresentation (L := L) rho) h x.down :=
  rfl

/-- Forgetting the universe lift identifies the transported action with the
ordinary induced action. -/
noncomputable def indBaseChangeTargetEquiv
    (phi : S →* H) (rho : Representation K S A) :
    (indBaseChangeTargetRepresentation (L := L) phi rho).Equiv
      (Representation.ind phi
        (baseChangeRepresentation (L := L) rho)) := by
  apply Representation.Equiv.mk
    (InducedCarrier.linearEquiv phi
      (baseChangeRepresentation (L := L) rho))
  intro h
  apply LinearMap.ext
  intro x
  rfl

set_option maxHeartbeats 800000 in
noncomputable def indBaseChangeLinearEquiv
    (phi : S →* H) (rho : Representation K S A) :
    L ⊗[K] IndBaseChangeSource phi rho ≃ₗ[L]
      IndBaseChangeTarget (L := L) phi rho := by
  let e₁ :=
    coinvariantsBaseChangeEquiv (K := K) (L := L) (G := S)
      (V := K[H] ⊗[K] A)
      (indTensorRepresentation phi rho)
  let e₂ :=
    coinvariantsEquiv (K := L) (S := S)
      (V := L ⊗[K] (K[H] ⊗[K] A))
      (W := L[H] ⊗[L] (L ⊗[K] A))
      (indTensorBaseChangeRepresentationEquiv (K := K) (L := L) phi rho)
  let e₀ :
      L ⊗[K] IndBaseChangeSource phi rho ≃ₗ[L]
        L ⊗[K] ExplicitIndV phi rho :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L)
      (InducedCarrier.explicitLinearEquiv phi rho)
  exact ((e₀.trans e₁).trans e₂).trans
    (InducedCarrier.explicitLinearEquiv phi
      (baseChangeRepresentation (L := L) rho)).symm

set_option maxHeartbeats 800000 in
@[simp] theorem indBaseChangeLinearEquiv_tmul_mk
    (phi : S →* H) (rho : Representation K S A)
    (c : L) (h : H) (a : A) :
    (indBaseChangeLinearEquiv (K := K) (L := L) phi rho
        (c ⊗ₜ[K] InducedCarrier.mk
          (Representation.IndV.mk phi rho h a))).down =
      Representation.IndV.mk phi (baseChangeRepresentation (L := L) rho) h
        (c ⊗ₜ[K] a) := by
  classical
  simp [indBaseChangeLinearEquiv, coinvariantsBaseChangeEquiv,
    InducedCarrier.explicitLinearEquiv_apply, InducedCarrier.explicitLinearEquiv_symm_apply,
    Representation.IndV.mk, coinvariantsEquiv,
    indTensorBaseChangeRepresentationEquiv]

set_option maxHeartbeats 800000 in
theorem indBaseChangeLinearEquiv_intertwines
    (phi : S →* H) (rho : Representation K S A)
    (h : H) (x : L ⊗[K] IndBaseChangeSource phi rho) :
    indBaseChangeLinearEquiv (K := K) (L := L) phi rho
        ((indBaseChangeSourceRepresentation phi rho h).baseChange L x) =
      indBaseChangeTargetRepresentation (L := L) phi rho h
        (indBaseChangeLinearEquiv (K := K) (L := L) phi rho x) := by
  classical
  apply (InducedCarrier.linearEquiv phi
    (baseChangeRepresentation (L := L) rho)).injective
  induction x using TensorProduct.induction_on with
  | zero => simp [indBaseChangeSourceRepresentation,
      indBaseChangeTargetRepresentation]
  | tmul c q =>
      rcases q with ⟨q⟩
      induction q using Representation.Coinvariants.induction_on with
      | h y =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | tmul p a =>
              induction p using MonoidAlgebra.induction_linear with
              | zero => simp
              | add p q hp hq =>
                  simpa only [add_tmul, map_add, tmul_add,
                    InducedCarrier.mk_add, InducedCarrier.down_add] using
                  congrArg₂ (· + ·) hp hq
              | single i k =>
                  have hsingle :
                      MonoidAlgebra.single i k =
                        k • MonoidAlgebra.single i (1 : K) := by
                    rw [MonoidAlgebra.smul_single', mul_one]
                  rw [hsingle]
                  simp only [TensorProduct.smul_tmul]
                  simp only [InducedCarrier.linearEquiv_apply,
                    LinearMap.baseChange_tmul,
                    indBaseChangeSourceRepresentation_apply,
                    indBaseChangeTargetRepresentation_apply_down]
                  change
                    (indBaseChangeLinearEquiv (K := K) (L := L) phi rho
                      (c ⊗ₜ[K] InducedCarrier.mk
                        (Representation.ind phi rho h
                          (Representation.IndV.mk phi rho i (k • a))))).down =
                    Representation.ind phi
                      (baseChangeRepresentation (L := L) rho) h
                      ((indBaseChangeLinearEquiv (K := K) (L := L) phi rho
                        (c ⊗ₜ[K] InducedCarrier.mk
                          (Representation.IndV.mk phi rho i (k • a)))).down)
                  rw [Representation.ind_mk,
                    indBaseChangeLinearEquiv_tmul_mk,
                    indBaseChangeLinearEquiv_tmul_mk,
                    Representation.ind_mk]
          | add x y hx hy =>
              simpa only [map_add, tmul_add, InducedCarrier.mk_add,
                InducedCarrier.down_add] using congrArg₂ (· + ·) hx hy
  | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy

set_option maxHeartbeats 800000 in
noncomputable def indBaseChangeEquiv
    (phi : S →* H) (rho : Representation K S A) :
    (@baseChangeRepresentation K L H (IndBaseChangeSource phi rho)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (indBaseChangeSourceRepresentation phi rho)).Equiv
        (indBaseChangeTargetRepresentation (L := L) phi rho) := by
  apply Representation.Equiv.mk
    (indBaseChangeLinearEquiv (K := K) (L := L) phi rho)
  intro h
  apply LinearMap.ext
  intro x
  exact indBaseChangeLinearEquiv_intertwines phi rho h x

end IndBaseChange

section IndEquiv

variable {K S H A B : Type} [Field K] [Group S] [Group H]
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- Induction carries an equivalence of source representations to an equivalence of the
induced representations. -/
noncomputable def indEquivOfEquiv (phi : S →* H)
    (rho : Representation K S A) (tau : Representation K S B)
    (e : rho.Equiv tau) :
    (Representation.ind phi rho).Equiv (Representation.ind phi tau) :=
  Representation.equivOfIso ((Rep.indFunctor K phi).mapIso (Rep.mkIso e))

end IndEquiv

section IndDescent

variable {K L S H A : Type} [Field K] [Field L] [Group S] [Group H]
variable [AddCommGroup A] [Module L A]

/-- Inducing a representation that descends along a field embedding again gives a
representation descending along that embedding. -/
theorem Descends.ind (fieldMap : K →+* L) (phi : S →* H)
    (rho : Representation L S A) (h : Descends fieldMap rho) :
    Descends fieldMap (Representation.ind phi rho) := by
  rcases h with ⟨W, instAdd, instModule, sigma, f, hf⟩
  letI : AddCommGroup W := instAdd
  letI : Module K W := instModule
  letI : Algebra K L := fieldMap.toAlgebra
  let e : (baseChangeRepresentation (L := L) sigma).Equiv rho :=
    Representation.Equiv.mk f fun g ↦ by
      ext x
      exact hf g x
  let indEquiv :
      (baseChangeRepresentation (K := K) (L := L)
        (indBaseChangeSourceRepresentation phi sigma)).Equiv
        (Representation.ind phi rho) :=
    (indBaseChangeEquiv (K := K) (L := L) phi sigma).trans
      ((indBaseChangeTargetEquiv (L := L) phi sigma).trans
        (indEquivOfEquiv phi _ _ e))
  refine ⟨IndBaseChangeSource phi sigma, inferInstance, inferInstance,
    indBaseChangeSourceRepresentation phi sigma, indEquiv.toLinearEquiv, ?_⟩
  intro g x
  exact LinearMap.congr_fun (indEquiv.toIntertwiningMap.isIntertwining' g) x

end IndDescent

section CyclotomicIndDescent

/-- A one-dimensional representation of a subgroup descends after induction to an ambient finite
group, using the cyclotomic field of the ambient exponent. -/
theorem oneDimensional_ind_descends_cyclotomic
    (G H : Type) [Group G] [Fintype G] [Group H]
    (inclusion : H →* G) (hinclusion : Function.Injective inclusion)
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ H V) (e : ℂ ≃ₗ[ℂ] V) :
    Descends (cyclotomicEmbedding G) (Representation.ind inclusion rho) := by
  apply Descends.ind (cyclotomicEmbedding G) inclusion rho
  apply oneDimensional_descends (cyclotomicEmbedding G) rho e
  intro h
  apply mem_fieldRange_cyclotomicEmbedding_of_pow_exponent_eq_one G
  rw [← map_pow]
  have hh : h ^ Monoid.exponent G = 1 := by
    apply hinclusion
    rw [map_pow, map_one, Monoid.pow_exponent_eq_one]
  rw [hh, map_one]

/-- Any representation equivariantly identified with an induced one-dimensional
subgroup representation descends to the ambient exponent cyclotomic field. -/
theorem equiv_ind_oneDimensional_descends_cyclotomic
    (G H : Type) [Group G] [Fintype G] [Group H]
    (inclusion : H →* G) (hinclusion : Function.Injective inclusion)
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ H V) (basis : ℂ ≃ₗ[ℂ] V)
    (U : Type) [AddCommGroup U] [Module ℂ U]
    (tau : Representation ℂ G U)
    (e : (Representation.ind inclusion rho).Equiv tau) :
    Descends (cyclotomicEmbedding G) tau := by
  apply Descends.of_equiv (cyclotomicEmbedding G)
    (Representation.ind inclusion rho) tau e.toLinearEquiv
  · intro g x
    exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
  · exact oneDimensional_ind_descends_cyclotomic G H inclusion hinclusion V rho basis

end CyclotomicIndDescent

end Submission.Helpers
