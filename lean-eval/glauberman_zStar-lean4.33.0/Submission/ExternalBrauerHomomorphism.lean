import Submission.BrauerHomomorphism

namespace Submission

open scoped BigOperators
open MulAction

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance externalBrauerDecidableEq {α : Type*} : DecidableEq α :=
  Classical.decEq α
local instance externalBrauerDecidableProp (P : Prop) : Decidable P :=
  Classical.propDecidable P

def actionFixedSubgroup
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H] :
    Subgroup H where
  carrier := {h | ∀ p : P, p • h = h}
  one_mem' p := smul_one p
  mul_mem' {a b} ha hb p := by rw [smul_mul', ha p, hb p]
  inv_mem' {a} ha p := by
    have hap := ha p
    change (MulDistribMulAction.toMonoidHom H p) a = a at hap
    change (MulDistribMulAction.toMonoidHom H p) a⁻¹ = a⁻¹
    rw [(MulDistribMulAction.toMonoidHom H p).map_inv, hap]

noncomputable def actionGroupAlgebraAutomorphism
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H]
    (p : P) :
    MonoidAlgebra BrauerField H ≃ₐ[BrauerField]
      MonoidAlgebra BrauerField H :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    ((MulDistribMulAction.toMulAut P H) p)

noncomputable def actionFixedGroupAlgebra
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H] :
    Subalgebra BrauerField (MonoidAlgebra BrauerField H) :=
  ⨅ p : P, AlgHom.equalizer
    (actionGroupAlgebraAutomorphism P H p).toAlgHom
    (AlgHom.id BrauerField (MonoidAlgebra BrauerField H))

theorem mem_actionFixedGroupAlgebra
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H]
    (x : MonoidAlgebra BrauerField H) :
    x ∈ actionFixedGroupAlgebra P H ↔
      ∀ p : P, actionGroupAlgebraAutomorphism P H p x = x := by
  simp [actionFixedGroupAlgebra]

theorem actionFixedGroupAlgebra_coeff_smul
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H]
    (x : actionFixedGroupAlgebra P H) (p : P) (h : H) :
    x.1.coeff (p • h) = x.1.coeff h := by
  have hfixed := (mem_actionFixedGroupAlgebra P H x.1).mp x.2 p
  have hcoeff := congrArg
    (fun y : MonoidAlgebra BrauerField H ↦ y.coeff (p • h)) hfixed
  simpa [actionGroupAlgebraAutomorphism] using hcoeff.symm

noncomputable def actionBrauerProjection
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H] :
    actionFixedGroupAlgebra P H →ₗ[BrauerField]
      MonoidAlgebra BrauerField (actionFixedSubgroup P H) where
  toFun x := MonoidAlgebra.comapDomain
    (actionFixedSubgroup P H).subtype Subtype.val_injective x.1
  map_add' x y := by ext h; simp
  map_smul' r x := by ext h; simp

@[simp]
theorem actionBrauerProjection_coeff
    (P H : Type*) [Group P] [Group H] [MulDistribMulAction P H]
    (x : actionFixedGroupAlgebra P H) (h : actionFixedSubgroup P H) :
    (actionBrauerProjection P H x).coeff h = x.1.coeff (h : H) := by
  simp [actionBrauerProjection]

private theorem sum_eq_sum_fixedPoints_of_isPGroup_external
    {p : ℕ} {P α k : Type*}
    [Group P] [MulAction P α] [Fintype α]
    [Fintype (fixedPoints P α)]
    [Field k] [CharP k p] [Fact p.Prime]
    (hP : IsPGroup p P) (f : α → k)
    (hf : ∀ (q : P) (a : α), f (q • a) = f a) :
    ∑ a : α, f a = ∑ a : fixedPoints P α, f a := by
  have fiberCard (z : k) :
      (Nat.card {a : α // f a = z} : k) =
        Nat.card {a : fixedPoints P α // f a.1 = z} := by
    letI : MulAction P {a : α // f a = z} := {
      smul q a := ⟨q • a.1, (hf q a.1).trans a.2⟩
      one_smul a := Subtype.ext (one_smul P a.1)
      mul_smul q r a := Subtype.ext (mul_smul q r a.1) }
    let fixedFiberEquiv :
        fixedPoints P {a : α // f a = z} ≃
          {a : fixedPoints P α // f a.1 = z} := {
      toFun a :=
        ⟨⟨a.1.1, by
          rw [mem_fixedPoints]
          intro q
          exact congrArg Subtype.val ((mem_fixedPoints.mp a.2) q)⟩,
          a.1.2⟩
      invFun a :=
        ⟨⟨a.1.1, a.2⟩, by
          rw [mem_fixedPoints]
          intro q
          apply Subtype.ext
          exact (mem_fixedPoints.mp a.1.2) q⟩
      left_inv a := by ext; rfl
      right_inv a := by ext; rfl }
    calc
      (Nat.card {a : α // f a = z} : k) =
          Nat.card (fixedPoints P {a : α // f a = z}) :=
        CharP.natCast_eq_natCast' k p
          (hP.card_modEq_card_fixedPoints {a : α // f a = z})
      _ = Nat.card {a : fixedPoints P α // f a.1 = z} := by
        rw [Nat.card_congr fixedFiberEquiv]
  let values : Finset k := Finset.univ.image f
  calc
    ∑ a : α, f a =
        ∑ z ∈ values, ∑ a ∈ Finset.univ with f a = z, z := by
      symm
      rw [Finset.sum_fiberwise_of_maps_to'
        (fun a _ ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        (fun z : k ↦ z)]
    _ = ∑ z ∈ values,
        ∑ a ∈ (Finset.univ : Finset (fixedPoints P α))
          with f a.1 = z, z := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← Fintype.card_subtype (fun a : α ↦ f a = z),
        ← Fintype.card_subtype
          (fun a : fixedPoints P α ↦ f a.1 = z)]
      simpa [Nat.card_eq_fintype_card] using
        congrArg (fun n : k ↦ n * z) (fiberCard z)
    _ = ∑ a : fixedPoints P α, f a := by
      rw [Finset.sum_fiberwise_of_maps_to'
        (fun a _ ↦ Finset.mem_image.mpr
          ⟨a.1, Finset.mem_univ _, rfl⟩)
        (fun z : k ↦ z)]

theorem actionBrauerProjection_coeff_sum
    (P H : Type*) [Group P] [Group H] [Finite H]
    [MulDistribMulAction P H]
    (hP : IsPGroup 2 P) (x : actionFixedGroupAlgebra P H) :
    (actionBrauerProjection P H x).coeff.sum
        (fun _ coefficient ↦ coefficient) =
      x.1.coeff.sum (fun _ coefficient ↦ coefficient) := by
  rw [Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  let fixedEquiv : fixedPoints P H ≃ actionFixedSubgroup P H := {
    toFun h := ⟨h.1, (mem_fixedPoints.mp h.2)⟩
    invFun h := ⟨h.1, mem_fixedPoints.mpr h.2⟩
    left_inv h := by ext; rfl
    right_inv h := by ext; rfl }
  calc
    ∑ h : actionFixedSubgroup P H,
        (actionBrauerProjection P H x).coeff h =
        ∑ h : actionFixedSubgroup P H, x.1.coeff (h : H) := by
      apply Finset.sum_congr rfl
      intro h _
      exact actionBrauerProjection_coeff P H x h
    _ = ∑ h : fixedPoints P H, x.1.coeff h.1 := by
      symm
      apply Fintype.sum_equiv fixedEquiv
      intro h
      rfl
    _ = ∑ h : H, x.1.coeff h :=
      (sum_eq_sum_fixedPoints_of_isPGroup_external hP
        (fun h : H ↦ x.1.coeff h)
        (fun p h ↦ actionFixedGroupAlgebra_coeff_smul P H x p h)).symm

theorem actionBrauerProjection_map_mul
    (P H : Type*) [Group P] [Group H] [Finite H]
    [MulDistribMulAction P H]
    (hP : IsPGroup 2 P) (x y : actionFixedGroupAlgebra P H) :
    actionBrauerProjection P H (x * y) =
      actionBrauerProjection P H x * actionBrauerProjection P H y := by
  ext c
  rw [actionBrauerProjection_coeff]
  change (x.1 * y.1).coeff (c : H) = _
  rw [MonoidAlgebra.coeff_mul_apply_left,
    MonoidAlgebra.coeff_mul_apply_left]
  simp only [actionBrauerProjection_coeff, Finsupp.sum]
  letI : MulAction P {h : H // h ∈ x.1.coeff.support} := {
    smul p h := ⟨p • h.1, by
      rw [Finsupp.mem_support_iff]
      rw [actionFixedGroupAlgebra_coeff_smul P H x p h.1]
      exact Finsupp.mem_support_iff.mp h.2⟩
    one_smul h := Subtype.ext (one_smul P h.1)
    mul_smul p r h := Subtype.ext (mul_smul p r h.1) }
  let summand : {h : H // h ∈ x.1.coeff.support} → BrauerField :=
    fun h ↦ x.1.coeff h.1 * y.1.coeff (h.1⁻¹ * (c : H))
  have summandInvariant
      (p : P) (h : {h : H // h ∈ x.1.coeff.support}) :
      summand (p • h) = summand h := by
    have hcFixed : p • (c : H) = (c : H) := c.2 p
    have harg : (p • h.1)⁻¹ * (c : H) =
        p • (h.1⁻¹ * (c : H)) := by
      rw [smul_mul', hcFixed]
      exact congrArg (fun z : H ↦ z * (c : H))
        ((MulDistribMulAction.toMonoidHom H p).map_inv h.1).symm
    change x.1.coeff (p • h.1) *
          y.1.coeff ((p • h.1)⁻¹ * (c : H)) =
        x.1.coeff h.1 * y.1.coeff (h.1⁻¹ * (c : H))
    rw [actionFixedGroupAlgebra_coeff_smul P H x p h.1, harg,
      actionFixedGroupAlgebra_coeff_smul P H y p]
  let fixedSupportEquiv :
      fixedPoints P {h : H // h ∈ x.1.coeff.support} ≃
        {d : actionFixedSubgroup P H //
          d ∈ (actionBrauerProjection P H x).coeff.support} := {
    toFun a :=
      ⟨⟨a.1.1, fun p ↦
          congrArg Subtype.val ((mem_fixedPoints.mp a.2) p)⟩, by
        simpa only [Finsupp.mem_support_iff,
          actionBrauerProjection_coeff] using a.1.2⟩
    invFun d :=
      ⟨⟨d.1.1, by
          simpa only [Finsupp.mem_support_iff,
            actionBrauerProjection_coeff] using d.2⟩, by
        rw [mem_fixedPoints]
        intro p
        apply Subtype.ext
        exact d.1.2 p⟩
    left_inv a := by ext; rfl
    right_inv d := by ext; rfl }
  calc
    ∑ h ∈ x.1.coeff.support,
        x.1.coeff h * y.1.coeff (h⁻¹ * (c : H)) =
        ∑ h : {h : H // h ∈ x.1.coeff.support}, summand h := by
      simpa only [Finset.univ_eq_attach, summand] using
        (Finset.sum_attach x.1.coeff.support
          (fun h ↦ x.1.coeff h * y.1.coeff (h⁻¹ * (c : H)))).symm
    _ = ∑ h : fixedPoints P {h : H // h ∈ x.1.coeff.support},
        summand h :=
      sum_eq_sum_fixedPoints_of_isPGroup_external hP summand summandInvariant
    _ = ∑ d : {d : actionFixedSubgroup P H //
          d ∈ (actionBrauerProjection P H x).coeff.support},
        (actionBrauerProjection P H x).coeff d.1 *
          y.1.coeff ((d.1 : H)⁻¹ * (c : H)) := by
      apply Fintype.sum_equiv fixedSupportEquiv
      intro h
      rfl
    _ = ∑ d ∈ (actionBrauerProjection P H x).coeff.support,
        (actionBrauerProjection P H x).coeff d *
          y.1.coeff ((d : H)⁻¹ * (c : H)) := by
      simpa only [Finset.univ_eq_attach] using
        Finset.sum_attach (actionBrauerProjection P H x).coeff.support
          (fun d ↦ (actionBrauerProjection P H x).coeff d *
            y.1.coeff ((d : H)⁻¹ * (c : H)))

noncomputable def actionBrauerHomomorphism
    (P H : Type*) [Group P] [Group H] [Finite H]
    [MulDistribMulAction P H] (hP : IsPGroup 2 P) :
    actionFixedGroupAlgebra P H →ₐ[BrauerField]
      MonoidAlgebra BrauerField (actionFixedSubgroup P H) where
  toFun := actionBrauerProjection P H
  map_one' := by
    ext h
    rw [actionBrauerProjection_coeff]
    change (1 : MonoidAlgebra BrauerField H).coeff (h : H) =
      (1 : MonoidAlgebra BrauerField (actionFixedSubgroup P H)).coeff h
    by_cases hh : (h : H) = 1
    · have hh' : h = 1 := Subtype.ext hh
      subst h
      simp [MonoidAlgebra.one_def]
    · have hh' : h ≠ 1 := fun h' ↦ hh (congrArg Subtype.val h')
      simp [MonoidAlgebra.one_def, hh, hh']
  map_mul' := actionBrauerProjection_map_mul P H hP
  map_zero' := (actionBrauerProjection P H).map_zero
  map_add' := (actionBrauerProjection P H).map_add
  commutes' := by
    intro r
    ext h
    rw [actionBrauerProjection_coeff]
    change (MonoidAlgebra.single (1 : H) r).coeff (h : H) =
      (MonoidAlgebra.single (1 : actionFixedSubgroup P H) r).coeff h
    by_cases hh : (h : H) = 1
    · have hh' : h = 1 := Subtype.ext hh
      subst h
      simp
    · have hh' : h ≠ 1 := fun h' ↦ hh (congrArg Subtype.val h')
      simp [hh, hh']

end

end Submission
