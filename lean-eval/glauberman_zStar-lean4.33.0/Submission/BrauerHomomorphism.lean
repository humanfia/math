import Submission.BrauerFixedAlgebra
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Basic

namespace Submission

open scoped BigOperators
open MulAction
noncomputable section

local instance {α : Type*} : DecidableEq α := Classical.decEq α
local instance brauerHomomorphismDecidableProp
    (P : Prop) : Decidable P := Classical.propDecidable P

private theorem sum_eq_sum_fixedPoints_of_isPGroup
    {p : ℕ} {Q α k : Type*}
    [Group Q] [MulAction Q α] [Fintype α]
    [Fintype (fixedPoints Q α)]
    [Field k] [CharP k p] [Fact p.Prime]
    (hP : IsPGroup p Q) (f : α → k)
    (hf : ∀ (q : Q) (a : α), f (q • a) = f a) :
    ∑ a : α, f a = ∑ a : fixedPoints Q α, f a := by
  classical
  have fiber_card (z : k) :
      (Nat.card {a : α // f a = z} : k) =
        Nat.card {a : fixedPoints Q α // f a.1 = z} := by
    letI : MulAction Q {a : α // f a = z} := {
      smul q a := ⟨q • a.1, (hf q a.1).trans a.2⟩
      one_smul a := Subtype.ext (one_smul Q a.1)
      mul_smul q r a := Subtype.ext (mul_smul q r a.1) }
    let fixedFiberEquiv :
        fixedPoints Q {a : α // f a = z} ≃
          {a : fixedPoints Q α // f a.1 = z} := {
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
          Nat.card (fixedPoints Q {a : α // f a = z}) :=
        CharP.natCast_eq_natCast' k p
          (hP.card_modEq_card_fixedPoints {a : α // f a = z})
      _ = Nat.card {a : fixedPoints Q α // f a.1 = z} := by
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
        ∑ a ∈ (Finset.univ : Finset (fixedPoints Q α))
          with f a.1 = z, z := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← Fintype.card_subtype (fun a : α ↦ f a = z),
        ← Fintype.card_subtype
          (fun a : fixedPoints Q α ↦ f a.1 = z)]
      simpa [Nat.card_eq_fintype_card] using
        congrArg (fun n : k ↦ n * z) (fiber_card z)
    _ = ∑ a : fixedPoints Q α, f a := by
      rw [Finset.sum_fiberwise_of_maps_to'
        (fun a _ ↦ Finset.mem_image.mpr
          ⟨a.1, Finset.mem_univ _, rfl⟩)
        (fun z : k ↦ z)]

local instance conjugationAction {G : Type*} [Group G]
    (Q : Subgroup G) : MulAction Q G :=
  MulAction.compHom G (ConjAct.toConjAct.toMonoidHom.comp Q.subtype)

private theorem conjugationAction_apply
    {G : Type*} [Group G] (Q : Subgroup G) (q : Q) (g : G) :
    q • g = (q : G) * g * (q : G)⁻¹ := rfl

private theorem conjugation_fixed_iff_mem_centralizer
    {G : Type*} [Group G] (Q : Subgroup G) (g : G) :
    g ∈ fixedPoints Q G ↔ g ∈ Subgroup.centralizer (Q : Set G) := by
  rw [mem_fixedPoints, Subgroup.mem_centralizer_iff]
  constructor
  · intro h q hq
    exact (mul_inv_eq_iff_eq_mul).mp (h ⟨q, hq⟩)
  · intro h q
    change (q : G) * g * (q : G)⁻¹ = g
    rw [h q q.property, mul_assoc, mul_inv_cancel, mul_one]

theorem brauerProjection_map_mul
    {G : Type*} [Group G] (Q : Subgroup G)
    (hQ : IsPGroup 2 Q) (x y : brauerFixedSubalgebra Q) :
    brauerProjection Q (x * y) =
      brauerProjection Q x * brauerProjection Q y := by
  classical
  ext c
  rw [brauerProjection_coeff]
  change (x.1 * y.1).coeff (c : G) = _
  rw [MonoidAlgebra.coeff_mul_apply_left,
    MonoidAlgebra.coeff_mul_apply_left]
  simp only [brauerProjection_coeff, Finsupp.sum]
  letI : MulAction Q {g : G // g ∈ x.1.coeff.support} := {
    smul q g := ⟨(q : G) * g.1 * (q : G)⁻¹, by
      rw [Finsupp.mem_support_iff]
      rw [brauerFixedSubalgebra_coeff_conj Q x q g.1]
      exact Finsupp.mem_support_iff.mp g.2⟩
    one_smul g := by
      apply Subtype.ext
      change (1 : G) * g.1 * (1 : G)⁻¹ = g.1
      simp
    mul_smul q r g := by
      apply Subtype.ext
      change ((q : G) * (r : G)) * g.1 * ((q : G) * (r : G))⁻¹ =
        (q : G) * ((r : G) * g.1 * (r : G)⁻¹) * (q : G)⁻¹
      group }
  let summand : {g : G // g ∈ x.1.coeff.support} → BrauerField :=
    fun g ↦ x.1.coeff g.1 * y.1.coeff (g.1⁻¹ * (c : G))
  have summand_invariant
      (q : Q) (g : {g : G // g ∈ x.1.coeff.support}) :
      summand (q • g) = summand g := by
    have hcqinv : ((q : G)⁻¹ : G) * (c : G) =
        (c : G) * (q : G)⁻¹ :=
      (Subgroup.mem_centralizer_iff.mp c.2) (q : G)⁻¹ (Q.inv_mem q.2)
    change
      x.1.coeff ((q : G) * g.1 * (q : G)⁻¹) *
          y.1.coeff (((q : G) * g.1 * (q : G)⁻¹)⁻¹ * (c : G)) =
        x.1.coeff g.1 * y.1.coeff (g.1⁻¹ * (c : G))
    rw [brauerFixedSubalgebra_coeff_conj Q x q g.1]
    rw [show ((q : G) * g.1 * (q : G)⁻¹)⁻¹ * (c : G) =
        (q : G) * (g.1⁻¹ * (c : G)) * (q : G)⁻¹ by
      calc
        ((q : G) * g.1 * (q : G)⁻¹)⁻¹ * (c : G) =
            (q : G) * g.1⁻¹ * (q : G)⁻¹ * (c : G) := by group
        _ = (q : G) * g.1⁻¹ * ((q : G)⁻¹ * (c : G)) := by group
        _ = (q : G) * g.1⁻¹ * ((c : G) * (q : G)⁻¹) := by
          rw [hcqinv]
        _ = (q : G) * (g.1⁻¹ * (c : G)) * (q : G)⁻¹ := by group]
    rw [brauerFixedSubalgebra_coeff_conj Q y q]
  let fixedSupportEquiv :
      fixedPoints Q {g : G // g ∈ x.1.coeff.support} ≃
        {d : Subgroup.centralizer (Q : Set G) //
          d ∈ (brauerProjection Q x).coeff.support} := {
    toFun a :=
      ⟨⟨a.1.1, (conjugation_fixed_iff_mem_centralizer Q a.1.1).mp (by
        rw [mem_fixedPoints]
        intro q
        exact congrArg Subtype.val ((mem_fixedPoints.mp a.2) q))⟩, by
        simpa only [Finsupp.mem_support_iff, brauerProjection_coeff] using a.1.2⟩
    invFun d :=
      ⟨⟨d.1.1, by
        simpa only [Finsupp.mem_support_iff, brauerProjection_coeff] using d.2⟩, by
        rw [mem_fixedPoints]
        intro q
        apply Subtype.ext
        exact (mem_fixedPoints.mp
          ((conjugation_fixed_iff_mem_centralizer Q d.1.1).mpr d.1.2)) q⟩
    left_inv a := by ext; rfl
    right_inv d := by ext; rfl }
  calc
    ∑ g ∈ x.1.coeff.support, x.1.coeff g * y.1.coeff (g⁻¹ * (c : G)) =
        ∑ g : {g : G // g ∈ x.1.coeff.support}, summand g := by
      simpa only [Finset.univ_eq_attach, summand] using
        (Finset.sum_attach x.1.coeff.support
          (fun g ↦ x.1.coeff g * y.1.coeff (g⁻¹ * (c : G)))).symm
    _ = ∑ g : fixedPoints Q {g : G // g ∈ x.1.coeff.support}, summand g :=
      sum_eq_sum_fixedPoints_of_isPGroup hQ summand summand_invariant
    _ = ∑ d : {d : Subgroup.centralizer (Q : Set G) //
          d ∈ (brauerProjection Q x).coeff.support},
        (brauerProjection Q x).coeff d.1 *
          y.1.coeff ((d.1 : G)⁻¹ * (c : G)) := by
      apply Fintype.sum_equiv fixedSupportEquiv
      intro g
      rfl
    _ = ∑ d ∈ (brauerProjection Q x).coeff.support,
        (brauerProjection Q x).coeff d * y.1.coeff ((d : G)⁻¹ * (c : G)) := by
      simpa only [Finset.univ_eq_attach] using
        Finset.sum_attach (brauerProjection Q x).coeff.support
          (fun d ↦ (brauerProjection Q x).coeff d *
            y.1.coeff ((d : G)⁻¹ * (c : G)))

noncomputable def brauerHomomorphism
    {G : Type*} [Group G] (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    brauerFixedSubalgebra Q →ₐ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) where
  toFun := brauerProjection Q
  map_one' := by
    ext c
    rw [brauerProjection_coeff]
    change (1 : MonoidAlgebra BrauerField G).coeff (c : G) =
      (1 : MonoidAlgebra BrauerField
        (Subgroup.centralizer (Q : Set G))).coeff c
    by_cases hc : (c : G) = 1
    · have hc' : c = 1 := Subtype.ext hc
      subst c
      simp [MonoidAlgebra.one_def]
    · have hc' : c ≠ 1 := fun h ↦ hc (congrArg Subtype.val h)
      simp [MonoidAlgebra.one_def, hc, hc']
  map_mul' := brauerProjection_map_mul Q hQ
  map_zero' := (brauerProjection Q).map_zero
  map_add' := (brauerProjection Q).map_add
  commutes' := by
    intro r
    ext c
    rw [brauerProjection_coeff]
    change (MonoidAlgebra.single (1 : G) r).coeff (c : G) =
      (MonoidAlgebra.single
        (1 : Subgroup.centralizer (Q : Set G)) r).coeff c
    by_cases hc : (c : G) = 1
    · have hc' : c = 1 := Subtype.ext hc
      subst c
      simp
    · have hc' : c ≠ 1 := fun h ↦ hc (congrArg Subtype.val h)
      simp [hc, hc']

theorem brauerHomomorphism_coeff_sum
    {G : Type*} [Group G] [Fintype G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (x : brauerFixedSubalgebra Q) :
    (brauerHomomorphism Q hQ x).coeff.sum (fun _ coefficient ↦ coefficient) =
      x.1.coeff.sum (fun _ coefficient ↦ coefficient) := by
  rw [Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  letI : MulAction Q G := conjugationAction Q
  let fixedEquiv :
      fixedPoints Q G ≃ Subgroup.centralizer (Q : Set G) := {
    toFun g := ⟨g.1, (conjugation_fixed_iff_mem_centralizer Q g.1).mp g.2⟩
    invFun c := ⟨c.1, (conjugation_fixed_iff_mem_centralizer Q c.1).mpr c.2⟩
    left_inv g := by ext; rfl
    right_inv c := by ext; rfl }
  calc
    ∑ c : Subgroup.centralizer (Q : Set G),
        (brauerHomomorphism Q hQ x).coeff c =
        ∑ c : Subgroup.centralizer (Q : Set G), x.1.coeff (c : G) := by
      apply Finset.sum_congr rfl
      intro c _
      exact brauerProjection_coeff Q x c
    _ = ∑ g : fixedPoints Q G, x.1.coeff g.1 := by
      symm
      apply Fintype.sum_equiv fixedEquiv
      intro g
      rfl
    _ = ∑ g : G, x.1.coeff g :=
      (sum_eq_sum_fixedPoints_of_isPGroup hQ (fun g : G ↦ x.1.coeff g)
        (fun q g ↦ brauerFixedSubalgebra_coeff_conj Q x q g)).symm

end
end Submission
