import Submission.PermutationInduction
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

namespace Submission.Helpers

noncomputable section

section FinitePosetInversion

open Finset
open IncidenceAlgebra

variable {α : Type} [Fintype α] [PartialOrder α] [DecidableLE α]

/-- Every integer-valued function on a finite poset is an upper-set sum of
integer coefficients.  This is the form of Möbius inversion used below. -/
theorem exists_upper_sum_coefficients (q : α → ℤ) :
    ∃ b : α → ℤ,
      ∀ x, q x = ∑ y ∈ Finset.univ.filter (x ≤ ·), b y := by
  classical
  letI : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  letI : LocallyFiniteOrderTop α := {
    finsetIci x := Finset.univ.filter (x ≤ ·)
    finsetIoi x := Finset.univ.filter (x < ·)
    finset_mem_Ici x y := by simp
    finset_mem_Ioi x y := by simp }
  let b : α → ℤ := fun x =>
    ∑ y ∈ Ici x, mu ℤ x y * q y
  refine ⟨b, fun x => ?_⟩
  symm
  calc
    ∑ y ∈ Ici x, b y =
        ∑ y ∈ Ici x, ∑ z ∈ Ici y, mu ℤ y z * q z := by
      rfl
    _ = ∑ z ∈ Ici x, ∑ y ∈ Icc x z, mu ℤ y z * q z := by
      rw [sum_sigma' (Ici x) fun y => Ici y]
      rw [sum_sigma' (Ici x) fun z => Icc x z]
      apply sum_nbij' (fun ⟨a, c⟩ => ⟨c, a⟩)
          (fun ⟨a, c⟩ => ⟨c, a⟩) <;>
        aesop (add unsafe le_trans)
    _ = ∑ z ∈ Ici x, (∑ y ∈ Icc x z, mu ℤ y z) * q z := by
      congr with z
      rw [sum_mul]
    _ = ∑ z ∈ Ici x, if x = z then q z else 0 := by
      apply sum_congr rfl
      intro z _
      rw [sum_Icc_mu_left]
      split <;> simp_all
    _ = q x := by
      simp

end FinitePosetInversion

section CosetMarkCount

variable {G : Type} [Group G] [Fintype G]

open Function

omit [Fintype G] in
theorem quotientRightRelEquivQuotientLeftRel_smul
    (H : Subgroup G) (g : G) (q : RightCoset H) :
    QuotientGroup.quotientRightRelEquivQuotientLeftRel H (g • q) =
      g • QuotientGroup.quotientRightRelEquivQuotientLeftRel H q := by
  induction q using Quotient.inductionOn' with
  | _ x =>
      change
        QuotientGroup.mk ((x * g⁻¹)⁻¹) =
          QuotientGroup.mk (g * x⁻¹)
      rw [mul_inv_rev, inv_inv]

/-- The fixed points in the right-coset convention used by induction agree
with the fixed points for the usual left action on left cosets. -/
noncomputable def rightCosetFixedEquivLeftCosetFixed
    (H : Subgroup G) (g : G) :
    fixedPoints (g • · : RightCoset H → RightCoset H) ≃
      fixedPoints (g • · : G ⧸ H → G ⧸ H) where
  toFun q :=
    ⟨QuotientGroup.quotientRightRelEquivQuotientLeftRel H q,
      by
        change
          g • QuotientGroup.quotientRightRelEquivQuotientLeftRel H q =
            QuotientGroup.quotientRightRelEquivQuotientLeftRel H q
        rw [← quotientRightRelEquivQuotientLeftRel_smul]
        exact congrArg
          (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) q.2⟩
  invFun q :=
    ⟨(QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm q,
      by
        change
          g • (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm q =
            (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm q
        apply
          (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).injective
        rw [quotientRightRelEquivQuotientLeftRel_smul]
        have hq := q.2
        change g • (q : G ⧸ H) = q at hq
        simpa only [Equiv.apply_symm_apply] using hq⟩
  left_inv q := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    simp

omit [Fintype G] in
theorem cosetMark_eq_leftCoset_fixedPoints_ncard
    (H : Subgroup G) (g : G) :
    cosetMark H g =
      (fixedPoints (g • · : G ⧸ H → G ⧸ H)).ncard := by
  change
    Nat.card (fixedPoints (g • · : RightCoset H → RightCoset H)) =
      Nat.card (fixedPoints (g • · : G ⧸ H → G ⧸ H))
  exact Nat.card_congr (rightCosetFixedEquivLeftCosetFixed H g)

/-- Inversion exchanges the two orientations of conjugation appearing in
the left- and right-coset conventions. -/
def inverseConjugateEquiv (H : Subgroup G) (g : G) :
    {x : G // x⁻¹ * g * x ∈ H} ≃
      {x : G // x * g * x⁻¹ ∈ H} where
  toFun x := ⟨x.1⁻¹, by simpa using x.2⟩
  invFun x := ⟨x.1⁻¹, by simpa using x.2⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

omit [Fintype G] in
/-- A coset mark, multiplied by the subgroup order, counts the ambient
elements whose conjugate lies in the subgroup. -/
theorem card_conjugates_eq_card_mul_cosetMark
    (H : Subgroup G) (g : G) :
    Nat.card {x : G // x * g * x⁻¹ ∈ H} =
      Nat.card H * cosetMark H g := by
  let t : Set (G ⧸ H) :=
    fixedPoints (g • · : G ⧸ H → G ⧸ H)
  have hpre :
      QuotientGroup.mk ⁻¹' t =
        {x : G | x⁻¹ * g * x ∈ H} := by
    ext x
    change (g • (x : G ⧸ H)) = (x : G ⧸ H) ↔ _
    rw [eq_comm]
    change (x : G ⧸ H) = (g * x : G) ↔ _
    simpa [mul_assoc] using
      (QuotientGroup.eq (s := H) (a := x) (b := g * x))
  calc
    Nat.card {x : G // x * g * x⁻¹ ∈ H} =
        Nat.card {x : G // x⁻¹ * g * x ∈ H} :=
      Nat.card_congr (inverseConjugateEquiv H g).symm
    _ = Nat.card (QuotientGroup.mk ⁻¹' t) :=
      Nat.card_congr (Equiv.setCongr hpre).symm
    _ = Nat.card H * Nat.card t :=
      QuotientGroup.card_preimage_mk H t
    _ = Nat.card H * cosetMark H g := by
      rw [cosetMark_eq_leftCoset_fixedPoints_ncard,
        ← Nat.card_coe_set_eq]

end CosetMarkCount

section ArtinMarkIdentity

variable {G : Type} [Group G] [Fintype G]

/-- The finite poset of cyclic subgroups of a finite group. -/
abbrev CyclicSubgroup (G : Type) [Group G] :=
  {H : Subgroup G // IsCyclic H}

noncomputable instance : Fintype (CyclicSubgroup G) :=
  Fintype.ofFinite _

/-- The cyclic subgroup generated by an element, as a member of the cyclic
subgroup poset. -/
def cyclicSubgroupOfElement (g : G) : CyclicSubgroup G :=
  ⟨Subgroup.zpowers g, inferInstance⟩

omit [Fintype G] in
@[simp]
theorem cyclicSubgroupOfElement_le_iff (g : G) (C : CyclicSubgroup G) :
    cyclicSubgroupOfElement g ≤ C ↔ g ∈ C.1 :=
  Subgroup.zpowers_le

/-- The counting form of Artin induction.  A conjugacy-invariant integer
function on cyclic subgroups, multiplied by the group order, is an integral
linear combination of transitive coset marks. -/
theorem exists_artin_mark_coefficients
    (q : CyclicSubgroup G → ℤ)
    (hq : ∀ x g : G,
      q (cyclicSubgroupOfElement (x * g * x⁻¹)) =
        q (cyclicSubgroupOfElement g)) :
    ∃ c : CyclicSubgroup G → ℤ, ∀ g : G,
      ∑ C : CyclicSubgroup G,
          c C * (cosetMark C.1 g : ℤ) =
        (Nat.card G : ℤ) * q (cyclicSubgroupOfElement g) := by
  classical
  letI : DecidableLE (CyclicSubgroup G) := Classical.decRel _
  obtain ⟨b, hb⟩ := exists_upper_sum_coefficients q
  let c : CyclicSubgroup G → ℤ := fun C =>
    (Nat.card C.1 : ℤ) * b C
  refine ⟨c, fun g => ?_⟩
  have hcount (C : CyclicSubgroup G) :
      ((Nat.card {x : G // x * g * x⁻¹ ∈ C.1} : ℕ) : ℤ) =
        ∑ x : G, if x * g * x⁻¹ ∈ C.1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact
      (Finset.sum_boole (R := ℤ)
        (fun x : G => x * g * x⁻¹ ∈ C.1) Finset.univ).symm
  calc
    ∑ C : CyclicSubgroup G, c C * (cosetMark C.1 g : ℤ) =
        ∑ C : CyclicSubgroup G,
          b C * ((Nat.card C.1 : ℤ) * (cosetMark C.1 g : ℤ)) := by
      apply Finset.sum_congr rfl
      intro C _
      dsimp [c]
      ring
    _ = ∑ C : CyclicSubgroup G,
          b C * ((Nat.card {x : G // x * g * x⁻¹ ∈ C.1} : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro C _
      rw [card_conjugates_eq_card_mul_cosetMark]
      push_cast
      rfl
    _ = ∑ C : CyclicSubgroup G,
          b C * ∑ x : G, if x * g * x⁻¹ ∈ C.1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [hcount]
    _ = ∑ x : G, ∑ C : CyclicSubgroup G,
          if x * g * x⁻¹ ∈ C.1 then b C else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro C _
      split <;> simp_all
    _ = ∑ x : G,
          q (cyclicSubgroupOfElement (x * g * x⁻¹)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hb, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro C _
      simp only [cyclicSubgroupOfElement_le_iff]
    _ = ∑ _x : G, q (cyclicSubgroupOfElement g) := by
      apply Finset.sum_congr rfl
      intro x _
      exact hq x g
    _ = (Nat.card G : ℤ) * q (cyclicSubgroupOfElement g) := by
      rw [Finset.sum_const, Nat.card_eq_fintype_card]
      simp

end ArtinMarkIdentity

end

end Submission.Helpers
