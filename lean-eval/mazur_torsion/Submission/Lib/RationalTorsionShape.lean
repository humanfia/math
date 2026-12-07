import Submission.Lib.RationalTorsionShape.Doubles
import Submission.Lib.RationalTorsionShape.TwoTorsion
namespace Submission.Lib.RationalTorsionShape
open AddSubgroup
variable {G : Type*} [AddCommGroup G] [Finite G]
/-- Adjoining an involution outside a cyclic subgroup of index at most two
gives an internal direct product. -/
private theorem prod_of_involution {C : AddSubgroup G} (T : G)
    (hT : 2 • T = 0) (hn : T ∉ C) (hcard : Nat.card G ≤ 2 * Nat.card C) :
    Nonempty (G ≃+ ZMod 2 × C) := by
  classical
  have ht0 : (zmultiplesHom G T) ((2 : ℕ) : ℤ) = 0 := by
    change ((2 : ℕ) : ℤ) • T = 0
    rwa [natCast_zsmul]
  let t : ZMod 2 →+ G := ZMod.lift 2 ⟨zmultiplesHom G T, ht0⟩
  have ht : t 1 = T := by
    simpa [t] using ZMod.lift_coe 2 (⟨zmultiplesHom G T, ht0⟩) (1 : ℤ)
  let f := t.coprod C.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨i,c⟩ h
    change t i + c.val = 0 at h
    fin_cases i
    · change t 0 + c.val = 0 at h
      have hc : c.val = 0 := by simpa only [map_zero, zero_add] using h
      exact Prod.ext rfl (Subtype.ext hc)
    · change t 1 + c.val = 0 at h
      rw [ht] at h
      exact (hn ((eq_neg_of_add_eq_zero_left h) ▸ C.neg_mem c.prop)).elim
  have heq : Nat.card (ZMod 2 × C) = Nat.card G := by
    apply le_antisymm (Nat.card_le_card_of_injective f hf)
    simpa [Nat.card_prod, Nat.card_zmod] using hcard
  exact ⟨(AddEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, heq⟩)).symm⟩
/-- A finite abelian group with cyclic doubling image and at most four points
killed by two is cyclic, or a product of a cyclic group of even order with ℤ/2. -/
theorem group_shape_of_cyclic_doubles (D : G →+ G) (hD : ∀ g, D g = 2 • g)
    (hcyc : IsAddCyclic D.range) (hker : Nat.card D.ker ≤ 4) :
    (∃ n : ℕ, 0 < n ∧ Nonempty (G ≃+ ZMod n)) ∨
    (∃ m : ℕ, 0 < m ∧ Nonempty (G ≃+ ZMod 2 × ZMod (2 * m))) := by
  classical
  by_cases hc : IsAddCyclic G
  · exact Or.inl ⟨Nat.card G, Nat.card_pos, ⟨(zmodAddCyclicAddEquiv hc).symm⟩⟩
  right
  obtain ⟨g, hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := G))
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' (AddMonoid.exponent G)
  swap
  · exfalso
    apply hc
    apply isAddCyclic_of_injective D.rangeRestrict
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hy' : 2 • y = 0 := (hD y).symm.trans (congrArg Subtype.val hy)
    have hy0 := AddMonoid.exponent_nsmul_eq_zero y
    simpa [h, add_nsmul, mul_nsmul, hy'] using hy0
  have hm : 0 < m := by have := addOrderOf_pos g; omega
  have hord : addOrderOf g = 2 * m := hg.trans h
  let C := zmultiples g
  have hC : Nat.card C = 2 * m := (Nat.card_zmultiples g).trans hord
  have hDle : Nat.card D.range ≤ m := by
    apply Nat.le_of_dvd hm
    rw [← IsAddCyclic.exponent_eq_card]
    apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    rintro ⟨_, y, rfl⟩
    apply Subtype.ext
    change m • D y = 0
    rw [hD, ← mul_nsmul, ← h]
    exact AddMonoid.exponent_nsmul_eq_zero _
  have hz : zmultiples (2 • g) = D.range := by
    apply AddSubgroup.eq_of_le_of_card_ge
    · exact zmultiples_le.mpr ⟨g, hD g⟩
    · simpa [Nat.card_zmultiples, addOrderOf_nsmul, hord, Nat.gcd_eq_right (dvd_mul_right 2 m)]
        using hDle
  obtain ⟨y, hy⟩ : ∃ y : G, y ∉ C := by
    by_contra! hall
    exact hc ⟨g, hall⟩
  obtain ⟨k, hk⟩ : 2 • y ∈ zmultiples (2 • g) := hz ▸ ⟨y, hD y⟩
  let T := y - k • g
  have hT : 2 • T = 0 := by
    rw [show 2 • T = 2 • y - k • (2 • g) by simp [T, nsmul_sub, smul_comm (2 : ℕ)]]
    exact sub_eq_zero.mpr hk.symm
  have hn : T ∉ C := by
    intro ht
    exact hy (by simpa [T] using C.add_mem ht (C.zsmul_mem (mem_zmultiples g) k))
  have hbound : Nat.card G ≤ 2 * Nat.card C := by
    rw [← AddSubgroup.card_ker_mul_card_range D, hC]
    exact (Nat.mul_le_mul hker hDle).trans_eq (by omega)
  obtain ⟨e⟩ := prod_of_involution T hT hn hbound
  have ec : Nonempty (C ≃+ ZMod (2 * m)) := hC ▸ ⟨(zmodAddCyclicAddEquiv inferInstance).symm⟩
  exact ⟨m, hm, ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) ec.some)⟩⟩
open WeierstrassCurve
/-- The abstract shape of the rational torsion subgroup, before imposing the
arithmetic restrictions on the possible element orders. -/
theorem rational_torsion_shape (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    let G := AddCommGroup.torsion E.toAffine.Point
    (∃ n : ℕ, 0 < n ∧ Nonempty (G ≃+ ZMod n)) ∨
    (∃ m : ℕ, 0 < m ∧ Nonempty (G ≃+ ZMod 2 × ZMod (2 * m))) := by
  classical
  let G := AddCommGroup.torsion E.toAffine.Point
  let : Finite G := Affine.finite_torsion
  let D := nsmulAddMonoidHom (α := G) 2
  obtain ⟨A, hA⟩ := exists_zmultiples_contains_doubles G
  have hle : D.range ≤ zmultiples A := by rintro _ ⟨P, rfl⟩; exact hA P
  have hcyc := isAddCyclic_of_injective (inclusion hle) (inclusion_injective hle)
  apply group_shape_of_cyclic_doubles D (fun _ => rfl) hcyc
  let i (P : D.ker) : {Q : E.toAffine.Point // 2 • Q = 0} :=
    ⟨P.val.val, congrArg Subtype.val (show 2 • P.val = 0 from P.prop)⟩
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun q : {Q : E.toAffine.Point // 2 • Q = 0} => q.val) he))
  have : Finite {P : E.toAffine.Point // 2 • P = 0} := by
    let j (P : {P : E.toAffine.Point // 2 • P = 0}) : G :=
      ⟨P.val, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, P.prop⟩⟩
    exact Finite.of_injective j (fun _ _ he => Subtype.ext (congrArg (fun q : G => q.val) he))
  exact (Nat.card_le_card_of_injective i hi).trans (card_two_torsion_le_four E)
end Submission.Lib.RationalTorsionShape
