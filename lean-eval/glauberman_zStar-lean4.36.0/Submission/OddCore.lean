import Mathlib

namespace Submission

abbrev OddNormalSubgroup (G : Type*) [Group G] :=
  {H : Subgroup G // H.Normal ∧ Odd (Nat.card H)}

def oddCore (G : Type*) [Group G] : Subgroup G :=
  ⨆ H : OddNormalSubgroup G, H.1

instance oddCore_normal (G : Type*) [Group G] : (oddCore G).Normal := by
  letI (H : OddNormalSubgroup G) : H.1.Normal := H.2.1
  exact Subgroup.iSup_normal _

theorem normal_finset_sup_oddNormalSubgroup
    {G : Type*} [Group G] (s : Finset (OddNormalSubgroup G)) :
    (s.sup fun H ↦ H.1).Normal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert H s hH ih =>
      rw [Finset.sup_insert]
      letI : H.1.Normal := H.2.1
      letI : (s.sup fun K ↦ K.1).Normal := ih
      infer_instance

theorem odd_card_sup
    {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (_hHnormal : H.Normal) (hHodd : Odd (Nat.card H))
    (hKnormal : K.Normal) (hKodd : Odd (Nat.card K)) :
    Odd (Nat.card ↥(H ⊔ K)) := by
  letI : H.Normal := _hHnormal
  letI : K.Normal := hKnormal
  have hrelOdd : Odd (K.relIndex (H ⊔ K)) := by
    rw [Subgroup.relIndex_sup_right]
    exact Odd.of_dvd_nat hHodd (Subgroup.relIndex_dvd_card K H)
  have hcard : Nat.card K * K.relIndex (H ⊔ K) = Nat.card ↥(H ⊔ K) := by
    calc
      Nat.card K * K.relIndex (H ⊔ K) =
          Nat.card (K.subgroupOf (H ⊔ K)) * (K.subgroupOf (H ⊔ K)).index := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv]
            rfl
      _ = Nat.card ↥(H ⊔ K) := (K.subgroupOf (H ⊔ K)).card_mul_index
  rw [← hcard]
  exact hKodd.mul hrelOdd

theorem odd_card_finset_sup_oddNormalSubgroup
    {G : Type*} [Group G] [Finite G] (s : Finset (OddNormalSubgroup G)) :
    Odd (Nat.card ↥(s.sup fun H ↦ H.1)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert H s hH ih =>
      rw [Finset.sup_insert]
      exact odd_card_sup H.1 (s.sup fun K ↦ K.1) H.2.1 H.2.2
        (normal_finset_sup_oddNormalSubgroup s) ih

theorem odd_card_oddCore (G : Type*) [Group G] [Finite G] :
    Odd (Nat.card (oddCore G)) := by
  classical
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  letI : Fintype (OddNormalSubgroup G) := Fintype.ofFinite _
  rw [oddCore, ← Finset.sup_univ_eq_iSup]
  exact odd_card_finset_sup_oddNormalSubgroup
    (G := G) (Finset.univ : Finset (OddNormalSubgroup G))

theorem le_oddCore
    {G : Type*} [Group G] (H : Subgroup G) (hHnormal : H.Normal)
    (hHodd : Odd (Nat.card H)) : H ≤ oddCore G := by
  exact le_iSup (fun K : OddNormalSubgroup G ↦ K.1) ⟨H, hHnormal, hHodd⟩

instance oddCore_characteristic (G : Type*) [Group G] [Finite G] :
    (oddCore G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  intro e
  apply le_oddCore
  · exact MulEquiv.normal_map_iff.mpr (oddCore_normal G)
  · rw [Subgroup.card_map_of_injective e.injective]
    exact odd_card_oddCore G

end Submission
