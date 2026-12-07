import Submission.Obl.RankRibbonCyclicExtraction.FirstReturn

namespace Submission.Obl.RankRibbonCyclicExtraction

open Submission.Obl.RankBigonMatching

variable {D V : Type*} [DecidableEq D]

/-- The permutation obtained by following the cyclic list in each fiber. Empty
fiber lists cause no problem because there is no dart over them. -/
def listFiberPerm (q : D → V) (p : V → List D)
    (hm : ∀ v i, i ∈ p v ↔ q i = v) : Equiv.Perm D where
  toFun a := (p (q a)).formPerm a
  invFun a := (p (q a)).formPerm.symm a
  left_inv a := by
    have hf : q ((p (q a)).formPerm a) = q a :=
      (hm _ _).mp (List.formPerm_apply_mem_of_mem ((hm _ _).mpr rfl))
    dsimp
    rw [hf]
    exact Equiv.symm_apply_apply _ a
  right_inv a := by
    have hi : q ((p (q a)).formPerm.symm a) = q a := by
      apply (hm _ _).mp
      apply (List.formPerm_mem_iff_mem (l := p (q a))).mp
      simpa using (hm (q a) a).mpr rfl
    dsimp
    rw [hi]
    exact Equiv.apply_symm_apply _ a

theorem listFiberPerm_apply {q : D → V} {p : V → List D}
    (hm : ∀ v i, i ∈ p v ↔ q i = v) (a : D) :
    listFiberPerm q p hm a = (p (q a)).formPerm a := rfl

/-- Every nonempty fiber is one port cycle of its assembled permutation. -/
theorem listFiberPerm_cycle {q : D → V} {p : V → List D}
    (hm : ∀ v i, i ∈ p v ↔ q i = v) (v : V)
    (hn : (p v).Nodup) (hpos : 0 < (p v).length) :
    PortCycle (listFiberPerm q p hm) (p v) := by
  refine ⟨hn, hpos, ?_⟩
  rw [(formPerm_portCycle (p v) hn hpos).rotate_one]
  apply List.map_congr_left
  intro a ha
  rw [listFiberPerm_apply, (hm v a).mp ha]

/-- Keep the marked darts, retaining their original identities as a subtype. -/
def markedPorts (P : D → Bool) (L : List D) : List {a : D // P a = true} :=
  L.filterMap (fun a => if h : P a = true then some ⟨a, h⟩ else none)

theorem markedPorts_val (P : D → Bool) (L : List D) :
    (markedPorts P L).map Subtype.val = L.filter P := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : P a = true
    · simpa [markedPorts, ha] using congrArg (List.cons a) ih
    · simpa [markedPorts, ha] using ih

theorem mem_markedPorts (P : D → Bool) (L : List D) (a : {a : D // P a = true}) :
    a ∈ markedPorts P L ↔ a.val ∈ L := by
  constructor
  · intro ha
    have hv : a.val ∈ L.filter P := by
      rw [← markedPorts_val]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    exact (List.mem_filter.mp hv).1
  · intro ha
    have hv : a.val ∈ (markedPorts P L).map Subtype.val := by
      rw [markedPorts_val]
      exact List.mem_filter.mpr ⟨ha, a.property⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hv
    exact Subtype.ext he ▸ hb

theorem markedPorts_nodup (P : D → Bool) {L : List D} (hn : L.Nodup) :
    (markedPorts P L).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [markedPorts_val]
  exact hn.filter P

theorem markedPorts_length (P : D → Bool) (L : List D) :
    (markedPorts P L).length = (L.filter P).length := by
  rw [← markedPorts_val P L, List.length_map]

/-- Filtering each fiber preserves the membership/source convention. -/
theorem markedPorts_mem_iff (P : D → Bool) {q : D → V} {p : V → List D}
    (hm : ∀ v i, i ∈ p v ↔ q i = v) (v : V) (a : {a : D // P a = true}) :
    a ∈ markedPorts P (p v) ↔ q a.val = v := by
  rw [mem_markedPorts, hm]

/-- Forming a cyclic permutation commutes with an injective change of dart names
on the listed darts. -/
theorem formPerm_map_apply {T : Type*} [DecidableEq T] (f : D → T)
    (hf : Function.Injective f) (S : List D) (hn : S.Nodup) {a : D} (ha : a ∈ S) :
    (S.map f).formPerm (f a) = f (S.formPerm a) := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
  have ht' : t < (S.map f).length := by simpa using ht
  have hb := List.formPerm_apply_getElem (S.map f) (hn.map hf) t ht'
  have hs := congrArg f (List.formPerm_apply_getElem S hn t ht)
  simp only [List.getElem_map, List.length_map] at hb
  exact hb.trans hs.symm

theorem markedPorts_formPerm_val (P : D → Bool) (L : List D) (hn : L.Nodup)
    {a : {a : D // P a = true}} (ha : a.val ∈ L) :
    ((markedPorts P L).formPerm a).val = (L.filter P).formPerm a.val := by
  have he := formPerm_map_apply Subtype.val Subtype.val_injective
    (markedPorts P L) (markedPorts_nodup P hn) ((mem_markedPorts P L a).mpr ha)
  rw [markedPorts_val] at he
  exact he.symm

end Submission.Obl.RankRibbonCyclicExtraction
