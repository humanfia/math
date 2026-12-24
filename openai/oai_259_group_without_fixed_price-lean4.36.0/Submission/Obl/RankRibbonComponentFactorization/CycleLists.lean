import Submission.Obl.RankRibbonComponentFactorization.Components
import Submission.Obl.RankBigonMatching.Ports
import Submission.Lib.PermutationPotentials

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

open Submission.Obl.RankBigonMatching

variable {D H : Type*} [Group H]

/-- A cycle list based at the specified dart, including singleton cycles. -/
def cycleList (ρ : Equiv.Perm D) (x : D) : List D :=
  (List.range (Function.minimalPeriod ρ x)).map (fun k => (ρ ^ k) x)

def cycleProduct (ρ : Equiv.Perm D) (z : D → H) (x : D) : H :=
  ((cycleList ρ x).map z).prod

variable [Finite D]

theorem cycleList_cycle (ρ : Equiv.Perm D) (x : D) : PortCycle ρ (cycleList ρ x) := by
  have hm : 0 < Function.minimalPeriod ρ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts x)
  constructor
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro a ha b hb he
    apply Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.mp ha) (List.mem_range.mp hb)
    simpa only [← Equiv.Perm.coe_pow] using he
  · simpa [cycleList] using hm
  · apply List.ext_getElem
    · simp [cycleList]
    · intro n hn hn'
      have hnlt : n < Function.minimalPeriod ρ x := by simpa [cycleList] using hn
      simp only [cycleList, List.getElem_rotate, List.length_map, List.length_range,
        List.getElem_map, List.getElem_range]
      have he := Function.iterate_mod_minimalPeriod_eq (f := ρ) (x := x) (n := n + 1)
      simpa only [← Equiv.Perm.coe_pow, pow_succ', Equiv.Perm.mul_apply] using he

theorem cycleList_head (ρ : Equiv.Perm D) (x : D) : (cycleList ρ x).head? = some x := by
  have hm : 0 < Function.minimalPeriod ρ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts x)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp [cycleList, hn, List.range_succ_eq_map]

theorem exists_cycleList (ρ : Equiv.Perm D) (x : D) :
    ∃ U, cycleList ρ x = x :: U := by
  cases he : cycleList ρ x with
  | nil => have := cycleList_head ρ x; simp [he] at this
  | cons a U =>
    have ha : a = x := by simpa [he] using cycleList_head ρ x
    exact ⟨U, by rw [ha]⟩

theorem cycleList_eq {ρ : Equiv.Perm D} {x : D} {U : List D}
    (h : PortCycle ρ (x :: U)) : cycleList ρ x = x :: U := by
  apply List.ext_getElem
  · simp [cycleList, h.minimalPeriod_eq_length (List.mem_cons_self)]
  · intro n hn hn'
    simp only [cycleList, List.getElem_map, List.getElem_range]
    have he := h.pow_getElem n 0 (by simp : 0 < (x :: U).length)
    change (ρ ^ n) x = (x :: U)[(0 + n) % (x :: U).length]'(Nat.mod_lt _ (by simp)) at he
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hn'] using he

theorem cycleProduct_eq {ρ : Equiv.Perm D} {x : D} {U : List D}
    (h : PortCycle ρ (x :: U)) (z : D → H) :
    cycleProduct ρ z x = ((x :: U).map z).prod := by
  rw [cycleProduct, cycleList_eq h]

theorem sameCycle_iff_mem {ρ : Equiv.Perm D} {P : List D} (h : PortCycle ρ P)
    {a b : D} (ha : a ∈ P) : ρ.SameCycle a b ↔ b ∈ P := by
  constructor
  · intro hs
    obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
    exact h.pow_mem ha k
  · intro hb
    obtain ⟨k, _, hk⟩ := h.exists_pow_eq ha hb
    exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hk⟩

/-- Successor conditions along a list with prescribed initial and final points. -/
def CyclePath (f : D → D) (a : D) : List D → D → Prop
  | [], b => f a = b
  | c :: U, b => f a = c ∧ CyclePath f c U b

theorem cyclePath_map (f : D → D) (a b : D) (U : List D) :
    CyclePath f a U b ↔ (a :: U).map f = U ++ [b] := by
  induction U generalizing a with
  | nil => simp [CyclePath]
  | cons c U ih => simp [CyclePath, ih]

theorem cyclePath_append (f : D → D) (a b c : D) (U V : List D) :
    CyclePath f a (U ++ b :: V) c ↔ CyclePath f a U b ∧ CyclePath f b V c := by
  induction U generalizing a with
  | nil => simp [CyclePath]
  | cons t U ih => simp [CyclePath, ih, and_assoc]

theorem cyclePath_of_cycle {ρ : Equiv.Perm D} {x : D} {U : List D}
    (h : PortCycle ρ (x :: U)) : CyclePath ρ x U x := by
  apply (cyclePath_map ρ x x U).mpr
  simpa using h.rotate_one.symm

theorem portCycle_of_path {ρ : Equiv.Perm D} {x : D} {U : List D}
    (hn : (x :: U).Nodup) (hp : CyclePath ρ x U x) : PortCycle ρ (x :: U) := by
  refine ⟨hn, by simp, ?_⟩
  simpa using ((cyclePath_map ρ x x U).mp hp).symm

variable [DecidableEq D]

theorem cyclePath_cut (ρ : Equiv.Perm D) (x y a b : D) (U : List D)
    (h : CyclePath ρ a U b) (havoid : ∀ t ∈ U, t ≠ x ∧ t ≠ y) :
    CyclePath (cut ρ x y) a U (Equiv.swap x y b) := by
  induction U generalizing a with
  | nil =>
    change Equiv.swap x y (ρ a) = Equiv.swap x y b
    exact congrArg (Equiv.swap x y) h
  | cons t U ih =>
    obtain ⟨hat, ht⟩ := h
    refine ⟨?_, ih t ht (fun u hu => havoid u (List.mem_cons_of_mem _ hu))⟩
    change Equiv.swap x y (ρ a) = t
    rw [hat]
    exact Equiv.swap_apply_of_ne_of_ne (havoid t List.mem_cons_self).1
      (havoid t List.mem_cons_self).2

/-- The two arcs of a split vertex become separate rotation cycles. -/
theorem split_cycles (ρ : Equiv.Perm D) (x y : D) (U V : List D)
    (h : PortCycle ρ (x :: (U ++ y :: V))) :
    PortCycle (cut ρ x y) (x :: U) ∧ PortCycle (cut ρ x y) (y :: V) := by
  have hnod := h.nodup
  simp only [List.nodup_cons, List.nodup_append] at hnod
  obtain ⟨hx, hU, hV, hdisj⟩ := hnod
  have hyU : y ∉ U := by
    intro hy
    exact hdisj y hy y List.mem_cons_self rfl
  have havU : ∀ t ∈ U, t ≠ x ∧ t ≠ y := by
    intro t ht
    exact ⟨fun he => hx (by simp [← he, ht]), fun he => hyU (he ▸ ht)⟩
  have havV : ∀ t ∈ V, t ≠ x ∧ t ≠ y := by
    intro t ht
    exact ⟨fun he => hx (by simp [← he, ht]), fun he => hV.1 (he ▸ ht)⟩
  have hp := cyclePath_of_cycle h
  obtain ⟨hpU, hpV⟩ := (cyclePath_append ρ x y x U V).mp hp
  constructor
  · apply portCycle_of_path (List.nodup_cons.mpr ⟨fun hm => hx (List.mem_append_left _ hm), hU⟩)
    simpa only [Equiv.swap_apply_right] using cyclePath_cut ρ x y x y U hpU havU
  · apply portCycle_of_path (List.nodup_cons.mpr hV)
    simpa only [Equiv.swap_apply_left] using cyclePath_cut ρ x y y x V hpV havV

/-- Joining two distinct vertex cycles splices their based lists. -/
theorem join_cycles (ρ : Equiv.Perm D) (x y : D) (U V : List D)
    (hP : PortCycle ρ (x :: U)) (hQ : PortCycle ρ (y :: V))
    (hs : ¬ ρ.SameCycle x y) : PortCycle (cut ρ x y) (x :: (U ++ y :: V)) := by
  have hdis : List.Disjoint (x :: U) (y :: V) := by
    intro t ht ht'
    exact hs (((sameCycle_iff_mem hP List.mem_cons_self).mpr ht).trans
      ((sameCycle_iff_mem hQ List.mem_cons_self).mpr ht').symm)
  have hnod : (x :: (U ++ y :: V)).Nodup := by
    change ((x :: U) ++ (y :: V)).Nodup
    exact List.nodup_append.mpr ⟨hP.nodup, hQ.nodup, fun a ha b hb he => hdis (he ▸ ha) hb⟩
  have havU : ∀ t ∈ U, t ≠ x ∧ t ≠ y := by
    intro t ht
    exact ⟨fun he => hP.nodup.notMem (he ▸ ht),
      fun he => hdis (List.mem_cons_of_mem _ ht) (by simp [he])⟩
  have havV : ∀ t ∈ V, t ≠ x ∧ t ≠ y := by
    intro t ht
    exact ⟨fun he => hdis (by simp [he]) (List.mem_cons_of_mem _ ht),
      fun he => hQ.nodup.notMem (he ▸ ht)⟩
  apply portCycle_of_path hnod
  apply (cyclePath_append (cut ρ x y) x y x U V).mpr
  exact ⟨by simpa using cyclePath_cut ρ x y x x U (cyclePath_of_cycle hP) havU,
    by simpa using cyclePath_cut ρ x y y y V (cyclePath_of_cycle hQ) havV⟩


/-- Changing the first port only conjugates a boundary product. -/
theorem cycleList_portProduct_conjugate {ρ : Equiv.Perm D} {P : List D}
    (hP : PortCycle ρ P) (z : D → H) {a : D} (ha : a ∈ P) :
    ∃ g : H, cycleProduct ρ z a = g * (P.map z).prod * g⁻¹ := by
  obtain ⟨U, V, hUV⟩ := List.append_of_mem ha
  have hrot := hP.rotate U.length
  rw [hUV, List.rotate_append_length_eq] at hrot
  change PortCycle ρ (a :: (V ++ U)) at hrot
  refine ⟨(U.map z).prod⁻¹, ?_⟩
  rw [cycleProduct_eq hrot, hUV]
  simp only [List.map_cons, List.map_append, List.prod_append, List.prod_cons]
  group

theorem cycleProduct_conjugate (ρ : Equiv.Perm D) (z : D → H) {a b : D}
    (h : ρ.SameCycle a b) :
    ∃ g : H, cycleProduct ρ z b = g * cycleProduct ρ z a * g⁻¹ := by
  obtain ⟨U, hU⟩ := exists_cycleList ρ a
  have hc := cycleList_cycle ρ a
  rw [hU] at hc
  obtain ⟨g, hg⟩ := cycleList_portProduct_conjugate hc z ((sameCycle_iff_mem hc List.mem_cons_self).mp h)
  exact ⟨g, by simpa only [cycleProduct, hU] using hg⟩

/-- A rotation cycle missing the two cut ports is unchanged. -/
theorem portCycle_cut {ρ : Equiv.Perm D} {P : List D} (h : PortCycle ρ P)
    (x y : D) (hx : x ∉ P) (hy : y ∉ P) : PortCycle (cut ρ x y) P := by
  refine ⟨h.nodup, h.positive, h.rotate_one.trans ?_⟩
  apply List.map_congr_left
  intro t ht
  have hm : ρ t ∈ P := by simpa only [pow_one] using h.pow_mem ht 1
  change ρ t = Equiv.swap x y (ρ t)
  exact (Equiv.swap_apply_of_ne_of_ne (fun he : ρ t = x => hx (he ▸ hm))
    (fun he : ρ t = y => hy (he ▸ hm))).symm

theorem cycleList_cut_eq (ρ : Equiv.Perm D) (x y a : D)
    (hx : ¬ (cut ρ x y).SameCycle a x) (hy : ¬ (cut ρ x y).SameCycle a y) :
    cycleList (cut ρ x y) a = cycleList ρ a := by
  obtain ⟨U, hU⟩ := exists_cycleList (cut ρ x y) a
  have hp := cycleList_cycle (cut ρ x y) a
  rw [hU] at hp
  have hx' : x ∉ a :: U := fun hm => hx ((sameCycle_iff_mem hp List.mem_cons_self).mpr hm)
  have hy' : y ∉ a :: U := fun hm => hy ((sameCycle_iff_mem hp List.mem_cons_self).mpr hm)
  have hold : PortCycle ρ (a :: U) := by
    simpa only [cut_cut] using portCycle_cut hp x y hx' hy'
  rw [hU, cycleList_eq hold]

theorem sameCycle_cut_iff (ρ : Equiv.Perm D) (x y a b : D)
    (hx : ¬ (cut ρ x y).SameCycle a x) (hy : ¬ (cut ρ x y).SameCycle a y) :
    (cut ρ x y).SameCycle a b ↔ ρ.SameCycle a b := by
  have he := cycleList_cut_eq ρ x y a hx hy
  have ha : a ∈ cycleList (cut ρ x y) a := by
    obtain ⟨U, hU⟩ := exists_cycleList (cut ρ x y) a
    simp [hU]
  have ha' : a ∈ cycleList ρ a := he ▸ ha
  rw [sameCycle_iff_mem (cycleList_cycle (cut ρ x y) a) ha,
    sameCycle_iff_mem (cycleList_cycle ρ a) ha', he]

/-- The labels at a removed edge are replaced by the identity. -/
def eraseLabels (x y : D) (z : D → H) (t : D) : H :=
  if t = x ∨ t = y then 1 else z t

theorem cycleProduct_cut_eq (ρ : Equiv.Perm D) (z : D → H) (x y a : D)
    (hx : ¬ (cut ρ x y).SameCycle a x) (hy : ¬ (cut ρ x y).SameCycle a y) :
    cycleProduct (cut ρ x y) (eraseLabels x y z) a = cycleProduct ρ z a := by
  unfold cycleProduct
  rw [cycleList_cut_eq ρ x y a hx hy]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t ht
  have ha : a ∈ cycleList (cut ρ x y) a := by
    obtain ⟨U, hU⟩ := exists_cycleList (cut ρ x y) a
    simp [hU]
  have ht' : t ∈ cycleList (cut ρ x y) a := by
    rwa [cycleList_cut_eq ρ x y a hx hy]
  have hst := (sameCycle_iff_mem (cycleList_cycle (cut ρ x y) a) ha).mpr ht'
  exact if_neg (by rintro (rfl | rfl); exact hx hst; exact hy hst)

end
end Submission.Obl.RankRibbonComponentFactorization
