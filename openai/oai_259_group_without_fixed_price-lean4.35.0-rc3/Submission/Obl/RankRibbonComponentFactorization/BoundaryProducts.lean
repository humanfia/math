import Submission.Obl.RankRibbonComponentFactorization.CycleLists
import Submission.Obl.RankRibbonComponentFactorization.Euler

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

open Submission.Obl.RankBigonMatching

variable {D H : Type*} [DecidableEq D] [Group H]

theorem eraseLabels_arcs (x y : D) (z : D → H) (U V : List D)
    (hn : (x :: (U ++ y :: V)).Nodup) :
    U.map (eraseLabels x y z) = U.map z ∧ V.map (eraseLabels x y z) = V.map z := by
  have hnod := hn
  simp only [List.nodup_cons, List.nodup_append] at hnod
  obtain ⟨hx, hU, hV, hdisj⟩ := hnod
  have hyU : y ∉ U := fun hy => hdisj y hy y List.mem_cons_self rfl
  constructor
  · apply List.map_congr_left
    intro t ht
    apply if_neg
    rintro (rfl | rfl)
    · exact hx (List.mem_append_left _ ht)
    · exact hyU ht
  · apply List.map_congr_left
    intro t ht
    apply if_neg
    rintro (rfl | rfl)
    · exact hx (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    · exact hV.1 ht

theorem eraseLabels_inverse (α : Equiv.Perm D) (hinv : ∀ i, α (α i) = i)
    (z : D → H) (hz : ∀ i, z (α i) = (z i)⁻¹) (x : D) :
    ∀ t, eraseLabels x (α x) z (cut α x (α x) t) = (eraseLabels x (α x) z t)⁻¹ := by
  intro t
  by_cases hx : t = x
  · subst t; simp [eraseLabels, cut, Equiv.Perm.mul_apply]
  by_cases hy : t = α x
  · subst t; simp [eraseLabels, cut, Equiv.Perm.mul_apply, hinv]
  have hax : α t ≠ x := fun h => hy ((hinv t).symm.trans (congrArg α h))
  have hay : α t ≠ α x := fun h => hx (α.injective h)
  rw [cut_pair_apply α hinv x t hx hy]
  simp [eraseLabels, hx, hy, hax, hay, hz]

theorem eraseLabels_fixed (α : Equiv.Perm D) (hinv : ∀ i, α (α i) = i)
    (z : D → H) (hz : ∀ i, α i = i → z i = 1) (x : D) :
    ∀ t, cut α x (α x) t = t → eraseLabels x (α x) z t = 1 := by
  intro t ht
  by_cases hx : t = x
  · simp [eraseLabels, hx]
  by_cases hy : t = α x
  · simp [eraseLabels, hy]
  rw [cut_pair_apply α hinv x t hx hy] at ht
  simpa [eraseLabels, hx, hy] using hz t ht

variable [Finite D]

/-- Removing an edge between two vertices merges their ordered boundaries. -/
theorem cycleProduct_join (ρ : Equiv.Perm D) (z : D → H) (x y : D)
    (hs : ¬ ρ.SameCycle x y) (hz : z y = (z x)⁻¹) :
    cycleProduct (cut ρ x y) (eraseLabels x y z) x =
      (z x)⁻¹ * cycleProduct ρ z x * z x * cycleProduct ρ z y := by
  obtain ⟨U, hU⟩ := exists_cycleList ρ x
  obtain ⟨V, hV⟩ := exists_cycleList ρ y
  have hP := cycleList_cycle ρ x
  have hQ := cycleList_cycle ρ y
  rw [hU] at hP
  rw [hV] at hQ
  have hjoin := join_cycles ρ x y U V hP hQ hs
  obtain ⟨hEU, hEV⟩ := eraseLabels_arcs x y z U V hjoin.nodup
  rw [cycleProduct_eq hjoin, cycleProduct_eq hP, cycleProduct_eq hQ]
  simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, hEU, hEV]
  have hx : eraseLabels x y z x = 1 := by simp [eraseLabels]
  have hy : eraseLabels x y z y = 1 := by simp [eraseLabels]
  rw [hx, hy, hz]
  group

/-- Removing a loop writes its boundary as the product of its two new boundaries. -/
theorem cycleProduct_split (ρ : Equiv.Perm D) (z : D → H) (x y : D)
    (hne : x ≠ y) (hs : ρ.SameCycle x y) (hz : z y = (z x)⁻¹) :
    cycleProduct ρ z x =
      z x * cycleProduct (cut ρ x y) (eraseLabels x y z) x * (z x)⁻¹ *
        cycleProduct (cut ρ x y) (eraseLabels x y z) y := by
  obtain ⟨W, hW⟩ := exists_cycleList ρ x
  have hp := cycleList_cycle ρ x
  rw [hW] at hp
  have hy : y ∈ W := by
    have hm := (sameCycle_iff_mem hp List.mem_cons_self).mp hs
    simpa only [List.mem_cons, hne.symm, false_or] using hm
  obtain ⟨U, V, hUV⟩ := List.append_of_mem hy
  rw [hUV] at hp
  obtain ⟨hpU, hpV⟩ := split_cycles ρ x y U V hp
  obtain ⟨hEU, hEV⟩ := eraseLabels_arcs x y z U V hp.nodup
  rw [cycleProduct_eq hp, cycleProduct_eq hpU, cycleProduct_eq hpV]
  simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, hEU, hEV]
  have hx : eraseLabels x y z x = 1 := by simp [eraseLabels]
  have hy : eraseLabels x y z y = 1 := by simp [eraseLabels]
  rw [hx, hy, hz]
  group

end
end Submission.Obl.RankRibbonComponentFactorization
