import Submission.Obl.RankBigonMatching.Interfaces
import Submission.Obl.RankBigonMatching.Fiber
import Submission.Obl.RankBigonMatching.Numeric
import Submission.Obl.RankBigonMatching.RunExtraction

namespace Submission.Obl.RankBigonMatching

theorem cyclic_runs : CyclicRuns := by
  classical
  intro d L ρ O B hnodup hlarge hrotate hvalid hpositive
  let hc : PortCycle ρ L := ⟨hnodup, by omega, hrotate⟩
  let X := {i : Fin d // i ∈ L}
  let r : Equiv.Perm X := hc.onList
  let O' : X → Bool := fun i => O i.val
  let B' : X → Bool := fun i => B i.val
  have hsum : (∑ i : X, Numeric.weight r O' B' i) =
      (L.map (flagWeight ρ O B)).sum := by
    rw [← hc.onList_sum (flagWeight ρ O B)]
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  have hv : ∀ i : X, B' i = true → O' i = true ∧ O' (r i) = true := by
    intro i hi
    exact hvalid i.val i.property hi
  have ht : ∀ a b : X, ∃ k : ℕ, (r ^ k) a = b := hc.onList_transitive
  have hl : 7 ≤ Fintype.card X := by
    change 7 ≤ Fintype.card {i : Fin d // i ∈ L}
    rw [hc.onList_card]
    exact hlarge
  have hpos : (∑ i : X, Numeric.weight r O' B' i) < 2 := by rwa [hsum]
  rcases Numeric.positive_pattern r O' B' ht hl hv hpos with hall | ⟨hone, hinner, hpat⟩
  · left
    intro i hi
    exact hall ⟨i, hi⟩
  · right
    refine ⟨by rwa [← hsum], ?_⟩
    let outer : Finset (Fin d) := Finset.univ.filter (fun i => O i = true)
    let bigon : Finset (Fin d) := Finset.univ.filter (fun i => B i = true)
    rcases hpat with ⟨hall, b, hbad⟩ | ⟨hexit, hbad⟩
    · have ho : ∀ i ∈ L, i ∈ outer := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall ⟨i, hi⟩⟩
      have hg : ∀ i ∈ L, i ≠ b.val → i ∈ bigon := by
        intro i hi hne
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hn
        have he := hbad ⟨i, hi⟩ hn
        exact hne (congrArg Subtype.val he)
      have hrun := backward_run_of_one_bad_corner hc outer bigon ho b.property hg
      refine ⟨b.val, L.length, b.property, hc.positive, le_rfl, by omega, ?_, ?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp (hrun.1 j hj)).2
      · intro j hj
        exact (Finset.mem_filter.mp (hrun.2 j hj)).2
    · obtain ⟨b, hexit⟩ := Finset.card_eq_one.mp hexit
      have hb : b ∈ Numeric.exits r O' := by rw [hexit]; simp
      have hbo : O b.val = true := (Finset.mem_filter.mp hb).2.1
      have hbn : O (ρ b.val) ≠ true := (Finset.mem_filter.mp hb).2.2
      have himage : (Numeric.inner O').image (fun i : X => i.val) =
          L.toFinset \ outer := by
        ext i
        constructor
        · intro hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
          refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr a.property, ?_⟩
          intro ho
          exact (Finset.mem_filter.mp ha).2 ((Finset.mem_filter.mp ho).2)
        · intro hi
          obtain ⟨hiL, hio⟩ := Finset.mem_sdiff.mp hi
          refine Finset.mem_image.mpr ⟨⟨i, List.mem_toFinset.mp hiL⟩, ?_, rfl⟩
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          intro ho
          exact hio (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
      have hbound : (L.toFinset \ outer).card ≤ 3 := by
        rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
        exact hinner
      have hg : ∀ i ∈ L, i ∈ outer → ρ i ∈ outer → i ∈ bigon := by
        intro i hi ho hn
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have hm : (⟨i, hi⟩ : X) ∈ Numeric.bad r O' B' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2,
            (Finset.mem_filter.mp hn).2, hnot⟩
        have hcard := Finset.card_pos.mpr ⟨(⟨i, hi⟩ : X), hm⟩
        omega
      have hu : ∀ i ∈ L, i ∈ outer → ρ i ∉ outer → i = b.val := by
        intro i hi ho hn
        have hm : (⟨i, hi⟩ : X) ∈ Numeric.exits r O' := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2, ?_⟩
          intro he
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
        rw [hexit, Finset.mem_singleton] at hm
        exact congrArg Subtype.val hm
      have hbo' : b.val ∈ outer := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbo⟩
      have hbn' : ρ b.val ∉ outer := fun hn => hbn (Finset.mem_filter.mp hn).2
      obtain ⟨k, hk, hkle, hnear, ho, hbig⟩ :=
        backward_run_of_unique_transition hc outer bigon hbound hg b.property hbo' hbn' hu
      refine ⟨b.val, k, b.property, hk, hkle, hnear, ?_, ?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp (ho j hj)).2
      · intro j hj
        exact (Finset.mem_filter.mp (hbig j hj)).2

end Submission.Obl.RankBigonMatching
