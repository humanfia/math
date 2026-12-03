import Submission.Obl.RankRibbonComponentFactorization.BoundaryProducts
import Submission.Obl.RankRibbonComponentFactorization.FactorLists

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

variable {D H : Type*} [Group H]

/-- A factorization indexed by distinct rotation cycles outside the root cycle. -/
structure CycleFactorization (α ρ : Equiv.Perm D) (z : D → H) (o : D)
    (T : List (H × D)) : Prop where
  nodup : (T.map (fun e => vertex ρ e.2)).Nodup
  inner : ∀ e ∈ T, ¬ ρ.SameCycle o e.2
  connected : ∀ e ∈ T, Connected α ρ o e.2
  product : factorProduct (cycleProduct ρ z) T = cycleProduct ρ z o

@[simp] theorem conjugateFactors_vertices {V : Type*} (v : D → V) (g : H) (T : List (H × D)) :
    (conjugateFactors g T).map (fun e => v e.2) = T.map (fun e => v e.2) := by
  simp only [conjugateFactors, List.map_map, Function.comp_def]

variable [Finite D]

theorem cycleProduct_one (ρ : Equiv.Perm D) (z : D → H) (o : D)
    (hz : ∀ t, ρ.SameCycle o t → z t = 1) : cycleProduct ρ z o = 1 := by
  unfold cycleProduct
  apply List.prod_eq_one
  intro g hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
  apply hz t
  obtain ⟨U, hU⟩ := exists_cycleList ρ o
  have hp := cycleList_cycle ρ o
  rw [hU] at hp ht
  exact (sameCycle_iff_mem hp List.mem_cons_self).mpr ht

theorem CycleFactorization.nil (α ρ : Equiv.Perm D) (z : D → H) (o : D)
    (hz : cycleProduct ρ z o = 1) : CycleFactorization α ρ z o [] := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  simpa using hz.symm

theorem CycleFactorization.rebase {α ρ : Equiv.Perm D} {z : D → H}
    {o x : D} {T : List (H × D)} (h : CycleFactorization α ρ z x T)
    (hs : ρ.SameCycle x o) : ∃ U, CycleFactorization α ρ z o U := by
  classical
  obtain ⟨g, hg⟩ := cycleProduct_conjugate ρ z hs
  refine ⟨conjugateFactors g T, ?_⟩
  constructor
  · simpa using h.nodup
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact fun hse => h.inner f hf (hs.trans hse)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact (connected_of_sameCycle α ρ hs.symm).trans (h.connected f hf)
  · rw [factorProduct_conjugateFactors, h.product, hg]

variable [DecidableEq D]

/-- Distinct unaffected cycles remain distinct before the cut. -/
theorem nodup_vertices_before_cut (ρ : Equiv.Perm D) (x y : D) (T : List (H × D))
    (hn : (T.map (fun e => vertex (cut ρ x y) e.2)).Nodup)
    (ha : ∀ e ∈ T, ¬ (cut ρ x y).SameCycle e.2 x ∧ ¬ (cut ρ x y).SameCycle e.2 y) :
    (T.map (fun e => vertex ρ e.2)).Nodup := by
  rw [List.Nodup, List.pairwise_map] at hn ⊢
  apply hn.imp_of_mem
  intro e f he hf hne heq
  apply hne
  apply Quotient.sound
  exact (sameCycle_cut_iff ρ x y e.2 f.2 (ha e he).1 (ha e he).2).mpr
    (Quotient.exact heq)

/-- Boundary factors on untouched cycles keep exactly the same values. -/
theorem factorProduct_before_cut (ρ : Equiv.Perm D) (z : D → H) (x y : D)
    (T : List (H × D))
    (ha : ∀ e ∈ T, ¬ (cut ρ x y).SameCycle e.2 x ∧ ¬ (cut ρ x y).SameCycle e.2 y) :
    factorProduct (cycleProduct ρ z) T =
      factorProduct (cycleProduct (cut ρ x y) (eraseLabels x y z)) T := by
  unfold factorProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  rw [cycleProduct_cut_eq ρ z x y e.2 (ha e he).1 (ha e he).2]

/-- The factorization after merging the root with one inner vertex gives the old one. -/
theorem CycleFactorization.of_join {α ρ : Equiv.Perm D} {z : D → H}
    (hinv : ∀ i, α (α i) = i) (hz : ∀ i, z (α i) = (z i)⁻¹) (x : D)
    (hs : ¬ ρ.SameCycle x (α x)) {T : List (H × D)}
    (h : CycleFactorization (cut α x (α x)) (cut ρ x (α x))
      (eraseLabels x (α x) z) x T) : ∃ U, CycleFactorization α ρ z x U := by
  let y := α x
  let P := cut ρ x y
  let A := cut α x y
  have hxy : P.SameCycle x y :=
    Submission.Lib.PermutationPotentials.CycleSwaps.sameCycle_swap_mul_of_not_sameCycle ρ x y hs
  have ha : ∀ e ∈ T, ¬ P.SameCycle e.2 x ∧ ¬ P.SameCycle e.2 y := by
    intro e he
    refine ⟨fun heq => h.inner e he heq.symm, ?_⟩
    exact fun heq => h.inner e he (hxy.trans heq.symm)
  have hn := nodup_vertices_before_cut ρ x y T h.nodup ha
  have hp : factorProduct (cycleProduct ρ z) T = cycleProduct P (eraseLabels x y z) x := by
    rw [factorProduct_before_cut ρ z x y T ha]
    exact h.product
  have hnot : ∀ e ∈ T, ¬ ρ.SameCycle x e.2 ∧ ¬ ρ.SameCycle y e.2 := by
    intro e he
    refine ⟨?_, ?_⟩
    · intro hh
      exact (ha e he).1 ((sameCycle_cut_iff ρ x y e.2 x (ha e he).1 (ha e he).2).mpr hh.symm)
    · intro hh
      exact (ha e he).2 ((sameCycle_cut_iff ρ x y e.2 y (ha e he).1 (ha e he).2).mpr hh.symm)
  have hj : vertex ρ y ∉ T.map (fun e => vertex ρ e.2) := by
    intro hm
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    exact (hnot e he).2 (Quotient.exact heq).symm
  refine ⟨conjugateFactors (z x) T ++ [(z x, y)], ?_⟩
  constructor
  · simpa only [List.map_append, conjugateFactors_vertices, List.map_singleton,
      List.concat_eq_append] using List.Nodup.concat hj hn
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact (hnot f hf).1
    · have heq := List.mem_singleton.mp he
      simpa only [heq] using hs
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact connected_cut_le α ρ x y (connected_alpha α ρ x) _ _ (h.connected f hf)
    · have heq := List.mem_singleton.mp he
      simpa only [heq] using connected_alpha α ρ x
  · rw [factorProduct_append, factorProduct_conjugateFactors, hp]
    simp only [factorProduct_cons, factorProduct_nil, mul_one]
    have hmerge := cycleProduct_join ρ z x y hs (hz x)
    change cycleProduct P (eraseLabels x y z) x = _ at hmerge
    rw [hmerge]
    group

end
end Submission.Obl.RankRibbonComponentFactorization
