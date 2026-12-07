import Submission.Obl.RankRibbonComponentFactorization.Factorization

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

noncomputable section

variable {D H : Type*} [DecidableEq D] [Finite D] [Group H]

/-- The two separated sides of a loop have disjoint inner boundary factors. -/
theorem CycleFactorization.of_split {α ρ : Equiv.Perm D} {z : D → H}
    (hz : ∀ i, z (α i) = (z i)⁻¹) (x : D) (hne : α x ≠ x)
    (hs : ρ.SameCycle x (α x))
    (hsep : ¬ Connected (cut α x (α x)) (cut ρ x (α x)) x (α x))
    {T U : List (H × D)}
    (hT : CycleFactorization (cut α x (α x)) (cut ρ x (α x))
      (eraseLabels x (α x) z) x T)
    (hU : CycleFactorization (cut α x (α x)) (cut ρ x (α x))
      (eraseLabels x (α x) z) (α x) U) :
    ∃ W, CycleFactorization α ρ z x W := by
  let y := α x
  let A := cut α x y
  let P := cut ρ x y
  have haT : ∀ e ∈ T, ¬ P.SameCycle e.2 x ∧ ¬ P.SameCycle e.2 y := by
    intro e he
    refine ⟨fun heq => hT.inner e he heq.symm, ?_⟩
    intro heq
    exact hsep ((hT.connected e he).trans (connected_of_sameCycle A P heq))
  have haU : ∀ e ∈ U, ¬ P.SameCycle e.2 x ∧ ¬ P.SameCycle e.2 y := by
    intro e he
    refine ⟨?_, fun heq => hU.inner e he heq.symm⟩
    intro heq
    exact hsep ((hU.connected e he).trans (connected_of_sameCycle A P heq)).symm
  have hnT := nodup_vertices_before_cut ρ x y T hT.nodup haT
  have hnU := nodup_vertices_before_cut ρ x y U hU.nodup haU
  have hpT : factorProduct (cycleProduct ρ z) T = cycleProduct P (eraseLabels x y z) x :=
    (factorProduct_before_cut ρ z x y T haT).trans hT.product
  have hpU : factorProduct (cycleProduct ρ z) U = cycleProduct P (eraseLabels x y z) y :=
    (factorProduct_before_cut ρ z x y U haU).trans hU.product
  refine ⟨conjugateFactors (z x) T ++ U, ?_⟩
  constructor
  · simp only [List.map_append, conjugateFactors_vertices]
    apply List.nodup_append.mpr ⟨hnT, hnU, ?_⟩
    intro a ha b hb heq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    have hsame : P.SameCycle e.2 f.2 :=
      (sameCycle_cut_iff ρ x y e.2 f.2 (haT e he).1 (haT e he).2).mpr
        (Quotient.exact heq)
    exact hsep ((hT.connected e he).trans
      ((connected_of_sameCycle A P hsame).trans (hU.connected f hf).symm))
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      intro hsame
      exact (haT f hf).1 ((sameCycle_cut_iff ρ x y f.2 x
        (haT f hf).1 (haT f hf).2).mpr hsame.symm)
    · intro hsame
      exact (haU e he).1 ((sameCycle_cut_iff ρ x y e.2 x
        (haU e he).1 (haU e he).2).mpr hsame.symm)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact connected_cut_le α ρ x y (connected_alpha α ρ x) _ _ (hT.connected f hf)
    · exact (connected_alpha α ρ x).trans
        (connected_cut_le α ρ x y (connected_alpha α ρ x) _ _ (hU.connected e he))
  · rw [factorProduct_append, factorProduct_conjugateFactors, hpT, hpU]
    exact (cycleProduct_split ρ z x y hne.symm hs (hz x)).symm

variable [Fintype D]

/-- Component boundary factorization for a spherical inverse-labelled ribbon map.
Fixed pairing darts are permitted and carry the identity label. -/
theorem spherical_cycle_factorization (E : ℕ) (α ρ : Equiv.Perm D) (z : D → H)
    (hinv : ∀ i, α (α i) = i)
    (hz : ∀ i, z (α i) = (z i)⁻¹)
    (hfixed : ∀ i, α i = i → z i = 1)
    (hcard : α.support.card = 2 * E) (hsph : Spherical α ρ E) (o : D) :
    ∃ T, CycleFactorization α ρ z o T := by
  induction E generalizing α ρ z o with
  | zero =>
    have he : α = 1 := Equiv.Perm.card_support_eq_zero.mp (by simpa using hcard)
    have hz' : ∀ i, z i = 1 := fun i => hfixed i (by simp [he])
    exact ⟨[], CycleFactorization.nil α ρ z o (cycleProduct_one ρ z o (fun i _ => hz' i))⟩
  | succ E ih =>
    by_cases hactive : ∃ x, ρ.SameCycle o x ∧ α x ≠ x
    · obtain ⟨x, hox, hx⟩ := hactive
      have hsupport := card_support_cut_pair α hinv x hx
      have hsmall : (cut α x (α x)).support.card = 2 * E := by omega
      have hinv' := cut_pair_involutive α hinv x
      have hz' := eraseLabels_inverse α hinv z hz x
      have hfixed' := eraseLabels_fixed α hinv z hfixed x
      by_cases hs : ρ.SameCycle x (α x)
      · obtain ⟨hsphere, hsep⟩ := spherical_cut_split E α ρ hinv hcard hsph x hx hs
        obtain ⟨T, hT⟩ := ih (cut α x (α x)) (cut ρ x (α x)) (eraseLabels x (α x) z)
          hinv' hz' hfixed' hsmall hsphere x
        obtain ⟨U, hU⟩ := ih (cut α x (α x)) (cut ρ x (α x)) (eraseLabels x (α x) z)
          hinv' hz' hfixed' hsmall hsphere (α x)
        obtain ⟨W, hW⟩ := CycleFactorization.of_split hz x hx hs hsep hT hU
        exact hW.rebase hox.symm
      · have hsphere := spherical_cut_join E α ρ hinv hsph x hs
        obtain ⟨T, hT⟩ := ih (cut α x (α x)) (cut ρ x (α x)) (eraseLabels x (α x) z)
          hinv' hz' hfixed' hsmall hsphere x
        obtain ⟨W, hW⟩ := CycleFactorization.of_join hinv hz x hs hT
        exact hW.rebase hox.symm
    · have hzroot : ∀ t, ρ.SameCycle o t → z t = 1 := by
        intro t ht
        apply hfixed t
        by_contra hne
        exact hactive ⟨t, ht, hne⟩
      exact ⟨[], CycleFactorization.nil α ρ z o (cycleProduct_one ρ z o hzroot)⟩

end
end Submission.Obl.RankRibbonComponentFactorization
