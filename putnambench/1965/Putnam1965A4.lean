import Mathlib

open EuclideanGeometry Topology Filter Complex

/--
At a party, no boy dances with every girl, but each girl dances with at least one boy. Prove that there exist girls $g$ and $h$ and boys $b$ and $c$ such that $g$ dances with $b$ and $h$ dances with $c$, but $h$ does not dance with $b$ and $g$ does not dance with $c$.
-/
theorem putnam_1965_a4
{G B : Type*}
[Fintype G] [Nonempty G]
[Fintype B] [Nonempty B]
(dances : G → B → Prop)
(h : (¬∃ b : B, ∀ g : G, dances g b) ∧ ∀ g : G, ∃ b : B, dances g b)
: ∃ g h : G, ∃ b c : B, dances g b ∧ dances h c ∧ ¬dances h b ∧ ¬dances g c :=
by
  classical
  let partners : G → Finset B := fun g => Finset.univ.filter fun b => dances g b
  let g : G := Function.argmin fun g : G => (partners g).card
  have hmin : ∀ x : G, (partners g).card ≤ (partners x).card := by
    intro x
    simpa [g] using
      (Function.argmin_le (f := fun x : G => (partners x).card) x)
  rcases h.2 g with ⟨b, hgb⟩
  have hbmem : b ∈ partners g := by
    simp [partners, hgb]
  have hnot_univ : ¬∀ x : G, dances x b := by
    intro hb
    exact h.1 ⟨b, hb⟩
  rcases not_forall.mp hnot_univ with ⟨hgirl, hhgb⟩
  have hc_exists : ∃ c : B, dances hgirl c ∧ ¬dances g c := by
    by_contra hc
    push_neg at hc
    have hsubset : partners hgirl ⊆ partners g := by
      intro c hc_mem
      have hhc : dances hgirl c := by
        simpa [partners] using hc_mem
      have hgc : dances g c := hc c hhc
      simp [partners, hgc]
    have hb_not_mem : b ∉ partners hgirl := by
      simp [partners, hhgb]
    have hproper : partners hgirl ⊂ partners g := by
      exact ssubset_of_subset_not_subset hsubset fun hrev => hb_not_mem (hrev hbmem)
    have hlt : (partners hgirl).card < (partners g).card :=
      Finset.card_lt_card hproper
    exact (not_lt_of_ge (hmin hgirl)) hlt
  rcases hc_exists with ⟨c, hhc, hgc⟩
  exact ⟨g, hgirl, b, c, hgb, hhc, hhgb, hgc⟩
