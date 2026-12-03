import Submission.Obl.FixedPriceConstruction.Amalgam

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.FixedPriceConstruction

open Monoid

variable {A : Type*} [Group A]

private theorem exists_letter (J : Subgroup A) {x : Amalgam J}
    (hx : x ∈ leftFactor J ∨ x ∈ rightFactor J) :
    ∃ s : Σ i, Factor J i, (PushoutI.of (φ := factorMap J) s.1) s.2 = x := by
  rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact ⟨⟨false, a⟩, ha⟩
  · exact ⟨⟨true, b⟩, hb⟩

private noncomputable def pickLetter (J : Subgroup A) (x : Amalgam J) :
    Σ i, Factor J i :=
  @Classical.epsilon (Σ i, Factor J i) ⟨⟨false, 1⟩⟩
    (fun s => (PushoutI.of (φ := factorMap J) s.1) s.2 = x)

private theorem pickLetter_lift (J : Subgroup A) {x : Amalgam J}
    (hx : x ∈ leftFactor J ∨ x ∈ rightFactor J) :
    (PushoutI.of (φ := factorMap J) (pickLetter J x).1) (pickLetter J x).2 = x :=
  Classical.epsilon_spec (exists_letter J hx)

private theorem pickLetter_idx_false (J : Subgroup A) {x : Amalgam J}
    (hx : x ∈ leftFactor J) (hxH : x ∉ edgeGroup J) : (pickLetter J x).1 = false := by
  have hp : x ∈ (PushoutI.of (φ := factorMap J) (pickLetter J x).1).range :=
    ⟨_, pickLetter_lift J (Or.inl hx)⟩
  cases hb : (pickLetter J x).1
  · rfl
  · rw [hb] at hp
    exact False.elim (hxH (factor_intersection J ▸
      (show x ∈ leftFactor J ⊓ rightFactor J from ⟨hx, hp⟩)))

private theorem pickLetter_idx_true (J : Subgroup A) {x : Amalgam J}
    (hx : x ∈ rightFactor J) (hxH : x ∉ edgeGroup J) :
    (pickLetter J x).1 = true := by
  have hp : x ∈ (PushoutI.of (φ := factorMap J) (pickLetter J x).1).range :=
    ⟨_, pickLetter_lift J (Or.inr hx)⟩
  cases hb : (pickLetter J x).1
  · rw [hb] at hp
    exact False.elim (hxH (factor_intersection J ▸
      (show x ∈ leftFactor J ⊓ rightFactor J from ⟨hp, hx⟩)))
  · rfl

/-- The alternating-list certificate in the construction interface. -/
theorem alternating_prod_not_mem (J : Subgroup A) (l : List (Amalgam J))
    (hlen : 2 ≤ l.length)
    (hmem : ∀ z ∈ l, z ∉ edgeGroup J ∧ (z ∈ leftFactor J ∨ z ∈ rightFactor J))
    (hchain : l.IsChain (fun x y =>
      (x ∈ leftFactor J ∧ y ∈ rightFactor J) ∨
      (x ∈ rightFactor J ∧ y ∈ leftFactor J))) :
    l.prod ∉ leftFactor J ∧ l.prod ∉ rightFactor J := by
  classical
  let s := l.map (pickLetter J)
  have hslen : 2 ≤ s.length := by simpa [s] using hlen
  have hsred : ∀ x ∈ s, x.2 ∉ (factorMap J x.1).range := by
    intro x hx hbase
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj⟩ := hbase
    apply (hmem z hz).1
    rw [edgeGroup_eq_base_range]
    refine ⟨j, ?_⟩
    calc
      PushoutI.base (factorMap J) j =
          (PushoutI.of (φ := factorMap J) (pickLetter J z).1)
            ((factorMap J (pickLetter J z).1) j) :=
        (PushoutI.of_apply_eq_base (factorMap J) _ j).symm
      _ = z := by rw [hj, pickLetter_lift J (hmem z hz).2]
  have hschain : s.IsChain (fun x y => x.1 ≠ y.1) := by
    apply (List.isChain_map _).mpr
    apply hchain.imp_of_mem_imp
    intro x y hx hy hxy
    rcases hxy with ⟨hxL, hyB⟩ | ⟨hxB, hyL⟩
    · rw [pickLetter_idx_false J hxL (hmem x hx).1, pickLetter_idx_true J hyB (hmem y hy).1]
      decide
    · rw [pickLetter_idx_true J hxB (hmem x hx).1, pickLetter_idx_false J hyL (hmem y hy).1]
      decide
  have hsprod : (s.map (fun x => (PushoutI.of (φ := factorMap J) x.1) x.2)).prod =
      l.prod := by
    congr 1
    simp only [s, List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    exact pickLetter_lift J (hmem x hx).2
  constructor
  · simpa only [hsprod, leftFactor, iota] using
      reduced_list_prod_not_mem_factor (factorMap_injective J) s hslen hsred hschain false
  · simpa only [hsprod, rightFactor, rightInclusion] using
      reduced_list_prod_not_mem_factor (factorMap_injective J) s hslen hsred hschain true

end Submission.Obl.FixedPriceConstruction
