import Submission.Obl.RankRibbonDipoleShortening.Encoding

set_option autoImplicit false

namespace Submission.Obl.RankRibbonDipoleShortening

variable {D X : Type}

theorem source_rotate {q : D → X} {p : X → List D} {ρ : Equiv.Perm D}
    (hp : Ports q p ρ) (i : D) : q (ρ i) = q i := by
  apply ((hp (q i)).2.2.2 (ρ i)).mp
  rw [← List.mem_rotate (n := 1), (hp (q i)).2.2.1]
  exact List.mem_map.mpr ⟨i, ((hp (q i)).2.2.2 i).mpr rfl, rfl⟩

theorem sameCycle_source {q : D → X} {p : X → List D} {ρ : Equiv.Perm D}
    (hp : Ports q p ρ) {i j : D} (h : ρ.SameCycle i j) : q i = q j := by
  exact Submission.Lib.RibbonPermutation.sameCycle_le_setoid ρ (Setoid.ker q) id
    (fun x => (source_rotate hp x).symm) h

theorem rotate_to_cons (P : List D) (i : D) (hi : i ∈ P) :
    ∃ k U, P.rotate k = i :: U := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hi
  have hh : (P.rotate k).head? = some i := by
    rw [List.head?_rotate hk, List.getElem?_eq_getElem hk, he]
  cases hP : P.rotate k with
  | nil => simp [hP] at hh
  | cons a U =>
    have hai : a = i := by simpa [hP] using hh
    exact ⟨k, U, by simpa [hai] using hP⟩

theorem rotated_cycle (P : List D) (ρ : Equiv.Perm D)
    (h : P.rotate 1 = P.map ρ) (k : ℕ) :
    (P.rotate k).rotate 1 = (P.rotate k).map ρ :=
  Submission.Lib.RankWordMatching.rotate_preserves_port_order P ρ h k

theorem not_both_rotation_fixed (α ρ : Equiv.Perm D) (i : D)
    (hα : ∀ j, α (α j) = j) (hc : Connected α ρ)
    (hout : ∃ j, j ≠ i ∧ j ≠ α i) : ¬ (ρ i = i ∧ ρ (α i) = α i) := by
  rintro ⟨hi, ha⟩
  let P : D → Prop := fun j => j = i ∨ j = α i
  have hpα : ∀ j, P j ↔ P (α j) := by
    intro j
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (hα i)
    · rintro (hj | hj)
      · exact Or.inr ((hα j).symm.trans (congrArg α hj))
      · exact Or.inl (α.injective hj)
  have hpρ : ∀ j, P j ↔ P (ρ j) := by
    intro j
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl hi
      · exact Or.inr ha
    · rintro (hj | hj)
      · exact Or.inl (ρ.injective (hj.trans hi.symm))
      · exact Or.inr (ρ.injective (hj.trans ha.symm))
  have hall : ∀ j k, Relation.EqvGen (fun a b => b = α a ∨ b = ρ a) j k → (P j ↔ P k) := by
    intro j k h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact hpα a
      · exact hpρ a
    | refl => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨o, hoi, hoa⟩ := hout
  exact (hall i o (hc i o)).mp (Or.inl rfl) |>.elim hoi hoa

theorem cut_face_count [Finite D] [DecidableEq D] (φ : Equiv.Perm D) (i : D)
    (hi : φ i ≠ i) : faceCount (cut φ i) = faceCount φ + 1 := by
  exact Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_sameCycle
    φ i (φ i) (Ne.symm hi) (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl φ i))

theorem bubble_face_count {N d : ℕ} (q : Fin d → Option (Fin N))
    (p : Option (Fin N) → List (Fin d)) (ρ α : Equiv.Perm (Fin d))
    (hp : Ports q p ρ) (hα : ∀ j, α (α j) = j) (hfixed : ∀ j, α j ≠ j)
    (hc : Connected α ρ) (i : Fin d) (v w : Fin N)
    (hi : q i = some v) (ha : q (α i) = some w) (hvw : v ≠ w)
    (hout : ∃ j, j ≠ i ∧ j ≠ α i) :
    faceCount (bubbleFace α ρ i) = faceCount (α * ρ) + 2 := by
  let φ := α * ρ
  have hfi : φ i ≠ i := by
    intro h
    have hh : ρ i = α i := α.injective (by simpa [φ, Equiv.Perm.mul_apply, hα] using h)
    have hq := source_rotate hp i
    rw [hh, hi, ha] at hq
    exact hvw (Option.some.inj hq).symm
  have hfa : φ (α i) ≠ α i := by
    intro h
    have hh : ρ (α i) = i := α.injective (by simpa [φ, Equiv.Perm.mul_apply, hα] using h)
    have hq := source_rotate hp (α i)
    rw [hh, hi, ha] at hq
    exact hvw (Option.some.inj hq)
  have hsecond : cut φ i (α i) ≠ α i := by
    intro h
    by_cases h1 : φ (α i) = i
    · have h2 : φ i = α i := by simpa [cut, Equiv.Perm.mul_apply, h1] using h
      have hri : ρ i = i := α.injective (by simpa [φ, Equiv.Perm.mul_apply, hα] using h2)
      have hra : ρ (α i) = α i := α.injective (by simpa [φ, Equiv.Perm.mul_apply, hα] using h1)
      exact not_both_rotation_fixed α ρ i hα hc hout ⟨hri, hra⟩
    · have h2 : φ (α i) ≠ φ i := fun h => hfixed i (φ.injective h)
      have he := Equiv.swap_apply_of_ne_of_ne h1 h2
      exact hfa (by simpa only [cut, Equiv.Perm.mul_apply, he] using h)
  have h1 := cut_face_count φ i hfi
  have h2 := cut_face_count (cut φ i) (α i) hsecond
  change faceCount (cut (cut φ i) (α i)) = faceCount φ + 2
  omega

end Submission.Obl.RankRibbonDipoleShortening
