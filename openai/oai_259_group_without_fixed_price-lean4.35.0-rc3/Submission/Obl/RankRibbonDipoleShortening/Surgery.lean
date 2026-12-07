import Submission.Lib.PermutationPotentials.CycleSwaps
import Submission.Obl.RankBigonMatching.Local

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.RankRibbonDipoleShortening

open Equiv Equiv.Perm
open Submission.Obl.RankBigonMatching

variable {D V : Type*} [DecidableEq D]

/-- Reconnect two different vertex cycles, retaining the joining darts as a bubble. -/
def rewire (ρ : Equiv.Perm D) (i j : D) : Equiv.Perm D :=
  let σ := Equiv.swap j (ρ i) * ρ
  Equiv.swap i (σ j) * σ

private theorem map_swap_eq_self (L : List D) (a b : D)
    (ha : a ∉ L) (hb : b ∉ L) : L.map (Equiv.swap a b) = L := by
  calc
    L.map (Equiv.swap a b) = L.map id := List.map_congr_left (fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx)))
    _ = L := List.map_id L

/-- The two specified darts become the two sides of one vertex. -/
theorem rewire_pair (ρ : Equiv.Perm D) (i j : D)
    (hij : i ≠ j) (hρi : ρ i ≠ j) (hρj : ρ j ≠ i) :
    rewire ρ i j i = j ∧ rewire ρ i j j = i := by
  let σ := Equiv.swap j (ρ i) * ρ
  have hσi : σ i = j := by simp [σ, Equiv.Perm.mul_apply]
  have hσj : σ j ≠ j := by
    intro h
    have := σ.injective (h.trans hσi.symm)
    exact hij this.symm
  constructor
  · change Equiv.swap i (σ j) (σ i) = j
    rw [hσi, Equiv.swap_apply_of_ne_of_ne hij.symm hσj.symm]
  · change Equiv.swap i (σ j) (σ j) = i
    exact Equiv.swap_apply_right _ _

/-- Port orders after reconnecting the two endpoint cycles. -/
theorem rewire_rotate (ρ : Equiv.Perm D) (i j : D) (U W : List D)
    (hnd : (i :: U ++ j :: W).Nodup)
    (hU : (i :: U).rotate 1 = (i :: U).map ρ)
    (hW : (j :: W).rotate 1 = (j :: W).map ρ) :
    (U ++ W).rotate 1 = (U ++ W).map (rewire ρ i j) := by
  have hij : i ≠ j := by
    intro h
    exact hnd.notMem (by simp [h])
  have hiU : i ∉ U := fun h => hnd.notMem (by simp [h])
  have hiW : i ∉ W := fun h => hnd.notMem (by simp [h])
  have hjU : j ∉ U := by
    have ht := hnd.tail
    exact fun h => (List.nodup_append.mp ht).2.2 j h j (by simp) rfl
  have hjW : j ∉ W := by
    have ht := (List.nodup_append.mp hnd.tail).2.1
    exact ht.notMem
  cases U with
  | nil =>
    have hρi : ρ i = i := by simpa using hU.symm
    cases W with
    | nil => simp
    | cons b W =>
      have hρj : ρ j = b := by simpa using congrArg List.head? hW.symm
      have hiW' : i ∉ W := fun h => hiW (by simp [h])
      have hjW' : j ∉ W := fun h => hjW (by simp [h])
      have hib : i ≠ b := fun h => hiW (by simp [h])
      have hjb : j ≠ b := fun h => hjW (by simp [h])
      have hbW : b ∉ W := by simpa using (List.nodup_append.mp hnd.tail).2.1.tail.notMem
      have hm := congrArg (List.map (Equiv.swap i b) ∘ List.map (Equiv.swap j i)) hW
      simp only [List.rotate_cons_succ, List.rotate_zero, List.map_append,
        List.map_cons, List.map_singleton, Function.comp_apply] at hm
      rw [map_swap_eq_self W j i hjW' hiW', map_swap_eq_self W i b hiW' hbW] at hm
      simpa [rewire, Equiv.Perm.mul_apply, hρi, hρj, hij, hij.symm,
        hib, hib.symm, hjb, hjb.symm, List.map_map, Function.comp_def, Equiv.swap_apply_def] using hm
  | cons a U =>
    have hρi : ρ i = a := by simpa using congrArg List.head? hU.symm
    have hiU' : i ∉ U := fun h => hiU (by simp [h])
    have hjU' : j ∉ U := fun h => hjU (by simp [h])
    have hia : i ≠ a := fun h => hiU (by simp [h])
    have hja : j ≠ a := fun h => hjU (by simp [h])
    have haU : a ∉ U := by
      have ht := (List.nodup_append.mp hnd.tail).1
      exact ht.notMem
    cases W with
    | nil =>
      have hρj : ρ j = j := by simpa using hW.symm
      have hm := congrArg (List.map (Equiv.swap i a) ∘ List.map (Equiv.swap j a)) hU
      simp only [List.rotate_cons_succ, List.rotate_zero, List.map_append,
        List.map_cons, List.map_singleton, Function.comp_apply] at hm
      rw [map_swap_eq_self U j a hjU' haU, map_swap_eq_self U i a hiU' haU] at hm
      simpa [rewire, Equiv.Perm.mul_apply, hρi, hρj, hij, hij.symm,
        hia, hia.symm, hja, hja.symm, List.map_map, Function.comp_def, Equiv.swap_apply_def] using hm
    | cons b W =>
      have hρj : ρ j = b := by simpa using congrArg List.head? hW.symm
      have hiW' : i ∉ W := fun h => hiW (by simp [h])
      have hjW' : j ∉ W := fun h => hjW (by simp [h])
      have hib : i ≠ b := fun h => hiW (by simp [h])
      have hjb : j ≠ b := fun h => hjW (by simp [h])
      have hbW : b ∉ W := by simpa using (List.nodup_append.mp hnd.tail).2.1.tail.notMem
      have hab : a ≠ b := by
        exact (List.nodup_append.mp hnd.tail).2.2 a (by simp) b (by simp)
      have haW : a ∉ W := by
        intro h
        exact (List.nodup_append.mp hnd.tail).2.2 a (by simp) a (by simp [h]) rfl
      have hbU : b ∉ U := by
        intro h
        exact (List.nodup_append.mp hnd.tail).2.2 b (by simp [h]) b (by simp) rfl
      have hmU := congrArg (List.map (Equiv.swap i b) ∘ List.map (Equiv.swap j a)) hU
      have hmW := congrArg (List.map (Equiv.swap i b) ∘ List.map (Equiv.swap j a)) hW
      simp only [List.rotate_cons_succ, List.rotate_zero, List.map_append,
        List.map_cons, List.map_singleton, Function.comp_apply] at hmU hmW
      rw [map_swap_eq_self U j a hjU' haU, map_swap_eq_self U i b hiU' hbU] at hmU
      rw [map_swap_eq_self W j a hjW' haW, map_swap_eq_self W i b hiW' hbW] at hmW
      have hmapU : (a :: U).map (rewire ρ i j) = U ++ [b] := by
        simpa [rewire, Equiv.Perm.mul_apply, hρi, hρj, hij, hij.symm,
          hia, hia.symm, hja, hja.symm, hib, hib.symm, hjb, hjb.symm,
          hab, hab.symm, List.map_map, Function.comp_def, Equiv.swap_apply_def] using hmU.symm
      have hmapW : (b :: W).map (rewire ρ i j) = W ++ [a] := by
        simpa [rewire, Equiv.Perm.mul_apply, hρi, hρj, hij, hij.symm,
          hia, hia.symm, hja, hja.symm, hib, hib.symm, hjb, hjb.symm,
          hab, hab.symm, List.map_map, Function.comp_def, Equiv.swap_apply_def] using hmW.symm
      rw [List.map_append, hmapU, hmapW]
      simp [List.rotate_cons_succ, List.append_assoc]

/-- Turn one dart of a face into a singleton face. -/
def cutFace (φ : Equiv.Perm D) (i : D) : Equiv.Perm D :=
  Equiv.swap i (φ i) * φ

private theorem mul_swap' (f : Equiv.Perm D) (i j : D) :
    f * Equiv.swap i j = Equiv.swap (f i) (f j) * f := by
  ext a
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.apply_eq_iff_eq]
  split_ifs <;> rfl

/-- Reconnecting an edge cuts its two darts out of the face permutation. -/
theorem rewire_face (α ρ : Equiv.Perm D) (i : D) (hα : ∀ a, α (α a) = a) :
    α * rewire ρ i (α i) = cutFace (cutFace (α * ρ) i) (α i) := by
  have hstep (f : Equiv.Perm D) (a b : D) :
      α * (Equiv.swap a b * f) = Equiv.swap (α a) (α b) * (α * f) := by
    rw [← mul_assoc, mul_swap', mul_assoc]
  unfold rewire cutFace
  rw [hstep, hstep]
  simp only [hα, Equiv.Perm.mul_apply]
  have he := congrArg (fun f : Equiv.Perm D => f (ρ (α i)))
    (mul_swap' α (α i) (ρ i))
  simp only [Equiv.Perm.mul_apply, hα] at he
  rw [he]

/-- A nontrivial cut adds exactly one face. -/
theorem card_cutFace [Finite D] (φ : Equiv.Perm D) (i : D) (hi : φ i ≠ i) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (cutFace φ i))) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) + 1 := by
  exact Submission.Lib.PermutationPotentials.CycleSwaps.card_cycles_swap_mul_of_sameCycle
    φ i (φ i) hi.symm (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _))

/-- Both face cuts are nontrivial for a non-loop edge outside a two-dart component. -/
theorem rewire_face_card [Finite D] (α ρ : Equiv.Perm D) (i : D)
    (hα : ∀ a, α (α a) = a) (hi : α i ≠ i)
    (hρi : ρ i ≠ α i) (hρj : ρ (α i) ≠ i)
    (hrest : ρ i ≠ i ∨ ρ (α i) ≠ α i) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * rewire ρ i (α i)))) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) + 2 := by
  have hf : (α * ρ) i ≠ i := by
    intro h
    exact hρi (by simpa [Equiv.Perm.mul_apply, hα] using congrArg α h)
  have hg : (α * ρ) (α i) ≠ α i := by
    intro h
    exact hρj (by simpa [Equiv.Perm.mul_apply, hα] using congrArg α h)
  have hn : cutFace (α * ρ) i (α i) ≠ α i := by
    intro h
    simp only [cutFace, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h
    split_ifs at h with h₁ h₂
    · have hri : ρ i = i := by simpa [Equiv.Perm.mul_apply, hα] using congrArg α h
      have hrj : ρ (α i) = α i := by simpa [hα] using congrArg α h₁
      exact hrest.elim (fun hn => hn hri) (fun hn => hn hrj)
    · exact hi h.symm
    · exact hg h
  rw [rewire_face α ρ i hα, card_cutFace _ _ hn, card_cutFace _ _ hf]

end Submission.Obl.RankRibbonDipoleShortening
