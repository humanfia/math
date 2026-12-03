import Submission.Obl.RankBigonMatching.Ports

namespace Submission.Obl.RankRibbonCyclicExtraction

open Submission.Obl.RankBigonMatching

variable {D : Type*} [DecidableEq D]

/-- The permutation formed from a nodup list has that list as its port cycle. -/
theorem formPerm_portCycle (S : List D) (hn : S.Nodup) (hpos : 0 < S.length) :
    PortCycle S.formPerm S := by
  refine ⟨hn, hpos, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_rotate] at hi
    rw [List.getElem_rotate, List.getElem_map, List.formPerm_apply_getElem S hn i hi]

/-- Rotating a list of dart blocks rotates its exact flattened spelling. -/
theorem rotate_dartBlocks (g : D → List D) (S : List D) {t : ℕ} (ht : t ≤ S.length) :
    (S.rotate t).flatMap (fun a => a :: g a) =
      (S.flatMap (fun a => a :: g a)).rotate
        ((S.take t).flatMap (fun a => a :: g a)).length := by
  rw [List.rotate_eq_drop_append_take ht, List.flatMap_append]
  have he : S.flatMap (fun a => a :: g a) =
      (S.take t).flatMap (fun a => a :: g a) ++
        (S.drop t).flatMap (fun a => a :: g a) := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [he, List.rotate_append_length_eq]

/-- Every marked dart can be made the head of the list and of its expanded blocks
by compatible rotations. -/
theorem rotate_dartBlocks_at (g : D → List D) (S : List D) {a : D} (ha : a ∈ S) :
    ∃ t : ℕ, ∃ R : List D,
      S.rotate t = a :: R ∧
      (S.flatMap (fun a => a :: g a)).rotate
        ((S.take t).flatMap (fun a => a :: g a)).length =
          a :: (g a ++ R.flatMap (fun a => a :: g a)) := by
  obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp ha
  have hh : (S.rotate t).head? = some a := by rw [List.head?_rotate ht, List.getElem?_eq_getElem ht, he]
  cases hs : S.rotate t with
  | nil => simp [hs] at hh
  | cons b R =>
    have hba : b = a := by simpa [hs] using hh
    subst b
    refine ⟨t, R, hs, ?_⟩
    rw [← rotate_dartBlocks g S ht.le, hs]
    rfl

/-- A full-dart cyclic block spelling certifies both the induced next retained
dart and the original orbit spelling of every intervening gap. -/
theorem firstReturn_of_dartBlocks (ρ : Equiv.Perm D) (S : List D) (g : D → List D)
    (hn : S.Nodup)
    (hc : PortCycle ρ (S.flatMap (fun a => a :: g a))) {a : D} (ha : a ∈ S) :
    (ρ ^ ((g a).length + 1)) a = S.formPerm a ∧
      (g a).length < Function.minimalPeriod ρ a ∧
      g a = (List.range (g a).length).map (fun j => (ρ ^ (j + 1)) a) := by
  obtain ⟨t, R, hs, he⟩ := rotate_dartBlocks_at g S ha
  have hcycle : PortCycle ρ (a :: (g a ++ R.flatMap (fun a => a :: g a))) :=
    he ▸ hc.rotate ((S.take t).flatMap (fun a => a :: g a)).length
  have hperiod := hcycle.minimalPeriod_eq_length (by simp : a ∈ a :: _)
  have hlen : (g a).length < (a :: (g a ++ R.flatMap (fun a => a :: g a))).length := by
    simp only [List.length_cons, List.length_append]
    omega
  have hgap : g a = (List.range (g a).length).map (fun j => (ρ ^ (j + 1)) a) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      have hjfull : j + 1 < (a :: (g a ++ R.flatMap (fun a => a :: g a))).length := by
        simp only [List.length_cons, List.length_append]
        omega
      have hp := hcycle.pow_getElem (j + 1) 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.zero_add, Nat.mod_eq_of_lt hjfull] at hp
      simp only [List.getElem_map, List.getElem_range]
      simpa only [List.getElem_cons_succ, List.getElem_append_left hj] using hp.symm
  refine ⟨?_, hperiod ▸ hlen, hgap⟩
  have hform : (a :: R).formPerm = S.formPerm := by
    rw [← hs]
    exact List.formPerm_rotate S hn t
  cases R with
  | nil =>
    rw [← hform, List.formPerm_singleton, Equiv.Perm.one_apply]
    simpa only [List.flatMap_nil, List.append_nil, List.length_cons,
      Nat.add_comm 1] using hcycle.pow_length (by simp : a ∈ a :: _)
  | cons b R =>
    rw [← hform, List.formPerm_apply_head a b R (hs ▸ List.nodup_rotate.mpr hn)]
    have hjfull : (g a).length + 1 <
        (a :: (g a ++ (b :: R).flatMap (fun a => a :: g a))).length := by
      simp only [List.flatMap_cons, List.length_cons, List.length_append]
      omega
    have hp := hcycle.pow_getElem ((g a).length + 1) 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.zero_add, Nat.mod_eq_of_lt hjfull,
      List.getElem_cons_succ] at hp
    simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.flatMap_cons, List.cons_append, List.getElem_cons_zero] using hp

end Submission.Obl.RankRibbonCyclicExtraction
