import Submission.Obl.RankMarkedCut.Blocks
import Submission.Obl.RankMinimalGraph.Core

/-! Reading a cyclic port decomposition in the reverse orientation. -/

namespace Submission.Obl.RankMarkedCut

open Submission.Obl.RankMinimalGraph (inverseWord wordValue)

variable {D : Type*} {α : Type}

/-- Reversing the cyclic order replaces the successor by its inverse. -/
theorem reverse_successor (L : List D) (ρ : Equiv.Perm D)
    (hs : L.rotate 1 = L.map ρ) :
    L.reverse.rotate 1 = L.reverse.map (fun i => ρ⁻¹ i) := by
  have hi : (L.map (fun i => ρ⁻¹ i)).rotate 1 = L := by
    rw [← List.map_rotate, hs, List.map_map]
    simp
  rw [List.rotate_eq_iff] at hi
  rw [List.rotate_reverse, ← hi, ← List.map_reverse]

/-- Replacing every cyclic port by a fixed spelling preserves cyclic rotation. -/
theorem flatMap_isRotated {E : Type*} (f : D → List E) {L K : List D}
    (h : List.IsRotated L K) : List.IsRotated (L.flatMap f) (K.flatMap f) := by
  obtain ⟨j, rfl⟩ := h
  let m := j % L.length
  have hL : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
  have hrot : L.rotate j = L.drop m ++ L.take m := List.rotate_eq_drop_append_take_mod
  refine ⟨(L.take m |>.flatMap f).length, ?_⟩
  calc
    (L.flatMap f).rotate (L.take m |>.flatMap f).length =
        ((L.take m).flatMap f ++ (L.drop m).flatMap f).rotate
          (L.take m |>.flatMap f).length := by
            congr 1
            rw [← List.flatMap_append, ← hL]
    _ = (L.drop m).flatMap f ++ (L.take m).flatMap f := List.rotate_append_length_eq _ _
    _ = (L.rotate j).flatMap f := by rw [hrot, List.flatMap_append]

private def weave {E : Type*} (F G : List (List E)) : List E :=
  (List.zipWith (fun f g => f ++ g) F G).flatten

private theorem weave_map {E : Type*} (f g : D → List E) (L : List D) :
    weave (L.map f) (L.map g) = L.flatMap (fun i => f i ++ g i) := by
  induction L with
  | nil => rfl
  | cons i L ih => simpa [weave] using congrArg (fun T => (f i ++ g i) ++ T) ih

private theorem weave_shift {E : Type*} (F G : List (List E)) (g h : List E)
    (hlen : F.length = G.length + 1) :
    g ++ weave F (G ++ [h]) = weave (g :: G) F ++ h := by
  induction G generalizing F g h with
  | nil =>
    cases F with
    | nil => simp at hlen
    | cons f F =>
      have hF : F = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst F
      simp [weave, List.append_assoc]
  | cons g' G ih =>
    cases F with
    | nil => simp at hlen
    | cons f F =>
      have hlen' : F.length = G.length + 1 := by simpa using hlen
      have hh := ih F g' h hlen'
      simp only [weave, List.zipWith_cons_cons, List.flatten_cons,
        List.cons_append] at hh ⊢
      simpa only [List.append_assoc] using congrArg (fun T => g ++ f ++ T) hh

/-- Moving the first coefficient gap across the seam moves each other gap
    to the preceding exterior port. -/
theorem interleave_shift {E : Type*} (f g : D → List E) (L : List D)
    (τ : Equiv.Perm D) (hs : L.rotate 1 = L.map τ) :
    List.IsRotated (L.flatMap (fun i => g i ++ f i))
      (L.flatMap (fun i => f i ++ g (τ i))) := by
  cases L with
  | nil => exact List.IsRotated.refl _
  | cons a L =>
    have hm : (a :: L).map (fun i => g (τ i)) = (L ++ [a]).map g := by
      change (a :: L).map (g ∘ τ) = (L ++ [a]).map g
      rw [← List.map_map, ← hs, List.rotate_cons_succ]
      simp
    have hm' : L.map g ++ [g a] = (a :: L).map (fun i => g (τ i)) := by
      simpa only [List.map_append, List.map_singleton] using hm.symm
    have hw := weave_shift ((a :: L).map f) (L.map g) (g a) (g a) (by simp)
    rw [hm'] at hw
    change g a ++ weave ((a :: L).map f) ((a :: L).map (fun i => g (τ i))) =
      weave ((a :: L).map g) ((a :: L).map f) ++ g a at hw
    rw [weave_map, weave_map] at hw
    have he : (a :: L).flatMap (fun i => f i ++ g (τ i)) =
        f a ++ L.flatMap (fun i => g i ++ f i) ++ g a := by
      apply List.append_cancel_left (as := g a)
      simpa only [List.flatMap_cons, List.append_assoc] using hw
    rw [he]
    refine ⟨(g a).length, ?_⟩
    simpa only [List.flatMap_cons, List.append_assoc] using
      List.rotate_append_length_eq (g a) (f a ++ L.flatMap (fun i => g i ++ f i))

/-- The inverse word has a cyclic port spelling with flipped letters and
    inverses of the gaps on the preceding ports. -/
theorem inverse_blocks_isRotated (l : D → α × Bool) (g : D → List (α × Bool))
    (L : List D) (ρ : Equiv.Perm D) (hs : L.rotate 1 = L.map ρ) :
    List.IsRotated (inverseWord (blocks l g L))
      (blocks (fun i => ((l i).1, !(l i).2))
        (fun i => inverseWord (g (ρ⁻¹ i))) L.reverse) := by
  have hi : inverseWord (blocks l g L) =
      L.reverse.flatMap (fun i => inverseWord (g i) ++ [((l i).1, !(l i).2)]) := by
    simp [inverseWord, blocks, List.reverse_flatMap, List.map_flatMap,
      List.map_append, Function.comp_def]
  rw [hi]
  exact interleave_shift (fun i => [((l i).1, !(l i).2)])
    (fun i => inverseWord (g i)) L.reverse ρ⁻¹ (reverse_successor L ρ hs)

/-- A backward inner core is an original-spelling cyclic interval of the
    inverse boundary word. -/
theorem inverse_core_cyclic (l : D → α × Bool) (g : D → List (α × Bool))
    (L : List D) (ρ : Equiv.Perm D) (hs : L.rotate 1 = L.map ρ)
    {b : D} (hb : b ∈ L) {k : ℕ} (hk : k ≤ L.length) :
    ∃ j, core (fun i => ((l i).1, !(l i).2))
      (fun i => inverseWord (g (ρ⁻¹ i))) (orbit ρ⁻¹ b k) <:+:
        (inverseWord (blocks l g L)).rotate j := by
  obtain ⟨t, ht⟩ := inverse_blocks_isRotated l g L ρ hs
  obtain ⟨j, hj⟩ := core_orbit_cyclic
    (fun i => ((l i).1, !(l i).2)) (fun i => inverseWord (g (ρ⁻¹ i)))
    L.reverse ρ⁻¹ (reverse_successor L ρ hs) (List.mem_reverse.mpr hb)
    (by simpa using hk)
  refine ⟨t + j, ?_⟩
  simpa only [← ht, List.rotate_rotate] using hj

end Submission.Obl.RankMarkedCut
