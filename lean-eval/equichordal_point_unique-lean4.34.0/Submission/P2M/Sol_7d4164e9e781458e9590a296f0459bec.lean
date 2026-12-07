import Submission.P2M.Context_c33af02a828646f2bfdd0ee6c812d3b2
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Mathlib.Tactic
                                                       
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_7d4164e9e781458e9590a296f0459bec.solution :
    (∀ w : List Bool, ∃ n : ℕ, w = fanWordCore w ++ List.replicate n false) ∧
    (∀ (w : List Bool) (n : ℕ),
      fanWordCore (w ++ List.replicate n false) = fanWordCore w) ∧
    (∀ w : List Bool, fanWordCore (fanWordCore w) = fanWordCore w) ∧
    (∀ u v : List Bool, fanWordCore u = fanWordCore v ↔
      ∃ m n : ℕ, u ++ List.replicate m false = v ++ List.replicate n false) := by
  have hsplit (w : List Bool) : ∃ n : ℕ, w = fanWordCore w ++ List.replicate n false := by
    refine ⟨(w.rtakeWhile Bool.not).length, ?_⟩
    have ht : w.rtakeWhile Bool.not = List.replicate (w.rtakeWhile Bool.not).length false := by
      apply List.eq_replicate_length.mpr
      intro s hs
      have h := List.mem_rtakeWhile_imp hs
      cases s <;> simp_all
    rw [← ht]
    exact (List.rdropWhile_append_rtakeWhile (p := Bool.not) (l := w)).symm
  have happend (w : List Bool) (n : ℕ) :
      fanWordCore (w ++ List.replicate n false) = fanWordCore w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 = n + 1 from rfl, List.replicate_add, ← List.append_assoc]
      simpa only [List.replicate_one, fanWordCore,
        List.rdropWhile_concat_pos _ _ _ (by decide : Bool.not false = true)] using ih
  refine ⟨hsplit, happend, List.rdropWhile_idempotent Bool.not, ?_⟩
  intro u v
  constructor
  · intro h
    obtain ⟨m, hm⟩ := hsplit u
    obtain ⟨n, hn⟩ := hsplit v
    refine ⟨n, m, ?_⟩
    rw [hm, hn, h, List.append_assoc, List.append_assoc,
      ← List.replicate_add, ← List.replicate_add, Nat.add_comm m n]
  · rintro ⟨m, n, heq⟩
    have h := congrArg fanWordCore heq
    simpa only [happend] using h

