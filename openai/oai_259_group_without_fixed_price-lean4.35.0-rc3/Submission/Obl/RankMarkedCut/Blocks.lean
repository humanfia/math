import Submission.Obl.RankMarkedCut.Cycles

namespace Submission.Obl.RankMarkedCut

variable {D X Y : Type*}

/-- The spelling of a list of blocks. -/
def blocks (l : D → X) (g : D → List X) (L : List D) : List X :=
  L.flatMap (fun i => [l i] ++ g i)

/-- The interval from the first exterior letter to the last exterior letter,
retaining the original spelling of every internal gap. -/
def core (l : D → X) (g : D → List X) (L : List D) : List X :=
  blocks l g L.dropLast ++ (L.getLast?.toList.map l)

@[simp] theorem blocks_nil (l : D → X) (g : D → List X) : blocks l g [] = [] := rfl

@[simp] theorem blocks_cons (l : D → X) (g : D → List X) (a : D) (L : List D) :
    blocks l g (a :: L) = [l a] ++ g a ++ blocks l g L := by simp [blocks, List.append_assoc]

@[simp] theorem blocks_append (l : D → X) (g : D → List X) (L R : List D) :
    blocks l g (L ++ R) = blocks l g L ++ blocks l g R := by simp [blocks]

@[simp] theorem core_nil (l : D → X) (g : D → List X) : core l g [] = [] := rfl

@[simp] theorem core_singleton (l : D → X) (g : D → List X) (a : D) :
    core l g [a] = [l a] := by simp [core]

@[simp] theorem core_concat (l : D → X) (g : D → List X) (L : List D) (a : D) :
    core l g (L ++ [a]) = blocks l g L ++ [l a] := by
  simp [core, List.getLast?_append]

@[simp] theorem core_cons_cons (l : D → X) (g : D → List X) (a b : D) (L : List D) :
    core l g (a :: b :: L) = [l a] ++ g a ++ core l g (b :: L) := by
  simp [core, List.append_assoc]

/-- A core is a prefix of the block spelling of its ports. -/
theorem core_prefix (l : D → X) (g : D → List X) (L : List D) :
    core l g L <+: blocks l g L := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L, a, rfl⟩
  · simp
  · refine ⟨g a, ?_⟩
    simp [List.concat_eq_append, blocks, List.append_assoc]

/-- Taking the core commutes with any change of letter alphabet. -/
theorem map_core (f : X → Y) (l : D → X) (g : D → List X) (L : List D) :
    (core l g L).map f = core (f ∘ l) (fun a => (g a).map f) L := by
  simp [core, blocks, List.map_flatMap, List.map_map, Function.comp_def]

/-- Both endpoints of a nonempty core are exterior letters of its port list. -/
theorem head_core (l : D → X) (g : D → List X) (L : List D) :
    (core l g L).head? = L.head?.map l := by
  cases L with
  | nil => simp
  | cons a L => cases L <;> simp

theorem last_core (l : D → X) (g : D → List X) (L : List D) :
    (core l g L).getLast? = L.getLast?.map l := by
  rcases List.eq_nil_or_concat L with rfl | ⟨L, a, rfl⟩
  · simp
  · simp only [List.concat_eq_append, core_concat, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.map_some]

/-- Core spells at least one letter per exterior port. -/
theorem length_core (l : D → X) (g : D → List X) (L : List D) :
    L.length ≤ (core l g L).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L => simp only [core_cons_cons, List.length_append, List.length_singleton,
        List.length_cons] at *; omega

/-- The interval associated with a port orbit is a cyclic infix of the entire
spelling. -/
theorem core_orbit_cyclic (l : D → X) (g : D → List X) (L : List D)
    (ρ : Equiv.Perm D) (hs : L.rotate 1 = L.map ρ) {a : D} (ha : a ∈ L)
    {k : ℕ} (hk : k ≤ L.length) :
    ∃ j, core l g (orbit ρ a k) <:+: (blocks l g L).rotate j := by
  obtain ⟨j, hj, hfull⟩ := orbit_eq_rotate L ρ hs ha
  have ht : orbit ρ a k <+: L.rotate j := by
    rw [← hfull]
    apply List.IsPrefix.map
    simpa only [List.take_range, Nat.min_eq_left hk] using
      List.take_prefix k (List.range L.length)
  have hb := (ht.flatMap (fun i => [l i] ++ g i)).isInfix
  have hc := (core_prefix l g (orbit ρ a k)).isInfix.trans hb
  refine ⟨(blocks l g (L.take j)).length, ?_⟩
  have hrot : blocks l g (L.rotate j) =
      (blocks l g L).rotate (blocks l g (L.take j)).length := by
    rw [List.rotate_eq_drop_append_take hj.le, blocks_append]
    have hsplit : blocks l g L = blocks l g (L.take j) ++ blocks l g (L.drop j) := by
      rw [← blocks_append, List.take_append_drop]
    rw [hsplit, List.rotate_append_length_eq]
  rw [← hrot]
  exact hc

/-- Filtering away coefficient gaps recovers exactly the exterior labels. -/
theorem filter_blocks (E : X → Bool) (l : D → X) (g : D → List X)
    (hl : ∀ a, E (l a) = true) (hg : ∀ a, ∀ x ∈ g a, E x = false)
    (L : List D) : (blocks l g L).filter E = L.map l := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hg' : (g a).filter E = [] := List.filter_eq_nil_iff.mpr (by intro x hx; simp [hg a x hx])
    simp [hl, hg', ih, List.filter_append]

end Submission.Obl.RankMarkedCut
