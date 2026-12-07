import Submission.Lib.LeeSaddles

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles

variable {b : KnotBraid}

def firstLevel (b : KnotBraid) : Crossing b :=
  ⟨0, List.length_pos_iff.mpr b.nonempty⟩

def firstStrand (b : KnotBraid) : Fin b.strands :=
  ⟨0, (b.valid _ (List.getElem_mem (n := (firstLevel b).val) (firstLevel b).isLt)).2 |> Nat.zero_lt_of_lt⟩

private def level (b : KnotBraid) (n : ℕ) : Crossing b :=
  ⟨n % b.word.length, Nat.mod_lt _ (firstLevel b).isLt⟩

private def step (g : ℤ) (p : ℕ) : ℕ :=
  if p = g.natAbs then g.natAbs + 1 else if p = g.natAbs + 1 then g.natAbs else p

private theorem transport_word (w : List ℤ) (C : ℕ → ℕ → Bool)
    (h : ∀ (i : Fin w.length) p, C i.val p = C (i.val + 1) (step w[i] p))
    (p : ℕ) : C 0 p = C w.length (endPos w p) := by
  induction w generalizing p C with
  | nil => rfl
  | cons g w ih =>
    exact (h ⟨0, by simp⟩ p).trans
      (ih (fun i => C (i+1)) (fun i => h i.succ) (step g p))

private theorem step_position (j : Crossing b) (i : Fin b.strands) :
    step b.word[j.val] (i.val + 1) =
      (Equiv.swap (leftStrand j) (rightStrand j) i).val + 1 := by
  have hL := leftStrand_succ j
  by_cases hl : i = leftStrand j
  · subst i
    simp [step, hL, rightStrand]
  by_cases hr : i = rightStrand j
  · subst i
    simp [step, rightStrand, hL]
  have hn : i.val + 1 ≠ b.word[j.val].natAbs := fun h => hl (Fin.ext (Nat.add_right_cancel (h.trans hL.symm)))
  have hn' : i.val ≠ b.word[j.val].natAbs := fun h => hr (Fin.ext h)
  simp [step, hn, hn', Equiv.swap_apply_of_ne_of_ne hl hr]

/-- A labeling transported through the actual braid crossings is constant along
the closed braid. Use the one-component hypothesis at the first level. -/
theorem constant_of_transport (f : Node b → Bool)
    (h : ∀ j i, f (j, i) = f (nextCrossing j, Equiv.swap (leftStrand j) (rightStrand j) i)) :
    ∀ p, f p = f (firstLevel b, firstStrand b) := by
  let C (n p : ℕ) := if hp : 1 ≤ p ∧ p ≤ b.strands then
    f (level b n, ⟨p-1, by omega⟩) else false
  have hC (n : ℕ) (i : Fin b.strands) : C n (i.val+1) = f (level b n, i) := by
    simp [C, i.isLt]
  have hlevel (i : Crossing b) : level b i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hstep (j : Crossing b) (p : ℕ) :
      C j.val p = C (j.val + 1) (step b.word[j.val] p) := by
    by_cases hp : 1 ≤ p ∧ p ≤ b.strands
    · let i : Fin b.strands := ⟨p-1, by omega⟩
      have hpos : i.val + 1 = p := by dsimp [i]; omega
      rw [← hpos, step_position, hC, hC, hlevel]
      exact h j i
    · have hv := b.valid _ (List.getElem_mem (n := j.val) j.isLt)
      have h₁ : p ≠ b.word[j.val].natAbs := by omega
      have h₂ : p ≠ b.word[j.val].natAbs + 1 := by omega
      simp [C, step, hp, h₁, h₂]
  have hcycle (p : ℕ) : C 0 p = C 0 (endPos b.word p) := by
    have hc := transport_word b.word C hstep p
    have hl : level b b.word.length = level b 0 := Fin.ext (by simp [level])
    simpa only [C, hl] using hc
  have hfirst (i : Fin b.strands) : C 0 (i.val+1) = C 0 1 := by
    obtain ⟨k, hk⟩ := b.oneComponent (i.val+1) (by omega) i.isLt
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hcycle _).symm.trans ih
  have hall (n : ℕ) (hn : n ≤ b.word.length) :
      ∀ i : Fin b.strands, f (level b n, i) = C 0 1 := by
    induction n with
    | zero => exact fun i => (hC 0 i).symm.trans (hfirst i)
    | succ n ih =>
      intro i
      let j : Crossing b := ⟨n, by omega⟩
      let e := Equiv.swap (leftStrand j) (rightStrand j)
      obtain ⟨i', hi⟩ := e.surjective i
      have hx := h j i'
      change f (j, i') = f (level b (n+1), e i') at hx
      rw [hi] at hx
      exact hx.symm.trans ((hlevel j) ▸ ih (by omega) i')
  rintro ⟨j, i⟩
  rw [← hlevel j, hall _ j.isLt.le]
  simpa only [firstStrand, Nat.zero_add, show level b 0 = firstLevel b from Fin.ext (Nat.zero_mod _)] using hC 0 (firstStrand b)

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
