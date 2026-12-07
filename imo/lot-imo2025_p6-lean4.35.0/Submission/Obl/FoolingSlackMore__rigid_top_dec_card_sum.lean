import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_card_sum`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card_sum`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMore__rigid_top_dec_card_sum/`
belong to this obligation.
-/

theorem Submission.FoolingSlackMore.rigid_top_dec_card_sum : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (u v : ℕ) (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → (∀ z : Imo2025P6.Point n, (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) → z ∉ all_black) → (∀ z : Imo2025P6.Point n, (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → z ∉ all_black) → (∀ (r c : Fin n), r.val + 1 = u → c.val + 1 = v → (r, c) ∉ all_black) → (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))))).card = n - 2 → (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card = n - 2 → 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ z ∈ S0, z ∉ all_black) ∧ S0.card + (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∧ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card = 2 * n - 3 := by
  intro n _ hn2 all_black u v S0 hS0 hVw hHw hCw hVcard hHcard hu1 hun hv1 hvn
  classical
  -- The three parts of the star: the centre `C`, the vertical flags `V` and the
  -- horizontal flags `H`.
  let Vf : Imo2025P6.Point n → Prop := fun z =>
    ∃ x ∈ all_black, x.2 = z.2 ∧
      ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))
  let Hf : Imo2025P6.Point n → Prop := fun z =>
    ∃ x ∈ all_black, x.1 = z.1 ∧
      ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))
  let Cf : Imo2025P6.Point n → Prop := fun z => z.1.val + 1 = u ∧ z.2.val + 1 = v
  let V : Finset (Imo2025P6.Point n) := Finset.univ.filter Vf
  let H : Finset (Imo2025P6.Point n) := Finset.univ.filter Hf
  let C : Finset (Imo2025P6.Point n) := Finset.univ.filter Cf
  have hmemV : ∀ z : Imo2025P6.Point n, z ∈ V ↔ Vf z := by intro z; simp [V]
  have hmemH : ∀ z : Imo2025P6.Point n, z ∈ H ↔ Hf z := by intro z; simp [H]
  have hmemC : ∀ z : Imo2025P6.Point n, z ∈ C ↔ Cf z := by intro z; simp [C]
  have hVcard' : V.card = n - 2 := hVcard
  have hHcard' : H.card = n - 2 := hHcard
  -- the centre cell
  let r0 : Fin n := ⟨u - 1, by omega⟩
  let c0c : Fin n := ⟨v - 1, by omega⟩
  let c0 : Imo2025P6.Point n := (r0, c0c)
  have hc0fst : c0.1.val = u - 1 := rfl
  have hc0snd : c0.2.val = v - 1 := rfl
  -- `C` is exactly the singleton of the centre
  have hCeq : C = {c0} := by
    ext z
    rw [hmemC z, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hz1 : z.1 = c0.1 := by
        apply Fin.ext
        rw [hc0fst]
        omega
      have hz2 : z.2 = c0.2 := by
        apply Fin.ext
        rw [hc0snd]
        omega
      exact Prod.ext hz1 hz2
    · rintro rfl
      exact ⟨by rw [hc0fst]; omega, by rw [hc0snd]; omega⟩
  have hCcard : C.card = 1 := by rw [hCeq]; simp
  -- `S0` is the union of the three parts
  have hS0eq : S0 = C ∪ (V ∪ H) := by
    ext z
    rw [hS0 z]
    simp only [Cf, Vf, Hf, hmemC z, hmemV z, hmemH z, Finset.mem_union]
  -- the centre is not a flag, so `C` is disjoint from `V ∪ H`
  have hdisj : Disjoint C (V ∪ H) := by
    rw [Finset.disjoint_left]
    intro z hzC hzVH
    rw [hmemC z] at hzC
    simp only [Vf, Hf, hmemV z, hmemH z, Finset.mem_union] at hzVH
    obtain ⟨hzu, hzv⟩ := hzC
    rcases hzVH with hV | hH
    · obtain ⟨x, hxmem, hxcol, hcase⟩ := hV
      rcases hcase with ⟨hxlt, hxeq⟩ | ⟨hxge, hxeq⟩ <;> omega
    · obtain ⟨x, hxmem, hxrow, hcase⟩ := hH
      rcases hcase with ⟨hxlt, hxeq⟩ | ⟨hxge, hxeq⟩ <;> omega
  -- every cell of the star is white
  have hwhite : ∀ z ∈ S0, z ∉ all_black := by
    intro z hz
    rw [hS0 z] at hz
    rcases hz with ⟨h1, h2⟩ | hV | hH
    · exact hCw z.1 z.2 h1 h2
    · exact hVw z hV
    · exact hHw z hH
  -- the flags that are both vertical and horizontal
  have hinter : (Finset.univ.filter (fun z : Imo2025P6.Point n => Vf z ∧ Hf z)) = V ∩ H := by
    ext z
    simp only [V, H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  -- cardinality: `|S0| + |V ∩ H| = |C| + |V ∪ H| + |V ∩ H| = 1 + |V| + |H| = 2n - 3`
  have hcard : S0.card + (Finset.univ.filter (fun z : Imo2025P6.Point n => Vf z ∧ Hf z)).card = 2 * n - 3 := by
    rw [hinter, hS0eq, Finset.card_union_of_disjoint hdisj, hCcard]
    have hunion := Finset.card_union_add_card_inter V H
    omega
  exact ⟨hwhite, hcard⟩
