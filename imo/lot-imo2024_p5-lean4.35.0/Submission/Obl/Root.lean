import ChallengeDeps
import Submission.Helpers
import Submission.Obl.no_two_attempts
import Submission.Obl.two_attempts_of_interior
import Submission.Obl.two_attempts_of_left_edge
import Submission.Obl.two_attempts_of_right_edge

set_option maxRecDepth 6000

open Imo2024P5
open Classical
variable {N : ℕ}

namespace Submission

/-! ### Monotonicity of winning within a given number of attempts -/

lemma winsIn_succ {s : Strategy 2022} {m : MonsterData 2022} {k : ℕ}
    (h : s.WinsIn m k) : s.WinsIn m (k + 1) := by
  unfold Strategy.WinsIn at *
  simp only [Strategy.play]
  rw [Fin.range_snoc]
  exact Or.inr h

lemma winsIn_mono {s : Strategy 2022} {m : MonsterData 2022} {k l : ℕ}
    (hkl : k ≤ l) (h : s.WinsIn m k) : s.WinsIn m l := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact winsIn_succ ih

lemma forcesWinIn_mono {s : Strategy 2022} {k l : ℕ} (hkl : k ≤ l)
    (h : s.ForcesWinIn k) : s.ForcesWinIn l :=
  fun m => winsIn_mono hkl (h m)

/-! ### The first-attempt path: a sweep of row 1 -/

/-- The interior row `1`. -/
private def rowOne : InteriorRow 2022 := ⟨(1 : Fin 2024), by decide⟩

private def sweepRow0 : List (Cell 2022) := [((0 : Fin 2024), (0 : Fin 2023))]

private def sweepRow1 : List (Cell 2022) :=
  (List.finRange 2023).map (fun c : Fin 2023 => ((1 : Fin 2024), c))

private def sweepDescent : List (Cell 2022) :=
  (List.finRange 2022).map (fun r : Fin 2022 =>
    ((⟨r.val + 2, by omega⟩ : Fin 2024), (Fin.last 2022)))

private def sweepCells : List (Cell 2022) := sweepRow0 ++ sweepRow1 ++ sweepDescent

private lemma sweepRow1_chain : sweepRow1.IsChain Adjacent := by
  unfold sweepRow1
  rw [← List.ofFn_eq_map]
  rw [List.isChain_ofFn]
  intro i hi
  simp [Adjacent, Nat.dist]

private lemma sweepDescent_chain : sweepDescent.IsChain Adjacent := by
  unfold sweepDescent
  rw [← List.ofFn_eq_map]
  rw [List.isChain_ofFn]
  intro i hi
  simp [Adjacent, Nat.dist]

private lemma sweepRow0_chain : sweepRow0.IsChain Adjacent := by
  unfold sweepRow0
  exact List.isChain_singleton _

private lemma sweepRow1_head : sweepRow1.head? = some ((1 : Fin 2024), (0 : Fin 2023)) := by
  unfold sweepRow1
  rw [← List.ofFn_eq_map, List.ofFn_succ]
  rw [List.head?_cons]

private lemma sweepRow1_last : sweepRow1.getLast? = some ((1 : Fin 2024), (Fin.last 2022)) := by
  unfold sweepRow1
  rw [← List.ofFn_eq_map, List.ofFn_succ']
  rw [List.concat_eq_append, List.getLast?_concat]

private lemma sweepDescent_head : sweepDescent.head? = some ((⟨2, by omega⟩ : Fin 2024), (Fin.last 2022)) := by
  unfold sweepDescent
  rw [← List.ofFn_eq_map, List.ofFn_succ]
  rw [List.head?_cons]
  congr 2

private lemma sweepDescent_last : sweepDescent.getLast? = some ((⟨2023, by omega⟩ : Fin 2024), (Fin.last 2022)) := by
  unfold sweepDescent
  rw [← List.ofFn_eq_map, List.ofFn_succ']
  rw [List.concat_eq_append, List.getLast?_concat]
  rfl

private lemma sweepCells_chain : sweepCells.IsChain Adjacent := by
  unfold sweepCells
  rw [List.isChain_append]
  constructor
  · rw [List.isChain_append]
    refine ⟨sweepRow0_chain, sweepRow1_chain, ?_⟩
    intro x hx y hy
    rw [sweepRow0, List.getLast?_singleton] at hx
    rw [sweepRow1_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    simp [Adjacent, Nat.dist]
  · refine ⟨sweepDescent_chain, ?_⟩
    intro x hx y hy
    rw [List.getLast?_append, sweepRow1_last] at hx
    simp only [Option.or, Option.mem_def, Option.some.injEq] at hx
    rw [sweepDescent_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    simp [Adjacent, Nat.dist]

private lemma sweepCells_head : sweepCells.head? = some ((0 : Fin 2024), (0 : Fin 2023)) := by
  unfold sweepCells
  rw [List.head?_append, List.head?_append]
  rw [sweepRow0, List.head?_singleton]
  rfl

private lemma sweepCells_last : sweepCells.getLast? = some ((⟨2023, by omega⟩ : Fin 2024), (Fin.last 2022)) := by
  unfold sweepCells
  rw [List.getLast?_append, List.getLast?_append, sweepRow1_last, sweepDescent_last]
  rfl

private lemma sweepCells_ne : sweepCells ≠ [] := by
  unfold sweepCells sweepRow0
  simp

private def sweepPath : Path 2022 :=
  Imo2024P5.Path.mk sweepCells sweepCells_ne
    (by
      have h := List.head?_eq_some_head (l := sweepCells) sweepCells_ne
      rw [sweepCells_head] at h
      injection h with h'
      exact (congrArg Prod.fst h').symm)
    (by
      have h := List.getLast?_eq_some_getLast (l := sweepCells) sweepCells_ne
      rw [sweepCells_last] at h
      injection h with h'
      exact (congrArg Prod.fst h').symm)
    sweepCells_chain

/-! ### The first monster on the sweep path -/

private lemma mem_monsterCells_iff (m : MonsterData 2022) (r : Fin 2024) (c : Fin 2023) :
    (((r, c)) : Cell 2022) ∈ m.monsterCells ↔
      ∃ x : InteriorRow 2022, (x : Fin 2024) = r ∧ m x = c := by
  unfold MonsterData.monsterCells
  rw [Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨x, by rw [h1, h2]⟩

private lemma zero_row_not_mem (m : MonsterData 2022) (c : Fin 2023) :
    (((0 : Fin 2024), c) : Cell 2022) ∉ m.monsterCells := by
  rw [mem_monsterCells_iff]
  rintro ⟨x, hx, -⟩
  have h1 : (1 : Fin 2024) ≤ (x : Fin 2024) := x.2.1
  rw [hx] at h1
  exact absurd h1 (by decide)

private lemma rowOne_mem_iff (m : MonsterData 2022) (c : Fin 2023) :
    (((1 : Fin 2024), c) : Cell 2022) ∈ m.monsterCells ↔ c = m rowOne := by
  rw [mem_monsterCells_iff]
  constructor
  · rintro ⟨x, hx, hm⟩
    have hx' : x = rowOne := by
      apply Subtype.ext
      simpa [rowOne] using hx
    subst hx'
    exact hm.symm
  · intro hc
    exact ⟨rowOne, rfl, hc.symm⟩

private lemma pred_rowOne (m : MonsterData 2022) (c : Fin 2023) :
    (((((1 : Fin 2024), c)) : Cell 2022) ∈ m.monsterCells : Bool) = decide (c = m rowOne) := by
  by_cases h : c = m rowOne
  · simp [rowOne_mem_iff, h]
  · simp [rowOne_mem_iff, h]

private lemma finRange_find_eq : ∀ (n : ℕ) (c : Fin n),
    (List.finRange n).find? (fun x => decide (x = c)) = some c
  | 0, c => Fin.elim0 c
  | n + 1, c => by
      rw [List.finRange_succ]
      cases c using Fin.cases with
      | zero => rfl
      | succ c' =>
          rw [List.find?_cons]
          have h0 : ¬ ((0 : Fin (n + 1)) = Fin.succ c') := fun h => by
            have hv := congrArg Fin.val h
            simp at hv
          rw [decide_eq_false h0]
          rw [List.find?_map]
          change Option.map (fun x : Fin n => Fin.succ x)
            (List.find? (fun x : Fin n => decide (Fin.succ x = Fin.succ c'))
              (List.finRange n)) = some (Fin.succ c')
          have h : (fun x : Fin n => decide (Fin.succ x = Fin.succ c')) = (fun x => decide (x = c')) := by
            funext x
            by_cases hx : x = c'
            · subst hx; rfl
            · rw [decide_eq_false hx, decide_eq_false]
              intro hc
              exact hx (Fin.succ_inj.mp hc)
          rw [h, finRange_find_eq n c']
          rfl

private lemma sweepRow1_find (m : MonsterData 2022) :
    sweepRow1.find? (fun x => (x ∈ m.monsterCells : Bool)) =
      some (((1 : Fin 2024), m rowOne) : Cell 2022) := by
  unfold sweepRow1
  rw [List.find?_map]
  change Option.map (fun c : Fin 2023 => ((1 : Fin 2024), c))
      (List.find? (fun c : Fin 2023 =>
        ((fun x : Cell 2022 => (x ∈ m.monsterCells : Bool)) ((1 : Fin 2024), c)))
        (List.finRange 2023)) = some (((1 : Fin 2024), m rowOne) : Cell 2022)
  have h : (fun c : Fin 2023 =>
        ((fun x : Cell 2022 => (x ∈ m.monsterCells : Bool)) ((1 : Fin 2024), c)))
      = (fun c => decide (c = m rowOne)) := by
    funext c
    exact pred_rowOne m c
  rw [h, finRange_find_eq]
  rfl

private lemma sweepRow0_find (m : MonsterData 2022) :
    sweepRow0.find? (fun x => (x ∈ m.monsterCells : Bool)) = none := by
  unfold sweepRow0
  rw [List.find?_cons]
  have h : (((((0 : Fin 2024), (0 : Fin 2023))) : Cell 2022) ∈ m.monsterCells : Bool) = false := by
    simp [zero_row_not_mem m (0 : Fin 2023)]
  rw [h]
  rfl

private lemma sweep_firstMonster (m : MonsterData 2022) :
    Path.firstMonster sweepPath m = some (((1 : Fin 2024), m rowOne) : Cell 2022) := by
  show sweepCells.find? (fun x => (x ∈ m.monsterCells : Bool)) = _
  unfold sweepCells
  rw [List.find?_append, List.find?_append, sweepRow0_find, sweepRow1_find]
  rfl

/-! ### Equation lemmas for `Strategy.play` -/

lemma play_succ_castSucc (s : Strategy 2022) (m : MonsterData 2022) (k : ℕ) (i : Fin k) :
    Strategy.play s m (k + 1) i.castSucc = Strategy.play s m k i := by
  simp only [Strategy.play, Fin.snoc_castSucc]

lemma play_succ_last (s : Strategy 2022) (m : MonsterData 2022) (k : ℕ) :
    Strategy.play s m (k + 1) (Fin.last k) = (s (Strategy.play s m k)).firstMonster m := by
  simp only [Strategy.play, Fin.snoc_last]

/-! ### Selecting the two-attempt continuation -/

private noncomputable def pick (c1 : Fin 2023) : Strategy 2022 :=
  if h0 : c1 = 0 then two_attempts_of_left_edge.choose
  else if hN : c1 = 2022 then two_attempts_of_right_edge.choose
  else (two_attempts_of_interior c1 h0 hN).choose

private lemma pick_spec {c1 : Fin 2023} {m : MonsterData 2022}
    (hm : (((1 : Fin 2024), c1) : Cell 2022) ∈ m.monsterCells) :
    (pick c1).WinsIn m 2 := by
  unfold pick
  split_ifs with h0 hN
  · rw [h0] at hm
    exact two_attempts_of_left_edge.choose_spec m hm
  · rw [hN] at hm
    exact two_attempts_of_right_edge.choose_spec m hm
  · exact (two_attempts_of_interior c1 h0 hN).choose_spec m hm

/-! ### The full three-attempt strategy -/

private noncomputable def fullStrategy : Strategy 2022 :=
  fun k =>
    match k with
    | 0 => fun _ => sweepPath
    | 1 => fun h =>
        match h 0 with
        | some x => if x.1 = 1 then (pick x.2) Fin.elim0 else sweepPath
        | none => sweepPath
    | 2 => fun h =>
        match h 0 with
        | some x => if x.1 = 1 then (pick x.2) (fun _ : Fin 1 => h 1) else sweepPath
        | none => sweepPath
    | _ => fun _ => sweepPath

theorem imo2024_p5 : IsLeast {k | ∃ s : Strategy 2022, s.ForcesWinIn k} answer := by
  constructor
  · change ∃ s : Strategy 2022, s.ForcesWinIn 3
    refine ⟨fullStrategy, ?_⟩
    intro m
    set c : Fin 2023 := m rowOne with hc
    have hfirst : Path.firstMonster sweepPath m = some (((1 : Fin 2024), c) : Cell 2022) := by
      rw [sweep_firstMonster]
    have hplay1 : Strategy.play fullStrategy m 1 (0 : Fin 1) =
        some (((1 : Fin 2024), c) : Cell 2022) := by
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, play_succ_last]
      rw [show fullStrategy (Strategy.play fullStrategy m 0) = sweepPath from rfl, hfirst]
    have hbase : (pick c) Fin.elim0 = (pick c) (Strategy.play (pick c) m 0) := rfl
    have hplay2_0 : Strategy.play fullStrategy m 2 (0 : Fin 2) =
        some (((1 : Fin 2024), c) : Cell 2022) := by
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, play_succ_castSucc]
      exact hplay1
    have hfs1 : fullStrategy (Strategy.play fullStrategy m 1) = (pick c) Fin.elim0 := by
      show (match (Strategy.play fullStrategy m 1) 0 with
            | some x => if x.1 = 1 then (pick x.2) Fin.elim0 else sweepPath
            | none => sweepPath) = (pick c) Fin.elim0
      rw [hplay1]
      simp
    have hplay2_1 : Strategy.play fullStrategy m 2 (1 : Fin 2) =
        ((pick c) Fin.elim0).firstMonster m := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, play_succ_last, hfs1]
    have hfs2 : fullStrategy (Strategy.play fullStrategy m 2) =
        (pick c) (fun _ : Fin 1 => Strategy.play fullStrategy m 2 (1 : Fin 2)) := by
      show (match (Strategy.play fullStrategy m 2) 0 with
            | some x => if x.1 = 1 then
                (pick x.2) (fun _ : Fin 1 => (Strategy.play fullStrategy m 2) 1) else sweepPath
            | none => sweepPath) =
          (pick c) (fun _ : Fin 1 => (Strategy.play fullStrategy m 2) 1)
      rw [hplay2_0]
      simp
    have hplay3_2 : Strategy.play fullStrategy m 3 (2 : Fin 3) =
        ((pick c) (fun _ : Fin 1 => (Strategy.play fullStrategy m 2) (1 : Fin 2))).firstMonster m := by
      rw [show (2 : Fin 3) = Fin.last 2 from rfl, play_succ_last, hfs2]
    have hmem : (((1 : Fin 2024), c) : Cell 2022) ∈ m.monsterCells := by
      rw [hc]
      exact (rowOne_mem_iff m (m rowOne)).mpr rfl
    have hchild : (pick c).WinsIn m 2 := pick_spec hmem
    obtain ⟨i, hi⟩ := hchild
    fin_cases i
    · have h0eq : (pick c).play m 2 (0 : Fin 2) = ((pick c) Fin.elim0).firstMonster m := by
        rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, play_succ_castSucc]
        rw [show (0 : Fin 1) = Fin.last 0 from rfl, play_succ_last]
        rfl
      have h2 : Strategy.play fullStrategy m 2 (1 : Fin 2) = none := by
        rw [hplay2_1]
        simp only [Fin.mk_zero] at hi
        rw [h0eq] at hi
        exact hi
      exact winsIn_mono (by omega : 2 ≤ 3) ⟨1, h2⟩
    · have hpath : (pick c) (fun _ : Fin 1 => (Strategy.play fullStrategy m 2) (1 : Fin 2)) =
          (pick c) (Strategy.play (pick c) m 1) := by
        congr 1
        funext j
        fin_cases j
        simp only [Fin.mk_zero]
        have hR : (pick c).play m 1 (0 : Fin 1) = ((pick c) Fin.elim0).firstMonster m := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, play_succ_last]
          rfl
        rw [hR, hplay2_1]
      have h3 : Strategy.play fullStrategy m 3 (2 : Fin 3) = none := by
        rw [hplay3_2, hpath, ← play_succ_last (pick c) m 1]
        simpa using hi
      exact ⟨2, h3⟩
  · intro k hk
    change 3 ≤ k
    obtain ⟨s, hs⟩ := hk
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    obtain ⟨m, hm⟩ := no_two_attempts s
    exact hm (winsIn_mono hk2 (hs m))

end Submission
