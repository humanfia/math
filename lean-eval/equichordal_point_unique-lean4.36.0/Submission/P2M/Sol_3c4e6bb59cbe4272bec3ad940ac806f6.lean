import Submission.P2M.Context_f6f13fa9aa794422815150ccd7da6640
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
                                                                       

open Geometry.Equichordal Set

private theorem history_ext {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    {x y : AnchoredProjectiveHistory b φ n}
    (hp : anchoredHistoryParameter x = anchoredHistoryParameter y)
    (hh : ∀ i, anchoredHistoryPhase x i = anchoredHistoryPhase y i) : x = y := by
  apply Subtype.ext
  exact Prod.ext hp (Subtype.ext (funext hh))

private theorem append_drop {B : Type*} {b : ℂ} {φ : B → CP2}
    (s : B → B) (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z)))
    (n : ℕ) (x : AnchoredProjectiveHistory b φ (n + 1)) :
    anchoredHistoryDrop (n + 1) (anchoredHistoryAppend s h (n + 1) x) =
      anchoredHistoryAppend s h n (anchoredHistoryDrop n x) := by
  refine history_ext ?_ ?_
  · rfl
  intro i
  induction i using Fin.lastCases with
  | last => simp [anchoredHistoryPhase, anchoredHistoryDrop, anchoredHistoryAppend]
  | cast i =>
      simp only [anchoredHistoryPhase, anchoredHistoryDrop, anchoredHistoryAppend,
        ← Fin.castSucc_succ, Fin.snoc_castSucc]

theorem _root_.P2M_Sol_3c4e6bb59cbe4272bec3ad940ac806f6.solution {B : Type*} (b : ℂ) (φ : B → CP2)
    (s : B → B) (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z))) :
    (∀ n (x : AnchoredProjectiveHistory b φ n),
      anchoredHistoryParameter (anchoredHistoryAppend s h n x) =
        s (anchoredHistoryParameter x) ∧
      ∀ i, anchoredHistoryPhase (anchoredHistoryAppend s h n x) i.castSucc =
        anchoredHistoryPhase x i) ∧
    (∀ z, anchoredHistoryDrop 0 (anchoredHistoryAppend s h 0 (anchoredHistoryZero φ z)) =
      anchoredHistoryZero φ (s z)) ∧
    (∀ n (x : AnchoredProjectiveHistory b φ (n + 1)),
      anchoredHistoryDrop (n + 1) (anchoredHistoryAppend s h (n + 1) x) =
        anchoredHistoryAppend s h n (anchoredHistoryDrop n x)) ∧
    (∀ n (x : AnchoredProjectiveHistory b φ n)
      (y : AnchoredProjectiveHistory b φ (n + 2)),
      anchoredHistoryDrop (n + 1) y = anchoredHistoryAppend s h n x →
      ∃ z : AnchoredProjectiveHistory b φ (n + 1),
        anchoredHistoryDrop n z = x ∧ anchoredHistoryAppend s h (n + 1) z = y) ∧
    (∀ n, range (anchoredHistoryAppend s h n) =
      anchoredHistoryLastEdge n ⁻¹' range (anchoredHistoryAppend s h 0)) := by
  have hphase (n : ℕ) (x : AnchoredProjectiveHistory b φ n) (i : Fin (n + 1)) :
      anchoredHistoryPhase (anchoredHistoryAppend s h n x) i.castSucc =
        anchoredHistoryPhase x i := by
    simp only [anchoredHistoryPhase, anchoredHistoryAppend, Fin.snoc_castSucc]
  refine ⟨fun n x => ⟨rfl, hphase n x⟩, ?_, append_drop s h, ?_, ?_⟩
  · intro z
    refine history_ext ?_ ?_
    · rfl
    intro i
    fin_cases i
    rfl
  · intro n x y hy
    have hr : CartesianProjectiveRelation b (anchoredHistoryPhase y 0)
        (anchoredHistoryPhase x 0) := by
      have he := y.val.2.property 0
      change CartesianProjectiveRelation b (anchoredHistoryPhase y 0)
        (anchoredHistoryPhase (anchoredHistoryDrop (n + 1) y) 0) at he
      rw [hy] at he
      simpa only [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
        hphase] using he
    let z := anchoredHistoryPrepend x (anchoredHistoryPhase y 0) hr
    have hdz : anchoredHistoryDrop n z = x := by
      refine history_ext ?_ ?_
      · rfl
      intro i
      rfl
    refine ⟨z, hdz, ?_⟩
    have he := (append_drop s h n z).trans ((congrArg (anchoredHistoryAppend s h n) hdz).trans hy.symm)
    refine history_ext ?_ ?_
    · exact congrArg (@anchoredHistoryParameter B b φ (n + 1)) he
    intro i
    induction i using Fin.cases with
    | zero => exact hphase (n + 1) z 0
    | succ i => exact congrArg (fun t => anchoredHistoryPhase t i) he
  · intro n
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨anchoredHistoryZero φ (anchoredHistoryParameter x), ?_⟩
      refine history_ext ?_ ?_
      · rfl
      intro i
      fin_cases i
      · simpa [anchoredHistoryPhase, anchoredHistoryLastEdge, anchoredHistoryAppend,
          anchoredHistoryZero, anchoredHistoryParameter] using x.property.symm
      · simp [anchoredHistoryPhase, anchoredHistoryLastEdge, anchoredHistoryAppend,
          anchoredHistoryZero, anchoredHistoryParameter, Fin.snoc]
    · rintro ⟨z, hz⟩
      have hp := congrArg anchoredHistoryParameter hz
      have hlast := congrArg (fun t => anchoredHistoryPhase t 0) hz
      have hz0 : anchoredHistoryPhase z 0 = φ (anchoredHistoryParameter z) := z.property
      let x : AnchoredProjectiveHistory b φ n :=
        ⟨(anchoredHistoryParameter z, ⟨fun i => anchoredHistoryPhase y i.castSucc,
          fun i => y.val.2.property i.castSucc⟩), by
          change anchoredHistoryPhase y (Fin.last n).castSucc = φ (anchoredHistoryParameter z)
          exact hlast.symm.trans hz0⟩
      refine ⟨x, ?_⟩
      refine history_ext ?_ ?_
      · exact hp
      intro i
      induction i using Fin.lastCases with
      | cast i => exact hphase n x i
      | last =>
          simp only [anchoredHistoryPhase, anchoredHistoryAppend, Fin.snoc_last]
          change φ (s (anchoredHistoryParameter z)) = anchoredHistoryPhase y (Fin.last (n + 1))
          change s (anchoredHistoryParameter z) = anchoredHistoryParameter y at hp
          rw [hp]
          exact y.property.symm

