import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
import Submission.Obl.FoolingSlackMeet__slots
import Submission.Obl.FoolingSlackMeet__coverBelow

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option autoImplicit false

/-!
# Cover of the upper conflict graph, by reflection

The upper conflict graph of the board `B` at the cross cell `(rstar, cstar)` is the lower
conflict graph of the row-reflected board `B' = {(n-1-r, c) : (r,c) ∈ B}` at the cross cell
`(n-1-rstar, cstar)`, with the roles of the increasing and the decreasing chain exchanged.
The lower cover `Submission.FoolingSlackMeet.coverBelow` applied to the reflected board,
mapped back, gives the upper cover.
-/

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6
open Submission.Lib.FoolingSlots
open Submission.Lib.Fooling (BetweenBox)

variable {n : ℕ} [NeZero n]

/-- The row reflection `r ↦ n - 1 - r`. -/
def rho (r : Fin n) : Fin n := ⟨n - 1 - r.val, by omega⟩

@[simp] theorem rho_val (r : Fin n) : (rho r).val = n - 1 - r.val := rfl

theorem rho_rho (r : Fin n) : rho (rho r) = r := by
  apply Fin.ext
  simp only [rho_val]
  have := r.isLt
  omega

theorem rho_injective : Function.Injective (rho : Fin n → Fin n) := by
  intro a b h
  have h1 : (rho a).val = (rho b).val := congrArg Fin.val h
  simp only [rho_val] at h1
  exact Fin.ext (by omega)

theorem rho_lt_iff {a b : Fin n} : rho a < rho b ↔ b < a := by
  simp only [Fin.lt_def, rho_val]
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- The row reflection of a point. -/
def rhoP (z : Point n) : Point n := (rho z.1, z.2)

theorem rhoP_injective : Function.Injective (rhoP : Point n → Point n) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  have hval : a.1.val = b.1.val := by
    have h3 : (rho a.1).val = (rho b.1).val := congrArg Fin.val h1
    simp only [rho_val] at h3
    omega
  exact Prod.ext (Fin.ext hval) h2

theorem rhoP_rhoP (z : Point n) : rhoP (rhoP z) = z := by
  simp [rhoP, rho_rho]

/-- Reflection preserves the closed bounding box relation. -/
theorem betweenBox_rhoP {z z' b : Point n}
    (h : BetweenBox z z' b) :
    BetweenBox (rhoP z) (rhoP z') (rhoP b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show min (rho z.1).val (rho z'.1).val ≤ (rho b.1).val
    simp only [rho_val]
    omega
  · show (rho b.1).val ≤ max (rho z.1).val (rho z'.1).val
    simp only [rho_val]
    omega
  · simpa [rhoP] using h3
  · simpa [rhoP] using h4

theorem betweenBox_rhoP_iff {z z' b : Point n} :
    BetweenBox (rhoP z) (rhoP z') (rhoP b) ↔ BetweenBox z z' b := by
  constructor
  · intro h
    have := betweenBox_rhoP h
    simpa [rhoP_rhoP] using this
  · exact betweenBox_rhoP

section Cover

open Submission.Obl.FoolingSlackMeet__slots (CrossAbove CrossBelow OwnAbove OwnBelow OwnRel Slot NearLeft NearRight)
open Submission.Obl.FoolingSlackMeet__coverBelow (dStat dLow dHigh lowRows highRows mem_dStat mem_dLow mem_dHigh)

/-- The upper duplicate filter of `Submission.FoolingSlackMeet.slots`. -/
def dAbove (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n =>
    r.val < rstar.val ∧
      (((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨
       ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))

/-- `rho` reindexes the rows: the lower duplicate filter of the reflected board at `rho r`
is the upper duplicate filter of the original board at `r`. -/
theorem dAbove_card_eq (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (dAbove σ rstar cstar).card =
      (dStat (fun r => σ (rho r)) (rho rstar) cstar).card := by
  classical
  have hpred : ∀ r : Fin n,
      ((rho rstar).val < (rho r).val ∧
        (((∃ s : Fin n, s.val + 1 = (rho r).val ∧
            (σ (rho s)).val + 1 = (σ (rho (rho r))).val ∧
            (σ (rho (rho r))).val < cstar.val)) ∨
         ((∃ s : Fin n, s.val + 1 = (rho r).val ∧
            (σ (rho (rho r))).val + 1 = (σ (rho s)).val ∧
            cstar.val < (σ (rho (rho r))).val)))) ↔
      (r.val < rstar.val ∧
        (((∃ s : Fin n, s.val = r.val + 1 ∧ (σ s).val + 1 = (σ r).val ∧ (σ r).val < cstar.val)) ∨
         ((∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))) := by
    intro r
    have hlt : (rho rstar).val < (rho r).val ↔ r.val < rstar.val := by
      simp only [rho_val]; omega
    have hA : ∀ s : Fin n, ((rho s).val = r.val + 1 ↔ s.val + 1 = (rho r).val) := by
      intro s; simp only [rho_val]; constructor <;> intro h <;> omega
    have hB : ∀ s : Fin n, ((rho s).val + 1 = (rho r).val ↔ s.val = r.val + 1) := by
      intro s; simp only [rho_val]; constructor <;> intro h <;> omega
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · obtain ⟨s, hs, h3, h4⟩ := h2
        refine ⟨hlt.mp h1, Or.inl ⟨rho s, (hA s).mpr hs, ?_, ?_⟩⟩
        · simpa [rho_rho] using h3
        · simpa [rho_rho] using h4
      · obtain ⟨s, hs, h3, h4⟩ := h2
        refine ⟨hlt.mp h1, Or.inr ⟨rho s, (hA s).mpr hs, ?_, ?_⟩⟩
        · simpa [rho_rho] using h3
        · simpa [rho_rho] using h4
    · rintro ⟨h1, h2 | h2⟩
      · obtain ⟨s, hs, h3, h4⟩ := h2
        refine ⟨hlt.mpr h1, Or.inl ⟨rho s, (hB s).mpr hs, ?_, ?_⟩⟩
        · simpa [rho_rho] using h3
        · simpa [rho_rho] using h4
      · obtain ⟨s, hs, h3, h4⟩ := h2
        refine ⟨hlt.mpr h1, Or.inr ⟨rho s, (hB s).mpr hs, ?_, ?_⟩⟩
        · simpa [rho_rho] using h3
        · simpa [rho_rho] using h4
  have himg : dStat (fun r => σ (rho r)) (rho rstar) cstar =
      (dAbove σ rstar cstar).image rho := by
    ext r
    constructor
    · intro h
      rw [mem_dStat] at h
      refine Finset.mem_image.mpr ⟨rho r, ?_, rho_rho r⟩
      rw [dAbove, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact (hpred (rho r)).mp (by simpa [rho_rho] using h)
    · intro h
      obtain ⟨r0, hr0, hr⟩ := Finset.mem_image.mp h
      rw [dAbove, Finset.mem_filter] at hr0
      simp only [Finset.mem_univ, true_and] at hr0
      rw [mem_dStat]
      rw [← hr]
      exact (hpred r0).mpr hr0
  rw [himg, Finset.card_image_of_injective _ rho_injective]

end Cover

end Submission.Obl.SlackTwo__meet

namespace Submission.Obl.SlackTwo__meet

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox)
open Submission.Obl.FoolingSlackMeet__slots (CrossAbove CrossBelow OwnAbove OwnBelow OwnRel)
open Submission.Obl.FoolingSlackMeet__coverBelow (dStat mem_dStat)

variable {n : ℕ} [NeZero n]

/-- `Fin.rev` of an index. -/
def finRev {k : ℕ} (i : Fin k) : Fin k := ⟨k - 1 - i.val, by omega⟩

@[simp] theorem finRev_val {k : ℕ} (i : Fin k) : (finRev i).val = k - 1 - i.val := rfl

theorem finRev_finRev {k : ℕ} (i : Fin k) : finRev (finRev i) = i := by
  apply Fin.ext
  simp only [finRev_val]
  have := i.isLt
  omega

theorem finRev_lt {k : ℕ} {i j : Fin k} (h : i < j) : finRev j < finRev i := by
  simp only [Fin.lt_def, finRev_val]
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem finRev_injective {k : ℕ} : Function.Injective (finRev : Fin k → Fin k) := by
  intro a b h
  have := congrArg finRev h
  simpa [finRev_finRev] using this

/-- The upper cover of the conflict graph, obtained by reflection from the lower cover. -/
theorem coverAbove
    (h2 : 2 ≤ n)
    {B : Finset (Point n)} {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hgraph : ∀ (r c : Fin n), (r, c) ∈ B ↔ c = σ r)
    (hσ : Function.Injective σ)
    (hcx : cstar = σ rstar)
    (hI_mem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ_mem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hIstar : ∃ i : Fin L, row i = rstar)
    (hJstar : ∃ j : Fin D, row2 j = rstar) :
    ∃ W : Finset (Point n),
      W.card + (dAbove σ rstar cstar).card ≤
        rstar.val - (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card
          - (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card ∧
      (∀ z ∈ W, (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s)) ∨
        (z.1.val < rstar.val ∧ OwnRel σ cstar z.1 z.2)) ∧
      (∀ z : Point n, z.1.val < rstar.val →
        (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s) →
        ∀ z' : Point n, z'.1.val < rstar.val → OwnRel σ cstar z'.1 z'.2 → z ≠ z' →
        z'.1.val ≤ z.1.val →
        ¬ (∃ b : Point n, b ∈ B ∧ BetweenBox z z' b) → z ∈ W ∨ z' ∈ W) := by
  classical
  -- the reflected board
  set σ' : Fin n → Fin n := fun r => σ (rho r) with hσ'def
  set B' : Finset (Point n) := B.image rhoP with hB'def
  set rstar' : Fin n := rho rstar with hrstar'def
  -- the graph of the reflected board
  have hgraph' : ∀ (r c : Fin n), (r, c) ∈ B' ↔ c = σ' r := by
    intro r c
    constructor
    · intro h
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.mp h
      have h1 : rho b.1 = r := congrArg Prod.fst hbc
      have h2 : b.2 = c := congrArg Prod.snd hbc
      have h3 : b.1 = rho r := by
        rw [← h1]; simp [rho_rho]
      have := (hgraph b.1 b.2).mp hb
      rw [h3, h2] at this
      simpa [hσ'def] using this
    · intro h
      refine Finset.mem_image.mpr ⟨(rho r, c), ?_, ?_⟩
      · rw [hgraph]; simpa [hσ'def] using h
      · simp [rhoP, rho_rho]
  have hσ'inj : Function.Injective σ' := fun a b h => rho_injective (hσ h)
  have hcx' : cstar = σ' rstar' := by
    simp only [hσ'def, hrstar'def, rho_rho]
    exact hcx
  -- the reflected increasing chain: the reverse of `J`
  set rowA : Fin D → Fin n := fun i => rho (row2 (finRev i)) with hrowAdef
  set colA : Fin D → Fin n := fun i => col2 (finRev i) with hcolAdef
  have hA_mem : ∀ i : Fin D, (rowA i, colA i) ∈ B' := by
    intro i
    refine Finset.mem_image.mpr ⟨(row2 (finRev i), col2 (finRev i)), hJ_mem _, ?_⟩
    simp [rhoP, hrowAdef, hcolAdef]
  have hA_row : ∀ i j : Fin D, i < j → rowA i < rowA j := by
    intro i j hij
    have h1 : finRev j < finRev i := finRev_lt hij
    have h2 : row2 (finRev j) < row2 (finRev i) := hrow2 _ _ h1
    have h3 := rho_lt_iff (a := row2 (finRev i)) (b := row2 (finRev j))
    exact h3.mpr h2
  have hA_col : ∀ i j : Fin D, i < j → colA i < colA j := by
    intro i j hij
    have h1 : finRev j < finRev i := finRev_lt hij
    have h2 : col2 (finRev i) < col2 (finRev j) := hcol2 _ _ h1
    simpa [hcolAdef] using h2
  -- the reflected decreasing chain: the reverse of `I`
  set rowB : Fin L → Fin n := fun i => rho (row (finRev i)) with hrowBdef
  set colB : Fin L → Fin n := fun i => col (finRev i) with hcolBdef
  have hB_mem : ∀ i : Fin L, (rowB i, colB i) ∈ B' := by
    intro i
    refine Finset.mem_image.mpr ⟨(row (finRev i), col (finRev i)), hI_mem _, ?_⟩
    simp [rhoP, hrowBdef, hcolBdef]
  have hB_row : ∀ i j : Fin L, i < j → rowB i < rowB j := by
    intro i j hij
    have h1 : finRev j < finRev i := finRev_lt hij
    have h2 : row (finRev j) < row (finRev i) := hrow _ _ h1
    have h3 := rho_lt_iff (a := row (finRev i)) (b := row (finRev j))
    exact h3.mpr h2
  have hB_col : ∀ i j : Fin L, i < j → colB j < colB i := by
    intro i j hij
    have h1 : finRev j < finRev i := finRev_lt hij
    have h2 : col (finRev j) < col (finRev i) := hcol _ _ h1
    simpa [hcolBdef] using h2
  -- both reflected chains pass through the reflected cross row
  have hAstar : ∃ i : Fin D, rowA i = rstar' := by
    obtain ⟨j0, hj0⟩ := hJstar
    refine ⟨finRev j0, ?_⟩
    simp only [hrowAdef, finRev_finRev, hj0, hrstar'def]
  have hBstar : ∃ i : Fin L, rowB i = rstar' := by
    obtain ⟨i0, hi0⟩ := hIstar
    refine ⟨finRev i0, ?_⟩
    simp only [hrowBdef, finRev_finRev, hi0, hrstar'def]
  -- apply the lower cover to the reflected board
  obtain ⟨W', hW'card, hW'type, hW'cov⟩ :=
    Submission.FoolingSlackMeet.coverBelow n h2 B' σ' rstar' cstar D L rowA colA rowB colB
      hgraph' hσ'inj hcx' hA_mem hA_row hA_col hB_mem hB_row hB_col hAstar hBstar
  -- map it back
  refine ⟨W'.image rhoP, ?_, ?_, ?_⟩
  · -- cardinality
    have hcardW : (W'.image rhoP).card = W'.card :=
      Finset.card_image_of_injective _ rhoP_injective
    have hd : (dStat σ' rstar' cstar).card = (dAbove σ rstar cstar).card := by
      have := dAbove_card_eq σ rstar cstar
      simpa [hσ'def, hrstar'def] using this.symm
    -- the row counts of the reflected chains
    have hrowcount : (Finset.univ.filter (fun i : Fin D => rstar'.val < (rowA i).val)).card
        = (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card := by
      have hset : (Finset.univ.filter (fun i : Fin D => rstar'.val < (rowA i).val))
          = (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).image finRev := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          refine ⟨finRev i, ?_, finRev_finRev i⟩
          simp only [hrstar'def, hrowAdef, rho_val] at h ⊢
          omega
        · rintro ⟨j, hj, rfl⟩
          simp only [hrstar'def, hrowAdef, rho_val, finRev_finRev]
          omega
      rw [hset, Finset.card_image_of_injective _ finRev_injective]
    have hrowcount2 : (Finset.univ.filter (fun i : Fin L => rstar'.val < (rowB i).val)).card
        = (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card := by
      have hset : (Finset.univ.filter (fun i : Fin L => rstar'.val < (rowB i).val))
          = (Finset.univ.filter (fun j : Fin L => (row j).val < rstar.val)).image finRev := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          refine ⟨finRev i, ?_, finRev_finRev i⟩
          simp only [hrstar'def, hrowBdef, rho_val] at h ⊢
          omega
        · rintro ⟨j, hj, rfl⟩
          simp only [hrstar'def, hrowBdef, rho_val, finRev_finRev]
          omega
      rw [hset, Finset.card_image_of_injective _ finRev_injective]
    have hout : (n - 1 - rstar'.val)
        - (Finset.univ.filter (fun i : Fin D => rstar'.val < (rowA i).val)).card
        - (Finset.univ.filter (fun i : Fin L => rstar'.val < (rowB i).val)).card
        = rstar.val
          - (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val)).card
          - (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card := by
      rw [hrowcount, hrowcount2]
      simp only [hrstar'def, rho_val]
      omega
    have hWb : W'.card + (dStat σ' rstar' cstar).card ≤
        (n - 1 - rstar'.val)
          - (Finset.univ.filter (fun i : Fin D => rstar'.val < (rowA i).val)).card
          - (Finset.univ.filter (fun i : Fin L => rstar'.val < (rowB i).val)).card :=
      hW'card
    rw [hd] at hWb
    rw [hout] at hWb
    rw [hcardW]
    exact hWb
  · -- the cells of the cover are above cross or own flags
    intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    rcases hW'type z' hz' with ⟨h1, s, hs, h2⟩ | ⟨h1, hdisj⟩
    · -- a lower cross flag becomes an upper cross flag
      left
      refine ⟨?_, rho s, ?_, ?_⟩
      · simp only [hrstar'def, rho_val] at h1
        simp only [rhoP, rho_val]; omega
      · simp only [rhoP, rho_val]; omega
      · simpa [rhoP, hσ'def, rho_rho] using h2
    · -- a lower own flag becomes an upper own flag
      right
      refine ⟨?_, ?_⟩
      · simp only [hrstar'def, rho_val] at h1
        simp only [rhoP, rho_val]; omega
      · rcases hdisj with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left
          exact ⟨by simpa [rhoP, hσ'def] using ha, by simpa [rhoP, hσ'def] using hb⟩
        · right
          exact ⟨by simpa [rhoP, hσ'def] using ha, by simpa [rhoP, hσ'def] using hb⟩
  · -- the covering property
    intro z hzcross hcross z' hz'own hown hne hle hsep
    -- the reflected cells form a lower conflict pair
    have hlt : (rhoP z).1.val ≤ (rhoP z').1.val := by
      have h := hle
      simp only [rhoP, rho_val]
      omega
    have hcross' : rstar'.val < (rhoP z).1.val ∧
        (∃ s : Fin n, s.val + 1 = (rhoP z).1.val ∧ (rhoP z).2 = σ' s) := by
      refine ⟨?_, ?_⟩
      · have hzlt : z.1 < rstar := hzcross
        rw [hrstar'def]
        simp only [rhoP]
        exact rho_lt_iff.mpr hzlt
      · obtain ⟨s, hs, hz2⟩ := hcross
        refine ⟨rho s, ?_, ?_⟩
        · simp only [rhoP, rho_val]; omega
        · simp only [rhoP]; rw [hz2]; simp [hσ'def, rho_rho]
    have hown' : rstar'.val < (rhoP z').1.val ∧
        (((rhoP z').2.val + 1 = (σ' (rhoP z').1).val ∧
            (σ' (rhoP z').1).val < cstar.val) ∨
         ((σ' (rhoP z').1).val + 1 = (rhoP z').2.val ∧
            cstar.val < (σ' (rhoP z').1).val)) := by
      refine ⟨?_, ?_⟩
      · have hzlt : z'.1 < rstar := hz'own
        rw [hrstar'def]
        simp only [rhoP]
        exact rho_lt_iff.mpr hzlt
      · rcases hown with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨?_, ?_⟩
          · simpa [rhoP, hσ'def, rho_rho] using h1
          · simpa [rhoP, hσ'def, rho_rho] using h2
        · right
          refine ⟨?_, ?_⟩
          · simpa [rhoP, hσ'def, rho_rho] using h1
          · simpa [rhoP, hσ'def, rho_rho] using h2
    have hnsep : ¬ (∃ b : Point n, b ∈ B' ∧ BetweenBox (rhoP z) (rhoP z') b) := by
      rintro ⟨b, hb, hbox⟩
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.mp hb
      exact hsep ⟨b0, hb0, (betweenBox_rhoP_iff).mp (by simpa [rhoP_rhoP] using hbox)⟩
    have hne' : rhoP z ≠ rhoP z' := fun h => hne (rhoP_injective h)
    rcases hW'cov (rhoP z) hcross' (rhoP z') hown' hne' hlt hnsep with h | h
    · left
      exact Finset.mem_image.mpr ⟨rhoP z, h, rhoP_rhoP z⟩
    · right
      exact Finset.mem_image.mpr ⟨rhoP z', h, rhoP_rhoP z'⟩

end Submission.Obl.SlackTwo__meet
