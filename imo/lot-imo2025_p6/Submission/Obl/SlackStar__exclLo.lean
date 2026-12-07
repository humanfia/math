import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
set_option linter.unusedVariables false

/-!
# `Submission.SlackStar.exclLo`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SlackStar__exclLo`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SlackStar__exclLo/`
belong to this obligation.
-/

namespace Submission.Obl.SlackStar__exclLo

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox betweenBox_comm)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
  (not_between_row_up not_between_row_down not_between_col_left not_between_col_right)

variable {n : ℕ}

/-- A black cell is never in the bounding box of a pair of slots it does not separate. -/
lemma not_between_hsep {B : Finset (Point n)} {z z' x : Point n}
    (hsep : ¬ ∃ bb ∈ B, BetweenBox z z' bb) (hx : x ∈ B) : ¬ BetweenBox z z' x :=
  fun h => hsep ⟨x, hx, h⟩

/-- The same with the two slots of the box exchanged. -/
lemma not_between_hsep_comm {B : Finset (Point n)} {z z' x : Point n}
    (hsep : ¬ ∃ bb ∈ B, BetweenBox z z' bb) (hx : x ∈ B) : ¬ BetweenBox z' z x :=
  fun h => hsep ⟨x, hx, betweenBox_comm h⟩

end Submission.Obl.SlackStar__exclLo

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox)
open Submission.Obl.SlackStar__exclLo
open Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
  (not_between_row_up not_between_row_down not_between_col_left not_between_col_right)

theorem Submission.SlackStar.exclLo : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ j : Fin D, (row2 j, col2 j) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (x0 : Imo2025P6.Point n), x0 ∈ all_black → (∀ i : Fin L, (row i, col i) ≠ x0) → (∀ j : Fin D, (row2 j, col2 j) ≠ x0) → u ≤ x0.1.val → ∀ (a b c d : Imo2025P6.Point n), ((a.1.val + 1 = (x0).1.val ∧ (x0).1.val < u ∧ a.2 = (x0).2) ∨ ((x0).1.val + 1 = a.1.val ∧ u ≤ (x0).1.val ∧ a.2 = (x0).2)) → ((((∃ i : Fin L, (b.2 = col i ∧ (((row i).val < u ∧ b.1.val + 1 = (row i).val) ∨ (u ≤ (row i).val ∧ (row i).val + 1 = b.1.val)))) ∨ (∃ j : Fin D, (b.2 = col2 j ∧ (((row2 j).val < u ∧ b.1.val + 1 = (row2 j).val) ∨ (u ≤ (row2 j).val ∧ (row2 j).val + 1 = b.1.val))))) ∨ ((∃ i : Fin L, (b.1 = row i ∧ (((col i).val < v ∧ b.2.val + 1 = (col i).val) ∨ (v ≤ (col i).val ∧ (col i).val + 1 = b.2.val)))) ∨ (∃ j : Fin D, (b.1 = row2 j ∧ (((col2 j).val < v ∧ b.2.val + 1 = (col2 j).val) ∨ (v ≤ (col2 j).val ∧ (col2 j).val + 1 = b.2.val))))))) → ¬ ((b.2.val + 1 = (x0).2.val ∧ (x0).2.val < v ∧ b.1 = (x0).1) ∨ ((x0).2.val + 1 = b.2.val ∧ v ≤ (x0).2.val ∧ b.1 = (x0).1)) → ¬ (∃ bb ∈ all_black, min (a).1.val (b).1.val ≤ bb.1.val ∧ bb.1.val ≤ max (a).1.val (b).1.val ∧ min (a).2.val (b).2.val ≤ bb.2.val ∧ bb.2.val ≤ max (a).2.val (b).2.val) → a ≠ b → ((c.2.val + 1 = (x0).2.val ∧ (x0).2.val < v ∧ c.1 = (x0).1) ∨ ((x0).2.val + 1 = c.2.val ∧ v ≤ (x0).2.val ∧ c.1 = (x0).1)) → ((((∃ i : Fin L, (d.2 = col i ∧ (((row i).val < u ∧ d.1.val + 1 = (row i).val) ∨ (u ≤ (row i).val ∧ (row i).val + 1 = d.1.val)))) ∨ (∃ j : Fin D, (d.2 = col2 j ∧ (((row2 j).val < u ∧ d.1.val + 1 = (row2 j).val) ∨ (u ≤ (row2 j).val ∧ (row2 j).val + 1 = d.1.val))))) ∨ ((∃ i : Fin L, (d.1 = row i ∧ (((col i).val < v ∧ d.2.val + 1 = (col i).val) ∨ (v ≤ (col i).val ∧ (col i).val + 1 = d.2.val)))) ∨ (∃ j : Fin D, (d.1 = row2 j ∧ (((col2 j).val < v ∧ d.2.val + 1 = (col2 j).val) ∨ (v ≤ (col2 j).val ∧ (col2 j).val + 1 = d.2.val))))))) → ¬ ((d.1.val + 1 = (x0).1.val ∧ (x0).1.val < u ∧ d.2 = (x0).2) ∨ ((x0).1.val + 1 = d.1.val ∧ u ≤ (x0).1.val ∧ d.2 = (x0).2)) → ¬ (∃ bb ∈ all_black, min (c).1.val (d).1.val ≤ bb.1.val ∧ bb.1.val ≤ max (c).1.val (d).1.val ∧ min (c).2.val (d).2.val ≤ bb.2.val ∧ bb.2.val ≤ max (c).2.val (d).2.val) → c ≠ d → False := by
  intro n _ hn B hcard hrowinj hcolinj L D row col row2 col2
    hIs hIrow hIcol hJs hJrow hJcol u v hu1 hun hv1 hvn hcutI hcutJ
    x0 hx0B hx0I hx0J hux0 a b c d ha hbprov hbnotH hsepab habne
    hc hdprov hdnotV hsepcd hcdne
  classical
  -- `u ≤ x0.row` forces `a` to be the cell directly below `x0`
  obtain ⟨ha1, ha2⟩ : x0.1.val + 1 = a.1.val ∧ a.2 = x0.2 := by
    rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exfalso; omega
    · exact ⟨h1, h3⟩
  have ha2v : a.2.val = x0.2.val := congrArg Fin.val ha2
  -- the non-separation hypotheses, in `BetweenBox` form
  have hsab : ¬ ∃ bb ∈ B, BetweenBox a b bb := by simpa [BetweenBox] using hsepab
  have hscd : ¬ ∃ bb ∈ B, BetweenBox c d bb := by simpa [BetweenBox] using hsepcd
  -- the key inequality coming from the vertical slot `a` of `x0`
  have hA : x0.1.val + 1 ≤ b.1.val := by
    have h : ¬ BetweenBox a b x0 := not_between_hsep hsab hx0B
    have hle : a.1.val ≤ b.1.val := not_between_row_down h ha2.symm ha1
    omega
  rcases hc with ⟨hc1, hcv, hc1r⟩ | ⟨hc1, hcv, hc1r⟩
  · -- `x0` is SW: `c` is its left horizontal slot
    have hc1rV : c.1.val = x0.1.val := congrArg Fin.val hc1r
    have hC : d.2.val + 1 ≤ x0.2.val := by
      have h : ¬ BetweenBox c d x0 := not_between_hsep hscd hx0B
      have hle : d.2.val ≤ c.2.val := not_between_col_left h hc1r.symm hc1.symm
      omega
    -- the conflict through the vertical slot: only a left slot of a `J`-cell survives
    have hbSW : ∃ j : Fin D, b.1 = row2 j ∧ b.2.val + 1 = (col2 j).val ∧
        (col2 j).val < v ∧ x0.1.val < (row2 j).val ∧ x0.2.val < (col2 j).val := by
      rcases hbprov with (⟨i, hbi, hiV⟩ | ⟨j, hbj, hjV⟩) | (⟨i, hbi, hiH⟩ | ⟨j, hbj, hjH⟩)
      · rcases hiV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso; omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row i, col i) :=
            not_between_hsep_comm hsab (hIs i)
          have hle : b.1.val ≤ a.1.val := not_between_row_down hnb hbi.symm hrow
          have hri : (row i).val = x0.1.val := by omega
          exact hx0I i (hrowinj (row i, col i) (hIs i) x0 hx0B hri)
      · rcases hjV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso; omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row2 j, col2 j) :=
            not_between_hsep_comm hsab (hJs j)
          have hle : b.1.val ≤ a.1.val := not_between_row_down hnb hbj.symm hrow
          have hrj : (row2 j).val = x0.1.val := by omega
          exact hx0J j (hrowinj (row2 j, col2 j) (hJs j) x0 hx0B hrj)
      · rcases hiH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox b a (row i, col i) :=
            not_between_hsep_comm hsab (hIs i)
          have hle : a.2.val ≤ b.2.val := not_between_col_left hnb hbi.symm hcol1.symm
          have hri : (row i).val < u := (hcutI i).mpr hltv
          have hrowiV : b.1.val = (row i).val := congrArg Fin.val hbi
          omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row i, col i) :=
            not_between_hsep_comm hsab (hIs i)
          have hle : b.2.val ≤ a.2.val := not_between_col_right hnb hbi.symm hcol2
          omega
      · rcases hjH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · refine ⟨j, hbj, hcol1, hltv, ?_, ?_⟩
          · have hrowjV : b.1.val = (row2 j).val := congrArg Fin.val hbj
            omega
          · have hnb : ¬ BetweenBox b a (row2 j, col2 j) :=
              not_between_hsep_comm hsab (hJs j)
            have hle : a.2.val ≤ b.2.val := not_between_col_left hnb hbj.symm hcol1.symm
            omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row2 j, col2 j) :=
            not_between_hsep_comm hsab (hJs j)
          have hle : b.2.val ≤ a.2.val := not_between_col_right hnb hbj.symm hcol2
          omega
    -- the conflict through the horizontal slot: only a lower slot of a `J`-cell survives
    have hdSW : ∃ j : Fin D, d.1.val = (row2 j).val + 1 ∧ u ≤ (row2 j).val ∧ d.2 = col2 j ∧
        (row2 j).val < x0.1.val ∧ (col2 j).val < x0.2.val := by
      rcases hdprov with (⟨i, hdi, hiV⟩ | ⟨j, hdj, hjV⟩) | (⟨i, hdi, hiH⟩ | ⟨j, hdj, hjH⟩)
      · rcases hiV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          have hle : c.1.val ≤ d.1.val := not_between_row_up hnb hdi.symm hrow.symm
          omega
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          have hle : d.1.val ≤ c.1.val := not_between_row_down hnb hdi.symm hrow
          have hdiv : d.2.val = (col i).val := congrArg Fin.val hdi
          have hcoliv : (col i).val < v := by omega
          have hri : (row i).val < u := (hcutI i).mpr hcoliv
          omega
      · rcases hjV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          have hle : c.1.val ≤ d.1.val := not_between_row_up hnb hdj.symm hrow.symm
          omega
        · refine ⟨j, ?_, hge, hdj, ?_, ?_⟩
          · omega
          · have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
              not_between_hsep_comm hscd (hJs j)
            have hle : d.1.val ≤ c.1.val := not_between_row_down hnb hdj.symm hrow
            omega
          · have hdjv : d.2.val = (col2 j).val := congrArg Fin.val hdj
            omega
      · rcases hiH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          have hle : c.2.val ≤ d.2.val := not_between_col_left hnb hdi.symm hcol1.symm
          have hcol_eq : (col i).val = x0.2.val := by omega
          exact hx0I i (hcolinj (row i, col i) (hIs i) x0 hx0B hcol_eq)
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          have hle : d.2.val ≤ c.2.val := not_between_col_right hnb hdi.symm hcol2
          omega
      · rcases hjH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          have hle : c.2.val ≤ d.2.val := not_between_col_left hnb hdj.symm hcol1.symm
          have hcol_eq : (col2 j).val = x0.2.val := by omega
          exact hx0J j (hcolinj (row2 j, col2 j) (hJs j) x0 hx0B hcol_eq)
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          have hle : d.2.val ≤ c.2.val := not_between_col_right hnb hdj.symm hcol2
          omega
    -- the two surviving sources lie on the same chain in opposite order
    obtain ⟨jb, hb1, hb2, hbcol, hbrow, hbcol0⟩ := hbSW
    obtain ⟨jd, hd1, hd2, hd3, hdrow, hdcol⟩ := hdSW
    have hrowlt : (row2 jd).val < (row2 jb).val := by omega
    rcases lt_trichotomy jd jb with h | h | h
    · have hh : (col2 jb).val < (col2 jd).val := hJcol jd jb h
      omega
    · subst h
      exact absurd hrowlt (lt_irrefl _)
    · have hh : (row2 jb).val < (row2 jd).val := hJrow jb jd h
      omega
  · -- `x0` is SE: `c` is its right horizontal slot
    have hc1rV : c.1.val = x0.1.val := congrArg Fin.val hc1r
    have hC : c.2.val ≤ d.2.val := by
      have h : ¬ BetweenBox c d x0 := not_between_hsep hscd hx0B
      exact not_between_col_right h hc1r.symm hc1
    -- the conflict through the vertical slot: only a right slot of an `I`-cell survives
    have hbSE : ∃ i : Fin L, b.1 = row i ∧ (col i).val + 1 = b.2.val ∧
        v ≤ (col i).val ∧ x0.1.val < (row i).val ∧ (col i).val < x0.2.val := by
      rcases hbprov with (⟨i, hbi, hiV⟩ | ⟨j, hbj, hjV⟩) | (⟨i, hbi, hiH⟩ | ⟨j, hbj, hjH⟩)
      · rcases hiV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso; omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row i, col i) :=
            not_between_hsep_comm hsab (hIs i)
          have hle : b.1.val ≤ a.1.val := not_between_row_down hnb hbi.symm hrow
          have hri : (row i).val = x0.1.val := by omega
          exact hx0I i (hrowinj (row i, col i) (hIs i) x0 hx0B hri)
      · rcases hjV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso; omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row2 j, col2 j) :=
            not_between_hsep_comm hsab (hJs j)
          have hle : b.1.val ≤ a.1.val := not_between_row_down hnb hbj.symm hrow
          have hrj : (row2 j).val = x0.1.val := by omega
          exact hx0J j (hrowinj (row2 j, col2 j) (hJs j) x0 hx0B hrj)
      · rcases hiH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox b a (row i, col i) :=
            not_between_hsep_comm hsab (hIs i)
          have hle : a.2.val ≤ b.2.val := not_between_col_left hnb hbi.symm hcol1.symm
          omega
        · refine ⟨i, hbi, hcol2, hgev, ?_, ?_⟩
          · have hrowiV : b.1.val = (row i).val := congrArg Fin.val hbi
            omega
          · have hnb : ¬ BetweenBox b a (row i, col i) :=
              not_between_hsep_comm hsab (hIs i)
            have hle : b.2.val ≤ a.2.val := not_between_col_right hnb hbi.symm hcol2
            omega
      · rcases hjH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox b a (row2 j, col2 j) :=
            not_between_hsep_comm hsab (hJs j)
          have hle : a.2.val ≤ b.2.val := not_between_col_left hnb hbj.symm hcol1.symm
          omega
        · exfalso
          have hnb : ¬ BetweenBox b a (row2 j, col2 j) :=
            not_between_hsep_comm hsab (hJs j)
          have hle : b.2.val ≤ a.2.val := not_between_col_right hnb hbj.symm hcol2
          have hju : (row2 j).val < u := (hcutJ j).mpr hgev
          have hrowjV : b.1.val = (row2 j).val := congrArg Fin.val hbj
          omega
    -- the conflict through the horizontal slot: only a lower slot of an `I`-cell survives
    have hdSE : ∃ i : Fin L, d.1.val = (row i).val + 1 ∧ u ≤ (row i).val ∧ d.2 = col i ∧
        (row i).val < x0.1.val ∧ x0.2.val < (col i).val := by
      rcases hdprov with (⟨i, hdi, hiV⟩ | ⟨j, hdj, hjV⟩) | (⟨i, hdi, hiH⟩ | ⟨j, hdj, hjH⟩)
      · rcases hiV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          have hle : c.1.val ≤ d.1.val := not_between_row_up hnb hdi.symm hrow.symm
          omega
        · refine ⟨i, ?_, hge, hdi, ?_, ?_⟩
          · omega
          · have hnb : ¬ BetweenBox d c (row i, col i) :=
              not_between_hsep_comm hscd (hIs i)
            have hle : d.1.val ≤ c.1.val := not_between_row_down hnb hdi.symm hrow
            omega
          · have hdiv : d.2.val = (col i).val := congrArg Fin.val hdi
            omega
      · rcases hjV with ⟨hlt, hrow⟩ | ⟨hge, hrow⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          have hle : c.1.val ≤ d.1.val := not_between_row_up hnb hdj.symm hrow.symm
          omega
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          have hle : d.1.val ≤ c.1.val := not_between_row_down hnb hdj.symm hrow
          have hjdv : d.2.val = (col2 j).val := congrArg Fin.val hdj
          have hjv : v ≤ (col2 j).val := by omega
          have hju : (row2 j).val < u := (hcutJ j).mpr hjv
          omega
      · rcases hiH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          omega
        · exfalso
          have hnb : ¬ BetweenBox d c (row i, col i) :=
            not_between_hsep_comm hscd (hIs i)
          have hle : d.2.val ≤ c.2.val := not_between_col_right hnb hdi.symm hcol2
          have hcol_eq : (col i).val = x0.2.val := by omega
          exact hx0I i (hcolinj (row i, col i) (hIs i) x0 hx0B hcol_eq)
      · rcases hjH with ⟨hltv, hcol1⟩ | ⟨hgev, hcol2⟩
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          omega
        · exfalso
          have hnb : ¬ BetweenBox d c (row2 j, col2 j) :=
            not_between_hsep_comm hscd (hJs j)
          have hle : d.2.val ≤ c.2.val := not_between_col_right hnb hdj.symm hcol2
          have hcol_eq : (col2 j).val = x0.2.val := by omega
          exact hx0J j (hcolinj (row2 j, col2 j) (hJs j) x0 hx0B hcol_eq)
    -- the two surviving sources lie on the same chain in opposite order
    obtain ⟨ib, hb1, hb2, hbge, hbrow, hbcol⟩ := hbSE
    obtain ⟨id2, hd1, hdge, hd2, hdrow, hdcol⟩ := hdSE
    have hrowlt : (row id2).val < (row ib).val := by omega
    rcases lt_trichotomy id2 ib with h | h | h
    · have hh : (col id2).val < (col ib).val := hIcol id2 ib h
      omega
    · subst h
      exact absurd hrowlt (lt_irrefl _)
    · have hh : (row ib).val < (row id2).val := hIrow ib id2 h
      omega
