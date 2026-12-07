import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.LayerOrder
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.Tracks

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.GridMoveCalculus

open Submission.Lib.RectangularDiagrams

/-- A finite set of labeled points in parallel sections of a spatial link. -/
structure SectionPoints (A T : Type*) [TopologicalSpace T] where
  level : A → ℤ
  point : T → A → ℝ × ℝ
  continuous_point : ∀ a, Continuous (fun t => point t a)
  unique : ∀ t a b, level a = level b → point t a = point t b → a = b

def axis (s : Bool) (p : ℝ × ℝ) : ℝ := if s then p.1 else p.2

private theorem axes_ext (s : Bool) (p q : ℝ × ℝ) (h : axis s p = axis s q)
    (k : axis (!s) p = axis (!s) q) : p = q := by
  cases s <;> first | exact Prod.ext h k | exact Prod.ext k h

private theorem axis_side (s : Bool) (a b p q : ℝ × ℝ) (eq : axis s a = axis s b)
    (h : sameSide (a - b) (p - q)) : 0 < (axis (!s) a - axis (!s) b) * (axis (!s) p - axis (!s) q) := by
  cases s
  · exact h.2 (sub_eq_zero.mpr eq)
  · exact h.1 (sub_eq_zero.mpr eq)

namespace SectionPoints

variable {A T : Type*} [TopologicalSpace T] (P : SectionPoints A T)

/-- Rank observable for points on the slices of one parity. -/
noncomputable def score (s : Bool) (t : T) (a : A) : ℝ :=
  sliceScore (P.level a) (axis s (P.point t a))

theorem continuous_score (s : Bool) (a : A) : Continuous (fun t => P.score s t a) := by
  cases s
  · exact (continuous_sliceScore _).comp (P.continuous_point a).snd
  · exact (continuous_sliceScore _).comp (P.continuous_point a).fst

end SectionPoints

/-- Every incidence comes from one straight track, sampled at two adjacent
sections. The band identifies a coarse slab, and the clock gives fractional
height in that slab. -/
structure Sampling {C R E T : Type*} [TopologicalSpace T] (D : Incidence C R) (M : Tracks E T) where
  col : SectionPoints C T
  row : SectionPoints R T
  band : ℤ → ℤ
  clock : ℤ → ℤ → unitInterval
  edge : C → Bool → E
  adjacent : ∀ c b, row.level (D.markRow b c) = col.level c-1 ∨ row.level (D.markRow b c) = col.level c+1
  edge_band : ∀ c b, M.band (edge c b) = band (min (col.level c) (row.level (D.markRow b c)))
  on_col : ∀ t c b, col.point t c = M.atHeight (edge c b) t (clock (M.band (edge c b)) (col.level c))
  on_row : ∀ t c b, row.point t (D.markRow b c) =
    M.atHeight (edge c b) t (clock (M.band (edge c b)) (row.level (D.markRow b c)))

namespace Sampling

variable {C R E T : Type*} [TopologicalSpace T] {D : Incidence C R} {M : Tracks E T} (S : Sampling D M)

/-- All fine intervals have length less than this in their own coarse slab. -/
def Fine (ε : ℝ) : Prop :=
  ∀ c b, dist (S.clock (M.band (S.edge c b)) (S.col.level c))
    (S.clock (M.band (S.edge c b)) (S.row.level (D.markRow b c))) < ε

private theorem transpose_mark (s : Bool) : D.transpose.markRow s = (D.markRow s).symm := by
  cases s <;> rfl

def transpose : Sampling D.transpose M where
  col := S.row
  row := S.col
  band := S.band
  clock := S.clock
  edge r b := S.edge ((D.markRow b).symm r) b
  adjacent r b := by
    rw [transpose_mark]
    have h := S.adjacent ((D.markRow b).symm r) b
    rw [Equiv.apply_symm_apply] at h
    omega
  edge_band r b := by
    rw [transpose_mark, min_comm]
    simpa only [Equiv.apply_symm_apply] using S.edge_band ((D.markRow b).symm r) b
  on_col t r b := by simpa using S.on_row t ((D.markRow b).symm r) b
  on_row t r b := by rw [transpose_mark]; exact S.on_col t ((D.markRow b).symm r) b

theorem fine_transpose {ε : ℝ} (h : S.Fine ε) : S.transpose.Fine ε := by
  intro r b
  dsimp only [transpose]
  rw [transpose_mark, dist_comm]
  simpa only [Equiv.apply_symm_apply] using h ((D.markRow b).symm r) b

/-- If two distinct vertices tying in the observed axis have distinct neighbors
in the same slice, the neighbors have the same transverse order. -/
private theorem neighbors {ε : ℝ} (hc : M.Clearance ε) (hf : S.Fine ε)
    (s : Bool) (t : T) {a b : C} (ne : a ≠ b) (lev : S.col.level a = S.col.level b)
    (tie : axis s (S.col.point t a) = axis s (S.col.point t b))
    (i j : Bool) (hne : D.markRow i a ≠ D.markRow j b)
    (same : S.row.level (D.markRow i a) = S.row.level (D.markRow j b)) :
    0 < (axis (!s) (S.col.point t a) - axis (!s) (S.col.point t b)) *
      (axis (!s) (S.row.point t (D.markRow i a)) - axis (!s) (S.row.point t (D.markRow j b))) := by
  have band : M.band (S.edge a i) = M.band (S.edge b j) := by
    rw [S.edge_band, S.edge_band, lev, same]
  have hcol := S.on_col t b j
  have hrow := S.on_row t b j
  rw [← band, ← lev] at hcol
  rw [← band, ← same] at hrow
  apply axis_side s _ _ _ _ tie
  have unmixed := hc (S.edge a i) (S.edge b j) band t _ _ (hf a i)
  rw [← S.on_col t a i, ← hcol, ← S.on_row t a i, ← hrow] at unmixed
  exact unmixed (fun h => ne (S.col.unique t a b lev h))
    (fun h => hne (S.row.unique t _ _ same h))

theorem legalTies {ε : ℝ} (hc : M.Clearance ε) (hf : S.Fine ε) (s : Bool) (t : T) {n : ℕ+} :
    D.legalTies (n := n) (S.col.score s t) (S.row.score (!s) t) := by
  apply Incidence.legalTies_of_slices D _ _ _ _ S.adjacent
  intro a b ne lev eq
  by_cases sh : ∃ i, D.markRow i a = D.markRow (!i) b
  · exact .inl sh
  have distinct (i j : Bool) : D.markRow i a ≠ D.markRow j b := by
    by_cases e : i = j
    · subst j; exact (D.markRow i).injective.ne ne
    · have ej : j = !i := by cases i <;> cases j <;> simp_all
      exact fun h => sh ⟨i, ej ▸ h⟩
  have not_eq : axis (!s) (S.col.point t a) ≠ axis (!s) (S.col.point t b) :=
    fun h => ne (S.col.unique t a b lev (axes_ext s _ _ eq h))
  rcases lt_or_gt_of_ne not_eq with before | after
  · refine .inr (.inl fun i j same => ?_)
    have h := S.neighbors hc hf s t ne lev eq i j (distinct i j) same
    exact sub_neg.mp ((mul_pos_iff.mp h).resolve_left (fun p => before.not_gt (sub_pos.mp p.1))).2
  · refine .inr (.inr fun j i same => ?_)
    have h := S.neighbors hc hf s t ne lev eq i j (distinct i j) same.symm
    exact sub_pos.mp ((mul_pos_iff.mp h).resolve_right (fun p => after.not_gt (sub_neg.mp p.1))).2

/-- Any sufficiently fine sampling of a fixed-incidence straight-strand movie
in alternating slices has equivalent grids at its two ends. -/
theorem grid_moves [PreconnectedSpace T] {ε : ℝ} (hc : M.Clearance ε) (hf : S.Fine ε)
    (s : Bool) {n : ℕ+} {t u : T} {c d : C ≃ Fin n.val} {r q : R ≃ Fin n.val}
    (cp : Refines (S.col.score s t) c) (cq : Refines (S.col.score s u) d)
    (rp : Refines (S.row.score (!s) t) r) (rq : Refines (S.row.score (!s) u) q) :
    Relation.EqvGen Move (D.grid c r) (D.grid d q) := by
  apply D.moves_of_continuous_scores (S.col.score s) (S.row.score (!s))
    (S.col.continuous_score s) (S.row.continuous_score (!s)) (fun v => S.legalTies (n := n) hc hf s v) _ cp cq rp rq
  intro v
  simpa only [transpose, Bool.not_not] using S.transpose.legalTies (n := n) hc (S.fine_transpose hf) (!s) v

end Sampling

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
