import Submission.Obl.E197__sparse_transition_marks_from_affine_tests.MarkBounds

namespace Submission.Obl.E197__sparse_transition_marks_from_affine_tests.Tests

open Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

noncomputable section

variable (X : Tests)

def index (c : Bool) (n : ℤ) : ℕ := Function.invFun (X.e c) n.toNat

def rank (j : ℕ) (c : Bool) (n : ℤ) : ℝ := rankAt (X.e c) (X.N j) (X.index c n)

theorem enum_index {n : ℤ} (hn : 0 < n) {c : Bool} (hc : colour X.e n = c) :
    (X.e c (X.index c n) : ℤ) = n := by
  classical
  have hmem : n.toNat ∈ range (X.e c) := by
    cases c with
    | false =>
      have hnot : n.toNat ∉ range (X.e true) := by simpa [colour] using hc
      have hu : n.toNat ∈ range (X.e false) ∪ range (X.e true) := by
        rw [X.avoiding.1.2.2]
        show 0 < n.toNat
        omega
      exact hu.resolve_right hnot
    | true => simpa [colour] using hc
  rw [index, Function.invFun_eq hmem, Int.toNat_of_nonneg hn.le]

theorem rank_strictMono (j : ℕ) (c : Bool) : StrictMono (rankAt (X.e c) (X.N j)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [rankAt, Finset.sum_range_succ]
  exact (div_lt_div_iff_of_pos_right (X.scale_pos j)).mpr (lt_add_of_pos_right _ (Real.exp_pos _))

/-- In the enumeration order the middle value of a same-colour progression
cannot lie strictly between its endpoints. -/
theorem not_index_between {c : Bool} {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cx : colour X.e x = c) (cy : colour X.e y = c) (cz : colour X.e z = c)
    (hAP : x + z = y + y) (hxy : X.index c x < X.index c y)
    (hyz : X.index c y < X.index c z) : False := by
  apply X.avoiding.2 c
  refine ⟨X.index c x, X.index c y, X.index c z, hxy, hyz,
    fun h => (hxy.trans hyz).ne (X.avoiding.1.1 c h), ?_⟩
  zify
  rwa [X.enum_index hx cx, X.enum_index hy cy, X.enum_index hz cz]

theorem not_rank_between (j : ℕ) {c : Bool} {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (cx : colour X.e x = c) (cy : colour X.e y = c) (cz : colour X.e z = c)
    (hAP : x + z = y + y) (hxy : X.rank j c x < X.rank j c y)
    (hyz : X.rank j c y < X.rank j c z) : False :=
  X.not_index_between hx hy hz cx cy cz hAP
    ((X.rank_strictMono j c).lt_iff_lt.mp hxy) ((X.rank_strictMono j c).lt_iff_lt.mp hyz)

/-- Every source form in its own colour eventually comes after any fixed
index of that colour, uniformly over the divided window. -/
theorem eventually_index_gt (s u : ℤ) (hs : 0 < s) (c : Bool) (a : ℕ) :
    ∀ᶠ j in atTop, ∀ i ∈ Ico (X.lo j) (X.hi j), colour X.e (X.D.form s u i) = c →
      a < X.index c (X.D.form s u i) := by
  let b := ∑ k ∈ Finset.range (a+1), X.e c k
  filter_upwards [X.eventually_form_gt s u b hs] with j hj i hi hc
  have hlt := hj i hi
  have hp : 0 < X.D.form s u i := lt_of_le_of_lt (by positivity : (0 : ℤ) ≤ b) hlt
  by_contra! h
  have hm : X.index c (X.D.form s u i) ∈ Finset.range (a+1) := Finset.mem_range.mpr (by omega)
  have hle : X.e c (X.index c (X.D.form s u i)) ≤ b :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (X.e c k)) hm
  have := X.enum_index hp hc
  omega

theorem slopes_of_level {s : ℤ} {t : Site} (ht : X.D.AtLevel s t) :
    s = 1 ∨ s = 2 ∨ s = 4 :=
  ht.elim (fun h => Or.inl h.1) (fun h => Or.inr (h.imp And.left And.left))

theorem pos_of_level {s : ℤ} {t : Site} (ht : X.D.AtLevel s t) : 0 < s := by
  rcases X.slopes_of_level ht with rfl | rfl | rfl <;> decide

/-- The two tests on one reference form supply both its colour and its rank
window whenever its divided input avoids a set of fraction at most 2ε. -/
theorem clean_form {s : ℤ} (v : ℤ) {t : Site} (ht : X.D.AtLevel s t)
    (hv : (v : ZMod X.D.modulus) ∈ X.D.residues t) :
    ∀ᶠ j in atTop, ∃ E : Set ℤ, fraction (X.lo j) (X.hi j) E ≤ 2 * X.ε ∧
      ∀ i ∈ Ico (X.lo j) (X.hi j), i ∉ E →
        let n := X.D.form s v i
        0 < n ∧ colour X.e n = (if s = 2 then !(X.word i) else X.word i) ∧
        X.rank j (colour X.e n) n ∈ X.D.window (v : ZMod X.D.modulus) (colour X.e n) := by
  filter_upwards [X.eventually_lo_lt_hi, X.ranks s (X.slopes_of_level ht) v, X.colours s v t ht hv,
      X.eventually_form_gt s v 0 (X.pos_of_level ht)] with j hlt hr hc hpos
  let R := {i : ℤ | let n := X.D.form s v i
    X.rank j (colour X.e n) n ∉ X.D.window (v : ZMod X.D.modulus) (colour X.e n)}
  let C := {i : ℤ | colour X.e (X.D.form s v i) ≠ (if s = 2 then !(X.word i) else X.word i)}
  change fraction (X.lo j) (X.hi j) R ≤ X.ε at hr
  change fraction (X.lo j) (X.hi j) C ≤ X.ε at hc
  refine ⟨R ∪ C, (fraction_union_le hlt R C).trans (by linarith), ?_⟩
  intro i hi hn
  exact ⟨hpos i hi, not_ne_iff.mp (fun h => hn (Or.inr h)), not_not.mp (fun h => hn (Or.inl h))⟩

end
end Submission.Obl.E197__sparse_transition_marks_from_affine_tests.Tests
