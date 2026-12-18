import Submission.Obl.Clifford__triangleSliceInner.Taylor.Domain

/-! # A positivity test keeping the pure quadratic terms

Before applying the absolute coefficient bound we may subtract any
nonnegative quadratic. The digits at positions 1 and 2, or width and
2*width, suggest the slope and curvature. No accuracy assumption on
these suggestions enters the proof. -/

open Submission.Lib.CliffordPacked
set_option autoImplicit false
namespace Submission.Obl.Clifford__triangleSliceInner.Taylor

namespace Sign

def cost (a b : ℕ) := (b*b)/(4*a)+1

def quad (i a b c : ℕ) : M :=
  if a = 0 then nat 0 else
    ((Model.term grid (2*i) a 0 0).add (Model.term grid i b c 0)).add
      (Model.atom grid (cost a (b+c)) 0 0)

def digit (s : M) (i : ℕ) := s.data / B^i % B

def patch (s : M) (i : ℕ) : M :=
  let a := digit s (2*i) - C
  let d := digit s i
  quad i a (min (d-C) (2*a)) (min (C-d) (2*a))

def test (s : M) : Bool :=
  s.positive || ((s.sub (patch s 1)).sub (patch s grid.width)).positive

private theorem cost_ge {a : ℕ} (ha : a ≠ 0) (b c : ℕ) :
    ((b:ℝ)-c)^2 ≤ 4*(a:ℝ)*cost a (b+c) := by
  have h : (b+c)*(b+c) < 4*a*cost a (b+c) := by
    delta cost
    have hp := Nat.mod_lt ((b+c)*(b+c)) (show 0 < 4*a by omega)
    have he := Nat.mod_add_div ((b+c)*(b+c)) (4*a)
    rw [Nat.mul_add (4*a),Nat.mul_one]
    omega
  have h' : ((b:ℝ)+c)*(b+c) ≤ 4*(a:ℝ)*cost a (b+c) := by exact_mod_cast h.le
  linarith only [h',show 0 ≤ (b:ℝ)*c by positivity]

private theorem quad_has (u : Point) {i : ℕ} (hi : i = 1 ∨ i = grid.width) (a b c : ℕ) :
    ∃ y : ℝ, (quad i a b c).Has u y ∧ 0 ≤ y := by
  delta quad
  split
  · exact ⟨0,by simpa using nat_has u 0,le_rfl⟩
  next ha =>
    let x := mon grid u.x u.y i
    have hq : mon grid u.x u.y (2*i) = x^2 := by
      rcases hi with rfl|rfl <;> norm_num [x,mon,grid,Grid.width]
    have hp := Model.K_pos
    have h₁ : (Model.term grid (2*i) a 0 0).Has u (a*x^2/K) := by
      apply Model.term_has (by rcases hi with rfl|rfl <;> decide)
        (by rcases hi with rfl|rfl <;> decide)
      simp [hq,div_mul_cancel₀ _ hp.ne']
    have h₂ : (Model.term grid i b c 0).Has u (((b:ℝ)-c)*x/K) := by
      apply Model.term_has (by rcases hi with rfl|rfl <;> decide)
        (by rcases hi with rfl|rfl <;> decide)
      simp [x,div_mul_cancel₀ _ hp.ne']
    have h₃ : (Model.atom grid (cost a (b+c)) 0 0).Has u (cost a (b+c)/ (K:ℝ)) := by
      apply Model.atom_has
      simp [div_mul_cancel₀ _ hp.ne']
    refine ⟨_,(h₁.add h₂).add h₃,?_⟩
    rw [← add_div,← add_div]
    apply div_nonneg _ hp.le
    have ha' : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(a:ℝ) by positivity)
    linarith only [cost_ge ha b c,sq_nonneg (2*a*x+(b:ℝ)-c)]

theorem pos {u : Point} {x : ℝ} {s : M} (h : s.Has u x) (ht : test s) : 0 < x := by
  rcases Bool.or_eq_true_iff.mp ht with h'|h'
  · exact h.pos h'
  obtain ⟨y,hy,hy'⟩ := quad_has u (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = grid.width)
    (digit s 2 - C) (min (digit s 1-C) (2*(digit s 2-C))) (min (C-digit s 1) (2*(digit s 2-C)))
  let a := digit s (2*grid.width) - C
  let d := digit s grid.width
  obtain ⟨z,hz,hz'⟩ := quad_has u (i := grid.width) (Or.inr rfl) a (min (d-C) (2*a)) (min (C-d) (2*a))
  linarith only [((h.sub hy).sub hz).pos h',hy',hz']

end Sign
end Submission.Obl.Clifford__triangleSliceInner.Taylor
