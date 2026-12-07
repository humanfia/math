-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at f58a1ba,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/IntegerAlignment.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.AffineKnotMovie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerAlignment

open Submission.Lib.KirbyBands AffineKnotMovie

/-- The four coefficients of an affine coordinate function. -/
structure Form where
  x : ℚ
  y : ℚ
  z : ℚ
  offset : ℚ
  deriving DecidableEq

def Form.eval (f : Form) (v : Point) : ℚ := f.x*v 0 + f.y*v 1 + f.z*v 2 + f.offset

abbrev Matrix := Fin 3 → Form

def identityRows : Matrix := ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩]

def evaluate (m : Matrix) (v : Point) : Point := fun i => (m i).eval v

/-- Apply the elementary row operation to the affine matrix, including its translation column. -/
def update (m : Matrix) (r : Row) : Matrix := fun k =>
  if k = r.target then
    let a := m k
    let b := m r.source
    ⟨r.factor*a.x + r.shear*b.x, r.factor*a.y + r.shear*b.y,
      r.factor*a.z + r.shear*b.z, r.factor*a.offset + r.shear*b.offset + r.shift⟩
  else m k

private theorem evaluate_update (m : Matrix) (r : Row) (v : Point) :
    evaluate (update m r) v = r.apply (evaluate m v) := by
  funext k
  by_cases hk : k = r.target
  · simp [evaluate,update,Row.apply,Form.eval,hk]
    ring
  · simp [evaluate,update,Row.apply,Form.eval,hk]

private theorem run_matrix (p : Loop) (rs : List Row) (m : Matrix) :
    run (p.map (evaluate m)) rs = p.map (evaluate (rs.foldl update m)) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    change run ((p.map (evaluate m)).map r.apply) rs = _
    have he : r.apply ∘ evaluate m = evaluate (update m r) :=
      funext (fun v => (evaluate_update m r v).symm)
    rw [List.map_map,he]
    exact ih _

/-- Store one row with a common positive denominator. -/
structure IntegerForm where
  coeff : Vec
  offset : ℤ
  predDen : ℕ

def IntegerForm.den (f : IntegerForm) : ℤ := f.predDen + 1

def IntegerForm.rational (f : IntegerForm) : Form :=
  ⟨(f.coeff.x:ℚ)/f.den, (f.coeff.y:ℚ)/f.den, (f.coeff.z:ℚ)/f.den, (f.offset:ℚ)/f.den⟩

def IntegerForm.test (f : IntegerForm) (p : Vertex) (num den : ℤ) : Bool :=
  decide ((f.coeff.dot p.toVec + f.offset * p.den) * den = num * (p.den * f.den))

private theorem eval_of_test {f : IntegerForm} {p : Vertex} {num den : ℤ}
    (pos : 0 < den) (h : f.test p num den = true) :
    f.rational.eval p.point = (num : ℚ) / den := by
  have H : (f.coeff.dot p.toVec + f.offset * p.den) * den = num * (p.den * f.den) :=
    of_decide_eq_true h
  have Hq : (((f.coeff.x : ℚ)*p.x + (f.coeff.y : ℚ)*p.y + (f.coeff.z : ℚ)*p.z) +
      (f.offset : ℚ)*p.den) * den = (num : ℚ) * (p.den * f.den) := by
    exact_mod_cast H
  have hd : (den : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have hp : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.den_pos.ne'
  have hf : (f.den : ℚ) ≠ 0 := by
    exact_mod_cast (show f.den ≠ 0 by unfold IntegerForm.den; omega)
  change _ / (f.den : ℚ) * (_ / (p.den : ℚ)) + _ / _ * (_ / _) +
    _ / _ * (_ / _) + _ / _ = _
  field_simp
  linear_combination Hq

def checkLists (m : Fin 3 → IntegerForm) : List Vertex → List Vertex → Bool
  | [], [] => true
  | p::ps, q::qs =>
    ((m 0).test p q.x q.den && (m 1).test p q.y q.den && (m 2).test p q.z q.den) && checkLists m ps qs
  | _, _ => false

private theorem map_eq_of_check {m : Fin 3 → IntegerForm} {p q}
    (h : checkLists m p q = true) :
    (p.map Vertex.point).map (evaluate (fun i => (m i).rational)) = q.map Vertex.point := by
  induction p generalizing q with
  | nil => cases q <;> first | rfl | contradiction
  | cons a p ih =>
    cases q with
    | nil => contradiction
    | cons b q =>
      obtain ⟨headChecks,tailChecks⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hxy,h₂⟩ := Bool.and_eq_true_iff.mp headChecks
      obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hxy
      have head : evaluate (fun i => (m i).rational) a.point = b.point := by
        funext i
        fin_cases i
        · exact eval_of_test b.den_pos h₀
        · exact eval_of_test b.den_pos h₁
        · exact eval_of_test b.den_pos h₂
      simp only [List.map_cons,head,ih tailChecks]

theorem run_eq {p q : List Vertex} (rs : List Row) (m : Fin 3 → IntegerForm)
    (matrix : rs.foldl update identityRows = fun i => (m i).rational)
    (h : checkLists m p q = true) :
    run (p.map Vertex.point) rs = q.map Vertex.point := by
  have idRows : evaluate identityRows = id := by
    funext v i
    fin_cases i <;> simp [evaluate,identityRows,Form.eval]
  have H := run_matrix (p.map Vertex.point) rs identityRows
  rw [idRows,List.map_id,matrix] at H
  exact H.trans (map_eq_of_check h)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerAlignment
