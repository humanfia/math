import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.RegularCone

/-! Barycentric coordinates of the intersection of two oriented triangles. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (disk_weights disk bary)

namespace TrianglePair

abbrev Weights := Fin 3 → ℚ

def total (w : Weights) : ℚ := w 0 + w 1 + w 2

def evaluate (A : Triangle) (w : Weights) : Point := w 0 • A 0 + w 1 • A 1 + w 2 • A 2

def opposite (A : Triangle) (i : Fin 3) : Edge := (A (i+1), A (i+2))

/-- Both triples represent the same point in the planes of the two triangles. -/
structure Meet (A B : Triangle) (w z : Weights) : Prop where
  left_sum : total w = 1
  right_sum : total z = 1
  eq : evaluate A w = evaluate B z

theorem Meet.symm {A B : Triangle} {w z : Weights} (m : Meet A B w z) : Meet B A z w :=
  ⟨m.right_sum,m.left_sum,m.eq.symm⟩

def flux (A B : Triangle) (i : Fin 3) : ℤ :=
  piercing (B 0) (B 1, B 2) (opposite A i)

/-- The cofactors of the two normals give a common displacement in their planes. -/
def speed (A B : Triangle) (i : Fin 3) : ℚ :=
  triple (B 1-B 0) (B 2-B 0) ((opposite A i).2 - (opposite A i).1)

theorem total_speed (A B : Triangle) : total (speed A B) = 0 := by
  dsimp [speed,total,opposite,triple]
  ring

private theorem drift (A B : Triangle) :
    evaluate A (speed A B) = -evaluate B (speed B A) := by
  ext k
  fin_cases k <;> dsimp [evaluate,speed,opposite,triple] <;> ring

theorem Meet.shift {A B : Triangle} {w z : Weights} (m : Meet A B w z) (t : ℚ) :
    Meet A B (w + t • speed A B) (z - t • speed B A) := by
  have T (u v : Weights) : total (u + t • v) = total u + t*total v := by dsimp [total]; ring
  have E (C : Triangle) (u v : Weights) : evaluate C (u+t • v) = evaluate C u + t • evaluate C v := by
    dsimp [evaluate]; module
  have N (C : Triangle) (v : Weights) : evaluate C (-v) = -evaluate C v := by dsimp [evaluate]; module
  rw [sub_eq_add_neg,← smul_neg]
  constructor
  · simp [T,m.left_sum,total_speed]
  · rw [T,m.right_sum,show total (-speed B A) = -total (speed B A) by dsimp [total]; ring,
      total_speed]; ring
  · rw [E,E,N,m.eq,drift]

private def edgeWeights (i : Fin 3) (t : ℚ) : Weights :=
  fun k => if k = i+1 then 1-t else if k = i+2 then t else 0

private def faceWeights (u v : ℚ) : Weights := ![1-u-v,u,v]

private theorem edge_eval (A : Triangle) (i : Fin 3) (t : ℚ) :
    evaluate A (edgeWeights i t) = (1-t) • (opposite A i).1 + t • (opposite A i).2 := by
  fin_cases i <;> norm_num [evaluate,edgeWeights,opposite,Fin.reduceFinMk]
  abel

private theorem face_eval (B : Triangle) (u v : ℚ) :
    evaluate B (faceWeights u v) = (1-u-v) • B 0 + u • B 1 + v • B 2 := rfl

private theorem face_weights_eq {z : Weights} (h : total z = 1) : z = faceWeights (z 1) (z 2) := by
  ext j
  fin_cases j <;> dsimp [faceWeights,total] at *
  linarith

private theorem edge_weights_eq {w : Weights} {i : Fin 3} (h : total w = 1) (hi : w i = 0) :
    w = edgeWeights i (w (i+2)) := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [edgeWeights,total,Fin.reduceFinMk] at * <;> linarith

private theorem cramer (A B C Y : Point) :
    triple Y B C • A + triple A Y C • B + triple A B Y • C = triple A B C • Y := by
  ext k
  fin_cases k <;> dsimp [triple] <;> ring

private theorem coordinates_eq {A B C : Point} (hd : triple A B C ≠ 0)
    {u v t u' v' t' : ℚ} (h : u • A + v • B + t • C = u' • A + v' • B + t' • C) :
    u=u' ∧ v=v' ∧ t=t' := by
  have f (x y z : ℚ) :
      triple (x • A + y • B + z • C) B C = x * triple A B C ∧
      triple A (x • A + y • B + z • C) C = y * triple A B C ∧
      triple A B (x • A + y • B + z • C) = z * triple A B C := by
    dsimp [triple]
    constructor <;> [ring; constructor <;> ring]
  constructor
  · exact mul_right_cancel₀ hd (((f ..).1.symm.trans (congrArg (triple · B C) h)).trans (f ..).1)
  constructor
  · exact mul_right_cancel₀ hd (((f ..).2.1.symm.trans (congrArg (triple A · C) h)).trans (f ..).2.1)
  · exact mul_right_cancel₀ hd (((f ..).2.2.symm.trans (congrArg (triple A B) h)).trans (f ..).2.2)

private theorem params_of_piercing {o a b c d : Point} (hn : piercing o (a,b) (c,d) ≠ 0) :
    ∃ u v t : ℚ, 0 < u ∧ 0 < v ∧ u+v < 1 ∧ t ∈ Ioo 0 1 ∧
      triple (a-o) (b-o) (c-d) ≠ 0 ∧ c-o = u • (a-o) + v • (b-o) + t • (c-d) := by
  let A := a-o
  let B := b-o
  let C := c-d
  let Y := c-o
  let D := triple A B C
  let u := triple Y B C / D
  let v := triple A Y C / D
  let t := triple A B Y / D
  have H : D ≠ 0 ∧ 0 < u ∧ 0 < v ∧ u+v < 1 ∧ 0 < t ∧ t < 1 := by
    by_contra h
    exact hn (ite_eq_right_of_eq_false _ _ (eq_false h))
  obtain ⟨hd,hu,hv,hs,h₀,h₁⟩ := H
  refine ⟨u,v,t,hu,hv,hs,⟨h₀,h₁⟩,hd,?_⟩
  change Y = u • A + v • B + t • C
  calc
    _ = D⁻¹ • (D • Y) := (inv_smul_smul₀ hd Y).symm
    _ = _ := by rw [← cramer A B C Y]; simp [u,v,t,div_eq_inv_mul,smul_add,smul_smul]

theorem piercing_reverse (o a b c d : Point) :
    piercing o (a,b) (d,c) = -piercing o (a,b) (c,d) := by
  have rev (x y : Point) (hn : piercing o (a,b) (x,y) ≠ 0) :
      piercing o (a,b) (y,x) = -piercing o (a,b) (x,y) := by
    obtain ⟨u,v,t,hu,hv,hs,ht,hD,he⟩ := params_of_piercing hn
    have hneg : triple (a-o) (b-o) (y-x) = -triple (a-o) (b-o) (x-y) := by dsimp [triple]; ring
    have he' : y-o = u • (a-o) + v • (b-o) + (1-t) • (y-x) := by
      linear_combination (norm := module) he
    rw [piercing_of_parameters hD he hu hv hs ht,
      piercing_of_parameters (hneg ▸ neg_ne_zero.mpr hD) he' hu hv hs
        (show 1-t ∈ Ioo 0 1 by constructor <;> linarith [ht.1,ht.2]),hneg]
    rcases lt_or_gt_of_ne hD with hn|hp <;> simp [*,not_lt_of_gt]
  by_cases h : piercing o (a,b) (c,d) = 0
  · by_cases h' : piercing o (a,b) (d,c) = 0
    · simp [h,h']
    · linarith only [rev d c h']
  · exact rev c d h

theorem piercing_zero_of_clear {o a b c d : Point}
    (h : Disjoint (disk o a b) (segment ℚ c d)) : piercing o (a,b) (c,d) = 0 := by
  by_contra hn
  obtain ⟨u,v,t,hu,hv,hs,ht,_,he⟩ := params_of_piercing hn
  let x := (1-t) • c + t • d
  have hseg : x ∈ segment ℚ c d := ⟨1-t,t,by linarith [ht.2],ht.1.le,by ring,rfl⟩
  apply disjoint_left.mp h _ hseg
  apply disk_weights.mpr
  refine ⟨1-u-v,u,v,by linarith,hu.le,hv.le,by ring,?_⟩
  dsimp [x,bary]
  linear_combination (norm := module) he

structure Contact (A B : Triangle) (i : Fin 3) where
  w : Weights
  z : Weights
  meet : Meet A B w z
  zero : w i = 0
  left_pos : ∀ j, j ≠ i → 0 < w j
  right_pos : ∀ j, 0 < z j
  transverse : speed A B i ≠ 0
  value : flux A B i = if 0 < speed A B i then 1 else -1
  unique : ∀ w' z', Meet A B w' z' → w' i = 0 → w' = w ∧ z' = z

theorem contact_of_flux {A B : Triangle} {i : Fin 3} (hn : flux A B i ≠ 0) :
    Nonempty (Contact A B i) := by
  let e := opposite A i
  obtain ⟨u,v,t,hu,hv,hs,ht,hD,eqn⟩ := params_of_piercing (a := B 1) (b := B 2)
    (c := e.1) (d := e.2) hn
  have de : triple (B 1-B 0) (B 2-B 0) (e.1-e.2) = -speed A B i := by
    dsimp [speed,e,triple]; ring
  have hi0 : edgeWeights i t i = 0 := by fin_cases i <;> norm_num [edgeWeights,Fin.reduceFinMk]
  have hspeed : speed A B i ≠ 0 := fun h => hD (by simp [de,h])
  refine ⟨⟨edgeWeights i t, faceWeights u v, ⟨?_,?_,?_⟩, hi0, ?_,?_,hspeed,?_,?_⟩⟩
  · fin_cases i <;> norm_num [total,edgeWeights,Fin.reduceFinMk]
  · dsimp [total,faceWeights]; ring
  · rw [edge_eval,face_eval]
    change (1-t) • e.1 + t • e.2 = _
    linear_combination (norm := module) eqn
  · intro j hj
    fin_cases i <;> fin_cases j <;> norm_num [edgeWeights,Fin.reduceFinMk] at * <;> linarith [ht.1,ht.2]
  · intro j
    fin_cases j <;> dsimp [faceWeights] <;> linarith
  · change piercing _ _ (e.1,e.2) = _
    simp only [piercing_of_parameters hD eqn hu hv hs ht, de,neg_neg_iff_pos]
  · intro w z m hz
    have E := m.eq
    rw [edge_weights_eq m.left_sum hz,edge_eval,face_weights_eq m.right_sum,face_eval] at E
    let r := w (i+2)
    change (1-r) • e.1 + r • e.2 = _ at E
    have En : z 1 • (B 1-B 0) + z 2 • (B 2-B 0) + r • (e.1-e.2) =
        u • (B 1-B 0) + v • (B 2-B 0) + t • (e.1-e.2) := by
      linear_combination (norm := module) eqn - E
    obtain ⟨h₁,h₂,h₃⟩ := coordinates_eq hD En
    exact ⟨(edge_weights_eq m.left_sum hz).trans (congrArg (edgeWeights i) h₃),
      (face_weights_eq m.right_sum).trans (by rw [h₁,h₂])⟩

def Regular (A B : Triangle) : Prop := ∀ i, flux A B i ≠ 0 ∨
  Disjoint (disk (B 0) (B 1) (B 2)) (segment ℚ (opposite A i).1 (opposite A i).2)

theorem flux_ne_of_zero {A B : Triangle} (h : Regular A B) {i : Fin 3} {w z : Weights}
    (m : Meet A B w z) (hw : ∀ k, 0 ≤ w k) (hz : ∀ k, 0 ≤ z k) (hi : w i = 0) :
    flux A B i ≠ 0 := by
  apply (h i).resolve_right
  intro hd
  have hx : evaluate B z ∈ disk (B 0) (B 1) (B 2) :=
    disk_weights.mpr ⟨z 0,z 1,z 2,hz 0,hz 1,hz 2,m.right_sum,rfl⟩
  apply disjoint_left.mp hd hx
  rw [← m.eq,edge_weights_eq m.left_sum hi,edge_eval]
  let t := w (i+2)
  refine ⟨1-t,t,?_,hw _,by ring,rfl⟩
  have H := hw (i+1)
  rw [edge_weights_eq m.left_sum hi] at H
  simpa [edgeWeights,t] using H

end TrianglePair
end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
