import Submission.Lib.ConwayKirbyFrames.Cones

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.DirectCone

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Lib.KirbyMovieChecks Submission.Lib.ConwayKirbyFrames

/-- Reject even a boundary contact using the three homogeneous Cramer coordinates. -/
def misses (a b c y : Point) : Bool :=
  let d := triple a b c
  let t := triple a b y
  if d = 0 then decide (t ≠ 0)
  else
    decide (t/d < 0 ∨ 1 < t/d) ||
    let u := triple y b c / d
    let v := triple a y c / d
    decide (u < 0 ∨ v < 0 ∨ 1 < u+v)

private theorem includes {a b c y : Point} {u v t : ℚ}
    (he : y = u • a + v • b + t • c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v ≤ 1) (ht : t ∈ Icc (0:ℚ) 1) : misses a b c y = false := by
  let d := triple a b c
  have eqs : triple a b y = t*d ∧ triple y b c = u*d ∧ triple a y c = v*d := by
    subst y
    dsimp [d,triple]
    exact ⟨by ring,by ring,by ring⟩
  change (if d = 0 then decide (triple a b y ≠ 0) else _) = false
  by_cases hd : d=0
  · simp only [hd, ↓reduceIte, eqs.1, mul_zero]
    simp
  · simp only [hd, ↓reduceIte]
    rw [eqs.1, eqs.2.1, eqs.2.2]
    simp [d, show triple a b c ≠ 0 from hd, not_lt.mpr hu, not_lt.mpr hv,
      not_lt.mpr hs, not_lt.mpr ht.1, not_lt.mpr ht.2]

private theorem disjoint_of_misses {o : Point} {e f : Edge}
    (hm : misses (e.1-o) (e.2-o) (f.1-f.2) (f.1-o) = true) :
    Disjoint (convexHull ℚ ({o,e.1,e.2} : Set Point)) (segment ℚ f.1 f.2) := by
  rw [Set.disjoint_left, ←Cell.triangle_points]
  rintro z ⟨w,hw,hs,he⟩ hz
  rw [segment_eq_image] at hz
  obtain ⟨t,ht,he'⟩ := hz
  have hw' (i : Fin 3) : 0 ≤ w i := hw i
  rw [Fin.sum_univ_three] at hs he
  have hyp : f.1-o = w 1 • (e.1-o) + w 2 • (e.2-o) + t • (f.1-f.2) := by
    ext i
    have h := congrFun (he.trans he'.symm) i
    dsimp [Cell.triangle,Cell.closed] at h
    dsimp
    linear_combination -h + o i * hs
  have hh := includes hyp (hw' 1) (hw' 2) (by linarith [hw' 0]) ht
  simp_all

def test (o : Point) (p q : Loop) : Bool :=
  (edges p).all (fun e => faceRegular o e && (edges q).all (fun f =>
    misses (e.1-o) (e.2-o) (f.1-f.2) (f.1-o) || decide (piercing o e f ≠ 0) ||
      (Cell.triangle o e.1 e.2).separated (Cell.edge f))) &&
    decide (((edges p).map (fun e => ((edges q).map (piercing o e)).sum)).sum = 0)

theorem balanced {o : Point} {p q : Loop} (hp : Simple p) (hq : Simple q)
    (hd : Disjoint (locus p) (locus q)) (ht : test o p q = true) :
    BalancedCone p q := by
  obtain ⟨ha,hz⟩ := Bool.and_eq_true_iff.mp ht
  refine ⟨hp,hq,hd,o,?_,?_,of_decide_eq_true hz⟩
  · intro e he
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha e he)).1
    obtain ⟨i,j,hij⟩ := of_decide_eq_true (p := ∃ i j, _) h
    exact triangle_independent i j hij
  · intro e he f hf
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha e he)).2 f hf
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact Or.inr (disjoint_of_misses h)
    · exact Or.inl h
    · exact Or.inr (Cell.triangle_points .. ▸ Cell.edge_points .. ▸ Cell.disjoint_of_separated h)

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.DirectCone
