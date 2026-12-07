-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.PolygonChecks
import Submission.Lib.KirbyPictures

namespace Submission.Lib.ConwayKirbyFrames

open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures Submission.Lib.KirbyMovieChecks

/-- A nonzero two-coordinate minor certifies independence of a cone face. -/
def faceRegular (o : Point) (e : Edge) : Bool :=
  decide (∃ i j, (e.1 i - o i) * (e.2 j - o j) - (e.1 j - o j) * (e.2 i - o i) ≠ 0)

/-- Each cone face is transverse to the second loop at every hit. -/
def coneTest (o : Point) (p q : Loop) : Bool :=
  (edges p).all (fun e => faceRegular o e && (edges q).all (fun f =>
    decide (piercing o e f ≠ 0) || (Cell.triangle o e.1 e.2).separated (Cell.edge f))) &&
    decide (((edges p).map (fun e => ((edges q).map (piercing o e)).sum)).sum = 0)

theorem balancedCone_of_test {p q : Loop} {o : Point} (hp : Simple p) (hq : Simple q)
    (hd : Disjoint (locus p) (locus q)) (ht : coneTest o p q = true) : BalancedCone p q := by
  obtain ⟨ha, hz⟩ := Bool.and_eq_true_iff.mp ht
  refine ⟨hp, hq, hd, o, ?_, ?_, of_decide_eq_true hz⟩
  · intro e he
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha e he)).1
    obtain ⟨i,j,hij⟩ := of_decide_eq_true (p := ∃ i j, _) h
    exact triangle_independent i j hij
  · intro e he f hf
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha e he)).2
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h f hf) with h' | h'
    · exact Or.inl (of_decide_eq_true h')
    · exact Or.inr (Cell.triangle_points .. ▸ Cell.edge_points .. ▸ Cell.disjoint_of_separated h')

end Submission.Lib.ConwayKirbyFrames
