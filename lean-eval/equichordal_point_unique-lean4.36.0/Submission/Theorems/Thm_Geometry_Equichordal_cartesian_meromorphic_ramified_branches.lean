import Submission.P2M.Sol_38704b669b26411f9a7597d75a407f6e
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_meromorphic_ramified_branches (b a : ℂ) (p : ℂ → ℂ × ℂ) (m : ℤ)
    (hp1 : MeromorphicAt (fun z => (p z).1) a)
    (hp2 : MeromorphicAt (fun z => (p z).2) a)
    (hm : meromorphicOrderAt (fun z => affineDiscriminant b (p z)) a =
      (m : WithTop ℤ)) :
    ∃ (r : ℂ → ℂ) (q : ℂ → ℂ × ℂ),
      MeromorphicAt r 0 ∧ meromorphicOrderAt r 0 = (m : WithTop ℤ) ∧
      (∀ z, r (-z) = (-1 : ℂ) ^ m * r z) ∧
      MeromorphicAt (fun z => (q z).1) 0 ∧
      MeromorphicAt (fun z => (q z).2) 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        r z ≠ 0 ∧ r z ^ 2 = affineDiscriminant b (p (a + z ^ 2)) ∧
        q z = (-(p (a + z ^ 2)).1 + ((p (a + z ^ 2)).1 - b) / r z,
          -(p (a + z ^ 2)).2 + (p (a + z ^ 2)).2 / r z) ∧
        q z ≠ -(2 : ℂ) • p (a + z ^ 2) - q z ∧
        ∀ q' : ℂ × ℂ, CartesianAffineRelation b (p (a + z ^ 2)) q' ↔
          q' = q z ∨ q' = -(2 : ℂ) • p (a + z ^ 2) - q z := by
  first
    | (revert b a p m hp1 hp2 hm; exact @_root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution)
    | (revert b a p m hp1 hp2 hm; exact no_implicit_lambda% _root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution)
    | (revert b a p m hp1 hp2 hm; exact _root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution)
    | (apply _root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution <;> assumption)
    | exact _root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution
    | (intros; apply _root_.P2M_Sol_38704b669b26411f9a7597d75a407f6e.solution <;> assumption)
