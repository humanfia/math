import Submission.P2M.Sol_1c462331f42c4ed3ad0408f58f61c054
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_punctured_continuous_branch_meromorphic (b a : ℂ) (p q : ℂ → ℂ × ℂ)
    (hp1 : MeromorphicAt (fun z => (p z).1) a)
    (hp2 : MeromorphicAt (fun z => (p z).2) a)
    (hq : ∀ᶠ z in 𝓝[≠] a, ContinuousAt q z)
    (hrel : ∀ᶠ z in 𝓝[≠] a, CartesianAffineRelation b (p z) (q z))
    (hD : meromorphicOrderAt (fun z => affineDiscriminant b (p z)) a ≠ ⊤) :
    MeromorphicAt (fun z => (q z).1) a ∧
      MeromorphicAt (fun z => (q z).2) a ∧
      MeromorphicAt (fun z => (affineRootCoordinate b (p z, q z)).2) a ∧
      ∀ᶠ z in 𝓝[≠] a,
        (affineRootCoordinate b (p z, q z)).2 ^ 2 = affineDiscriminant b (p z) := by
  first
    | (revert b a p q hp1 hp2 hq hrel hD; exact @_root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution)
    | (revert b a p q hp1 hp2 hq hrel hD; exact no_implicit_lambda% _root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution)
    | (revert b a p q hp1 hp2 hq hrel hD; exact _root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution)
    | (apply _root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution <;> assumption)
    | exact _root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution
    | (intros; apply _root_.P2M_Sol_1c462331f42c4ed3ad0408f58f61c054.solution <;> assumption)
