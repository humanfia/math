import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnchoredHistories

namespace Geometry.Equichordal

open Metric Set

instance cartesianProjectiveHistoryT2 (b : ℂ) (n : ℕ) [T2Space CP2] :
    T2Space (CartesianProjectiveHistory b n) :=
  inferInstanceAs (T2Space {h : Fin (n + 1) → CP2 //
    ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)})

instance cartesianProjectiveHistorySecondCountable (b : ℂ) (n : ℕ)
    [SecondCountableTopology CP2] : SecondCountableTopology (CartesianProjectiveHistory b n) :=
  inferInstanceAs (SecondCountableTopology {h : Fin (n + 1) → CP2 |
    ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)})

instance anchoredProjectiveHistoryT2 {B : Type*} [TopologicalSpace B] [T2Space B]
    [T2Space CP2] (b : ℂ) (φ : B → CP2) (n : ℕ) :
    T2Space (AnchoredProjectiveHistory b φ n) :=
  inferInstanceAs (T2Space {p : B × CartesianProjectiveHistory b n //
    p.2.val (Fin.last n) = φ p.1})

instance anchoredProjectiveHistorySecondCountable {B : Type*} [TopologicalSpace B]
    [SecondCountableTopology B] [SecondCountableTopology CP2]
    (b : ℂ) (φ : B → CP2) (n : ℕ) :
    SecondCountableTopology (AnchoredProjectiveHistory b φ n) :=
  inferInstanceAs (SecondCountableTopology {p : B × CartesianProjectiveHistory b n |
    p.2.val (Fin.last n) = φ p.1})

instance boundaryAnchoredHistoryTopology {cfg : GeneralizedConfig} (D : BoundaryFanData cfg)
    (n : ℕ) : TopologicalSpace (BoundaryAnchoredHistory D n) :=
  inferInstanceAs (TopologicalSpace (AnchoredProjectiveHistory (cfg.b : ℂ)
    (boundaryHistoryAnchor D) n))

instance boundaryAnchoredHistoryT2 {cfg : GeneralizedConfig} (D : BoundaryFanData cfg)
    (n : ℕ) [T2Space CP2] : T2Space (BoundaryAnchoredHistory D n) :=
  inferInstanceAs (T2Space (AnchoredProjectiveHistory (cfg.b : ℂ) (boundaryHistoryAnchor D) n))

instance boundaryAnchoredHistorySecondCountable {cfg : GeneralizedConfig} (D : BoundaryFanData cfg)
    (n : ℕ) [SecondCountableTopology CP2] : SecondCountableTopology (BoundaryAnchoredHistory D n) :=
  inferInstanceAs (SecondCountableTopology
    (AnchoredProjectiveHistory (cfg.b : ℂ) (boundaryHistoryAnchor D) n))

end Geometry.Equichordal
