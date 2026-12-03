import Submission.Obl.hs304_finite_cw_no_edges_loops.FiniteInduction
import Submission.Obl.hs304_finite_cw_no_edges_loops.TopCellCover
import Submission.Obl.hs304_finite_cw_no_edges_loops.UnionCriterion
set_option linter.unusedVariables false

/-!
# `Submission.hs304_finite_cw_no_edges_loops`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_finite_cw_no_edges_loops`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_finite_cw_no_edges_loops/`
belong to this obligation.
-/

theorem Submission.hs304_finite_cw_no_edges_loops : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (C : Set Y) [Topology.CWComplex C] [Topology.CWComplex.Finite C], Subsingleton (Topology.CWComplex.cell C 0) → IsEmpty (Topology.CWComplex.cell C 1) → ∀ (x : C) (p : Path x x), Path.Homotopic p (Path.refl x) := by
  intro Y _ _ C _ _ hzero hone x p
  letI := hzero
  letI := hone
  letI : Nonempty C := ⟨x⟩
  haveI : SimplyConnectedSpace C :=
    Submission.Obl.hs304_finite_cw_no_edges_loops.simplyConnected_of_topCell_step
      (by
        intro D instCW instFinite a htop ha hD
        obtain ⟨U, V, hU, hV, hcover, hUsc, hVc, hInt⟩ :=
          Submission.Obl.hs304_finite_cw_no_edges_loops.topCell_cover D a htop ha
        haveI : SimplyConnectedSpace U := hUsc hD
        haveI : ContractibleSpace V := hVc
        haveI : PathConnectedSpace (U ∩ V : Set D) := hInt
        exact Submission.Obl.hs304_finite_cw_no_edges_loops.simplyConnected_union
          U V hU hV hcover) C
  exact SimplyConnectedSpace.paths_homotopic p (Path.refl x)
