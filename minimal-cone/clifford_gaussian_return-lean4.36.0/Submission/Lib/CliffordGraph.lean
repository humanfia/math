import Submission.Lib.CliffordGraph.Geometry
import Submission.Lib.CliffordGraph.Kernel
import Submission.Lib.CliffordGraph.Prescription

/-! # Lifting signed block-difference graphs

Adapted from: here:o001
Basic, Geometry, Kernel and solution are from x0006 at 77dec41, Motion at 49fc620.
Scalar relates these coordinates to the angular equation via the squared radius.
Prescription defines the forced equation, geometric margins and linear tests.

The nonlinear equation is tested on a compact subset of the plane. The
spectral condition concerns odd restrictions of smooth signed variations.
The Jacobi equation only needs to be checked in the interior. -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordPolynomial (jacobi)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph


theorem solution {g : Scalar} (hg : Shape g) (he : Equation g) (hn : Spectral g) :
    Admissible (profile g) ∧ Transverse (profile g) ∧ Solves 0 (profile g) ∧
      Nondegenerate (profile g) :=
  ⟨admissible hg,transverse hg,solves hg he,nondegenerate hg (regular hg) he hn⟩
