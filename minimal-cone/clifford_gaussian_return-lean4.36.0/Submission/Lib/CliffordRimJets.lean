import Submission.Lib.CliffordRim

/-! # First commutators of a quasilinear equation in physical height

In the equation for a word derivative, retain the first-order part of
the linearization and every term in which exactly one derivative lands
on a principal coefficient. The remaining expression is to be bounded
using the jet of the same order, before any coercivity estimate.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim
open Submission.Lib.CliffordSamples (Word partials coord)

def Size (m : ℕ) (V : Profile) (p : Point) (M : ℝ) :=
  1 ≤ M ∧ ∀ j ≤ m, ‖iteratedFDeriv ℝ j V p‖ ^ 2 ≤ M

def component : Index → (Point →L[ℝ] ℝ)
  | none => ContinuousLinearMap.snd ℝ X ℝ
  | some i => coord i

def principal (L : Law) (l t : ℝ) (u : Profile) (i j : Index) (p : Point) : ℝ :=
  L.entry (p,l,t,u p,fderiv ℝ u p) i j

/-- Partial derivative in the slope argument, with the Hessian held fixed. -/
def drift (L : Law) (l t : ℝ) (u : Profile) (p : Point) (i : Index) : ℝ :=
  deriv (fun r : ℝ =>
    let z : Args := (p,l,t,u p,fderiv ℝ u p + r • component i)
    (∑ a, ∑ b, L.entry z a b * partials u [a,b] p) + L.lower z) 0

/-- A row of the differentiated system with the first commutator.
The sum over positions counts repeated letters with their multiplicities. -/
def row (L : Law) (l t : ℝ) (u W : Profile) (p : Point) (w : Word) : ℝ :=
  (∑ i, ∑ j, principal L l t u i j p * partials W (i :: j :: w) p) +
    (∑ i, drift L l t u p i * partials W (i :: w) p) +
    ∑ k : Fin w.length, ∑ i, ∑ j,
      partials (principal L l t u i j) [w.get k] p *
        partials W (i :: j :: w.eraseIdx k.val) p

/-- A bound on the rows by a constant times one plus the jet size. -/
def Remainder (L : Law) (l t : ℝ) (u W : Profile) (p : Point) (n : ℕ) (C : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → (∀ w : Word, w.length ≤ n → |partials W w p| ≤ M) →
    ∀ w : Word, w.length ≤ n → |row L l t u W p w| ≤ C * M

end Submission.Lib.CliffordRimJets
