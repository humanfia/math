/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalJointSupport.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalJointSupport.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.SourceJointSupport

/-! The descendant census applied to the literal original path. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells

noncomputable section

def originalSupportPackets {W : ℕ} (p : OriginalPath W) : Support.PathPackets W :=
  ⟨p.C,p.lev,p.par,p.world,p.bin,p.center,p.velocity,p.frame,p.test,p.assigned,p.counted,p.lists⟩

def originalSupportBase {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (z : Incidence) :
    Fin 3 → ℝ :=
  Support.affineBase
    (Support.frameIntercept (p.T (p.lev b)) (p.center b) (p.velocity b) (p.frame b))
    (Support.frameVelocity (p.T (p.lev b)) (p.velocity b) (p.frame b)) z

/-- This is a census of the actual original descendants. Its profile
increment and all original determinant/time factors remain explicit.
The only mesh premises make the physical quadratic comparison accurate. -/
theorem original_joint_support {W m Mp Dp : ℕ} {p : OriginalPath W}
    {Nk L κ₁ δ₀ σp : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp) (hN : 1 ≤ Nk)
    (b o : Fin p.C) (hwo : p.world o = p.world b) (hB : 0 < B (p.world b))
    (n : ℕ) (hn : p.lev b+n < m)
    (S : Set Incidence) (hSb : S ⊆ p.counted b) (hSo : S ⊆ p.counted o)
    (hSopen : ∀ z ∈ S, (p.bin b:ℝ)/(2:ℝ)^p.T (p.lev b) < z.2 ∧
      z.2 < ((p.bin b:ℝ)+1)/(2:ℝ)^p.T (p.lev b))
    (hSterm : ∀ z ∈ S, ∃ b', p.lev b'=m-1 ∧ p.world b'=p.world b ∧ z ∈ p.counted b')
    {bm width : ℝ} (hbm : 0 < bm) (hwidth : 0 < width)
    (hmdo : delta Nk (p.r (p.lev b+n)) ≤ delta Nk (p.r (p.lev o)))
    (hresolve : bm ≤ ((2:ℝ)^p.T (p.lev b))⁻¹ *
      (2*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L)+2*p.κ) *
      ((2:ℝ)^p.T (p.lev b)/(2:ℝ)^p.T (p.lev b+n)))
    (hδ1 : bm*(Nk^Mp+2*p.κ+1) ≤ 1)
    (hsmall1 : 162*Nk^Mp*(1+2*Nk^Mp)^2*(bm*(Nk^Mp+2*p.κ+1)) ≤ B (p.world b)/(2*p.κ))
    (hsmall2 : 162*Nk^Mp*(1+2*Nk^Mp)^2*(bm*(Nk^Mp+2*p.κ+1)) ≤ delta Nk (p.r (p.lev b+n))) :
    ∃ Sj : Finset (Fin 4 → ℤ),
      (Sj.card:ℝ)*bm^3 ≤
        432*(2*((1+6*p.κ^3+18*p.κ^5)*delta Nk (p.r (p.lev b+n))/width)+2) *
          (((2:ℝ)^p.T (p.lev b))⁻¹ *
            (2*p.κ^3*Nk^(p.nw (p.lev b)+δ₀*L)+2*p.κ))^3 * p.κ^2 *
          Nk^((f (p.r (p.lev b+n))-f (p.r (p.lev b)))+
            (p.nw (p.lev b+n)-p.nw (p.lev b))+2*(δ₀*L)) ∧
      ∀ z ∈ S, jointCode bm width (originalSupportBase p b z)
        (eval (point z.1 z.2) (p.test o)) ∈ Sj := by
  have hp' : (originalSupportPackets p).Valid Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp
      p.r p.T p.nw p.κ := hp
  simpa only [originalSupportPackets,originalSupportBase,Support.mesh,delta,
    Submission.Obl.k4_quadratic_finite_greedy_cover.δ,
    show (216:ℝ)*2=432 by norm_num] using
    Support.PathPackets.source_joint_support hp' hN b o hwo hB n hn S hSb hSo hSopen hSterm
      hbm hwidth hmdo hresolve hδ1 hsmall1 hsmall2

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
