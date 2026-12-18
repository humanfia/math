import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordTransport
import Submission.Lib.CliffordPrescribedPath
import Submission.Obl.Clifford__prescribedLocalStep.Descent
import Submission.Obl.Clifford__prescribedLocalStep.Exclusion
import Submission.Obl.Clifford__prescribedLocalStep.Passage
import Submission.Obl.Clifford__prescribedLocalStep.Openness
import Submission.Obl.Clifford__prescribedLocalStep.Rim
import Submission.Obl.Clifford__prescribedLocalStep.Interior
import Submission.Obl.Clifford__prescribedCollar

/-! # A short downward step by regularization in an auxiliary dimension

Fix the tube width and the tail of scales from the estimates and the
local step. The trace test at the given graph yields one ratio of decrement
to graph amplitude at which neither obstruction occurs. The regularized
paths then reach their ends, and their limits descend to graphs.
-/

open Filter Set
open Submission.Lib.CliffordGraph Submission.Lib.CliffordPrescribedPath
open Submission.Obl.Clifford__prescribedLocalStep
open scoped Topology
set_option autoImplicit false

theorem Submission.Clifford.prescribedLocalStep : ∀ (f g : Submission.Lib.CliffordGraph.Scalar) (t : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → Submission.Lib.CliffordGraph.Shape g → t ∈ Set.Ioc (0 : ℝ) 1 → Submission.Lib.CliffordGraph.Prescribed f t g → Submission.Lib.CliffordTransport.KernelTest f t g → ∃ k : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd k ∧ Submission.Lib.CliffordGraph.Linearized f t g k 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ s ∈ Set.Ioo 0 (min ε t), ∃ h : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordTransport.Band (g + (-s) • k) (s*ε) h ∧ Submission.Lib.CliffordGraph.Prescribed f (t-s) h := by
  intro f g t hf hg ht he hk
  have hH := admissible hg
  have htH := transverse hg
  have hF : Submission.Lib.CliffordPrescribedPath.Forced f t (profile g) := initial hg he
  have hdet : DetectsAtZero f t (profile g) := detectsAtZero hf hg he hk
  -- One tube width for the estimates, the rim laws and the local step.
  obtain ⟨δ,hint,hrim,hcol,hopen⟩ :=
    ((Interior.prescribedInterior f t _ hf hH htH hF).and
      ((ForcedRim.rimLaws hf hH hF).and
        ((Submission.Clifford.prescribedCollar f t _ hf hH htH hF).and
          (openness f t _ hf hH htH hF)))).exists
  obtain ⟨N,hN,hi,hc,ho⟩ :=
    ((eventually_ge_atTop 2).and (hint.and ((hcol hrim).and hopen))).exists
  have hb := hc hi
  -- The ratio d excludes edge solutions and undetected edge directions.
  obtain ⟨d,hd,hclear⟩ := exclusion hf hH hF hdet δ N hb
  -- Each regularized path reaches its end. Pass to the Gaussian equation.
  obtain ⟨V,hv,hjb,hsol⟩ :=
    passage f t _ hf hH htH hF δ N hN hb d hd (by
      filter_upwards [hclear] with e hce k hA θ hθ hr
      obtain ⟨V,hV,hp⟩ := hr
      exact ho k e hA (e*d)
        ⟨mul_nonneg hA.2.2.1.le hd.1.le,mul_le_of_le_one_right hA.2.2.1.le hd.2⟩
        θ hθ V hV hp (hce k hA θ hθ V hV hp))
  exact descent hg ht.1 he V hv hjb hsol
