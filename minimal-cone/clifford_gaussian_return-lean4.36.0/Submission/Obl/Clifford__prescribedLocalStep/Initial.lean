import Submission.Obl.Clifford__prescribedLocalStep.Ambient

/-! # The prescribed equation at the starting profile -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph Submission.Lib.CliffordJets
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep
variable {H U V W : Profile} {f g k : Scalar} {t : ℝ} {p : Point}

theorem initial (hg : Shape g) (he : Prescribed f t g) : Forced f t (profile g) := by
  intro p hs hp hz
  obtain ⟨hd,S,hsign,hm⟩ := represent hs hp hz
  have hv := profile_variation hg
  have hq : Q (profile g) p = Q (profile g) (chart g (coord p)) := by
    delta Q
    conv => lhs; rw [← hm]
    rw [gx_closed hv S (rad_pos hp) (chart_nonneg hd) (chart_ne hd), hsign, one_smul, S.iso]
  have heq := sub_eq_zero.mp (he _ hd)
  rw [force, hq]
  conv => lhs; rw [← hm]
  rw [eq_closed hv S (rad_pos hp) (chart_nonneg hd) (chart_ne hd),
    hsign, residual_eq hg.smooth hd, heq]
  ring

end Submission.Obl.Clifford__prescribedLocalStep
