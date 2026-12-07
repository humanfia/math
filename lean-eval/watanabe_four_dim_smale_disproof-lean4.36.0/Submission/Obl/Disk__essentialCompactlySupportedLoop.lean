import Mathlib
import Submission.Lib.DiffeomorphismLoops
import Submission.Lib.FixedDisk
import Submission.Obl.Disk__nontrivialFundamentalGroup
import Submission.Obl.Disk__smoothRepresentative
import Submission.Obl.Disk__essentialCompactlySupportedLoop.FixedBall
import Submission.Obl.Disk__essentialCompactlySupportedLoop.SmoothTopology

open Submission.Lib.DiffeomorphismLoops
open Submission.Lib.FixedDisk
open scoped Manifold ContDiff

namespace Submission.Obl.Disk__essentialCompactlySupportedLoop

noncomputable section

local notation "I" => unitInterval
local notation "V₄" => EuclideanSpace ℝ (Fin 4)

/-- Record a diffeomorphism fixing the outside of the unit disk by its displacement. -/
private def ofPerm (g : Equiv.Perm V₄) (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g)
    (hinv : ContMDiff (𝓡 4) (𝓡 4) ∞ g.symm) (hfix : ∀ y, 1 < ‖y‖ → g y = y) :
    Space 4 := by
  let u : ContDiffMapSupportedIn V₄ V₄ ⊤ (ball 4) :=
    ⟨fun x ↦ g x - x, hg.contDiff.sub contDiff_id, fun x hx ↦ by
      have hout : x ∉ Metric.closedBall (0 : V₄) 1 := hx
      change g x - x = 0
      rw [hfix x (by simpa [Metric.mem_closedBall] using hout), sub_self]⟩
  let e : V₄ ≃ₘ[ℝ] V₄ := { toEquiv := g, contMDiff_toFun := hg, contMDiff_invFun := hinv }
  exact ⟨u, e, fun x ↦ by change g x = x + (g x - x); abel⟩

private theorem eval_ofPerm (g : Equiv.Perm V₄) (hg hinv hfix) (x : V₄) :
    eval (ofPerm g hg hinv hfix) x = g x := by
  change x + (g x - x) = g x
  abel

private theorem disk_ext {a b : Space 4} (h : ∀ x, eval a x = eval b x) : a = b :=
  Subtype.ext (ContDiffMapSupportedIn.ext fun x ↦ add_left_cancel (h x))

private theorem fixed_by_diskLoop (q : Path (identity 4) (identity 4)) (f : EuclideanLoop)
    (hf : ∀ t x, f.perm t x = eval (q t) x) : SupportedInBall 1 f.perm := by
  intro t x hx
  have hout : x ∉ ball 4 := by
    change x ∉ Metric.closedBall 0 1
    simpa [Metric.mem_closedBall] using hx
  rw [hf, eval, (q t).val.zero_on_compl hout]
  exact add_zero _

/-- A unit-disk-supported smooth contraction induces a homotopy of based paths in
the disk diffeomorphism space. The homotopy parameter is the first argument of
`Path.Homotopy` and the second argument of `Deformation.perm`. -/
theorem homotopic_refl_of_inBall (q : Path (identity 4) (identity 4))
    (f : EuclideanLoop) (hf : ∀ t x, f.perm t x = eval (q t) x)
    (h : Deformation f) (h₁ : h.IsContraction) (hfix : SupportedInBall 1 h.perm) :
    q.Homotopic (Path.refl (identity 4)) := by
  have hs (b : I × I) : ContMDiff (𝓡 4) (𝓡 4) ∞ (h.perm b) :=
    h.smooth.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
  have hi (b : I × I) : ContMDiff (𝓡 4) (𝓡 4) ∞ (h.perm b).symm :=
    h.smooth_inv.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
  let d (b : I × I) := ofPerm (h.perm b) (hs b) (hi b) (hfix b)
  have hd (b : I × I) (x : V₄) : eval (d b) x = h.perm b x := eval_ofPerm ..
  let J := (𝓡∂ 1).prod (𝓡∂ 1)
  have hu : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
      (fun z : (I × I) × V₄ ↦ (d z.1).val z.2) :=
    (h.smooth.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))).sub contMDiff_snd
  have hc : Continuous d := by
    apply Continuous.subtype_mk
    apply continuous_supported_of_spatial_derivatives
    intro i
    exact (smooth_spatial_iteratedFDeriv (fun b x ↦ (d b).val x) hu i).continuous
  refine ⟨{ toFun := fun z ↦ d z.swap
            continuous_toFun := hc.comp continuous_swap
            map_zero_left := fun t ↦ disk_ext fun x ↦ ?_
            map_one_left := fun t ↦ disk_ext fun x ↦ ?_
            prop' := fun s t ht ↦ ?_ }⟩
  · exact (hd (t, 0) x).trans (by rw [h.initial, hf]; rfl)
  · change eval (d (t, 1)) x = eval (identity 4) x
    rw [hd, h₁]
    exact (add_zero x).symm
  · change d (t, s) = q t
    have ht' : t = 0 ∨ t = 1 := ht
    rcases ht' with rfl | rfl
    · rw [q.source]
      exact disk_ext fun x ↦ (hd _ x).trans (by rw [h.left]; exact (add_zero x).symm)
    · rw [q.target]
      exact disk_ext fun x ↦ (hd _ x).trans (by rw [h.right]; exact (add_zero x).symm)

end

end Submission.Obl.Disk__essentialCompactlySupportedLoop

open Submission.Obl.Disk__essentialCompactlySupportedLoop in
theorem Submission.Disk.essentialCompactlySupportedLoop : ∃ f : Submission.Lib.DiffeomorphismLoops.EuclideanLoop, Submission.Lib.DiffeomorphismLoops.HasCommonCompactSupport f.perm ∧ ¬ ∃ h : Submission.Lib.DiffeomorphismLoops.Deformation f, h.IsContraction ∧ Submission.Lib.DiffeomorphismLoops.HasCommonCompactSupport h.perm := by
  have := Submission.Disk.nontrivialFundamentalGroup
  obtain ⟨c, hc⟩ := exists_ne (1 : FundamentalGroup (Space 4) (identity 4))
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.toPath
  obtain ⟨q, f, hpq, hf⟩ := Submission.Disk.smoothRepresentative p
  have hball := fixed_by_diskLoop q f hf
  refine ⟨f, (compactSupport_iff_exists_radius f.perm).mpr ⟨1, zero_lt_one, hball⟩, ?_⟩
  intro h
  obtain ⟨k, h₁, hfix⟩ := (compactContraction_iff_inBall f zero_lt_one hball).mp h
  have hnull := hpq.trans (homotopic_refl_of_inBall q f hf k h₁ hfix)
  apply hc
  exact congrArg FundamentalGroup.fromPath (hp.symm.trans (Path.Homotopic.Quotient.eq.mpr hnull))
