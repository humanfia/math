import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Concordance
import Submission.Obl.Piccirillo__realizeTorusWindingPL
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

/-! Replace a tube map by a PL winding representative, then correct its boundary
values on the collar outside the open half-depth tube. -/

open LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Lib.SolidTorusSlopes (Torus boundaryPoint)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

theorem Submission.Piccirillo.fillModelSolidTorusBoundary : ∀ u : Submission.Lib.PolyhedralTorus.tube ≃ₜ Submission.Lib.PolyhedralTorus.tube, ∃ v : Submission.Lib.PolyhedralTorus.tube ≃ₜ Submission.Lib.PolyhedralTorus.tube, (∀ x : Submission.Lib.PolyhedralTorus.tube, x.val ∈ frontier Submission.Lib.PolyhedralTorus.tube → v x = u x) ∧ Submission.Lib.PolyhedralPairs.Carries v Submission.Lib.PolyhedralTorus.core Submission.Lib.PolyhedralTorus.core ∧ ∃ U : Set LeanEval.KnotTheory.R3, IsOpen U ∧ Submission.Lib.PolyhedralTorus.core ⊆ U ∧ U ⊆ Submission.Lib.PolyhedralTorus.tube ∧ Submission.Lib.PolyhedralTorus.HasAffineFormulas v U := by
  intro u
  obtain ⟨b, hub⟩ := exists_boundary_action u
  obtain ⟨e, d, k, hb⟩ := winding_of_action u b hub
  obtain ⟨p, c, hpc, hc, hcore, hpl⟩ := Submission.Piccirillo.realizeTorusWindingPL e d k
  let discrepancy := b.trans c.symm
  have hcancel : (c.symm : C(Torus,Torus)).comp (c : C(Torus,Torus)) = ContinuousMap.id Torus :=
    ContinuousMap.ext (fun z => c.symm_apply_apply z)
  have hdis : ContinuousMap.Homotopic (ContinuousMap.id Torus) (discrepancy : C(Torus,Torus)) := by
    have h := (ContinuousMap.Homotopic.refl (c.symm : C(Torus,Torus))).comp (hc.trans hb)
    rwa [hcancel] at h
  obtain ⟨K, h₀, h₁⟩ := Submission.Piccirillo.concordanceOfTorusHomotopy discrepancy hdis
  obtain ⟨g, hg, hfix⟩ := extend_concordance discrepancy K h₀ h₁
  refine ⟨g.trans p, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := boundaryChart.surjective ⟨x,hx⟩
    obtain rfl : boundaryPoint z = x := congrArg Subtype.val hz
    rw [Homeomorph.trans_apply, hg z, hpc, hub]
    simp only [discrepancy, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · have fixed (x : tube) (hx : x.val ∈ core) : g x = x := by
      apply hfix
      rw [show depth x.val = 0 from hx]
      norm_num
    intro x
    apply Iff.trans _ (hcore (g x))
    constructor
    · intro hx
      rwa [fixed x hx]
    · intro hx
      simpa only [g.injective (fixed (g x) hx)] using hx
  · refine ⟨{x : R3 | depth x < 1/2}, isOpen_lt continuous_depth continuous_const, ?_, ?_, ?_⟩
    · intro x hx
      change depth x < 1/2
      rw [show depth x = 0 from hx]
      norm_num
    · intro x hx
      exact (show depth x < 1/2 from hx).le.trans (by norm_num)
    · obtain ⟨F,hF⟩ := hpl
      refine ⟨F, fun x hx => ?_⟩
      rw [Homeomorph.trans_apply, hfix x (show depth x < 1/2 from hx).le]
      exact hF x x.property
