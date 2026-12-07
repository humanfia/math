import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ConjugateMotion
import Submission.Lib.GermLocalization

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter Metric LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.GermLocalization
open Piccirillo__rectangularLinkOfGridReading (pieces_of_finitePL)
open scoped Topology unitInterval
noncomputable section

abbrev CompactAmbient (h : R3 ≃ₜ R3) : Prop := ∃ K : Set R3, IsCompact K ∧ EqOn h id Kᶜ

theorem CompactAmbient.of_change {h k : R3 ≃ₜ R3} (hh : CompactAmbient h) {C : Set R3}
    (hc : IsCompact C) (eq : EqOn k h Cᶜ) : CompactAmbient k := by
  obtain ⟨K,comp,fix⟩ := hh
  exact ⟨K ∪ C,comp.union hc,fun x hx => (eq (fun bad => hx (Or.inr bad))).trans
    (fix (fun bad => hx (Or.inl bad)))⟩

theorem AffineGerm.congr {h k : R3 → R3} {x : R3} (loc : AffineGerm h x) (he : h =ᶠ[𝓝 x] k) :
    AffineGerm k x := by
  obtain ⟨F,reg⟩ := loc
  exact ⟨F,(he.and reg).mono fun _ ⟨eq,r⟩ => eq ▸ r⟩

theorem germ_of_PL {h : R3 ≃ₜ R3} (pl : FinitePL h) (x : R3) : AffineGerm h x := by
  obtain ⟨⟨F,form⟩,_⟩ := pieces_of_finitePL pl
  exact ⟨F,Eventually.of_forall form⟩

set_option maxHeartbeats 600000 in
/-- Make a compactly supported ambient map piecewise affine near one point,
keeping the point's image and confining the modification to a prescribed open set. -/
theorem smooth_vertex_germ (h : R3 ≃ₜ R3) (compact : CompactAmbient h) {x : R3} {U : Set R3}
    (op : IsOpen U) (hx : x ∈ U) : ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧
      EqOn g h Kᶜ ∧ g x = h x ∧ AffineGerm g x := by
  let s (t : I) := (t:ℝ) • (h x - x)
  have cs : Continuous s := by dsimp [s]; fun_prop
  obtain ⟨j,J,pj,cJ,_,fJ,hj⟩ := relative_translation_path s cs (C := {x}) isCompact_singleton isOpen_univ
    (fun _ _ _ => trivial) 0 1
  have jx : j x = h x := by
    have e := hj x (mem_singleton x)
    change j (x+(0:ℝ) • (h x-x)) = x + (1:ℝ) • (h x-x) at e
    simpa using e
  let w := j.trans h.symm
  have wx : w x = x := by change h.symm (j x) = x; rw [jx,h.symm_apply_apply]
  obtain ⟨H,cH,fH⟩ := compact
  have fw : EqOn w id (J ∪ H)ᶜ := by
    intro y hy
    change h.symm (j y) = y
    rw [fJ (fun b => hy (Or.inl b)),id_eq]
    exact h.symm_apply_eq.mpr (fH (fun b => hy (Or.inr b))).symm
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp op x hx
  let V := ball x r ∩ w ⁻¹' ball x r
  have ox : x ∈ V := ⟨mem_ball_self hr,(by change w x ∈ ball x r; rw [wx]; exact mem_ball_self hr)⟩
  obtain ⟨D,cD,inside,sub⟩ := exists_compact_between (K := {x}) (U := V) isCompact_singleton
    (isOpen_ball.inter (isOpen_ball.preimage w.continuous)) (singleton_subset_iff.mpr ox)
  obtain ⟨p,K,cK,into,off,onD⟩ := restrict_support_to_ball w (cJ.union cH) fw cD x hr
    (union_subset (sub.trans inter_subset_left) (image_subset_iff.mpr (sub.trans inter_subset_right)))
  let g := p.trans h
  have eq : EqOn g j D := by
    intro y hy
    change h (p y) = j y
    rw [onD hy]
    exact h.apply_symm_apply _
  have xi := inside (mem_singleton x)
  exact ⟨g,K,cK,into.trans hU,fun y hy => congrArg h (off hy),(eq (interior_subset xi)).trans jx,
    (germ_of_PL pj x).congr (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp xi) (fun y hy => (eq hy).symm))⟩

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
