-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FixedControl.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FixedMarks
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RoundRecognition

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)
open scoped Topology

private theorem fixed_interval_leaf (γ : ℝ →ᵃ[ℝ] R3) (speed : Isometry γ) {l r : ℝ}
    (lt : l < r) (h : R3 ≃ₜ R3) (fix : ∀ t ∈ Icc l r, h (γ t)=γ t)
    (pl : ⇑h =ᶠ[𝓝 (γ l)] id) (pr : ⇑h =ᶠ[𝓝 (γ r)] id) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ l r) ∧ ∀ t ∈ Icc l r, PLAt (u.trans h) (γ t) := by
  obtain ⟨A,bm,ca,al,ar⟩ := normalized_diameter γ speed lt
  let e := affineAmbient A
  let i := Homeomorph.refl R3
  have si : SupportedIn i (ball 0 1) := ⟨∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩
  have pe : FormulasOn e univ := ⟨{A.toAffineMap},fun _ _ => ⟨_,Finset.mem_singleton_self _,rfl⟩⟩
  have mark : EqOn (i.trans (e.trans h)) e openAxis := by
    intro x hx
    have hc : x ∈ closedAxis := ⟨ball_subset_closedBall hx.1,hx.2⟩
    obtain ⟨t,ht,eq⟩ := (ca ▸ mem_image_of_mem A hc : A x ∈ γ '' Icc l r)
    change h (A x)=A x
    rw [← eq]
    exact fix t ht
  have ends (x) (hx : x ∈ closedAxis) (hb : x ∉ ball 0 1) : ⇑(i.trans (e.trans h)) =ᶠ[𝓝 x] e := by
    obtain ⟨t,rfl⟩ := hx.2
    have ab : |t| = 1 := le_antisymm (by simpa only [mem_closedBall,dist_zero_right,axial_norm] using hx.1)
      (by simpa only [mem_ball,dist_zero_right,axial_norm,not_lt] using hb)
    have p : ⇑h =ᶠ[𝓝 (A (axialPoint t))] id := by
      rcases (abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp ab with ht | ht
      · rwa [ht,ar]
      · rwa [ht,al]
    exact e.continuous.continuousAt.tendsto p
  obtain ⟨u,su,reg⟩ := straighten_axis_of_marked_trace
    (product_of_same_core TorusCurves.straighten_lifted_longitude compact_logspace_endpoint) (e.trans h) i e si pe mark ends
  exact transport_diameter_change γ h A bm ca u su reg

noncomputable def axialAffine : ℝ →ᵃ[ℝ] R3 :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (axialPoint 1)).toLinearMap.toAffineMap

theorem axialAffine_apply (t : ℝ) : axialAffine t = axialPoint t := by
  change t • axialPoint 1 = _; rw [axial_smul,mul_one]

theorem axial_isometry : Isometry axialAffine := Isometry.of_dist_eq (fun t z => by
  let V := (ContinuousLinearMap.id ℝ ℝ).smulRight (axialPoint 1)
  change dist (V t) (V z) = _
  rw [dist_eq_norm,← V.map_sub]
  change ‖axialAffine (t-z)‖ = dist t z
  rw [axialAffine_apply,axial_norm,Real.dist_eq])

/-- For one chart already fixing its parametrized segment, transverse PL
regularization has arbitrarily small displacement throughout three-space. -/
theorem controlled_fixed_axis (h : R3 ≃ₜ R3) {l r ε : ℝ} (lt : l<r) (hε : 0<ε)
    (fix : ∀ t ∈ Icc l r, h (axialPoint t)=axialPoint t)
    (pl : ⇑h =ᶠ[𝓝 (axialPoint l)] id) (pr : ⇑h =ᶠ[𝓝 (axialPoint r)] id) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall axialAffine l r) ∧
      (∀ t ∈ Icc l r, PLAt (u.trans h) (axialPoint t)) ∧ ∀ x, dist (u x) x < ε := by
  let Q (l r : ℝ) (g : R3 ≃ₜ R3) := (∀ t ∈ Icc l r, g (axialPoint t)=axialPoint t) ∧
    (⇑g =ᶠ[𝓝 (axialPoint l)] id) ∧ (⇑g =ᶠ[𝓝 (axialPoint r)] id)
  have base (l r : ℝ) (hlt : l<r) (g) (hg : Q l r g) := fixed_interval_leaf axialAffine axial_isometry hlt g
    (fun t ht => by rw [axialAffine_apply]; exact hg.1 t ht) ((axialAffine_apply l).symm ▸ hg.2.1)
    ((axialAffine_apply r).symm ▸ hg.2.2)
  have prep (l r : ℝ) (hlt : l<r) (g) (hg : Q l r g) (ρ : ℝ) (hρ : 0<ρ) (bd : ρ≤(r-l)/2) :
      ∃ v : R3 ≃ₜ R3, SupportedIn v (ball (axialAffine ((l+r)/2)) ρ) ∧
        Q l ((l+r)/2) (v.trans g) ∧ Q ((l+r)/2) r (v.trans g) := by
    let c := (l+r)/2
    have hi : c ∈ Ioo l r := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
    obtain ⟨v,sv,line,germ⟩ := install_interval_identity g hi hg.1 hg.2.1 hρ
    have sb : SupportedIn v (ball (axialAffine c) ρ) := (axialAffine_apply c).symm ▸ sv
    have sup : SupportedIn v (diameterBall axialAffine l r) := sb.mono (ball_subset_ball bd)
    have st (z : ℝ) (hz : z ∉ Ioo l r) (old : ⇑g =ᶠ[𝓝 (axialPoint z)] id) :
        ⇑(v.trans g) =ᶠ[𝓝 (axialPoint z)] id := by
      have out := mt (point_mem_diameterBall axial_isometry l r z).mp hz
      rw [axialAffine_apply] at out
      exact ((sup.eq_near out).fun_comp g).trans old
    have good (t) (ht : t ∈ Icc l r) : (v.trans g) (axialPoint t) = axialPoint t :=
      (congrArg g (line (mem_range_self t))).trans (hg.1 t ht)
    exact ⟨v,sb,⟨fun t ht => good t ⟨ht.1,ht.2.trans hi.2.le⟩,st l (fun hh => lt_irrefl _ hh.1) hg.2.1,germ⟩,
      fun t ht => good t ⟨hi.1.le.trans ht.1,ht.2⟩,germ,st r (fun hh => lt_irrefl _ hh.2) hg.2.2⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) (sub_pos.mpr lt)) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨u,su,reg,err⟩ := subdivide_prepared axialAffine axial_isometry Q base prep n l r lt h
    ⟨fix,pl,pr⟩ (ε/2) (half_pos hε)
  refine ⟨u,su,fun t ht => (axialAffine_apply t) ▸ reg t ht,fun x => ?_⟩
  linarith [err x,(lt_div_iff₀ (sub_pos.mpr lt)).mp hn]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
