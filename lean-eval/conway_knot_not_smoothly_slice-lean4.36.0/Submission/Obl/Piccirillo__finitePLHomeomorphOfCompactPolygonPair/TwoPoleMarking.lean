import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompatiblePole
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimReflection

open Set Metric Filter Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
noncomputable section

private theorem fixes_rim {u : R3 ≃ₜ R3} {U C : Set R3} (supp : SupportedIn u U)
    (line : EqOn u id (range axialPoint)) (localAxis : C ∩ U ⊆ range axialPoint) : EqOn u id C := by
  intro x hx
  by_cases hu : x ∈ U
  · exact line (localAxis ⟨hx,hu⟩)
  · exact supp.eq_off hu

/-- The first pole can be realized while fixing a horizontal polygon pointwise
and retaining an affine germ at a second pole. A reflection in the source
plane permits either ambient orientation of the first germ. -/
private theorem realize_first_pole (j : R3 ≃ₜ R3) {t s r : ℝ} (hr : 0 < r)
    (away : axialPoint s ∉ ball (axialPoint t) r) (pl : HasAffineFormulasAt j (axialPoint t))
    (aj : ∀ᶠ d in 𝓝 t, j (axialPoint d) = axialPoint d) {C : Set R3}
    (flat : C ⊆ range DiskSweep.planeAtZero) (loc : C ∩ ball (axialPoint t) r ⊆ range axialPoint) :
    ∃ (S : R3 ≃ₜ R3) (R : R3 ≃ᵃ[ℝ] R3), EqOn S id C ∧ EqOn S id (range axialPoint) ∧
      ⇑S =ᶠ[𝓝 (axialPoint t)] j ∧ ⇑S =ᶠ[𝓝 (axialPoint s)] R := by
  obtain ⟨A,u,aLine,su,uLine,val⟩ := factor_axial_pole j t pl aj hr
  obtain ⟨R,rPlane,invol,pos⟩ := positive_by_mirror A
  have rl : EqOn R id (range axialPoint) := by
    rintro _ ⟨d,rfl⟩
    exact rPlane (axial_horizontal d)
  have line : EqOn (A.trans R) id (range axialPoint) := fun x hx =>
    (congrArg R (aLine hx)).trans (rl hx)
  obtain ⟨w,sw,wLine,near⟩ := supported_axial_affine (A.trans R) line pos t hr
  let H := u.trans w
  have hLine : EqOn H id (range axialPoint) := fun x hx => (congrArg w (uLine hx)).trans (wLine hx)
  let S := H.trans R.toContinuousAffineEquiv.toHomeomorph
  have fixed := fixes_rim (su.trans sw) hLine loc
  have ut : Tendsto u (𝓝 (axialPoint t)) (𝓝 (axialPoint t)) := by
    simpa only [show u (axialPoint t) = axialPoint t from uLine (mem_range_self t)] using u.continuous.tendsto (axialPoint t)
  refine ⟨S,R,fun x hx => (congrArg R (fixed hx)).trans (rPlane (flat hx)),
    fun x hx => (congrArg R (hLine hx)).trans (rl hx),?_,?_⟩
  · filter_upwards [val,near.comp_tendsto ut] with x ux wx
    change R (w (u x)) = j x
    exact (congrArg R wx).trans ((invol _).trans ux.symm)
  · exact ((su.trans sw).eq_near away).fun_comp R

/-- Match two full ambient pole germs while retaining the action on a
prescribed horizontal perimeter whose two marked neighborhoods are axial. -/
theorem realize_two_pole_germs (j : R3 ≃ₜ R3) {t s : ℝ} (ne : t ≠ s)
    (pt : HasAffineFormulasAt j (axialPoint t)) (ps : HasAffineFormulasAt j (axialPoint s))
    (jt : ∀ᶠ d in 𝓝 t, j (axialPoint d) = axialPoint d)
    (js : ∀ᶠ d in 𝓝 s, j (axialPoint d) = axialPoint d)
    {C : Set R3} (flat : C ⊆ range DiskSweep.planeAtZero) {r : ℝ} (hr : 0 < r)
    (locT : C ∩ ball (axialPoint t) r ⊆ range axialPoint)
    (locS : C ∩ ball (axialPoint s) r ⊆ range axialPoint) :
    ∃ G : R3 ≃ₜ R3, EqOn G id C ∧ EqOn G id (range axialPoint) ∧
      ⇑G =ᶠ[𝓝 (axialPoint t)] j ∧ ⇑G =ᶠ[𝓝 (axialPoint s)] j := by
  let a := axialPoint t
  let b := axialPoint s
  have ab : a ≠ b := fun e => ne (congrArg (fun z : R3 => z 1) e)
  let d := min r (dist a b)
  have dp : 0 < d := lt_min hr (dist_pos.mpr ab)
  have sep₀ : b ∉ ball a d := by rw [mem_ball,dist_comm]; exact (min_le_right ..).not_gt
  have sep₁ : a ∉ ball b d := by rw [mem_ball]; exact (min_le_right ..).not_gt
  have loc {x : R3} : ball x d ⊆ ball x r := ball_subset_ball (min_le_left ..)
  obtain ⟨S,R,fix,line,first,rear⟩ := realize_first_pole j dp sep₀ pt jt flat
    ((inter_subset_inter_right _ loc).trans locT)
  let k := j.trans S.symm
  have aId : ⇑k =ᶠ[𝓝 a] id := first.mono fun x hx => S.symm_apply_eq.mpr hx.symm
  have bLine (z : ℝ) : S (axialPoint z) = axialPoint z := line (mem_range_self z)
  have pre : Tendsto S.symm (𝓝 b) (𝓝 b) := by
    simpa only [show S.symm b = b from S.symm_apply_eq.mpr (bLine s).symm] using S.symm.continuous.tendsto b
  have inv : ⇑S.symm =ᶠ[𝓝 b] R.symm := by
    filter_upwards [rear.comp_tendsto pre] with x hx
    exact R.injective ((show S (S.symm x) = R (S.symm x) from hx).symm.trans
      ((S.apply_symm_apply x).trans (R.apply_symm_apply x).symm))
  have ip : HasAffineFormulasAt S.symm b := by
    exact (show HasAffineFormulasAt R.symm.toAffineMap b from
      ⟨{R.symm.toAffineMap},Eventually.of_forall fun x => ⟨_,by simp,rfl⟩⟩).congr inv.symm
  have jb : j b = b := js.self_of_nhds
  have pk : HasAffineFormulasAt k b := (jb.symm ▸ ip).comp ps j.continuous.continuousAt
  have kLine : ∀ᶠ z in 𝓝 s, k (axialPoint z) = axialPoint z := js.mono fun z hz =>
    S.symm_apply_eq.mpr (hz.trans (bLine z).symm)
  obtain ⟨V,sV,vLine,vb⟩ := supported_compatible_axial_pole k s t ne.symm pk kLine aId dp
  have keep := fixes_rim sV vLine ((inter_subset_inter_right _ loc).trans locS)
  refine ⟨V.trans S,fun x hx => (congrArg S (keep hx)).trans (fix hx),
    fun x hx => (congrArg S (vLine hx)).trans (line hx),?_,?_⟩
  · filter_upwards [sV.eq_near sep₁,first] with x vx sx using (congrArg S vx).trans sx
  · exact vb.mono fun x hx => (congrArg S hx).trans (S.apply_symm_apply (j x))

/-- Upgrade a finite-affine unknotted polygon chart from agreement on the
axial germs to full ambient agreement near both marked points. -/
theorem correct_marked_chart (Q h : R3 ≃ₜ R3) (qpl : AffineCharts Q) {s t : ℝ} (ne : t ≠ s)
    (pt : HasAffineFormulasAt h (axialPoint t)) (ps : HasAffineFormulasAt h (axialPoint s))
    (jt : ∀ᶠ d in 𝓝 t, h (axialPoint d) = Q (axialPoint d))
    (js : ∀ᶠ d in 𝓝 s, h (axialPoint d) = Q (axialPoint d))
    {C : Set R3} (flat : C ⊆ range DiskSweep.planeAtZero) {r : ℝ} (hr : 0 < r)
    (locT : C ∩ ball (axialPoint t) r ⊆ range axialPoint)
    (locS : C ∩ ball (axialPoint s) r ⊆ range axialPoint) :
    ∃ P : R3 ≃ₜ R3, EqOn P Q C ∧ (⇑P =ᶠ[𝓝 (axialPoint t)] h) ∧ ⇑P =ᶠ[𝓝 (axialPoint s)] h := by
  let j := h.trans Q.symm
  have inv (x : R3) : HasAffineFormulasAt Q.symm x := by
    obtain ⟨F,f⟩ := qpl.backward
    exact ⟨F,Eventually.of_forall f⟩
  have germ (a : R3) (p : HasAffineFormulasAt h a) : HasAffineFormulasAt j a :=
    (inv (h a)).comp p h.continuous.continuousAt
  obtain ⟨G,fix,_,gt,gs⟩ := realize_two_pole_germs j ne (germ _ pt) (germ _ ps)
    (jt.mono fun z hz => Q.symm_apply_eq.mpr hz) (js.mono fun z hz => Q.symm_apply_eq.mpr hz) flat hr locT locS
  have eq {x : R3} (hx : G x = j x) : Q (G x) = h x := (congrArg Q hx).trans (Q.apply_symm_apply _)
  exact ⟨G.trans Q,fun x hx => congrArg Q (fix hx),gt.mono fun _ => eq,gs.mono fun _ => eq⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
