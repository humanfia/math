-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/NormalizedTrace.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceModel

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)
open scoped Topology

theorem axial_norm (t : ℝ) : ‖axialPoint t‖ = |t| := by
  have h := EuclideanSpace.real_norm_sq_eq (axialPoint t)
  rw [Fin.sum_univ_three] at h
  change ‖axialPoint t‖^2=0^2+t^2+0^2 at h
  nlinarith [sq_abs t,norm_nonneg (axialPoint t),abs_nonneg t]

theorem axial_smul (t u : ℝ) : t • axialPoint u = axialPoint (t*u) := by
  ext i
  fin_cases i <;> simp [axialPoint,smul_eq_mul]

set_option maxHeartbeats 500000 in
theorem normalized_diameter (γ : ℝ →ᵃ[ℝ] R3) (speed : Isometry γ)
    {l r : ℝ} (lt : l < r) :
    ∃ A : R3 ≃ᵃ[ℝ] R3, A '' ball 0 1 = diameterBall γ l r ∧
      A '' closedAxis = γ '' Icc l r ∧ A (axialPoint (-1)) = γ l ∧ A (axialPoint 1) = γ r := by
  let v := γ.linear 1
  have along (u t : ℝ) : γ (t+u) = t • v + γ u := by
    calc
      γ (t+u) = γ.linear t + γ u := γ.map_vadd u t
      _ = _ := by rw [← γ.linear.map_smul]; simp [smul_eq_mul]
  have hv : ‖v‖=1 := by
    have h := speed.dist_eq (1+0 : ℝ) 0
    rw [along 0 1,one_smul,dist_eq_norm,add_sub_cancel_right] at h
    simpa [Real.dist_eq] using h
  let o := (ℝ ∙ (axialPoint 1 - v))ᗮ.reflection
  have ov : o (axialPoint 1) = v := Submodule.reflection_sub (by simp [axial_norm,hv])
  let d := (r-l)/2
  let m := (l+r)/2
  have pos : 0 < d := half_pos (sub_pos.mpr lt)
  let scale := LinearEquiv.smulOfNeZero ℝ R3 d pos.ne'
  let A := ((o.toLinearEquiv.trans scale).toAffineEquiv).trans (AffineEquiv.constVAdd ℝ R3 (γ m))
  have av (x : R3) : A x = γ m + d • o x := rfl
  have ax (t : ℝ) : A (axialPoint t) = γ (d*t+m) := by
    have ab : axialPoint t = t • axialPoint 1 := by rw [axial_smul,mul_one]
    rw [av,ab,o.map_smul,ov,smul_smul,along,add_comm]
  have bm (x : R3) : A x ∈ diameterBall γ l r ↔ x ∈ ball 0 1 := by
    change dist (A x) (γ m) < d ↔ dist x 0 < 1
    rw [av,dist_eq_norm,add_sub_cancel_left,norm_smul,o.norm_map,Real.norm_of_nonneg pos.le,dist_zero_right]
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ pos : d*‖x‖ < d*1 ↔ ‖x‖ < 1)
  have ai (t : ℝ) : d*t+m ∈ Icc l r ↔ |t| ≤ 1 := by
    rw [abs_le]
    have lo : d*(-1)+m=l := by dsimp [d,m]; ring
    have hi : d*1+m=r := by dsimp [d,m]; ring
    change l ≤ d*t+m ∧ d*t+m ≤ r ↔ _
    rw [← lo,← hi]
    simp only [add_le_add_iff_right,mul_le_mul_iff_right₀ pos]
  have mem (t : ℝ) : axialPoint t ∈ closedAxis ↔ |t| ≤ 1 := by
    change axialPoint t ∈ closedBall 0 1 ∧ axialPoint t ∈ range axialPoint ↔ _
    rw [and_iff_left (mem_range_self t),mem_closedBall_zero_iff,axial_norm]
  refine ⟨A,?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact (bm y).mpr hy
    · intro hx
      exact ⟨A.symm x,(bm (A.symm x)).mp (by rw [A.apply_symm_apply]; exact hx),A.apply_symm_apply x⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht⟩ := hx.2
      subst x
      exact ⟨d*t+m,(ai t).mpr ((mem t).mp hx),(ax t).symm⟩
    · rintro _ ⟨t,ht,rfl⟩
      let u := (t-m)/d
      have tu : d*u+m=t := by dsimp [u]; field_simp [pos.ne']; ring
      exact ⟨axialPoint u,(mem u).mpr ((ai u).mp (tu ▸ ht)),(ax u).trans (congrArg γ tu)⟩
  · rw [ax,show d*(-1)+m=l by dsimp [d,m]; ring]
  · rw [ax,show d*1+m=r by dsimp [d,m]; ring]

/-- The remaining geometric input only concerns the parametrized trace of
one diameter. Its witness has no transverse regularity in the open ball. -/
def RealizesDiameterTraces : Prop :=
  ∀ h : R3 ≃ₜ R3, PLAt h (axialPoint (-1)) → PLAt h (axialPoint 1) →
    ∃ w P : R3 ≃ₜ R3, SupportedIn w (ball 0 1) ∧ FormulasOn P univ ∧
      EqOn (w.trans h) P openAxis ∧ ∀ x ∈ closedAxis, x ∉ ball 0 1 → ⇑(w.trans h) =ᶠ[𝓝 x] P

noncomputable def affineAmbient (A : R3 ≃ᵃ[ℝ] R3) : R3 ≃ₜ R3 :=
    ⟨A.toEquiv,A.toAffineMap.continuous_of_finiteDimensional,A.symm.toAffineMap.continuous_of_finiteDimensional⟩

theorem affine_PLAt (a : R3 ≃ᵃ[ℝ] R3) (x : R3) : HasAffineFormulasAt a x :=
    ⟨{a.toAffineMap},Eventually.of_forall fun _ => ⟨a.toAffineMap,Finset.mem_singleton_self _,rfl⟩⟩

theorem transport_diameter_change_spec (γ : ℝ →ᵃ[ℝ] R3) {l r : ℝ} (h : R3 ≃ₜ R3)
    (A : R3 ≃ᵃ[ℝ] R3) (bm : A '' ball 0 1 = diameterBall γ l r) (ca : A '' closedAxis = γ '' Icc l r)
    (a : R3 ≃ₜ R3) (sa : SupportedIn a (ball 0 1))
    (reg : ∀ x ∈ closedAxis, PLAt (a.trans ((affineAmbient A).trans h)) x) :
    let e := affineAmbient A
    let u := (e.symm.trans a).trans e
    SupportedIn u (diameterBall γ l r) ∧ ∀ t ∈ Icc l r, PLAt (u.trans h) (γ t) := by
  let e := affineAmbient A
  let u := (e.symm.trans a).trans e
  obtain ⟨K,hK,kb,off⟩ := sa
  refine ⟨⟨e '' K,hK.image e.continuous,bm ▸ image_mono kb,?_⟩,?_⟩
  · intro x hx
    have nk : e.symm x ∉ K := fun hh => hx ⟨_,hh,e.apply_symm_apply x⟩
    change e (a (e.symm x)) = x
    rw [off nk,id_eq,e.apply_symm_apply]
  · intro t ht
    have ctx : γ t ∈ A '' closedAxis := ca ▸ mem_image_of_mem γ ht
    obtain ⟨x,hx,hax⟩ := ctx
    have q : e.symm (γ t) = x := e.symm_apply_eq.mpr hax.symm
    have g : HasAffineFormulasAt (a.trans (e.trans h)) (e.symm (γ t)) := by rw [q]; exact reg x hx
    exact g.comp (affine_PLAt A.symm _) e.symm.continuous.continuousAt

theorem transport_diameter_change (γ : ℝ →ᵃ[ℝ] R3) {l r : ℝ} (h : R3 ≃ₜ R3)
    (A : R3 ≃ᵃ[ℝ] R3) (bm : A '' ball 0 1 = diameterBall γ l r) (ca : A '' closedAxis = γ '' Icc l r)
    (a : R3 ≃ₜ R3) (sa : SupportedIn a (ball 0 1))
    (reg : ∀ x ∈ closedAxis, PLAt (a.trans ((affineAmbient A).trans h)) x) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ l r) ∧ ∀ t ∈ Icc l r, PLAt (u.trans h) (γ t) := by
  exact ⟨_,transport_diameter_change_spec γ h A bm ca a sa reg⟩

theorem straightens_of_traces
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (traces : RealizesDiameterTraces) : StraightensDiameters := by
  intro γ speed l r lt h pl pr
  obtain ⟨A,bm,ca,al,ar⟩ := normalized_diameter γ speed lt
  let e := affineAmbient A
  have pre (t : ℝ) (hp : HasAffineFormulasAt h (A (axialPoint t))) : PLAt (e.trans h) (axialPoint t) :=
    hp.comp (affine_PLAt A _) e.continuous.continuousAt
  obtain ⟨w,P,sw,pP,eq,ends⟩ := traces (e.trans h) (pre _ (al ▸ pl)) (pre _ (ar ▸ pr))
  obtain ⟨a,sa,reg⟩ := straighten_axis_of_marked_trace products (e.trans h) w P sw pP eq ends
  exact transport_diameter_change γ h A bm ca a sa reg

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
