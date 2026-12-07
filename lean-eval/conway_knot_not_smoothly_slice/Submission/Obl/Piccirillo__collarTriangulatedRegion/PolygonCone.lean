import Submission.Obl.Piccirillo__collarTriangulatedRegion.TriangleCone
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies
import Submission.Obl.Piccirillo__collarTriangulatedRegion.LinkProjection

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology
noncomputable section

private theorem linear_charts {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) : AffineCharts e.toHomeomorph :=
  ⟨Formulas.affine e.toLinearEquiv.toLinearMap.toAffineMap,
    Formulas.affine e.symm.toLinearEquiv.toLinearMap.toAffineMap⟩

private def assemble : (ModelPlane × ℝ) ≃ₗ[ℝ] R3 where
  toFun p := WithLp.toLp 2 ![p.1 0,p.1 1,p.2]
  invFun x := (WithLp.toLp 2 ![x 0,x 1],x 2)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

private theorem assemble_scaled (v : ModelPlane) (t : ℝ) :
    assemble (t • v,t) = t • linkLift v := by
  ext i
  fin_cases i <;> simp [assemble,linkLift]

/-- A bounded-height cone on a polygon contains the germ of an ambient PL disk at its apex. -/
theorem disk_of_polygon_cone (J : Moise.PolygonalCircle) {S : Set R3}
    (h0 : (0 : R3) ∈ S) {r : ℝ} (hr : 0 < r)
    (hcone : ∀ q ∈ J.carrier, ∀ t ∈ Icc (0 : ℝ) r, t • linkLift q ∈ S) :
    ∃ k : ModelPlane × ℝ ≃ₜ R3, AffineCharts k ∧ k 0 = 0 ∧
      ∀ᶠ u in 𝓝 (0 : ModelPlane), k (u,0) ∈ S := by
  obtain ⟨R,hR⟩ := J.isCompact_closedRegion.isBounded.subset_ball (0 : ModelPlane)
  obtain ⟨h,hh,⟨C,hC,hJ,_⟩,hfix⟩ := J.polygonal_schoenflies_rel _ isOpen_ball hR
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ModelPlane) R).exists_bound_of_continuousOn
    ((h.continuous.sub continuous_id).continuousOn)
  have hb (x : ModelPlane) : ‖h x - x‖ ≤ max M 0 := by
    by_cases hx : x ∈ closedBall 0 R
    · exact (hM x hx).trans (le_max_left ..)
    · have hx' : x ∉ ball 0 R := fun h => hx (ball_subset_closedBall h)
      rw [hfix hx', id_eq,sub_self,norm_zero]
      exact le_max_right ..
  let Q := coneHomeomorph h hb
  obtain ⟨e,he,he0,heT⟩ := plane_to_triangle_cone hC
  let k := (e.trans Q.symm).trans assemble.toContinuousLinearEquiv.toHomeomorph
  have hQ0 : Q.symm 0 = 0 := by change (coneLift h.symm (0,0),0) = 0; simp [coneLift]
  have hk0 : k 0 = 0 := by
    change assemble (Q.symm (e 0)) = 0
    rw [he0,hQ0,map_zero]
  refine ⟨k,(he.trans (coneHomeomorph_charts hh hb).symm).trans (linear_charts _),hk0,?_⟩
  have hheight : Continuous (fun u : ModelPlane => (e (u,0)).2) :=
    continuous_snd.comp (e.continuous.comp (continuous_id.prodMk continuous_const))
  have hz : (e ((0 : ModelPlane),0)).2 = 0 := congrArg Prod.snd he0
  filter_upwards [hheight.continuousAt.eventually_lt continuousAt_const (hz ▸ hr)] with u hsmall
  by_cases hu : u = 0
  · subst u
    exact (show k (0,0) = 0 from hk0).symm ▸ h0
  obtain ⟨ht,hfront⟩ := heT u hu
  obtain ⟨v,hv,hvt⟩ := (hJ.symm ▸ hfront : (e (u,0)).2⁻¹ • (e (u,0)).1 ∈ h '' J.carrier)
  have heq : k (u,0) = (e (u,0)).2 • linkLift v := by
    change assemble (coneLift h.symm (e (u,0)), (e (u,0)).2) = _
    rw [coneLift,ite_eq_left ht,← hvt,h.symm_apply_apply,assemble_scaled]
  rw [heq]
  exact hcone v hv _ ⟨ht.le,hsmall.le⟩

/-- Pass from a disk chart in coordinates to a full surface germ in the original space. -/
theorem planeGerm_of_model_disk {S : Set R3} [ChartedSpace ModelPlane S]
    {x : R3} (k : ModelPlane × ℝ ≃ₜ R3) (hk : AffineCharts k) (hx : k 0 = x)
    (hsub : ∀ᶠ u in 𝓝 (0 : ModelPlane), k (u,0) ∈ S) : PlaneGerm S x := by
  let a := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane) (F := ModelPlane)
    (by simp [Plane,ModelPlane,Module.finrank_prod])
  let d := a.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  let e := (d.trans k).symm
  have hd : AffineCharts d := (linear_charts a).prodId
  have hd0 : d (0 : Coordinates) = 0 := Prod.ext (map_zero a) rfl
  apply planeGerm_of_plane_subset e (hd.trans hk).symm
  · apply (d.trans k).symm_apply_eq.mpr
    change x = k (d 0)
    rw [hd0,hx]
  · have hlim : Tendsto (fun p : Coordinates => a p.1) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt,Function.comp_def] using (a.continuous.comp continuous_fst).continuousAt (x := (0:Coordinates))
    filter_upwards [hlim.eventually hsub] with p hp
    rintro hz
    change k (a p.1,p.2) ∈ S
    rwa [hz]

end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
