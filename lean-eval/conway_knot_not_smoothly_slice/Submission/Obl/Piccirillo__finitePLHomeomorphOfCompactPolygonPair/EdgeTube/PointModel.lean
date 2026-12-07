-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PointModel.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.CapCompression
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TangentChart

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

private theorem extend_selection_near {f : R3 → R3} (cf : Continuous f) {p : R3} (hp : PLAt f p) :
    ∃ g : R3 → R3, Continuous g ∧ Formulas g ∧ g =ᶠ[𝓝 p] f := by
  classical
  obtain ⟨F,hF⟩ := hp
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp hF
  let N := ‖cubeCoordinates.symm.toContinuousLinearMap‖
  have hn : 0 ≤ N := norm_nonneg _
  let d := r/(N+1)
  have hd : 0 < d := div_pos hr (by positivity)
  let u (x : R3) := x-p
  let k (x : R3) := p + clippedError (fun _ => d) u x
  have ck : Continuous k := continuous_const.add (clippedError_continuous continuous_const (continuous_id.sub continuous_const))
  have Fk : Formulas k := (Formulas.const p).add
    (clippedError_formulas (Formulas.const d) (Formulas.id.sub (Formulas.const p)))
  have near : k =ᶠ[𝓝 p] id := by
    have co : Continuous (fun x : R3 => ‖cubeCoordinates (u x)‖) :=
      (cubeCoordinates.continuous.comp (continuous_id.sub continuous_const)).norm
    filter_upwards [co.continuousAt (x := p) (Iio_mem_nhds (show ‖cubeCoordinates (u p)‖ < d by simpa [u] using hd))] with x hx
    change p + clippedError (fun _ => d) u x = x
    rw [clippedError_eq (show ‖cubeCoordinates (u x)‖ ≤ d from le_of_lt hx)]
    dsimp [u]; abel
  have bound (x : R3) : k x ∈ ball p r := by
    rw [mem_ball,dist_eq_norm,show k x-p = clippedError (fun _ => d) u x by dsimp [k]; abel]
    have mulD : (N+1)*d=r := mul_div_cancel₀ _ (by linarith : N+1≠0)
    exact (clippedError_bound u (w := fun _ => d) (x := x) hd.le).trans_lt (by change N*d < r; nlinarith)
  obtain ⟨W,hW⟩ := Fk
  refine ⟨f ∘ k,cf.comp ck,⟨Finset.image₂ AffineMap.comp F W,fun x => ?_⟩,near.fun_comp f⟩
  obtain ⟨A,hA,ea⟩ := inside (bound x)
  obtain ⟨D,hD,ed⟩ := hW x
  exact ⟨_,Finset.mem_image₂.mpr ⟨A,hA,D,hD,rfl⟩,ea.trans (congrArg A ed)⟩

private theorem tangent_selection {f : R3 → R3} (cf : Continuous f) {p : R3} (hp : PLAt f p) :
    ∃ g : R3 → R3, Continuous g ∧ Formulas g ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) ∧
      g =ᶠ[𝓝 0] fun x => f (x+p)-f p := by
  obtain ⟨w,cw,Fw,eq⟩ := extend_selection_near cf hp
  obtain ⟨g,cg,Fg,hom,near⟩ := extend_linear_germ cw Fw p
  have tc : Tendsto (fun x : R3 => x+p) (𝓝 0) (𝓝 p) := by
    have c : Continuous (fun x : R3 => x+p) := by fun_prop
    simpa only [zero_add] using c.tendsto (0:R3)
  refine ⟨g,cg,Fg,hom,near.trans ?_⟩
  filter_upwards [eq.comp_tendsto tc] with x hx using congrArg₂ (·-·) hx eq.eq_of_nhds

/-- A finite-affine germ of a topological homeomorphism has a global PL
homogeneous model in coordinates centered at the marked source and image. -/
theorem conical_point_chart (h : R3 ≃ₜ R3) (p : R3) (hp : PLAt h p) :
    ∃ g : R3 ≃ₜ R3, AffineCharts g ∧ g 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) ∧
      ⇑g =ᶠ[𝓝 0] fun x => h (x+p)-h p := by
  obtain ⟨g,cg,Fg,hg,eg⟩ := tangent_selection h.continuous hp
  obtain ⟨j,cj,Fj,hj,ej⟩ := tangent_selection h.symm.continuous (inverse_PLAt hp)
  have zero {g : R3 → R3} (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) :
      g 0 = 0 := by simpa only [zero_smul] using hom 0 le_rfl 0
  have compose {f j : R3 → R3} (hf : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t • f x)
      (hj : ∀ t : ℝ, 0 ≤ t → ∀ x, j (t • x) = t • j x)
      (eq : j ∘ f =ᶠ[𝓝 0] id) : Function.LeftInverse j f :=
    fun x => congrFun (homogeneous_ext (fun t ht x => by simp only [Function.comp_apply,hf t ht,hj t ht])
      (fun _ _ _ => rfl) eq) x
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [zero hg] using cg.tendsto 0
  have tj : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [zero hj] using cj.tendsto 0
  have jg : Function.LeftInverse j g := compose hg hj (by
    filter_upwards [eg,ej.comp_tendsto tg] with x e f
    change j (g x) = x
    change j (g x) = h.symm (g x+h p) - h.symm (h p) at f
    rw [f,e,sub_add_cancel,h.symm_apply_apply,h.symm_apply_apply,add_sub_cancel_right])
  have gj : Function.LeftInverse g j := compose hj hg (by
    filter_upwards [ej,eg.comp_tendsto tj] with x e f
    change g (j x) = x
    change g (j x) = h (j x+p) - h p at f
    rw [f,e,h.symm_apply_apply,sub_add_cancel,h.apply_symm_apply,add_sub_cancel_right])
  exact ⟨⟨⟨g,j,jg,gj⟩,cg,cj⟩,⟨Fg,Fj⟩,zero hg,hg,eg⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
