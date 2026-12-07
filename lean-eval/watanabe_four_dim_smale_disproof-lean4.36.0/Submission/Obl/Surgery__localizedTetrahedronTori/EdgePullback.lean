-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/EdgePullback.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.InstalledForm
import Submission.Obl.Surgery__localizedTetrahedronTori.MomentChamberCoordinates
import Submission.Obl.Surgery__localizedTetrahedronTori.ProductIntegral

/-! Pull each graph edge through the Cartesian chamber chart. The ordered
pair always has its circle endpoint first. On the third graph edge,
exchange of the pair reverses the endpoint order in the graph integral. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.EdgePullback
open Set Filter Topology Function PhysicalKernels ProductIntegral
open Submission.Lib TetrahedronIntegral TetrahedronLocalization
open RoundLink LinkedSpines PairMapPolar
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped Manifold ContDiff
noncomputable section

def ordered (e : Fin 6) (z : Total) : PairChart := (parameter z,vertex z (tail e),vertex z (head e))

private theorem smooth_ordered (e : Fin 6) : ContDiff ℝ ∞ (ordered e) := by
  unfold ordered parameter vertex
  fun_prop

private theorem ordered_direct {e : Fin 6} (h : e ≠ 2) : ordered e = edgeProjection e := by
  fin_cases e <;> first | rfl | exact (h rfl).elim

private theorem ordered_reverse : ordered 2 = PairMapPolar.swap ∘ edgeProjection 2 := rfl

variable {S : PhysicalSurgerySystem.System} (F : Selection S) (W : Weights S) (a b : Bool)

private theorem ascending (e : Fin 6) {y : Total} (hy : y ∈ configurations) :
    pull (edgeProjection e) (interior (F.installed W a b)) y =
      pull (ordered e) (interior (F.installed W a b)) y := by
  by_cases h : e = 2
  · subst e
    have hd : ContDiff ℝ ∞ (edgeProjection 2) := by unfold edgeProjection vertex parameter; fun_prop
    have hs : ContDiff ℝ ∞ PairMapPolar.swap := contDiff_fst.prodMk ((contDiff_snd.comp contDiff_snd).prodMk
      (contDiff_fst.comp contDiff_snd))
    have hv : (edgeProjection 2 y).2.1 ≠ (edgeProjection 2 y).2.2 :=
      hy.2.ne (by decide : (0 : Fin 4) ≠ 3)
    rw [ordered_reverse,← chain (hd.differentiable (by simp) y) (hs.differentiable (by simp) _) _]
    exact (pull_eq_of_value (edgeProjection 2) (F.installed_symmetric W a b hv)).symm
  · rw [ordered_direct h]

private theorem room_value (e : Fin 6) {z : PairChart}
    (hx : z.2.1 ∈ roomAt S a b (owner (true,e))) (hy : z.2.2 ∈ roomAt S a b (owner (false,e))) :
    interior (F.installed W a b) z = pull (S.disk.model e ∘ F.physicalPair a b) linkProductForm z ∧
      DifferentiableAt ℝ (S.disk.model e ∘ F.physicalPair a b) z := by
  let _ : ContinuousSMul ℝ LinkPair := Prod.continuousSMul
  rcases z with ⟨q,u,v⟩
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  refine ⟨F.installed_on_room W a b e q hx hy,?_⟩
  let G := (change S a b).perm
  let z : PairChart := (q,G x,G y)
  have eq : F.physicalPair a b z = F.rawSystem.pair (times a b q) (x,y) := by
    change F.rawSystem.pair (times a b q) (G.symm (G x),G.symm (G y)) = _
    rw [G.symm_apply_apply,G.symm_apply_apply]
  have good : F.physicalPair a b z ∈ S.disk.valid e := eq ▸ F.pair_valid e (times a b q) hx hy
  have smooth : ContDiffAt ℝ ∞ (S.disk.model e) (F.physicalPair a b z) :=
    (EdgeReadout.leaves_smooth good.1).comp _ (S.disk.smooth_decode e).contDiffAt
  exact (smooth.differentiableAt (by simp)).comp z ((F.smooth_physicalPair a b).differentiable (by simp) z)

/-- The coordinate reflection of both incidence readouts is its own inverse. -/
private theorem reflect_twice (i j : Fin 4) (p : LinkPair) :
    ReflectedForms.pair i j (ReflectedForms.pair i j p) = p := by
  have twice (k : Fin 4) (s : ℝ) : PhysicalNormals.orientation k * (PhysicalNormals.orientation k * s) = s := by
    by_cases h : k = 2 <;> simp [PhysicalNormals.orientation,h]
  rw [ReflectedForms.pair_apply,ReflectedForms.pair_apply]
  apply Prod.ext
  · ext k; fin_cases k <;> simp [VertexDirections.reflectPlane,twice]
  · ext k; fin_cases k <;> simp [VertexDirections.reflectSpace,twice]

/-- Equality of the two endpoint maps on a neighborhood gives the entire
three-form identity, with all parameter components and the sign of the
two physical meridians. -/
theorem row (Z : Total ≃ₘ[ℝ] Total) (e : Fin 6) {x : Total}
    (hx : Z x ∈ chamber (regions S a b).piece 1) {g : Total → LinkPair}
    (germ : (S.disk.model (layer e) ∘ F.physicalPair a b) ∘ (ordered e ∘ Z) =ᶠ[𝓝 x]
      ReflectedForms.pair (tail e) (head e) ∘ g) :
    (pull (edgeProjection e) (interior (F.installed W a b)) (Z x)).compContinuousLinearMap (fderiv ℝ Z x) =
      sign e • pull g linkProductForm x := by
  let _ : ContinuousSMul ℝ LinkPair := Prod.continuousSMul
  let H := S.disk.model (layer e) ∘ F.physicalPair a b
  let d := ordered e ∘ Z
  let R := ReflectedForms.pair (tail e) (head e)
  have room := room_value F W a b (layer e) (z := ordered e (Z x)) (hx.2 (tail e)).2 (hx.2 (head e)).2
  have hZ := Z.contDiff.differentiable (by simp) x
  have he := (smooth_ordered e).differentiable (by simp) (Z x)
  have hd : DifferentiableAt ℝ d x := he.comp x hZ
  have hg : DifferentiableAt ℝ g x := by
    have hre : g =ᶠ[𝓝 x] R ∘ (H ∘ d) := by
      filter_upwards [germ] with u hu
      exact (reflect_twice (tail e) (head e) (g u)).symm.trans (congrArg R hu.symm)
    exact ((R.differentiableAt).comp x (room.2.comp x hd)).congr_of_eventuallyEq hre
  rw [ascending F W a b e hx.1]
  change pull Z (pull (ordered e) (interior (F.installed W a b))) x = _
  rw [chain hZ he,pull_eq_of_value d room.1,chain hd room.2,map_germ germ]
  exact ReflectedForms.pull_form _ _ hg

end
end Submission.Obl.Surgery__localizedTetrahedronTori.EdgePullback
