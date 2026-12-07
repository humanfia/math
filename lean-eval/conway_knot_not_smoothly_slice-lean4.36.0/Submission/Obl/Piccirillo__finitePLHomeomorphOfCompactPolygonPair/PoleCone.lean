import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TangentChart
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
noncomputable section

-- Adapted from same-tree o154/x0408, SmoothApproximation.lean at 036142e.
theorem formulas_coordinates {v : R3 → R3}
    (hv : ∀ i : Fin 3, Formulas (fun x => v x i)) : Formulas v := by
  classical
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  choose F hF using hv
  let A (c : ∀ i, F i) := e.symm.toLinearEquiv.toLinearMap.toAffineMap.comp
    (AffineMap.pi fun i => (c i).val)
  refine ⟨Finset.univ.image A, fun x => ?_⟩
  choose L hL he using fun i => hF i x
  let c (i) : F i := ⟨L i, hL i⟩
  refine ⟨A c, Finset.mem_image_of_mem A (Finset.mem_univ c), ?_⟩
  apply e.injective
  funext i
  exact he i

/-- A finite family valid as a germ can be represented by a globally
defined finite selection with the same germ. -/
theorem HasAffineFormulasAt.iff_eventually_formulas {v : R3 → R3} {x : R3} :
    HasAffineFormulasAt v x ↔ ∃ f : R3 → R3, Formulas f ∧ v =ᶠ[𝓝 x] f := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    let good := fun y => ∃ A ∈ F, v y = A y
    let f (y : R3) := if good y then v y else 0
    refine ⟨f, ⟨insert (AffineMap.const ℝ R3 (0 : R3)) F, fun y => ?_⟩, ?_⟩
    · by_cases hy : good y
      · obtain ⟨A, ha, he⟩ := hy
        exact ⟨A, Finset.mem_insert_of_mem ha, (ite_eq_left (show good y from ⟨A, ha, he⟩)).trans he⟩
      · exact ⟨_, Finset.mem_insert_self .., ite_eq_right hy⟩
    · filter_upwards [hF] with y hy using (ite_eq_left hy).symm
  · rintro ⟨f, ⟨F, hF⟩, he⟩
    refine ⟨F, ?_⟩
    filter_upwards [he] with y hy using hy ▸ hF y


-- Adapted from same-tree o154/x0408, Clipping.lean at c141c9e.
abbrev cubeCoordinates := EuclideanSpace.equiv (Fin 3) ℝ
abbrev Cube := Fin 3 → ℝ

/-- Truncate each coordinate to the indicated interval. -/
def cubeClip (p : ℝ × Cube) : Cube := fun i => max (-p.1) (min p.1 (p.2 i))

theorem cubeClip_lipschitz : LipschitzWith 1 cubeClip := by
  have hr : LipschitzWith 1 (fun p : ℝ × Cube => p.1) := LipschitzWith.prod_fst
  have hi (i : Fin 3) : LipschitzWith 1 (fun p : ℝ × Cube => p.2 i) :=
    LipschitzWith.mk_one (fun x y => (dist_le_pi_dist x.2 y.2 i).trans (max_le_iff.mp le_rfl).2)
  apply LipschitzWith.mk_one
  intro x y
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h : LipschitzWith 1 (fun p : ℝ × Cube => max (-p.1) (min p.1 (p.2 i))) := by
    simpa only [max_self, Pi.neg_apply] using! hr.neg.max (hr.min (hi i))
  simpa only [cubeClip, NNReal.coe_one, one_mul] using! h.dist_le_mul x y

theorem norm_cubeClip_le {r : ℝ} (hr : 0 ≤ r) (z : Cube) : ‖cubeClip (r,z)‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply abs_le.mpr
  exact ⟨le_max_left .., max_le (neg_le_self hr) (min_le_left ..)⟩

theorem cubeClip_eq {r : ℝ} {z : Cube} (h : ‖z‖ ≤ r) : cubeClip (r,z) = z := by
  funext i
  have hi := abs_le.mp ((norm_le_pi_norm z i).trans h)
  exact (congrArg (max (-r)) (min_eq_right hi.2)).trans (max_eq_right hi.1)

@[simp] theorem cubeClip_zero (z : Cube) : cubeClip (0,z) = 0 :=
  norm_le_zero_iff.mp (norm_cubeClip_le le_rfl z)

/-- An ambient displacement using a PL operation in the source and target.
The width is nonnegative at every point where it is used for a bound. -/
def clippedError (width : R3 → ℝ) (e : R3 → R3) (x : R3) : R3 :=
  cubeCoordinates.symm (cubeClip (width x, cubeCoordinates (e x)))

theorem clippedError_formulas {w : R3 → ℝ} {f : R3 → R3} (hw : Formulas w) (hf : Formulas f) :
    Formulas (clippedError w f) := by
  apply formulas_coordinates
  intro i
  have hi := (Formulas.affine (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).toLinearMap.toAffineMap).comp hf
  have hn := ((Formulas.const 0).sub hw)
  change Formulas (fun x => max (-w x) (min (w x) (f x i)))
  simpa only [zero_sub, Function.comp_apply] using! hn.max (hw.min hi)

theorem clippedError_continuous {w : R3 → ℝ} {f : R3 → R3} (hw : Continuous w)
    (hf : Continuous f) : Continuous (clippedError w f) :=
  cubeCoordinates.symm.continuous.comp (cubeClip_lipschitz.continuous.comp
    (hw.prodMk (cubeCoordinates.continuous.comp hf)))

theorem clippedError_zero {w : R3 → ℝ} (f : R3 → R3) {x : R3} (h : w x = 0) :
    clippedError w f x = 0 := by simp [clippedError, h]

theorem clippedError_eq {w : R3 → ℝ} {f : R3 → R3} {x : R3} (h : ‖cubeCoordinates (f x)‖ ≤ w x) :
    clippedError w f x = f x := by simp [clippedError, cubeClip_eq h]

theorem clippedError_bound {w : R3 → ℝ} (f : R3 → R3) {x : R3} (h : 0 ≤ w x) :
    ‖clippedError w f x‖ ≤ ‖cubeCoordinates.symm.toContinuousLinearMap‖ * w x :=
  (cubeCoordinates.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_cubeClip_le h _) (norm_nonneg _))


theorem clippedError_lipschitz {w : R3 → ℝ} {f : R3 → R3} {B : Set R3} {k l : ℝ≥0}
    (hw : LipschitzWith l w) (hf : LipschitzOnWith k f B) :
    LipschitzOnWith (‖cubeCoordinates.symm.toContinuousLinearMap‖₊ *
      max l (‖cubeCoordinates.toContinuousLinearMap‖₊ * k)) (clippedError w f) B := by
  simpa only [clippedError, Function.comp_def, one_mul] using! cubeCoordinates.symm.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith
    (cubeClip_lipschitz.comp_lipschitzOnWith
      (hw.lipschitzOnWith.prodMk (cubeCoordinates.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hf)))


-- Adapted from same-tree o154/x0408, CapCompression.lean at c6a5f20.
theorem inverse_HasAffineFormulasAt {h : R3 ≃ₜ R3} {x : R3} (pl : HasAffineFormulasAt h x) : HasAffineFormulasAt h.symm (h x) := by
  obtain ⟨F,hF⟩ := pl
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hF
  let P := closedBall x (r/2)
  have hp : closure (interior P) = P := by
    rw [show P = closedBall x (r/2) from rfl,interior_closedBall _ (half_pos hr).ne',
      closure_ball _ (half_pos hr).ne']
  let j := h.image P
  obtain ⟨G,hG⟩ := Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.inverse_formulas_of_closed_source
    j isClosed_closedBall hp F (fun y => sub (closedBall_subset_ball (half_lt_self hr) y.2))
  have nbd : h '' P ∈ 𝓝 (h x) := by
    rw [← h.preimage_symm]
    apply h.symm.continuous.continuousAt.preimage_mem_nhds
    rw [h.symm_apply_apply]
    exact closedBall_mem_nhds _ (half_pos hr)
  refine ⟨G,mem_of_superset nbd ?_⟩
  intro y hy
  exact hG ⟨y,hy⟩


-- Adapted from same-tree o154/x0408, PointModel.lean at b7d9096.
private theorem extend_selection_near {f : R3 → R3} (cf : Continuous f) {p : R3} (hp : HasAffineFormulasAt f p) :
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

private theorem tangent_selection {f : R3 → R3} (cf : Continuous f) {p : R3} (hp : HasAffineFormulasAt f p) :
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
theorem conical_point_chart (h : R3 ≃ₜ R3) (p : R3) (hp : HasAffineFormulasAt h p) :
    ∃ g : R3 ≃ₜ R3, AffineCharts g ∧ g 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) ∧
      ⇑g =ᶠ[𝓝 0] fun x => h (x+p)-h p := by
  obtain ⟨g,cg,Fg,hg,eg⟩ := tangent_selection h.continuous hp
  obtain ⟨j,cj,Fj,hj,ej⟩ := tangent_selection h.symm.continuous (inverse_HasAffineFormulasAt hp)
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

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
