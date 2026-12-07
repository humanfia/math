-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/RadialCompactification.lean, DifferentialGeometry/Topology/Homeomorph/PlanarLocalization.lean, DifferentialGeometry/Topology/Homeomorph/PlanarGermIsotopy.lean, DifferentialGeometry/Topology/Manifold/SurfaceChartSmoothing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Topology.Homeomorph.Alexander
import Submission.DG.Topology.Homeomorph.Conjugate
import Submission.DG.Topology.Homeomorph.ClosedPasting
import Submission.DG.Topology.Homeomorph.JordanDiskMove
import Submission.DG.Topology.Homeomorph.PlanarExtension
import Submission.DG.Topology.Homeomorph.PlanarSphereExtension
import Submission.DG.Topology.Homeomorph.ConjugateFamily
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/RadialCompactification.lean ======
section


open Set Metric Filter Topology

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def compress (x : E) : E := (2 / max 2 (1 + ‖x‖)) • x

private noncomputable def expand (x : E) : E := (min 1 (2 - ‖x‖))⁻¹ • x

private theorem compress_eq_self {x : E} (hx : ‖x‖ ≤ 1) : compress x = x := by
  simp only [compress, max_eq_left (by linarith : 1 + ‖x‖ ≤ 2)]
  norm_num

private theorem expand_eq_self {x : E} (hx : ‖x‖ ≤ 1) : expand x = x := by
  simp only [expand, min_eq_left (by linarith : 1 ≤ 2 - ‖x‖), inv_one, one_smul]

private theorem norm_compress (x : E) :
    ‖compress x‖ = 2 * ‖x‖ / max 2 (1 + ‖x‖) := by
  rw [compress, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

private theorem compress_mem_ball (x : E) : compress x ∈ ball (0 : E) 2 := by
  rw [mem_ball, dist_zero_right, norm_compress, div_lt_iff₀ (by positivity)]
  linarith [le_max_right (2 : ℝ) (1 + ‖x‖)]

private theorem expand_compress (x : E) : expand (compress x) = x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [compress_eq_self hx, expand_eq_self hx]
  · have hx' : 1 < ‖x‖ := lt_of_not_ge hx
    have hd : max 2 (1 + ‖x‖) = 1 + ‖x‖ := max_eq_right (by linarith)
    have hpos : 0 < 1 + ‖x‖ := by positivity
    have hn : ‖compress x‖ = 2 * ‖x‖ / (1 + ‖x‖) := by rw [norm_compress, hd]
    have hc : 1 < ‖compress x‖ := by
      rw [hn, lt_div_iff₀ hpos]
      linarith
    have he : 2 - ‖compress x‖ = 2 / (1 + ‖x‖) := by
      rw [hn]
      field_simp
      ring
    rw [expand, min_eq_right (by linarith : 2 - ‖compress x‖ ≤ 1), he,
      compress, hd, inv_smul_smul₀ (by positivity)]

private theorem compress_expand {x : E} (hx : x ∈ ball (0 : E) 2) :
    compress (expand x) = x := by
  have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.mp hx
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [expand_eq_self hx1, compress_eq_self hx1]
  · have hx' : 1 < ‖x‖ := lt_of_not_ge hx1
    have hp : 0 < 2 - ‖x‖ := sub_pos.mpr hx2
    have he : expand x = (2 - ‖x‖)⁻¹ • x := by
      rw [expand, min_eq_right (by linarith)]
    have hn : ‖expand x‖ = ‖x‖ / (2 - ‖x‖) := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      ring
    have hg : 1 < ‖expand x‖ := by
      rw [hn, lt_div_iff₀ hp]
      linarith
    have hc : 2 / (1 + ‖expand x‖) = 2 - ‖x‖ := by
      rw [hn]
      field_simp
      ring
    rw [compress, max_eq_right (by linarith : 2 ≤ 1 + ‖expand x‖), hc,
      he, smul_inv_smul₀ hp.ne']

noncomputable def radialCompression : OpenPartialHomeomorph E E where
  toFun := compress
  invFun := expand
  source := univ
  target := ball 0 2
  map_source' x _ := compress_mem_ball x
  map_target' _ _ := mem_univ _
  left_inv' x _ := expand_compress x
  right_inv' _ hx := compress_expand hx
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := by
    apply Continuous.continuousOn
    exact (continuous_const.div (continuous_const.max (continuous_const.add continuous_norm))
      (fun x => ne_of_gt (by positivity : 0 < max 2 (1 + ‖x‖)))).smul continuous_id
  continuousOn_invFun := by
    apply ContinuousOn.fun_smul _ continuousOn_id
    apply ContinuousOn.inv₀
      (continuous_const.min (continuous_const.sub continuous_norm)).continuousOn
    intro x hx
    have h := mem_ball_zero_iff.mp hx
    exact ne_of_gt (lt_min zero_lt_one (sub_pos.mpr h))

@[simp]
theorem radialCompression_source : (radialCompression (E := E)).source = univ := rfl

@[simp]
theorem radialCompression_target : (radialCompression (E := E)).target = ball 0 2 := rfl

theorem radialCompression_apply (x : E) :
    radialCompression x = (2 / max 2 (1 + ‖x‖)) • x := rfl

theorem radialCompression_symm_apply (x : E) :
    radialCompression.symm x = (min 1 (2 - ‖x‖))⁻¹ • x := rfl

theorem radialCompression_eq_self {x : E} (hx : ‖x‖ ≤ 1) :
    radialCompression x = x := compress_eq_self hx

theorem radialCompression_symm_eq_self {x : E} (hx : ‖x‖ ≤ 1) :
    radialCompression.symm x = x := expand_eq_self hx

theorem norm_radialCompression_sub_le (x y : E) :
    ‖radialCompression x - radialCompression y‖ ≤
      4 / max 2 (1 + ‖x‖) * ‖x - y‖ := by
  let p := max 2 (1 + ‖x‖)
  let q := max 2 (1 + ‖y‖)
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hyq : ‖y‖ ≤ q := by dsimp [q]; linarith [le_max_right (2 : ℝ) (1 + ‖y‖)]
  have hd : |q - p| ≤ ‖x - y‖ := by
    have h := abs_max_sub_max_le_max (2 : ℝ) (1 + ‖y‖) 2 (1 + ‖x‖)
    have he : 1 + ‖y‖ - (1 + ‖x‖) = ‖y‖ - ‖x‖ := by ring
    rw [sub_self, abs_zero, he,
      show max (0 : ℝ) |‖y‖ - ‖x‖| = |‖y‖ - ‖x‖| from max_eq_right (abs_nonneg _)] at h
    exact h.trans (by simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x)
  have heq : (2 / p) • x - (2 / q) • y =
      (2 / p) • (x - y) + (2 / p - 2 / q) • y := by
    rw [smul_sub, sub_smul]
    abel
  have habs : |2 / p - 2 / q| = 2 * |q - p| / (p * q) := by
    have he : 2 / p - 2 / q = 2 * (q - p) / (p * q) := by field_simp
    rw [he, abs_div, abs_mul, abs_of_pos (mul_pos hp hq)]
    norm_num
  change ‖(2 / p) • x - (2 / q) • y‖ ≤ 4 / p * ‖x - y‖
  rw [heq]
  calc
    _ ≤ ‖(2 / p) • (x - y)‖ + ‖(2 / p - 2 / q) • y‖ := norm_add_le _ _
    _ = (2 / p) * ‖x - y‖ + (2 * |q - p| / (p * q)) * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 / p), habs]
    _ ≤ (2 / p) * ‖x - y‖ + (2 * ‖x - y‖ / (p * q)) * q := by
      gcongr
    _ = 4 / p * ‖x - y‖ := by field_simp; ring

theorem norm_radialCompression_conjugate_sub_le {f : E → E} {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) {x : E} (hx : x ∈ ball (0 : E) 2) (hx1 : 1 < ‖x‖) :
    ‖radialCompression (f (radialCompression.symm x)) - x‖ ≤ 2 * C * (2 - ‖x‖) := by
  have hp : 0 < 2 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hw : ‖radialCompression.symm x‖ = ‖x‖ / (2 - ‖x‖) := by
    rw [radialCompression_symm_apply, min_eq_right (by linarith), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    ring
  have hw1 : 1 < ‖radialCompression.symm x‖ := by
    rw [hw, lt_div_iff₀ hp]
    linarith
  have hd : max 2 (1 + ‖radialCompression.symm x‖) = 2 / (2 - ‖x‖) := by
    rw [max_eq_right (by linarith : 2 ≤ 1 + ‖radialCompression.symm x‖), hw]
    field_simp
    ring
  have h := norm_radialCompression_sub_le (radialCompression.symm x)
    (f (radialCompression.symm x))
  rw [(radialCompression (E := E)).right_inv hx, norm_sub_rev x] at h
  calc
    _ ≤ 4 / max 2 (1 + ‖radialCompression.symm x‖) *
        ‖radialCompression.symm x - f (radialCompression.symm x)‖ := h
    _ ≤ 4 / max 2 (1 + ‖radialCompression.symm x‖) * C := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [norm_sub_rev] using hf (radialCompression.symm x)
    _ = 2 * C * (2 - ‖x‖) := by rw [hd]; field_simp; ring

theorem continuous_radialCompression_conjugateMap {f : E → E} (hf : Continuous f)
    {C : ℝ} (hbound : ∀ x, ‖f x - x‖ ≤ C) :
    Continuous ((radialCompression (E := E)).symm.conjugateMap f) := by
  let e := radialCompression (E := E)
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ ball (0 : E) 2
  · have hh : ContinuousAt (fun y => e (f (e.symm y))) x :=
      (e.continuousAt (mem_univ _)).comp
        (hf.continuousAt.comp (e.continuousAt_symm hx))
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact e.symm.conjugateMap_of_mem f hy
  · have hx2 : 2 ≤ ‖x‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hx
    have heq : e.symm.conjugateMap f x = x := e.symm.conjugateMap_of_notMem f hx
    have hopen : IsOpen {y : E | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hnear : ∀ᶠ y in 𝓝 x, 1 < ‖y‖ := hopen.mem_nhds (by
      change 1 < ‖x‖
      linarith)
    have hb : Tendsto (fun y : E => 2 * C * max 0 (2 - ‖y‖)) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : E => 2 * C * max 0 (2 - ‖y‖)) :=
        continuous_const.fun_mul (continuous_const.max (continuous_const.fun_sub continuous_norm))
      simpa only [ContinuousAt, max_eq_left (by linarith : 2 - ‖x‖ ≤ 0), mul_zero] using
        hc.continuousAt (x := x)
    have hz : Tendsto (fun y : E => e.symm.conjugateMap f y - y) (𝓝 x) (𝓝 0) := by
      apply squeeze_zero_norm' _ hb
      filter_upwards [hnear] with y hy
      by_cases hy2 : y ∈ ball (0 : E) 2
      · rw [e.symm.conjugateMap_of_mem f hy2]
        exact (norm_radialCompression_conjugate_sub_le hbound hy2 hy).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      · rw [e.symm.conjugateMap_of_notMem f hy2, sub_self, norm_zero]
        positivity
    have hh := hz.add (continuous_id.continuousAt (x := x))
    change Tendsto (e.symm.conjugateMap f) (𝓝 x) (𝓝 (e.symm.conjugateMap f x))
    rw [heq]
    simpa only [sub_add_cancel, zero_add, id_eq] using hh

end OpenPartialHomeomorph

namespace Homeomorph

open OpenPartialHomeomorph (radialCompression)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def radialCompactification (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) : E ≃ₜ E := by
  let e := radialCompression (E := E)
  have hleft (g : E ≃ₜ E) :
      Function.LeftInverse (e.symm.conjugateMap g.symm) (e.symm.conjugateMap g) := by
    intro x
    by_cases hx : x ∈ e.target
    · rw [e.symm.conjugateMap_of_mem g hx, OpenPartialHomeomorph.symm_symm,
        e.symm.conjugateMap_of_mem g.symm (e.map_source (mem_univ _)),
        OpenPartialHomeomorph.symm_symm]
      rw [e.left_inv (mem_univ _), g.symm_apply_apply, e.right_inv hx]
    · rw [e.symm.conjugateMap_of_notMem g hx, e.symm.conjugateMap_of_notMem g.symm hx]
  have hi (x : E) : ‖f.symm x - x‖ ≤ C := by
    simpa only [f.apply_symm_apply, norm_sub_rev] using hf (f.symm x)
  exact {
    toFun := e.symm.conjugateMap f
    invFun := e.symm.conjugateMap f.symm
    left_inv := hleft f
    right_inv := hleft f.symm
    continuous_toFun := OpenPartialHomeomorph.continuous_radialCompression_conjugateMap
      f.continuous hf
    continuous_invFun := OpenPartialHomeomorph.continuous_radialCompression_conjugateMap
      f.symm.continuous hi }

theorem radialCompactification_apply (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) (x : E) :
    f.radialCompactification hf x = radialCompression.symm.conjugateMap f x := rfl

theorem radialCompactification_symm_apply (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) (x : E) :
    (f.radialCompactification hf).symm x =
      radialCompression.symm.conjugateMap f.symm x := rfl

theorem radialCompactification_eqOn_compl (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) :
    EqOn (f.radialCompactification hf) id (ball 0 2)ᶜ ∧
      EqOn (f.radialCompactification hf).symm id (ball 0 2)ᶜ :=
  ⟨fun _ hx => radialCompression.symm.conjugateMap_of_notMem f hx,
    fun _ hx => radialCompression.symm.conjugateMap_of_notMem f.symm hx⟩

theorem radialCompactification_apply_of_norm_le (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) {x : E} (hx : ‖x‖ ≤ 1) (hfx : ‖f x‖ ≤ 1) :
    f.radialCompactification hf x = f x := by
  rw [radialCompactification_apply,
    radialCompression.symm.conjugateMap_of_mem f (by
      change x ∈ ball (0 : E) 2
      rw [mem_ball, dist_zero_right]
      linarith)]
  rw [OpenPartialHomeomorph.symm_symm,
    OpenPartialHomeomorph.radialCompression_symm_eq_self hx,
    OpenPartialHomeomorph.radialCompression_eq_self hfx]

theorem radialCompactification_eventuallyEq (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) {x : E} (hx : ‖x‖ < 1) (hfx : ‖f x‖ < 1) :
    (f.radialCompactification hf : E → E) =ᶠ[𝓝 x] f := by
  have hU : IsOpen {y : E | ‖y‖ < 1} := isOpen_lt continuous_norm continuous_const
  have hV : IsOpen {y : E | ‖f y‖ < 1} :=
    isOpen_lt f.continuous.norm continuous_const
  filter_upwards [hU.mem_nhds hx, hV.mem_nhds hfx] with y hy hfy
  exact f.radialCompactification_apply_of_norm_le hf hy.le hfy.le

theorem exists_supported_isotopy_agreeing_of_bounded_displacement (f : E ≃ₜ E) {C : ℝ}
    (hf : ∀ x, ‖f x - x‖ ≤ C) :
    ∃ H : ℝ → E ≃ₜ E,
      Continuous (fun q : ℝ × E => H q.1 q.2) ∧
      Continuous (fun q : ℝ × E => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl E ∧
      (∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1 → H 1 x = f x) ∧
      (∀ t, EqOn (H t) id (ball 0 2)ᶜ ∧ EqOn (H t).symm id (ball 0 2)ᶜ) ∧
      (f 0 = 0 → (H 1 : E → E) =ᶠ[𝓝 0] f ∧ ∀ t, H t 0 = 0) := by
  let g := f.radialCompactification hf
  obtain ⟨H, hH, hHi, hH0, hH1, hfix, _, hzero⟩ :=
    g.alexander_trick (by norm_num : (0 : ℝ) ≤ 2) (f.radialCompactification_eqOn_compl hf).1
  refine ⟨H, hH, hHi, hH0, ?_, hfix, ?_⟩
  · intro x hx hfx
    rw [hH1]
    exact f.radialCompactification_apply_of_norm_le hf hx hfx
  · intro hf0
    have hg0 : g 0 = 0 := (f.radialCompactification_apply_of_norm_le hf
      (by simp) (by simp [hf0])).trans hf0
    refine ⟨?_, hzero hg0⟩
    rw [hH1]
    exact f.radialCompactification_eventuallyEq hf (by simp) (by simp [hf0])

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/RadialCompactification.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/PlanarLocalization.lean ======
section


open Set Metric Filter Topology Schoenflies
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PlanarJordan

namespace Homeomorph

private theorem image_closedBall_zero_of_norm
    {E : Type*} [NormedAddCommGroup E] (g : E ≃ₜ E) (hg : ∀ x, ‖g x‖ = ‖x‖) (r : ℝ) :
    g '' closedBall 0 r = closedBall 0 r := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [mem_closedBall, dist_zero_right, hg] using hx
  · intro y hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    have h := hg (g.symm y)
    rw [g.apply_symm_apply] at h
    simpa only [mem_closedBall, dist_zero_right, ← h] using hy

theorem exists_supported_eqOn_closedBall_or_reflection (f : Plane ≃ₜ Plane) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      (L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection) ∧
      ∃ g : Plane ≃ₜ Plane, ∃ R > 0,
        EqOn g (f ∘ L) (closedBall 0 1) ∧ EqOn g id (ball 0 R)ᶜ := by
  let K : Set Plane := closedBall 0 1
  let J : Set Plane := sphere 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hJ : IsJordanCurve J := by
    simpa only [Subtype.range_coe] using isJordanCurve_range_of_isEmbedding_circle
      (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : J → Plane))
  have hfront : frontier K = J := frontier_closedBall (0 : Plane) one_ne_zero
  have hregion : closure (inside J) = K := by
    rw [← hfront]
    apply closure_inside_frontier_eq_of_isCompact hK (hfront.symm ▸ hJ)
    rw [interior_closedBall (0 : Plane) one_ne_zero]
    exact nonempty_ball.mpr zero_lt_one
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp
    (hK.union (hK.image f.continuous)).isBounded
  have hRpos : 0 < R := by
    have h := hR (Or.inl (show (0 : Plane) ∈ K by simp [K]))
    simpa using h
  have hKR : K ⊆ ball 0 R := fun x hx => hR (Or.inl hx)
  have hfKR : f '' K ⊆ ball 0 R := fun x hx => hR (Or.inr hx)
  have hfr : closure (inside (f '' J)) = f '' K := by
    rw [← image_inside, ← f.image_closure, hregion]
  obtain ⟨h, hhK, hhfix⟩ := exists_image_closed_region_eqOn_compl hJ
    (isJordanCurve_image f hJ) isOpen_ball (convex_ball (0 : Plane) R).isPreconnected
    (hregion ▸ hKR) (hfr ▸ hfKR)
  rw [hregion, hfr] at hhK
  let q := f.trans h.symm
  have hqK : q '' K = K := by
    change (h.symm ∘ f) '' K = K
    rw [image_comp, ← hhK]
    exact h.symm_image_image K
  have hqJ : q '' J = J := by
    rw [← hfront, q.image_frontier, hqK]
  let ψ : J ≃ₜ J := (q.image J).trans (Homeomorph.setCongr hqJ)
  obtain ⟨L, hL, a, hanorm, haJ, hafix⟩ := exists_supported_homeomorph_sphere_or_reflection ψ
  let p := L.toHomeomorph.trans q
  have hpK : p '' K = K := by
    change (q ∘ L) '' K = K
    have hLK : L '' K = K := image_closedBall_zero_of_norm L.toHomeomorph L.norm_map 1
    rw [image_comp, hLK, hqK]
  have haK : a '' K = K := image_closedBall_zero_of_norm a hanorm 1
  have hpa : EqOn p a (frontier K) := by
    intro x hx
    have hxJ : x ∈ J := hfront ▸ hx
    exact (haJ ⟨x, hxJ⟩).symm
  obtain ⟨b, hbp, hba⟩ := p.exists_pasting_of_image_eq a hK.isClosed (hpK.trans haK.symm) hpa
  have hbfix : EqOn b id (ball 0 2)ᶜ := by
    intro x hx
    have hxK : x ∉ interior K := by
      rw [interior_closedBall (0 : Plane) one_ne_zero]
      exact fun hmem => hx (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hmem)
    exact (hba hxK).trans (hafix hx)
  refine ⟨L, hL, b.trans h, max R 2, hRpos.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    change h (b x) = f (L x)
    rw [hbp hx]
    exact h.apply_symm_apply (f (L x))
  · intro x hx
    have hxR : x ∉ ball (0 : Plane) R :=
      fun hmem => hx (ball_subset_ball (le_max_left _ _) hmem)
    have hx2 : x ∉ ball (0 : Plane) 2 :=
      fun hmem => hx (ball_subset_ball (le_max_right _ _) hmem)
    change h (b x) = x
    rw [hbfix hx2, id_eq, hhfix hxR]
    rfl

end Homeomorph

namespace OpenPartialHomeomorph

theorem exists_supported_eventuallyEq_or_reflection (e : OpenPartialHomeomorph Plane Plane)
    (h0 : (0 : Plane) ∈ e.source) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      (L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection) ∧
      ∃ g : Plane ≃ₜ Plane, ∃ R > 0,
        (g : Plane → Plane) =ᶠ[𝓝 0] (e ∘ L) ∧ EqOn g id (ball 0 R)ᶜ := by
  obtain ⟨f, hf, _⟩ := e.exists_homeomorph_eventuallyEq h0
  obtain ⟨L, hL, g, R, hR, hg, hfix⟩ := f.exists_supported_eqOn_closedBall_or_reflection
  have hL0 : Tendsto L (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := (0 : Plane))
  refine ⟨L, hL, g, R, hR, ?_, hfix⟩
  filter_upwards [hf.comp_tendsto hL0, ball_mem_nhds (0 : Plane) zero_lt_one] with x hx hxb
  exact (hg (ball_subset_closedBall hxb)).trans hx

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/PlanarLocalization.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/PlanarGermIsotopy.lean ======
section


open Set Metric Filter Topology Schoenflies
open DifferentialGeometry.Topology

namespace OpenPartialHomeomorph

theorem exists_supported_isotopy_linearizing_germ (e : OpenPartialHomeomorph Plane Plane)
    (h0 : (0 : Plane) ∈ e.source) (he0 : e 0 = 0) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      (L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection) ∧
      ∃ R > 0, ∃ H : ℝ → Plane ≃ₜ Plane,
        Continuous (fun p : ℝ × Plane => H p.1 p.2) ∧
        Continuous (fun p : ℝ × Plane => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl Plane ∧ (∀ t, H t 0 = 0) ∧
        (∀ t, EqOn (H t) id (ball 0 R)ᶜ ∧ EqOn (H t).symm id (ball 0 R)ᶜ) ∧
        (fun x => e (H 1 x)) =ᶠ[𝓝 0] L := by
  have ht : (0 : Plane) ∈ e.target := he0 ▸ e.map_source h0
  have hei0 : e.symm 0 = 0 := by simpa only [he0] using e.left_inv h0
  obtain ⟨L, hL, g, R, hR, hg, hfix⟩ := e.symm.exists_supported_eventuallyEq_or_reflection ht
  have hg0 : g 0 = 0 := by
    have h := hg.eq_of_nhds
    simpa only [Function.comp_apply, map_zero, hei0] using h
  obtain ⟨H, hH, hHi, hH0, hH1, hHfix, _, hHzero⟩ := g.alexander_trick hR.le hfix
  refine ⟨L, hL, R, hR, H, hH, hHi, hH0, hHzero hg0, hHfix, ?_⟩
  have hL0 : Tendsto L (𝓝 (0 : Plane)) (𝓝 0) := by
    simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := (0 : Plane))
  filter_upwards [hg, hL0.eventually (e.open_target.mem_nhds ht)] with x hx hxt
  rw [hH1, hx]
  exact e.right_inv hxt

theorem exists_isotopy_linearizing_germ_in_ball (e : OpenPartialHomeomorph Plane Plane)
    (h0 : (0 : Plane) ∈ e.source) (he0 : e 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
      (L = LinearIsometryEquiv.refl ℝ _ ∨ L = planarReflection) ∧
      ∃ K : Set Plane, IsCompact K ∧ K ⊆ ball 0 η ∧
        ∃ H : ℝ → Plane ≃ₜ Plane,
          Continuous (fun p : ℝ × Plane => H p.1 p.2) ∧
          Continuous (fun p : ℝ × Plane => (H p.1).symm p.2) ∧
          H 0 = Homeomorph.refl Plane ∧ (∀ t, H t 0 = 0) ∧
          (∀ t, EqOn (H t) id Kᶜ ∧ EqOn (H t).symm id Kᶜ) ∧
          (fun x => e (H 1 x)) =ᶠ[𝓝 0] L := by
  obtain ⟨L, hL, R, hR, D, hD, hDi, hD0, hDz, hDfix, hDe⟩ :=
    e.exists_supported_isotopy_linearizing_germ h0 he0
  have ha : 0 < η / 2 := by positivity
  let s : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (η / 2) ha.ne'
  let q : OpenPartialHomeomorph Plane Plane :=
    s.symm.toOpenPartialHomeomorph.trans (radialCompression.trans s.toOpenPartialHomeomorph)
  have hqs : q.source = univ := by simp [q]
  have hnorm (x : Plane) : ‖s.symm x‖ = (η / 2)⁻¹ * ‖x‖ := by
    change ‖(η / 2)⁻¹ • x‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have hqsmall {x : Plane} (hx : x ∈ ball 0 (η / 2)) : q x = x ∧ q.symm x = x := by
    have hn : ‖s.symm x‖ ≤ 1 := by
      rw [hnorm]
      have hlt : ‖x‖ < η / 2 := mem_ball_zero_iff.mp hx
      exact (by simpa only [inv_mul_cancel₀ ha.ne'] using
        mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr ha.le))
    constructor
    · change s (radialCompression (s.symm x)) = x
      rw [radialCompression_eq_self hn, s.apply_symm_apply]
    · change s (radialCompression.symm (s.symm x)) = x
      rw [radialCompression_symm_eq_self hn, s.apply_symm_apply]
  have hqrange (x : Plane) : q x ∈ ball 0 η := by
    have hn : ‖radialCompression (s.symm x)‖ < 2 :=
      mem_ball_zero_iff.mp (radialCompression.map_source (mem_univ _))
    rw [mem_ball_zero_iff]
    change ‖(η / 2) • radialCompression (s.symm x)‖ < η
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    nlinarith
  have hq0 := hqsmall (x := 0) (mem_ball_self ha)
  have hqt0 : (0 : Plane) ∈ q.target :=
    hq0.1 ▸ q.map_source (hqs ▸ mem_univ _)
  have hcompact : IsCompact (q '' closedBall (0 : Plane) R) :=
    (isCompact_closedBall (0 : Plane) R).image_of_continuousOn
      (q.continuousOn.mono (hqs ▸ subset_univ _))
  have hsub : q '' closedBall (0 : Plane) R ⊆ ball 0 η := by
    rintro _ ⟨x, _, rfl⟩
    exact hqrange x
  have hfix (t : ℝ) : EqOn (D t) id (closedBall (0 : Plane) R)ᶜ ∧
      EqOn (D t).symm id (closedBall (0 : Plane) R)ᶜ :=
    ⟨(hDfix t).1.mono (compl_subset_compl.mpr ball_subset_closedBall),
      (hDfix t).2.mono (compl_subset_compl.mpr ball_subset_closedBall)⟩
  obtain ⟨H, hH, hHi, hHe, hHfix⟩ := q.symm.exists_conjugate_homeomorph_family
    D hD hDi (isCompact_closedBall (0 : Plane) R) (by
      change closedBall (0 : Plane) R ⊆ q.source
      rw [hqs]
      exact subset_univ _) hfix
  have hHg : (H 1 : Plane → Plane) =ᶠ[𝓝 0] D 1 := by
    have ht : Tendsto (D 1) (𝓝 (0 : Plane)) (𝓝 0) := by
      simpa only [ContinuousAt, hDz] using (D 1).continuous.continuousAt (x := (0 : Plane))
    filter_upwards [q.open_target.mem_nhds hqt0, ball_mem_nhds _ ha,
      ht.eventually (ball_mem_nhds _ ha)] with x hx hxsmall hxD
    rw [(hHe 1 x).1, q.symm.conjugateMap_of_mem _ hx]
    change q (D 1 (q.symm x)) = D 1 x
    rw [(hqsmall hxsmall).2, (hqsmall hxD).1]
  refine ⟨L, hL, q '' closedBall 0 R, hcompact, hsub, H, hH, hHi, ?_, ?_, hHfix, ?_⟩
  · apply Homeomorph.ext
    intro x
    rw [(hHe 0 x).1, hD0]
    by_cases hx : x ∈ q.target
    · rw [q.symm.conjugateMap_of_mem _ hx]
      exact q.right_inv hx
    · exact q.symm.conjugateMap_of_notMem _ hx
  · intro t
    rw [(hHe t 0).1, q.symm.conjugateMap_of_mem _ hqt0]
    change q (D t (q.symm 0)) = 0
    rw [hq0.2, hDz, hq0.1]
  · filter_upwards [hHg, hDe] with x hx he
    rw [hx]
    exact he

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/PlanarGermIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SurfaceChartSmoothing.lean ======
section


open Set Metric Filter Topology Manifold Schoenflies
open scoped ContDiff Manifold

namespace DifferentialGeometry.Manifold

theorem exists_isotopy_smoothing_surface_chart
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℝ, Plane) ∞ M] (e : OpenPartialHomeomorph Plane M)
    {U : Set Plane} (hU : IsOpen U) (hU0 : (0 : Plane) ∈ U) (hUs : U ⊆ e.source) :
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ U ∧ IsCompact (e '' K) ∧
      ∃ a : ℝ → Plane ≃ₜ Plane,
        Continuous (fun p : ℝ × Plane => a p.1 p.2) ∧
        Continuous (fun p : ℝ × Plane => (a p.1).symm p.2) ∧
        a 0 = Homeomorph.refl Plane ∧ (∀ t, a t 0 = 0) ∧
        (∀ t, EqOn (a t) id Kᶜ ∧ EqOn (a t).symm id Kᶜ) ∧
        ∃ J : ℝ → M ≃ₜ M,
          Continuous (fun p : ℝ × M => J p.1 p.2) ∧
          Continuous (fun p : ℝ × M => (J p.1).symm p.2) ∧
          J 0 = Homeomorph.refl M ∧
          (∀ t, EqOn (J t) id (e '' K)ᶜ ∧ EqOn (J t).symm id (e '' K)ᶜ) ∧
          (∀ t q, q ∈ e.source →
            J t (e q) = e (a t q) ∧ (J t).symm (e q) = e ((a t).symm q)) ∧
          ∃ r > 0, ∃ c : OpenPartialHomeomorph Plane M,
            c.source = ball 0 r ∧ ball 0 r ⊆ U ∧
            (∀ q, c q = e (a 1 q)) ∧
            (∀ y, c.symm y = (a 1).symm (e.symm y)) ∧
            c.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ M ∧
            ∀ b : OpenPartialHomeomorph M Plane,
              b ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ M →
              ContDiffOn ℝ ∞ (c.trans b) (c.trans b).source ∧
              ContDiffOn ℝ ∞ (c.trans b).symm (c.trans b).target := by
  let b := chartAt Plane (e 0)
  let d := b.trans (Homeomorph.subRight (b (e 0))).toOpenPartialHomeomorph
  have hds : d.source = b.source := by simp [d]
  have hde : e 0 ∈ d.source := by rw [hds]; exact mem_chart_source Plane (e 0)
  have hd0 : d (e 0) = 0 := by change b (e 0) - b (e 0) = 0; exact sub_self _
  have hd : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ d d.source := by
    change ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
      (fun x => b x - b (e 0)) d.source
    exact ((contDiff_id.sub contDiff_const).contMDiff).comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℝ, Plane))).mono (fun _ hx => hx.1))
  have hdi : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ d.symm d.target := by
    change ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
      (fun x => b.symm (x + b (e 0))) d.target
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, Plane))).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn (fun _ hx => hx.2)
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU 0 hU0
  obtain ⟨L, _, K, hK, hKη, a, ha, hai, ha0, haz, hafix, hlinear⟩ :=
    (e.trans d).exists_isotopy_linearizing_germ_in_ball ⟨hUs hU0, hde⟩ hd0 hη
  have hKU : K ⊆ U := hKη.trans hηU
  have hKs : K ⊆ e.source := hKU.trans hUs
  have heK : IsCompact (e '' K) :=
    hK.image_of_continuousOn (e.continuousOn.mono hKs)
  obtain ⟨J, hJ, hJi, hJe, hJfix⟩ :=
    e.symm.exists_conjugate_homeomorph_family a ha hai hK hKs hafix
  have hJ0 : J 0 = Homeomorph.refl M := by
    apply Homeomorph.ext
    intro y
    rw [(hJe 0 y).1, ha0]
    by_cases hy : y ∈ e.target
    · rw [e.symm.conjugateMap_of_mem _ hy]
      exact e.right_inv hy
    · exact e.symm.conjugateMap_of_notMem _ hy
  have hframe (t : ℝ) (q : Plane) (hq : q ∈ e.source) :
      J t (e q) = e (a t q) ∧ (J t).symm (e q) = e ((a t).symm q) := by
    constructor
    · rw [(hJe t (e q)).1, e.symm.conjugateMap_of_mem _ (e.map_source hq)]
      change e (a t (e.symm (e q))) = _
      rw [e.left_inv hq]
    · rw [(hJe t (e q)).2, e.symm.conjugateMap_of_mem _ (e.map_source hq)]
      change e ((a t).symm (e.symm (e q))) = _
      rw [e.left_inv hq]
  let f := (a 1).toOpenPartialHomeomorph.trans e
  let g := f.trans d
  have hg0 : (0 : Plane) ∈ g.source := by
    change ((0 : Plane) ∈ univ ∧ a 1 0 ∈ e.source) ∧ e (a 1 0) ∈ d.source
    rw [haz]
    exact ⟨⟨mem_univ _, hUs hU0⟩, hde⟩
  have hn : (g.source ∩ {x | g x = L x} ∩ U) ∈ 𝓝 (0 : Plane) := by
    filter_upwards [g.open_source.mem_nhds hg0, hlinear, hU.mem_nhds hU0] with x hx he hu
    exact ⟨⟨hx, he⟩, hu⟩
  obtain ⟨r, hr, hrg⟩ := Metric.mem_nhds_iff.mp hn
  let c := f.restr (ball 0 r)
  have hcsource : c.source = ball 0 r := by
    rw [OpenPartialHomeomorph.restr_source, isOpen_ball.interior_eq]
    exact inter_eq_right.mpr (fun x hx => (hrg hx).1.1.1)
  have hcrU : ball (0 : Plane) r ⊆ U := fun _ hx => (hrg hx).2
  have hcds {x : Plane} (hx : x ∈ c.source) : c x ∈ d.source :=
    (hrg (hcsource ▸ hx)).1.1.2
  have hcoord {x : Plane} (hx : x ∈ c.source) : d (c x) = L x :=
    (hrg (hcsource ▸ hx)).1.2
  have hcf (x : Plane) (hx : x ∈ c.source) : c x = d.symm (L x) := by
    rw [← hcoord hx]
    exact (d.left_inv (hcds hx)).symm
  have hct {y : M} (hy : y ∈ c.target) : y ∈ d.source := by
    have h := hcds (c.map_target hy)
    rwa [c.right_inv hy] at h
  have hci (y : M) (hy : y ∈ c.target) : c.symm y = L.symm (d y) := by
    apply L.injective
    rw [L.apply_symm_apply]
    have h := hcoord (c.map_target hy)
    rw [c.right_inv hy] at h
    exact h.symm
  have hcsm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c c.source := by
    have hLs : MapsTo L c.source d.target := by
      intro x hx
      rw [← hcoord hx]
      exact d.map_source (hcds hx)
    exact (hdi.comp L.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn hLs).congr
      (fun x hx => hcf x hx)
  have hcsi : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ c.symm c.target :=
    (L.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      (hd.mono (fun _ hy => hct hy))).congr (fun y hy => hci y hy)
  refine ⟨K, hK, hKU, heK, a, ha, hai, ha0, haz, hafix, J, hJ, hJi,
    hJ0, hJfix, hframe, r, hr, c, hcsource, hcrU, fun _ => rfl, fun _ => rfl,
    c.symm.mem_maximalAtlas_of_contMDiffOn hcsi hcsm, ?_⟩
  intro b hb
  have hbsm := contMDiffOn_of_mem_maximalAtlas hb
  have hbsi := contMDiffOn_symm_of_mem_maximalAtlas hb
  constructor
  · exact (hbsm.comp (hcsm.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  · exact (hcsi.comp (hbsi.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/SurfaceChartSmoothing.lean ======
