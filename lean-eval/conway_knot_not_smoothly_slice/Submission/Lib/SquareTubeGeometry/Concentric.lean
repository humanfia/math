import Submission.Lib.TorusRegions
import Submission.Lib.SquareTubeGeometry.Model

/-! Concentric positive levels bound an explicit closed torus product. -/

noncomputable section

namespace Submission.Lib.SquareTubeGeometry

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
  Set Metric Topology Filter

theorem interior_sublevel {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    interior (sublevel r) = {x | depth x < r} := by
  have him : squareChart.IsImage (productDisk r) (sublevel r) := by
    intro p hp
    change depth (squareChart p) ≤ r ↔ p.1 ∈ univ ∧ p.2 ∈ closedBall 0 r
    simp [squareChart_depth hp]
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := squareChart_image_disk hr₂ ▸ interior_subset hx
    have hs := productDisk_source hr₂ hp
    have h := (him.interior hs).mp hx
    rw [productDisk, interior_prod_eq, interior_closedBall _ hr.ne'] at h
    exact (squareChart_depth hs).trans_lt (mem_ball_zero_iff.mp h.2)
  · intro hx
    exact mem_interior_iff_mem_nhds.mpr <| mem_of_superset
      ((isOpen_lt continuous_depth (continuous_const (y := r))).mem_nhds hx)
      (fun y hy => (show depth y < r from hy).le)

theorem frontier_sublevel {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    frontier (sublevel r) = {x | depth x = r} := by
  rw [frontier, (sublevel_compact hr₂).isClosed.closure_eq, interior_sublevel hr hr₂]
  ext x
  exact ⟨fun ⟨h₁,h₂⟩ => le_antisymm h₁ (le_of_not_gt h₂),
    fun (h : depth x = r) => ⟨h.le, h.not_lt⟩⟩

/-- The open chart obtained by rescaling just the two normal coordinates. -/
theorem chart_of_sublevel {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ p : Chart tube, p.carrier = sublevel r ∧ p.mark = core := by
  let a := (Homeomorph.refl Square).prodCongr (Homeomorph.smulOfNeZero (α := Plane) r hr.ne')
  let c := squareChart.symm.trans (a.toOpenPartialHomeomorph.trans squareChart)
  have h₂ : r < 2 := hr₁.trans (by norm_num)
  have hn (q : Square × Plane) : ‖(a q).2‖ = r * ‖q.2‖ := by
    change ‖r • q.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hmap (q : Square × Plane) : q ∈ productDisk 1 ↔ a q ∈ productDisk r := by
    simp only [productDisk, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff, hn]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ hr (b := ‖q.2‖) (c := 1)).symm
  have hc : tube ⊆ c.source := by
    intro x hx
    change x ∈ sublevel 1 at hx
    obtain ⟨q, hq, rfl⟩ := squareChart_image_disk (by norm_num : (1 : ℝ) < 2) ▸ hx
    have hs := productDisk_source (by norm_num) hq
    refine ⟨squareChart.map_source hs, trivial, ?_⟩
    change a (squareChart.symm (squareChart q)) ∈ squareChart.source
    rw [squareChart.left_inv hs]
    exact productDisk_source h₂ ((hmap _).mp hq)
  have he (q : Square × Plane) (hq : q ∈ squareChart.source) :
      c (squareChart q) = squareChart (a q) := by
    change squareChart (a (squareChart.symm (squareChart q))) = _
    rw [squareChart.left_inv hq]
  have him : c '' tube = sublevel r := by
    rw [← sublevel_one, ← squareChart_image_disk (by norm_num : (1 : ℝ) < 2),
      ← squareChart_image_disk h₂]
    ext y
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨a q,(hmap _).mp hq,(he _ (productDisk_source (by norm_num) hq)).symm⟩
    · rintro ⟨q,hq,rfl⟩
      have hpre := (hmap (a.symm q)).mpr (by rwa [a.apply_symm_apply])
      refine ⟨_, ⟨a.symm q,hpre,rfl⟩, ?_⟩
      rw [he _ (productDisk_source (by norm_num) hpre), a.apply_symm_apply]
  have hin : sublevel r ⊆ interior tube := by
    rw [← sublevel_one, interior_sublevel zero_lt_one (by norm_num)]
    exact fun _ hx => lt_of_le_of_lt hx hr₁
  refine ⟨⟨c,hc,him ▸ hin⟩, him, ?_⟩
  change c '' core = core
  apply Eq.trans _ (Set.image_id core)
  apply Set.image_congr
  intro x hx
  obtain ⟨q,hq,rfl⟩ := squareChart_image_disk (by norm_num : (0 : ℝ) < 2) ▸ (sublevel_zero ▸ hx)
  have hv := norm_le_zero_iff.mp (mem_closedBall_zero_iff.mp hq.2)
  rw [he _ (productDisk_source (by norm_num) hq)]
  apply congrArg squareChart
  exact Prod.ext rfl (show r • q.2 = q.2 by simp [hv])

/-- Coordinates on a positive level, with independent longitudinal and normal angles. -/
def shellPoint (r : ℝ) (a : Square × Square) : R3 := squareChart (a.1, r • a.2.val)

private theorem shellPoint_continuous : Continuous (fun q : ℝ × (Square × Square) =>
    shellPoint q.1 q.2) := by
  change Continuous (fun q : ℝ × (Square × Square) => horizontalHeight.symm
    ((2 + (q.1 • (q.2.2.val : Plane)).1) • q.2.1.val, (q.1 • (q.2.2.val : Plane)).2))
  fun_prop

private theorem shellPoint_mem {r : ℝ} (hr : 0 ≤ r) (a : Square × Square) :
    (a.1, r • a.2.val) ∈ productDisk r := by
  refine ⟨trivial, mem_closedBall_zero_iff.mpr ?_⟩
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp a.2.property]

theorem depth_shellPoint {r : ℝ} (hr : 0 ≤ r) (hr₂ : r < 2) (a : Square × Square) :
    depth (shellPoint r a) = r := by
  change depth (squareChart _) = _
  rw [squareChart_depth (productDisk_source hr₂ (shellPoint_mem hr a))]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp a.2.property]

theorem shellPoint_injective {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    Function.Injective (shellPoint r) := by
  intro a b hab
  have heq := squareChart.injOn (productDisk_source hr₂ (shellPoint_mem hr.le a))
    (productDisk_source hr₂ (shellPoint_mem hr.le b)) hab
  refine Prod.ext (show a.1 = b.1 from congrArg (Prod.fst : Square × Plane → Square) heq) ?_
  apply Subtype.ext
  exact (smul_right_injective (M := Plane) hr.ne') (congrArg Prod.snd heq)

theorem range_shellPoint {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    range (shellPoint r) = frontier (sublevel r) := by
  rw [frontier_sublevel hr hr₂]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact depth_shellPoint hr.le hr₂ a
  · intro (hx : depth x = r)
    obtain ⟨q,hq,rfl⟩ := squareChart_image_disk hr₂ ▸ (show x ∈ sublevel r from hx.le)
    have hn := (squareChart_depth (productDisk_source hr₂ hq)).symm.trans hx
    let a : Square := ⟨r⁻¹ • q.2, mem_sphere_zero_iff_norm.mpr (by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, hr.ne'])⟩
    exact ⟨(q.1,a), congrArg squareChart (Prod.ext rfl (show r • r⁻¹ • q.2 = q.2 by simp [hr.ne']))⟩

private def levelParam {r : ℝ} (hr : 0 < r) (hr₂ : r < 2) :
    Square × Square ≃ₜ frontier (sublevel r) :=
  let e := (Homeomorph.setCongr (range_shellPoint hr hr₂))
  (show Square × Square ≃ₜ range (shellPoint r) from
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective _ (shellPoint_injective hr hr₂))
      ((shellPoint_continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))).trans e

theorem concentric_product {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 2) :
    HasBoundaryProduct (sublevel r) (sublevel R) := by
  let I := Icc r R
  let shell := sublevel R \ interior (sublevel r)
  let f (p : I × (Square × Square)) : shell :=
    ⟨shellPoint p.1 p.2, by
      have heq := depth_shellPoint (hr.le.trans p.1.2.1) (p.1.2.2.trans_lt hR) p.2
      refine ⟨heq.le.trans p.1.2.2, ?_⟩
      rw [interior_sublevel hr (hrR.trans hR)]
      exact not_lt.mpr (p.1.2.1.trans heq.ge)⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he : shellPoint a.1 a.2 = shellPoint b.1 b.2 := congrArg Subtype.val hab
    have h₁ : a.1 = b.1 := Subtype.ext (by
      simpa only [depth_shellPoint (hr.le.trans a.1.2.1) (a.1.2.2.trans_lt hR),
        depth_shellPoint (hr.le.trans b.1.2.1) (b.1.2.2.trans_lt hR)] using congrArg depth he)
    rw [h₁] at he
    exact Prod.ext h₁ (shellPoint_injective (hr.trans_le b.1.2.1) (b.1.2.2.trans_lt hR) he)
  have hsur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have hxr : r ≤ depth x := by
      have hh := hx.2
      rw [interior_sublevel hr (hrR.trans hR)] at hh
      exact le_of_not_gt hh
    have hxR := (show depth x ≤ R from hx.1)
    have hx' := hr.trans_le hxr
    have hx₂ := hxR.trans_lt hR
    have hm : x ∈ frontier (sublevel (depth x)) := by rw [frontier_sublevel hx' hx₂]; rfl
    obtain ⟨a,ha⟩ := range_shellPoint hx' hx₂ ▸ hm
    exact ⟨(⟨_,hxr,hxR⟩,a), Subtype.ext ha⟩
  let k : I × (Square × Square) ≃ₜ shell :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hsur⟩)
      ((shellPoint_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _)
  let l := levelParam hr (hrR.trans hR)
  let j := ((iccHomeoI r R hrR).symm.prodCongr l.symm).trans k
  have hj (t : unitInterval) (x : frontier (sublevel r)) :
      (j (t,x)).val = shellPoint ((R-r)*(t:ℝ) + r) (l.symm x) := by
    change shellPoint ((iccHomeoI r R hrR).symm t).val (l.symm x) = _
    rw [iccHomeoI_symm_apply_coe]
  have ends (t : unitInterval) (s : ℝ) (hs : 0 < s) (hs₂ : s < 2)
      (ht : (R-r)*(t:ℝ) + r = s) :
      range (fun x => (j (t,x)).val) = frontier (sublevel s) := by
    simp only [hj, ht]
    rw [← range_shellPoint hs hs₂]
    exact l.symm.surjective.range_comp (shellPoint s)
  exact ⟨j, ends 0 r hr (hrR.trans hR) (by simp), ends 1 R (hr.trans hrR) hR (by simp)⟩

/-- A concentric closed tube fits in any prescribed open neighborhood of the core. -/
theorem small_tube_product (U : Set R3) (hU : IsOpen U) (hcore : core ⊆ U) :
    ∃ p : Chart tube, p.mark = core ∧ p.carrier ⊆ U ∧ HasBoundaryProduct p.carrier tube := by
  obtain ⟨s,hs,_,hsub⟩ := exists_thicker_sublevel (r := 0) (by norm_num) hU (sublevel_zero ▸ hcore)
  let r : ℝ := min s (1/2)
  have hr : 0 < r := lt_min hs (by norm_num)
  have hr₁ : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨p, hp, hm⟩ := chart_of_sublevel hr hr₁
  exact ⟨p, hm, hp ▸ (sublevel_mono (min_le_left _ _)).trans hsub,
    hp ▸ concentric_product hr hr₁ (by norm_num)⟩

end Submission.Lib.SquareTubeGeometry
