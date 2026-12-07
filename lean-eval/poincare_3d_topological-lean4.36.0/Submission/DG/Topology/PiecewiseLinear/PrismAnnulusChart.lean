-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/CornerRounding.lean, DifferentialGeometry/Topology/Manifold/RoundedStrip.lean, DifferentialGeometry/Topology/Manifold/RoundedCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismAnnulusChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.Manifold.Homeomorph.Transport
import Submission.DG.Topology.Simplex.NormedBall
import Submission.DG.Topology.PiecewiseLinear.PLBallSphere

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/CornerRounding.lean ======
section


open Set Topology
open scoped ContDiff

namespace DifferentialGeometry.Manifold

def cornerSquaring (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 * p.2, p.1 ^ 2 - p.2 ^ 2)

noncomputable def cornerRoot (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2) / 2),
    Real.sqrt ((Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2) / 2))

theorem contDiff_cornerSquaring : ContDiff ℝ ∞ cornerSquaring := by
  exact ((contDiff_const.mul contDiff_fst).mul contDiff_snd).prodMk
    ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2))

theorem continuous_cornerRoot : Continuous cornerRoot := by
  unfold cornerRoot
  fun_prop

theorem cornerRoot_nonneg (p : ℝ × ℝ) :
    0 ≤ (cornerRoot p).1 ∧ 0 ≤ (cornerRoot p).2 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

theorem cornerRoot_cornerSquaring {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    cornerRoot (cornerSquaring p) = p := by
  have hs : Real.sqrt ((2 * p.1 * p.2) ^ 2 + (p.1 ^ 2 - p.2 ^ 2) ^ 2) =
      p.1 ^ 2 + p.2 ^ 2 := by
    rw [show (2 * p.1 * p.2) ^ 2 + (p.1 ^ 2 - p.2 ^ 2) ^ 2 =
      (p.1 ^ 2 + p.2 ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  apply Prod.ext
  · change Real.sqrt ((Real.sqrt _ + (p.1 ^ 2 - p.2 ^ 2)) / 2) = p.1
    dsimp only [cornerSquaring]
    rw [hs, show (p.1 ^ 2 + p.2 ^ 2 + (p.1 ^ 2 - p.2 ^ 2)) / 2 = p.1 ^ 2 by ring]
    exact Real.sqrt_sq hp.1
  · change Real.sqrt ((Real.sqrt _ - (p.1 ^ 2 - p.2 ^ 2)) / 2) = p.2
    dsimp only [cornerSquaring]
    rw [hs, show (p.1 ^ 2 + p.2 ^ 2 - (p.1 ^ 2 - p.2 ^ 2)) / 2 = p.2 ^ 2 by ring]
    exact Real.sqrt_sq hp.2

theorem cornerSquaring_cornerRoot {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    cornerSquaring (cornerRoot p) = p := by
  let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hr : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |p.2| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])
  have hplus : 0 ≤ (r + p.2) / 2 := by have h := (abs_le.mp habs).1; linarith
  have hminus : 0 ≤ (r - p.2) / 2 := by have h := (abs_le.mp habs).2; linarith
  have hx : (cornerRoot p).1 ^ 2 = (r + p.2) / 2 := Real.sq_sqrt hplus
  have hy : (cornerRoot p).2 ^ 2 = (r - p.2) / 2 := Real.sq_sqrt hminus
  have hsq : (2 * (cornerRoot p).1 * (cornerRoot p).2) ^ 2 = p.1 ^ 2 := by
    calc
      _ = 4 * (cornerRoot p).1 ^ 2 * (cornerRoot p).2 ^ 2 := by ring
      _ = (r + p.2) * (r - p.2) := by rw [hx, hy]; ring
      _ = p.1 ^ 2 := by nlinarith [hr]
  apply Prod.ext
  · have hn := cornerRoot_nonneg p
    exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg (by norm_num) hn.1) hn.2) hp).mp hsq
  · change (cornerRoot p).1 ^ 2 - (cornerRoot p).2 ^ 2 = p.2
    rw [hx, hy]
    ring

noncomputable def quadrantHalfPlaneHomeomorph :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ≃ₜ {p : ℝ × ℝ | 0 ≤ p.1} where
  toFun p := ⟨cornerSquaring p.val, by
    change 0 ≤ 2 * p.val.1 * p.val.2
    exact mul_nonneg (mul_nonneg (by norm_num) p.property.1) p.property.2⟩
  invFun p := ⟨cornerRoot p.val, cornerRoot_nonneg p.val⟩
  left_inv p := Subtype.ext (cornerRoot_cornerSquaring p.property)
  right_inv p := Subtype.ext (cornerSquaring_cornerRoot p.property)
  continuous_toFun := by
    apply (contDiff_cornerSquaring.continuous.comp continuous_subtype_val).subtype_mk
  continuous_invFun := (continuous_cornerRoot.comp continuous_subtype_val).subtype_mk _

theorem cornerSquaring_fst_eq_zero_iff (p : ℝ × ℝ) :
    (cornerSquaring p).1 = 0 ↔ p.1 = 0 ∨ p.2 = 0 := by
  simp [cornerSquaring, mul_eq_zero]

theorem cornerSquaring_first_face_iff {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    (cornerSquaring p).1 = 0 ∧ (cornerSquaring p).2 ≤ 0 ↔ p.1 = 0 := by
  constructor
  · rintro ⟨hz, hn⟩
    rcases (cornerSquaring_fst_eq_zero_iff p).mp hz with h | h
    · exact h
    · change p.1 ^ 2 - p.2 ^ 2 ≤ 0 at hn
      rw [h] at hn
      nlinarith [hp.1]
  · intro h
    simp [cornerSquaring, h, sq_nonneg]

theorem cornerSquaring_second_face_iff {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    (cornerSquaring p).1 = 0 ∧ 0 ≤ (cornerSquaring p).2 ↔ p.2 = 0 := by
  constructor
  · rintro ⟨hz, hn⟩
    rcases (cornerSquaring_fst_eq_zero_iff p).mp hz with h | h
    · change 0 ≤ p.1 ^ 2 - p.2 ^ 2 at hn
      rw [h] at hn
      nlinarith [hp.2]
    · exact h
  · intro h
    simp [cornerSquaring, h, sq_nonneg]

private theorem norm_sq_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra hn
  apply hp
  apply Prod.ext
  · change p.1 = 0
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · change p.2 = 0
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private theorem cornerRoot_eq_first {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (ha : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2) :
    cornerRoot p = ((cornerRoot p).1, p.1 / (2 * (cornerRoot p).1)) := by
  have hx : 0 < (cornerRoot p).1 := Real.sqrt_pos.2 (by linarith)
  have h := congrArg Prod.fst (cornerSquaring_cornerRoot hp)
  refine Prod.ext rfl ?_
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx))).mpr
  change 2 * (cornerRoot p).1 * (cornerRoot p).2 = p.1 at h
  nlinarith [h]

private theorem cornerRoot_eq_second {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (ha : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2) :
    cornerRoot p = (p.1 / (2 * (cornerRoot p).2), (cornerRoot p).2) := by
  have hy : 0 < (cornerRoot p).2 := Real.sqrt_pos.2 (by linarith)
  have h := congrArg Prod.fst (cornerSquaring_cornerRoot hp)
  refine Prod.ext ?_ rfl
  apply (eq_div_iff (mul_ne_zero (by norm_num) (ne_of_gt hy))).mpr
  change 2 * (cornerRoot p).1 * (cornerRoot p).2 = p.1 at h
  nlinarith [h]

theorem contDiffWithinAt_cornerRoot {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hne : p ≠ 0) :
    ContDiffWithinAt ℝ ∞ cornerRoot {z : ℝ × ℝ | 0 ≤ z.1} p := by
  have hq := norm_sq_pos_of_ne_zero hne
  have hr : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) p :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt.sqrt (ne_of_gt hq)
  have hrpos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.2 hq
  by_cases ha : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + p.2
  · have hx : 0 < (cornerRoot p).1 := Real.sqrt_pos.2 (by linarith)
    have hf : ContDiffAt ℝ ∞ (fun z => (cornerRoot z).1) p :=
      ((hr.add contDiff_snd.contDiffAt).div_const 2).sqrt (by linarith)
    have hg := hf.prodMk (contDiff_fst.contDiffAt.div
      (contDiff_const.contDiffAt.mul hf) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)))
    refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ (cornerRoot_eq_first hp ha)
    have hu : {z : ℝ × ℝ | 0 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) + z.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_const
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.add continuous_snd)).mem_nhds ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with z hz hza
    exact cornerRoot_eq_first hz hza
  · have hb : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - p.2 := by linarith
    have hy : 0 < (cornerRoot p).2 := Real.sqrt_pos.2 (by linarith)
    have hf : ContDiffAt ℝ ∞ (fun z => (cornerRoot z).2) p :=
      ((hr.sub contDiff_snd.contDiffAt).div_const 2).sqrt (by linarith)
    have hg := (contDiff_fst.contDiffAt.div
      (contDiff_const.contDiffAt.mul hf)
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hy))).prodMk hf
    refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ (cornerRoot_eq_second hp hb)
    have hu : {z : ℝ × ℝ | 0 < Real.sqrt (z.1 ^ 2 + z.2 ^ 2) - z.2} ∈ 𝓝 p :=
      (isOpen_lt continuous_const
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.sub continuous_snd)).mem_nhds hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with z hz hzb
    exact cornerRoot_eq_second hz hzb

theorem contDiffOn_cornerRoot :
    ContDiffOn ℝ ∞ cornerRoot {p : ℝ × ℝ | 0 ≤ p.1 ∧ p ≠ 0} := by
  intro p hp
  exact (contDiffWithinAt_cornerRoot hp.1 hp.2).mono (fun _ h => h.1)

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/CornerRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RoundedStrip.lean ======
section


open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Manifold

def halfOpenStrip : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

noncomputable def halfOpenStripReflection : halfOpenStrip ≃ₜ halfOpenStrip where
  toFun p := ⟨(p.val.1, 1 - p.val.2), p.property.1, p.property.2.1,
    by linarith [p.property.2.2.2], by linarith [p.property.2.2.1]⟩
  invFun p := ⟨(p.val.1, 1 - p.val.2), p.property.1, p.property.2.1,
    by linarith [p.property.2.2.2], by linarith [p.property.2.2.1]⟩
  left_inv p := by apply Subtype.ext; refine Prod.ext rfl ?_; dsimp; ring
  right_inv p := by apply Subtype.ext; refine Prod.ext rfl ?_; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stripCornerMap (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(cornerSquaring p).1, (cornerSquaring p).2]

noncomputable def stripCornerRoot (q : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  cornerRoot (q 0, q 1)

theorem continuous_stripCornerMap : Continuous stripCornerMap := by
  unfold stripCornerMap cornerSquaring
  fun_prop

theorem continuous_stripCornerRoot : Continuous stripCornerRoot :=
  continuous_cornerRoot.comp (by fun_prop)

theorem stripCornerRoot_map {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    stripCornerRoot (stripCornerMap p) = p :=
  cornerRoot_cornerSquaring hp

theorem stripCornerMap_root {q : EuclideanSpace ℝ (Fin 2)} (hq : 0 ≤ q 0) :
    stripCornerMap (stripCornerRoot q) = q := by
  have h := cornerSquaring_cornerRoot (p := (q 0, q 1)) hq
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private noncomputable def stripCornerInv (q : EuclideanHalfSpace 2) : halfOpenStrip :=
  if h : (stripCornerRoot q.val).1 < 1 ∧ (stripCornerRoot q.val).2 ≤ 1 then
    ⟨stripCornerRoot q.val, (cornerRoot_nonneg _).1, h.1, (cornerRoot_nonneg _).2, h.2⟩
  else ⟨(0, 0), by norm_num [halfOpenStrip]⟩

private theorem stripCornerInv_val {q : EuclideanHalfSpace 2}
    (hq : (stripCornerRoot q.val).1 < 1 ∧ (stripCornerRoot q.val).2 < 1) :
    (stripCornerInv q).val = stripCornerRoot q.val := by
  simp [stripCornerInv, hq.1, hq.2.le]

noncomputable def halfOpenStripLowerChart :
    OpenPartialHomeomorph halfOpenStrip (EuclideanHalfSpace 2) where
  toFun p := ⟨stripCornerMap p.val,
    mul_nonneg (mul_nonneg (by norm_num) p.property.1) p.property.2.2.1⟩
  invFun := stripCornerInv
  source := {p | p.val.2 < 1}
  target := {q | (stripCornerRoot q.val).1 < 1 ∧ (stripCornerRoot q.val).2 < 1}
  map_source' p hp := by
    change (stripCornerRoot (stripCornerMap p.val)).1 < 1 ∧
      (stripCornerRoot (stripCornerMap p.val)).2 < 1
    rw [stripCornerRoot_map ⟨p.property.1, p.property.2.2.1⟩]
    exact ⟨p.property.2.1, hp⟩
  map_target' q hq := by
    change (stripCornerInv q).val.2 < 1
    rw [stripCornerInv_val hq]
    exact hq.2
  left_inv' p hp := by
    apply Subtype.ext
    have hr := stripCornerRoot_map ⟨p.property.1, p.property.2.2.1⟩
    change (stripCornerInv ⟨stripCornerMap p.val, _⟩).val = p.val
    rw [stripCornerInv_val (by rw [hr]; exact ⟨p.property.2.1, hp⟩)]
    exact hr
  right_inv' q hq := by
    apply Subtype.ext
    change stripCornerMap (stripCornerInv q).val = q.val
    rw [stripCornerInv_val hq]
    exact stripCornerMap_root q.property
  open_source := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  open_target :=
    (isOpen_lt ((continuous_stripCornerRoot.comp continuous_subtype_val).fst)
      continuous_const).inter
      (isOpen_lt ((continuous_stripCornerRoot.comp continuous_subtype_val).snd)
        continuous_const)
  continuousOn_toFun := by
    exact ((continuous_stripCornerMap.comp continuous_subtype_val).subtype_mk _).continuousOn
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Continuous.subtype_mk
    have h : Continuous (fun q : {q : EuclideanHalfSpace 2 |
        (stripCornerRoot q.val).1 < 1 ∧ (stripCornerRoot q.val).2 < 1} =>
        stripCornerRoot q.val.val) := continuous_stripCornerRoot.comp
      (continuous_subtype_val.comp continuous_subtype_val)
    exact h.congr (fun q => (stripCornerInv_val q.property).symm)

noncomputable def halfOpenStripChart (upper : Bool) :
    OpenPartialHomeomorph halfOpenStrip (EuclideanHalfSpace 2) :=
  if upper then halfOpenStripReflection.toOpenPartialHomeomorph.trans halfOpenStripLowerChart
  else halfOpenStripLowerChart

theorem mem_halfOpenStripChart_source (p : halfOpenStrip) (upper : Bool) :
    p ∈ (halfOpenStripChart upper).source ↔ if upper then 0 < p.val.2 else p.val.2 < 1 := by
  cases upper
  · rfl
  · change (True ∧ 1 - p.val.2 < 1) ↔ 0 < p.val.2
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨trivial, by linarith⟩

theorem halfOpenStripChart_cover (p : halfOpenStrip) :
    ∃ upper : Bool, p ∈ (halfOpenStripChart upper).source := by
  by_cases h : p.val.2 < 1
  · exact ⟨false, (mem_halfOpenStripChart_source p false).mpr h⟩
  · refine ⟨true, (mem_halfOpenStripChart_source p true).mpr ?_⟩
    simp only [↓reduceIte]
    linarith

@[instance_reducible]
noncomputable def halfOpenStripChartedSpace :
    ChartedSpace (EuclideanHalfSpace 2) halfOpenStrip where
  atlas := range halfOpenStripChart
  chartAt p := halfOpenStripChart (halfOpenStripChart_cover p).choose
  mem_chart_source p := (halfOpenStripChart_cover p).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem contDiff_stripCornerMap : ContDiff ℝ ∞ stripCornerMap := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> dsimp [stripCornerMap, cornerSquaring] <;> fun_prop

noncomputable def stripCornerTransition (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  stripCornerMap ((stripCornerRoot q).1, 1 - (stripCornerRoot q).2)

theorem contDiffWithinAt_stripCornerTransition {q : EuclideanSpace ℝ (Fin 2)}
    (hq : 0 ≤ q 0) (hne : (q 0, q 1) ≠ 0) :
    ContDiffWithinAt ℝ ∞ stripCornerTransition {z | 0 ≤ z 0} q := by
  have hr := (contDiffWithinAt_cornerRoot hq hne).comp q
    (show ContDiffWithinAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => (z 0, z 1))
      {z | 0 ≤ z 0} q from by fun_prop) (fun _ h => h)
  change ContDiffWithinAt ℝ ∞ stripCornerRoot {z | 0 ≤ z 0} q at hr
  exact contDiff_stripCornerMap.comp_contDiffWithinAt
    (hr.fst.prodMk (contDiffWithinAt_const.sub hr.snd))

theorem halfOpenStripChart_transition_eq (i j : Bool) (hij : i ≠ j)
    (q : EuclideanHalfSpace 2) (hq : q ∈ (halfOpenStripChart i).target) :
    ((halfOpenStripChart j) ((halfOpenStripChart i).symm q)).val =
      stripCornerTransition q.val := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · change stripCornerMap ((stripCornerInv q).val.1, 1 - (stripCornerInv q).val.2) = _
    rw [stripCornerInv_val hq]
    rfl
  · change stripCornerMap ((stripCornerInv q).val.1, 1 - (stripCornerInv q).val.2) = _
    rw [stripCornerInv_val hq.1]
    rfl
  · exact (hij rfl).elim

theorem halfOpenStripChart_overlap_root_pos (i j : Bool) (hij : i ≠ j)
    {q : EuclideanHalfSpace 2}
    (hq : q ∈ ((halfOpenStripChart i).symm.trans (halfOpenStripChart j)).source) :
    0 < (stripCornerRoot q.val).2 := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · have ht := (mem_halfOpenStripChart_source _ true).mp hq.2
    change 0 < (stripCornerInv q).val.2 at ht
    rwa [stripCornerInv_val hq.1] at ht
  · have ht := (mem_halfOpenStripChart_source _ false).mp hq.2
    change 1 - (stripCornerInv q).val.2 < 1 at ht
    rw [stripCornerInv_val hq.1.1] at ht
    linarith
  · exact (hij rfl).elim

theorem halfOpenStripChart_transition_contDiffOn (i j : Bool) :
    ContDiffOn ℝ ∞
      ((𝓡∂ 2) ∘ ((halfOpenStripChart i).symm.trans (halfOpenStripChart j)) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((halfOpenStripChart i).symm.trans (halfOpenStripChart j)).source ∩
        range (𝓡∂ 2)) := by
  by_cases hij : i = j
  · subst j
    apply contDiffOn_id.congr
    intro q hq
    change (((halfOpenStripChart i) ((halfOpenStripChart i).symm ((𝓡∂ 2).symm q))).val) = q
    rw [(halfOpenStripChart i).right_inv hq.1.1]
    exact (𝓡∂ 2).right_inv hq.2
  · have ht : ContDiffOn ℝ ∞ stripCornerTransition
        ((𝓡∂ 2).symm ⁻¹' ((halfOpenStripChart i).symm.trans (halfOpenStripChart j)).source ∩
          range (𝓡∂ 2)) := by
      intro q hq
      have hv : ((𝓡∂ 2).symm q).val = q := (𝓡∂ 2).right_inv hq.2
      have hn : 0 ≤ q 0 := by
        rw [← hv]
        exact ((𝓡∂ 2).symm q).property
      have hpos := halfOpenStripChart_overlap_root_pos i j hij hq.1
      rw [hv] at hpos
      have hne : (q 0, q 1) ≠ 0 := by
        intro heq
        change 0 < (cornerRoot (q 0, q 1)).2 at hpos
        rw [heq] at hpos
        norm_num [cornerRoot] at hpos
      apply (contDiffWithinAt_stripCornerTransition hn hne).mono
      rintro z ⟨_, w, rfl⟩
      exact w.property
    apply ht.congr
    intro q hq
    change (((halfOpenStripChart j) ((halfOpenStripChart i).symm ((𝓡∂ 2).symm q))).val) = _
    rw [halfOpenStripChart_transition_eq i j hij _ hq.1.1]
    rw [show ((𝓡∂ 2).symm q).val = q from (𝓡∂ 2).right_inv hq.2]

theorem halfOpenStrip_isManifold :
    let _ := halfOpenStripChartedSpace
    IsManifold (𝓡∂ 2) ∞ halfOpenStrip := by
  let _ := halfOpenStripChartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact halfOpenStripChart_transition_contDiffOn i j

theorem halfOpenStripChart_attaching_iff (p : halfOpenStrip) (i : Bool) :
    p.val.1 = 0 ↔
      (halfOpenStripChart i p).val 0 = 0 ∧ (halfOpenStripChart i p).val 1 ≤ 0 := by
  cases i
  · exact (cornerSquaring_first_face_iff ⟨p.property.1, p.property.2.2.1⟩).symm
  · exact (cornerSquaring_first_face_iff
      (p := (p.val.1, 1 - p.val.2))
      ⟨p.property.1, by linarith [p.property.2.2.2]⟩).symm

theorem halfOpenStripChart_normal_zero_iff (p : halfOpenStrip) (i : Bool)
    (hp : p ∈ (halfOpenStripChart i).source) :
    (halfOpenStripChart i p).val 0 = 0 ↔
      p.val.1 = 0 ∨ p.val.2 = 0 ∨ p.val.2 = 1 := by
  have hs := (mem_halfOpenStripChart_source p i).mp hp
  cases i
  · change 2 * p.val.1 * p.val.2 = 0 ↔ _
    have ht : p.val.2 ≠ 1 := ne_of_lt hs
    simp [mul_eq_zero, ht]
  · change 2 * p.val.1 * (1 - p.val.2) = 0 ↔ _
    have ht : p.val.2 ≠ 0 := ne_of_gt hs
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ht, false_or,
      sub_eq_zero, eq_comm (a := (1 : ℝ))]

theorem halfOpenStrip_boundary_iff (p : halfOpenStrip) :
    let _ := halfOpenStripChartedSpace
    p ∈ (𝓡∂ 2).boundary halfOpenStrip ↔
      p.val.1 = 0 ∨ p.val.2 = 0 ∨ p.val.2 = 1 := by
  let _ := halfOpenStripChartedSpace
  dsimp only
  change (𝓡∂ 2).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (halfOpenStripChart (halfOpenStripChart_cover p).choose p).val 0 ↔ _
  rw [eq_comm]
  exact halfOpenStripChart_normal_zero_iff p _ (halfOpenStripChart_cover p).choose_spec

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/RoundedStrip.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/RoundedCylinder.lean ======
section


open Set Metric Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Manifold

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def ballPrismCollar : TopologicalSpace.Opens
    (closedBall (0 : E) 1 × Icc (0 : ℝ) 1) where
  carrier := {p | p.1.val ≠ 0}
  is_open' := isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)

private theorem radial_norm (p : sphere (0 : E) 1 × halfOpenStrip) :
    ‖(1 - p.2.val.1) • p.1.val‖ = 1 - p.2.val.1 := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith [p.2.property.2.1]), mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

noncomputable def ballPrismCollarHomeomorph :
    (sphere (0 : E) 1 × halfOpenStrip) ≃ₜ ballPrismCollar E where
  toFun p := ⟨(⟨(1 - p.2.val.1) • p.1.val, by
      rw [mem_closedBall_zero_iff, radial_norm]
      linarith [p.2.property.1]⟩,
    ⟨p.2.val.2, p.2.property.2.2⟩), by
      change (1 - p.2.val.1) • p.1.val ≠ 0
      apply norm_ne_zero_iff.mp
      rw [radial_norm]
      linarith [p.2.property.2.1]⟩
  invFun p := (⟨‖p.val.1.val‖⁻¹ • p.val.1.val,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm p.property)⟩,
    ⟨(1 - ‖p.val.1.val‖, p.val.2.val),
      sub_nonneg.mpr (mem_closedBall_zero_iff.mp p.val.1.property),
      by linarith [norm_pos_iff.mpr p.property], p.val.2.property⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖(1 - p.2.val.1) • p.1.val‖⁻¹ • ((1 - p.2.val.1) • p.1.val) = p.1.val
      rw [radial_norm, smul_smul, inv_mul_cancel₀ (by linarith [p.2.property.2.1]), one_smul]
    · apply Subtype.ext
      refine Prod.ext ?_ rfl
      change 1 - ‖(1 - p.2.val.1) • p.1.val‖ = p.2.val.1
      rw [radial_norm]
      ring
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (1 - (1 - ‖p.val.1.val‖)) • (‖p.val.1.val‖⁻¹ • p.val.1.val) = p.val.1.val
      rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.property), one_smul]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hv : Continuous (fun p : ballPrismCollar E => p.val.1.val) := by fun_prop
    have ht : Continuous (fun p : ballPrismCollar E => p.val.2.val) := by fun_prop
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_norm.comp hv).inv₀
        (fun p => norm_ne_zero_iff.mpr p.property)).smul hv
    · apply Continuous.subtype_mk
      exact (continuous_const.sub (continuous_norm.comp hv)).prodMk ht

theorem ballPrismCollarHomeomorph_apply (p : sphere (0 : E) 1 × halfOpenStrip) :
    (ballPrismCollarHomeomorph E p).val.1.val = (1 - p.2.val.1) • p.1.val := rfl

theorem ballPrismCollarHomeomorph_symm_radial (p : ballPrismCollar E) :
    ((ballPrismCollarHomeomorph E).symm p).2.val.1 = 1 - ‖p.val.1.val‖ := rfl

theorem ballPrismCollarHomeomorph_symm_height (p : ballPrismCollar E) :
    ((ballPrismCollarHomeomorph E).symm p).2.val.2 = p.val.2.val := rfl

theorem ballPrismCollarHomeomorph_attaching_iff (p : ballPrismCollar E) :
    p.val.1.val ∈ sphere (0 : E) 1 ↔
      ((ballPrismCollarHomeomorph E).symm p).2.val.1 = 0 := by
  rw [mem_sphere_zero_iff_norm, ballPrismCollarHomeomorph_symm_radial, sub_eq_zero]
  exact eq_comm

@[instance_reducible]
noncomputable def ballPrismCollarChartedSpace (n : ℕ) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 2))
      (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let _ := halfOpenStripChartedSpace
  exact Homeomorph.pullbackChartedSpace
    (ballPrismCollarHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))).symm

theorem ballPrismCollar_isManifold (n : ℕ) :
    let _ := ballPrismCollarChartedSpace n
    IsManifold ((𝓡 n).prod (𝓡∂ 2)) ∞
      (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let _ := halfOpenStripChartedSpace
  let _ : IsManifold (𝓡∂ 2) ∞ halfOpenStrip := halfOpenStrip_isManifold
  exact Homeomorph.instIsManifoldPullback
    (ballPrismCollarHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))).symm

noncomputable def ballPrismCollarDiffeomorph (n : ℕ) :
    let _ := halfOpenStripChartedSpace
    let _ := ballPrismCollarChartedSpace n
    Diffeomorph ((𝓡 n).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2))
      (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1))))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × halfOpenStrip) ∞ := by
  let _ := halfOpenStripChartedSpace
  let _ : IsManifold (𝓡∂ 2) ∞ halfOpenStrip := halfOpenStrip_isManifold
  exact Homeomorph.pullbackDiffeomorph
    (ballPrismCollarHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))).symm

theorem ballPrismCollar_boundary_iff (n : ℕ)
    (p : ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) :
    let _ := ballPrismCollarChartedSpace n
    p ∈ ((𝓡 n).prod (𝓡∂ 2)).boundary
        (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) ↔
      p.val.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∨
        p.val.2.val = 0 ∨ p.val.2.val = 1 := by
  let _ := halfOpenStripChartedSpace
  let _ : IsManifold (𝓡∂ 2) ∞ halfOpenStrip := halfOpenStrip_isManifold
  let _ := ballPrismCollarChartedSpace n
  dsimp only
  rw [← (ballPrismCollarDiffeomorph n).preimage_boundary (by simp),
    ModelWithCorners.boundary_of_boundaryless_left]
  change (True ∧ ((ballPrismCollarHomeomorph _).symm p).2 ∈
    (𝓡∂ 2).boundary halfOpenStrip) ↔ _
  have hb := halfOpenStrip_boundary_iff ((ballPrismCollarHomeomorph _).symm p).2
  dsimp only at hb
  rw [true_and, hb, ← ballPrismCollarHomeomorph_attaching_iff]
  simp only [ballPrismCollarHomeomorph_symm_height]

noncomputable def ballPrismCollarChart (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (upper : Bool) :
    OpenPartialHomeomorph (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1))))
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 2)) :=
  (ballPrismCollarHomeomorph _).symm.toOpenPartialHomeomorph.trans
    ((chartAt (EuclideanSpace ℝ (Fin n)) v).prod (halfOpenStripChart upper))

theorem ballPrismCollarChart_mem_atlas (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (upper : Bool) :
    let _ := ballPrismCollarChartedSpace n
    ballPrismCollarChart n v upper ∈
      atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 2))
        (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let _ := halfOpenStripChartedSpace
  refine ⟨_, ?_, rfl⟩
  exact mem_image2_of_mem (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) v)
    (mem_range_self upper)

theorem ballPrismCollarChart_cover (n : ℕ)
    (p : ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) :
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∃ upper : Bool,
      p ∈ (ballPrismCollarChart n v upper).source := by
  let q := (ballPrismCollarHomeomorph _).symm p
  obtain ⟨upper, hu⟩ := halfOpenStripChart_cover q.2
  exact ⟨q.1, upper, trivial, mem_chart_source (EuclideanSpace ℝ (Fin n)) q.1, hu⟩

theorem ballPrismCollarChart_transition_eq (n : ℕ)
    (v w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i j : Bool) :
    (ballPrismCollarChart n v i).symm.trans (ballPrismCollarChart n w j) =
      ((chartAt (EuclideanSpace ℝ (Fin n)) v).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin n)) w)).prod
        ((halfOpenStripChart i).symm.trans (halfOpenStripChart j)) := by
  unfold ballPrismCollarChart
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc
      (ballPrismCollarHomeomorph _).symm.toOpenPartialHomeomorph.symm,
    ← _root_.Homeomorph.symm_toOpenPartialHomeomorph,
    ← _root_.Homeomorph.trans_toOpenPartialHomeomorph,
    _root_.Homeomorph.symm_trans_self]
  simp [← OpenPartialHomeomorph.prod_trans]
  rfl

theorem ballPrismCollarChart_transition_mem (n : ℕ)
    (v w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i j : Bool) :
    (ballPrismCollarChart n v i).symm.trans (ballPrismCollarChart n w j) ∈
      contDiffGroupoid ∞ ((𝓡 n).prod (𝓡∂ 2)) := by
  let _ := ballPrismCollarChartedSpace n
  let _ : IsManifold ((𝓡 n).prod (𝓡∂ 2)) ∞
      (ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) := ballPrismCollar_isManifold n
  exact (contDiffGroupoid ∞ ((𝓡 n).prod (𝓡∂ 2))).compatible
    (ballPrismCollarChart_mem_atlas n v i) (ballPrismCollarChart_mem_atlas n w j)

theorem ballPrismCollarChart_attaching_iff (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (i : Bool)
    (p : ballPrismCollar (EuclideanSpace ℝ (Fin (n + 1)))) :
    p.val.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔
      (ballPrismCollarChart n v i p).2.val 0 = 0 ∧
        (ballPrismCollarChart n v i p).2.val 1 ≤ 0 := by
  rw [ballPrismCollarHomeomorph_attaching_iff]
  exact halfOpenStripChart_attaching_iff _ i

end DifferentialGeometry.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/RoundedCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismAnnulusChart.lean ======
section


open Set Metric Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Manifold

noncomputable def prismBallHomeomorph :
    (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) ≃ₜ
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1) :=
  (_root_.Homeomorph.Set.prod _ _).trans
    (_root_.Homeomorph.prodCongr
      (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
        (EuclideanSpace.equiv (Fin 2) ℝ).symm) (_root_.Homeomorph.refl _))

theorem prismBallHomeomorph_mem_sphere_iff
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ))) :
    (prismBallHomeomorph p).1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      p.val.1 ∈ stdSimplexBoundary 2 := by
  have h := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ⟨p.val.1, p.property.1⟩
  exact h.trans ⟨fun hp => ⟨p.property.1, hp⟩, fun hp => hp.2⟩

noncomputable def prismAnnulusSource : TopologicalSpace.Opens
    (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)) where
  carrier := prismBallHomeomorph ⁻¹' ballPrismCollar (EuclideanSpace ℝ (Fin 2))
  is_open' := (ballPrismCollar _).isOpen.preimage prismBallHomeomorph.continuous

noncomputable def prismAnnulusHomeomorph :
    prismAnnulusSource ≃ₜ ballPrismCollar (EuclideanSpace ℝ (Fin 2)) :=
  prismBallHomeomorph.subtype (fun _ => Iff.rfl)

theorem mem_prismAnnulusSource_of_boundary
    (p : (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 3 → ℝ) × ℝ)))
    (hp : p.val.1 ∈ stdSimplexBoundary 2) : p ∈ prismAnnulusSource := by
  have hn := mem_sphere_zero_iff_norm.mp ((prismBallHomeomorph_mem_sphere_iff p).mpr hp)
  change (prismBallHomeomorph p).1.val ≠ 0
  intro heq
  rw [heq, norm_zero] at hn
  norm_num at hn

@[instance_reducible]
noncomputable def prismAnnulusChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2))
      prismAnnulusSource := by
  let _ := ballPrismCollarChartedSpace 1
  exact DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace prismAnnulusHomeomorph

theorem prismAnnulus_isManifold :
    let _ := prismAnnulusChartedSpace
    IsManifold ((𝓡 1).prod (𝓡∂ 2)) ∞ prismAnnulusSource := by
  let _ := ballPrismCollarChartedSpace 1
  let _ : IsManifold ((𝓡 1).prod (𝓡∂ 2)) ∞
      (ballPrismCollar (EuclideanSpace ℝ (Fin 2))) := ballPrismCollar_isManifold 1
  exact DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback prismAnnulusHomeomorph

noncomputable def prismAnnulusDiffeomorph :
    let _ := ballPrismCollarChartedSpace 1
    let _ := prismAnnulusChartedSpace
    Diffeomorph ((𝓡 1).prod (𝓡∂ 2)) ((𝓡 1).prod (𝓡∂ 2))
      prismAnnulusSource (ballPrismCollar (EuclideanSpace ℝ (Fin 2))) ∞ := by
  let _ := ballPrismCollarChartedSpace 1
  let _ : IsManifold ((𝓡 1).prod (𝓡∂ 2)) ∞
      (ballPrismCollar (EuclideanSpace ℝ (Fin 2))) := ballPrismCollar_isManifold 1
  exact DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph prismAnnulusHomeomorph

theorem prismAnnulus_boundary_iff (p : prismAnnulusSource) :
    let _ := prismAnnulusChartedSpace
    p ∈ ((𝓡 1).prod (𝓡∂ 2)).boundary prismAnnulusSource ↔
      p.val.val.1 ∈ stdSimplexBoundary 2 ∨ p.val.val.2 = 0 ∨ p.val.val.2 = 1 := by
  let _ := ballPrismCollarChartedSpace 1
  let _ := prismAnnulusChartedSpace
  dsimp only
  rw [← prismAnnulusDiffeomorph.preimage_boundary (by simp)]
  change prismAnnulusHomeomorph p ∈ ((𝓡 1).prod (𝓡∂ 2)).boundary
    (ballPrismCollar (EuclideanSpace ℝ (Fin 2))) ↔ _
  have hb := ballPrismCollar_boundary_iff 1 (prismAnnulusHomeomorph p)
  dsimp only at hb
  rw [hb]
  exact or_congr (prismBallHomeomorph_mem_sphere_iff p.val) Iff.rfl

noncomputable def prismAnnulusChart
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (upper : Bool) :
    OpenPartialHomeomorph prismAnnulusSource
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2)) :=
  prismAnnulusHomeomorph.toOpenPartialHomeomorph.trans (ballPrismCollarChart 1 v upper)

theorem prismAnnulusChart_mem_atlas
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (upper : Bool) :
    let _ := prismAnnulusChartedSpace
    prismAnnulusChart v upper ∈
      atlas (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2)) prismAnnulusSource :=
  ⟨_, ballPrismCollarChart_mem_atlas 1 v upper, rfl⟩

theorem prismAnnulusChart_mem_source_iff
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Bool) (p : prismAnnulusSource) :
    p ∈ (prismAnnulusChart v i).source ↔
      ((ballPrismCollarHomeomorph _).symm (prismAnnulusHomeomorph p)).1 ≠ -v ∧
        if i then 0 < p.val.val.2 else p.val.val.2 < 1 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  let q := (ballPrismCollarHomeomorph _).symm (prismAnnulusHomeomorph p)
  change (True ∧ True ∧ q.1 ∈ (stereographic' 1 (-v)).source ∧
    q.2 ∈ (halfOpenStripChart i).source) ↔ _
  rw [true_and, true_and, stereographic'_source, mem_compl_iff, mem_singleton_iff,
    mem_halfOpenStripChart_source]
  rfl

theorem prismAnnulusChart_cover (p : prismAnnulusSource) :
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ upper : Bool,
      p ∈ (prismAnnulusChart v upper).source := by
  obtain ⟨v, upper, hp⟩ := ballPrismCollarChart_cover 1 (prismAnnulusHomeomorph p)
  exact ⟨v, upper, trivial, hp⟩

theorem prismAnnulusChart_transition_mem
    (v w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i j : Bool) :
    (prismAnnulusChart v i).symm.trans (prismAnnulusChart w j) ∈
      contDiffGroupoid ∞ ((𝓡 1).prod (𝓡∂ 2)) := by
  let _ := prismAnnulusChartedSpace
  let _ : IsManifold ((𝓡 1).prod (𝓡∂ 2)) ∞ prismAnnulusSource := prismAnnulus_isManifold
  exact (contDiffGroupoid ∞ ((𝓡 1).prod (𝓡∂ 2))).compatible
    (prismAnnulusChart_mem_atlas v i) (prismAnnulusChart_mem_atlas w j)

theorem prismAnnulusChart_attaching_iff
    (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Bool) (p : prismAnnulusSource) :
    p.val.val.1 ∈ stdSimplexBoundary 2 ↔
      (prismAnnulusChart v i p).2.val 0 = 0 ∧ (prismAnnulusChart v i p).2.val 1 ≤ 0 := by
  rw [← prismBallHomeomorph_mem_sphere_iff p.val]
  exact ballPrismCollarChart_attaching_iff 1 v i (prismAnnulusHomeomorph p)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismAnnulusChart.lean ======
