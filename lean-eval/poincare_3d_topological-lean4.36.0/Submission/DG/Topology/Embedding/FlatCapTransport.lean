-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homeomorph/Graph.lean, DifferentialGeometry/Topology/Homeomorph/CylinderCap.lean, DifferentialGeometry/Topology/Embedding/FlatCapTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Topology.Embedding.CylinderCapRounding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homeomorph/Graph.lean ======
section


open Set

namespace Homeomorph

private noncomputable def intervalShift (a c b d t : ℝ) : ℝ :=
  t + (d - c) * max 0 (min ((t - a) / (c - a)) ((b - t) / (b - c)))

private theorem intervalShift_eq_self_of_le {a c b d t : ℝ}
    (hac : a < c) (ht : t ≤ a) : intervalShift a c b d t = t := by
  have hn : min ((t - a) / (c - a)) ((b - t) / (b - c)) ≤ 0 :=
    (min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hac).le)
  simp [intervalShift, max_eq_left hn]

private theorem intervalShift_eq_self_of_ge {a c b d t : ℝ}
    (hcb : c < b) (ht : b ≤ t) : intervalShift a c b d t = t := by
  have hn : min ((t - a) / (c - a)) ((b - t) / (b - c)) ≤ 0 :=
    (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hcb).le)
  simp [intervalShift, max_eq_left hn]

private theorem intervalShift_eq_left {a c b d t : ℝ}
    (hac : a < c) (hcb : c < b) (ht : t ∈ Icc a c) :
    intervalShift a c b d t = a + (t - a) * (d - a) / (c - a) := by
  have hca := sub_pos.mpr hac
  have hbc := sub_pos.mpr hcb
  have hmin : (t - a) / (c - a) ≤ (b - t) / (b - c) := by
    apply (div_le_div_iff₀ hca hbc).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hac.trans hcb).le)]
  have hn : 0 ≤ (t - a) / (c - a) := div_nonneg (sub_nonneg.mpr ht.1) hca.le
  simp only [intervalShift, min_eq_left hmin, max_eq_right hn]
  field_simp
  ring

private theorem intervalShift_eq_right {a c b d t : ℝ}
    (hac : a < c) (hcb : c < b) (ht : t ∈ Icc c b) :
    intervalShift a c b d t = b - (b - t) * (b - d) / (b - c) := by
  have hca := sub_pos.mpr hac
  have hbc := sub_pos.mpr hcb
  have hmin : (b - t) / (b - c) ≤ (t - a) / (c - a) := by
    apply (div_le_div_iff₀ hbc hca).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr (hac.trans hcb).le)]
  have hn : 0 ≤ (b - t) / (b - c) := div_nonneg (sub_nonneg.mpr ht.2) hbc.le
  simp only [intervalShift, min_eq_right hmin, max_eq_right hn]
  field_simp
  ring

private theorem intervalShift_left_mem {a c b d t : ℝ}
    (hac : a < c) (hcb : c < b) (had : a < d) (ht : t ∈ Icc a c) :
    intervalShift a c b d t ∈ Icc a d := by
  rw [intervalShift_eq_left hac hcb ht]
  have hca := sub_pos.mpr hac
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1)
      (sub_pos.mpr had).le) hca.le)
  · have hh : (t - a) * (d - a) / (c - a) ≤ d - a := by
      apply (div_le_iff₀ hca).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr had).le]
    linarith

private theorem intervalShift_right_mem {a c b d t : ℝ}
    (hac : a < c) (hcb : c < b) (hdb : d < b) (ht : t ∈ Icc c b) :
    intervalShift a c b d t ∈ Icc d b := by
  rw [intervalShift_eq_right hac hcb ht]
  have hbc := sub_pos.mpr hcb
  constructor
  · have hh : (b - t) * (b - d) / (b - c) ≤ b - d := by
      apply (div_le_iff₀ hbc).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hdb).le]
    linarith
  · exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
      (sub_pos.mpr hdb).le) hbc.le)

private theorem intervalShift_left_inv {a c b d : ℝ}
    (hac : a < c) (hcb : c < b) (had : a < d) (hdb : d < b) (t : ℝ) :
    intervalShift a d b c (intervalShift a c b d t) = t := by
  rcases le_total t a with ht | hat
  · rw [intervalShift_eq_self_of_le hac ht, intervalShift_eq_self_of_le had ht]
  rcases le_total b t with ht | htb
  · rw [intervalShift_eq_self_of_ge hcb ht, intervalShift_eq_self_of_ge hdb ht]
  rcases le_total t c with htc | hct
  · rw [intervalShift_eq_left had hdb (intervalShift_left_mem hac hcb had ⟨hat, htc⟩),
      intervalShift_eq_left hac hcb ⟨hat, htc⟩]
    field_simp [sub_ne_zero.mpr hac.ne', sub_ne_zero.mpr had.ne',
      sub_ne_zero.mpr hcb.ne', sub_ne_zero.mpr hdb.ne']
    ring
  · rw [intervalShift_eq_right had hdb (intervalShift_right_mem hac hcb hdb ⟨hct, htb⟩),
      intervalShift_eq_right hac hcb ⟨hct, htb⟩]
    field_simp [sub_ne_zero.mpr hac.ne', sub_ne_zero.mpr had.ne',
      sub_ne_zero.mpr hcb.ne', sub_ne_zero.mpr hdb.ne']
    ring

noncomputable def graphShift {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : ∀ x, f x ∈ Ioo a b) : X × ℝ ≃ₜ X × ℝ where
  toFun p := (p.1, intervalShift a 0 b (f p.1) p.2)
  invFun p := (p.1, intervalShift a (f p.1) b 0 p.2)
  left_inv p := Prod.ext rfl (intervalShift_left_inv ha hb (hab p.1).1 (hab p.1).2 p.2)
  right_inv p := Prod.ext rfl (intervalShift_left_inv (hab p.1).1 (hab p.1).2 ha hb p.2)
  continuous_toFun := by
    apply continuous_fst.prodMk
    exact (continuous_snd.add (((hf.comp continuous_fst).sub continuous_const).mul
      (continuous_const.max
        (((continuous_snd.sub continuous_const).div_const _).min
          ((continuous_const.sub continuous_snd).div_const _)))) :)
  continuous_invFun := by
    apply continuous_fst.prodMk
    exact (continuous_snd.add ((continuous_const.sub (hf.comp continuous_fst)).mul
      (continuous_const.max
        (((continuous_snd.sub continuous_const).div
          ((hf.comp continuous_fst).sub continuous_const)
          (fun p => (sub_pos.mpr (hab p.1).1).ne')).min
        ((continuous_const.sub continuous_snd).div
          (continuous_const.sub (hf.comp continuous_fst))
          (fun p => (sub_pos.mpr (hab p.1).2).ne'))))) :)

@[simp] theorem graphShift_apply_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : ∀ x, f x ∈ Ioo a b) (x : X) : graphShift hf ha hb hab (x, 0) = (x, f x) := by
  apply Prod.ext
  · rfl
  change intervalShift a 0 b (f x) 0 = f x
  rw [intervalShift_eq_left ha hb ⟨ha.le, le_rfl⟩]
  field_simp [ha.ne]
  ring

theorem graphShift_eq_self_of_eq_zero {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : ∀ x, f x ∈ Ioo a b) {p : X × ℝ} (hp : f p.1 = 0) :
    graphShift hf ha hb hab p = p := by
  apply Prod.ext
  · rfl
  change intervalShift a 0 b (f p.1) p.2 = p.2
  simp [intervalShift, hp]

theorem graphShift_eq_self_of_notMem_Ioo {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : ∀ x, f x ∈ Ioo a b) {p : X × ℝ} (hp : p.2 ∉ Ioo a b) :
    graphShift hf ha hb hab p = p := by
  apply Prod.ext
  · rfl
  change intervalShift a 0 b (f p.1) p.2 = p.2
  rcases not_and_or.mp hp with hp | hp
  · exact intervalShift_eq_self_of_le ha (le_of_not_gt hp)
  · exact intervalShift_eq_self_of_ge hb (le_of_not_gt hp)

theorem graphShift_eqOn_compl {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : ∀ x, f x ∈ Ioo a b) :
    EqOn (graphShift hf ha hb hab) id (tsupport f ×ˢ Icc a b)ᶜ := by
  intro p hp
  by_cases hx : p.1 ∈ tsupport f
  · apply graphShift_eq_self_of_notMem_Ioo
    intro ht
    exact hp ⟨hx, ht.1.le, ht.2.le⟩
  · exact graphShift_eq_self_of_eq_zero hf ha hb hab (image_eq_zero_of_notMem_tsupport hx)

theorem graphShift_image_graphOn {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hab : ∀ x, f x ∈ Ioo a b) (s : Set X) :
    graphShift hf ha hb hab '' (s ×ˢ {(0 : ℝ)}) = s.graphOn f := by
  ext p
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    rw [graphShift_apply_zero]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, rfl⟩, graphShift_apply_zero hf ha hb hab x⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/Graph.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/CylinderCap.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cylinder_cap_coordinates_mem_cylinder
    {a δ R b : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hR : 1 < R)
    (hδb : δ < b - a) (hδR : 2 * δ / a < R ^ 2 - 1)
    {x : E} (hx : x ∈ closedBall 0 1) {t : ℝ} (ht : t ∈ Icc (-δ) (a + δ)) :
    Diffeomorph.cylinderCapCoordinates a (x, t) ∈ ball (0 : E) R ×ˢ Ioo (-b) b := by
  have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  let z := t + a * (‖x‖ ^ 2 - 1)
  let M := Real.smoothMax (1 / 4) (1 / 2) (1 + z / a)
  have hMhalf : 1 / 2 ≤ M :=
    (le_max_left _ _).trans (Real.smoothMax.max_le (by norm_num) _ _)
  have hM : 0 < M := by linarith
  have hz : 1 + z / a = ‖x‖ ^ 2 + t / a := by
    dsimp [z]
    field_simp
    ring
  have harg : 1 + z / a ≤ M :=
    (le_max_right _ _).trans (Real.smoothMax.max_le (by norm_num) _ _)
  have htdiv : -δ / a ≤ t / a := div_le_div_of_nonneg_right ht.1 ha.le
  have hsM : ‖x‖ ^ 2 ≤ M + δ / a := by
    rw [hz] at harg
    rw [neg_div] at htdiv
    linarith
  have hprod := mul_le_mul_of_nonneg_right hMhalf (div_nonneg hδ.le ha.le)
  have hsratio : ‖x‖ ^ 2 ≤ M * (1 + 2 * δ / a) := by
    have heq : M * (1 + 2 * δ / a) = M + 2 * (M * (δ / a)) := by ring
    rw [heq]
    linarith
  have hsR : ‖x‖ ^ 2 < M * R ^ 2 := hsratio.trans_lt
    (mul_lt_mul_of_pos_left (by linarith : 1 + 2 * δ / a < R ^ 2) hM)
  have hnormsq : ‖(Real.sqrt M)⁻¹ • x‖ ^ 2 < R ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hM),
      mul_pow, inv_pow, Real.sq_sqrt hM.le, inv_mul_eq_div]
    exact (div_lt_iff₀ hM).mpr (by nlinarith [hsR])
  have hzl : -b < z := by
    have := mul_nonneg ha.le (sq_nonneg ‖x‖)
    dsimp [z]
    nlinarith [ht.1]
  have hzu : z < b := by
    have := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hxsq)
    dsimp [z]
    linarith [ht.2]
  rw [Diffeomorph.cylinderCapCoordinates_apply]
  refine ⟨?_, hzl, hzu⟩
  rw [mem_ball_zero_iff]
  change ‖(Real.sqrt M)⁻¹ • x‖ < R
  nlinarith [norm_nonneg ((Real.sqrt M)⁻¹ • x)]

theorem exists_cylinderCap_flattening_of_pos [ProperSpace E]
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hR : 1 < R) :
    ∃ H : (E × ℝ) ≃ₜ (E × ℝ),
      (∀ x ∈ closedBall (0 : E) 1, H (EuclideanGeometry.cylinderCap a x) = (x, 0)) ∧
      (∀ p : E × ℝ, ‖p.1‖ = 1 → 0 ≤ p.2 → H p = p) ∧
      ∃ C : Set (E × ℝ), IsCompact C ∧ C ⊆ ball (0 : E) R ×ˢ Ioo (-b) b ∧
        EqOn H id Cᶜ ∧ EqOn H.symm id Cᶜ := by
  have hRpos : 0 < R ^ 2 - 1 := by nlinarith
  obtain ⟨δ, hδ, hδmin⟩ := exists_between
    (lt_min (sub_pos.mpr hab) (div_pos (mul_pos ha hRpos) (by norm_num : (0 : ℝ) < 2)))
  have hδb : δ < b - a := hδmin.trans_le (min_le_left _ _)
  have hδR : 2 * δ / a < R ^ 2 - 1 := by
    apply (div_lt_iff₀ ha).mpr
    have hh := hδmin.trans_le (min_le_right _ _)
    nlinarith
  let f : E → ℝ := fun x => a * max 0 (1 - ‖x‖ ^ 2)
  have hf : Continuous f := (continuous_const (y := a)).mul
    ((continuous_const (y := (0 : ℝ))).max ((continuous_const (y := (1 : ℝ))).sub (continuous_norm.pow 2)))
  have hf_bounds (x : E) : 0 ≤ f x ∧ f x ≤ a := by
    refine ⟨mul_nonneg ha.le (le_max_left _ _), ?_⟩
    have hh : max 0 (1 - ‖x‖ ^ 2) ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg ‖x‖])
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans_eq (mul_one a)
  have hzero {x : E} (hx : 1 ≤ ‖x‖ ^ 2) : f x = 0 := by
    simp only [f, max_eq_left (sub_nonpos.mpr hx), mul_zero]
  have hf_support : tsupport f ⊆ closedBall (0 : E) 1 := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hxnorm : 1 < ‖x‖ := lt_of_not_ge (fun hh => hn (mem_closedBall_zero_iff.mpr hh))
    exact hx (hzero (by nlinarith))
  have hbound (x : E) : f x ∈ Ioo (-δ) (a + δ) := by
    obtain ⟨h₀, h₁⟩ := hf_bounds x
    constructor <;> linarith
  let G := graphShift hf (neg_lt_zero.mpr hδ) (by linarith : 0 < a + δ) hbound
  let D := (Diffeomorph.cylinderCapCoordinates (E := E) a).toHomeomorph
  let H := D.symm.trans (G.trans D)
  let B := closedBall (0 : E) 1 ×ˢ Icc (-δ) (a + δ)
  have hGfix : EqOn G id Bᶜ := by
    intro p hp
    apply graphShift_eqOn_compl hf (neg_lt_zero.mpr hδ) (by linarith) hbound
    exact fun hh => hp ⟨hf_support hh.1, hh.2⟩
  have hGsymfix : EqOn G.symm id Bᶜ := by
    intro p hp
    calc
      G.symm p = G.symm (G p) := congrArg G.symm (hGfix hp).symm
      _ = p := G.symm_apply_apply p
  refine ⟨H, ?_, ?_, D '' B,
    ((isCompact_closedBall (0 : E) 1).prod isCompact_Icc).image D.continuous, ?_, ?_, ?_⟩
  · intro x hx
    have hxsq : ‖x‖ ^ 2 ≤ 1 := by
      have hn := mem_closedBall_zero_iff.mp hx
      nlinarith [norm_nonneg x]
    have hinv : D.symm (x, 0) = (x, f x) := by
      rw [show D.symm (x, 0) =
        (Diffeomorph.cylinderCapCoordinates a).symm (x, 0) from rfl,
        Diffeomorph.cylinderCapCoordinates_symm_apply_of_snd_nonneg ha (le_refl 0)]
      simp only [zero_div, add_zero, Real.sqrt_one, one_smul, f,
        max_eq_right (sub_nonneg.mpr hxsq)]
    change D (G (D.symm (EuclideanGeometry.cylinderCap a x))) = (x, 0)
    rw [← Diffeomorph.cylinderCapCoordinates_apply_zero ha.ne' x]
    change D (G (D.symm (D (x, 0)))) = (x, 0)
    rw [D.symm_apply_apply, graphShift_apply_zero, ← hinv, D.apply_symm_apply]
  · intro p hp ht
    have hnorm : ‖(D.symm p).1‖ ^ 2 = 1 + p.2 / a := by
      rw [show D.symm p = (Diffeomorph.cylinderCapCoordinates a).symm p from rfl,
        Diffeomorph.cylinderCapCoordinates_symm_apply_of_snd_nonneg ha ht]
      change ‖Real.sqrt (1 + p.2 / a) • p.1‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hp, mul_one,
        Real.sq_sqrt (by have := div_nonneg ht ha.le; linarith)]
    have hfz : f (D.symm p).1 = 0 := hzero (by rw [hnorm]; have := div_nonneg ht ha.le; linarith)
    change D (G (D.symm p)) = p
    rw [graphShift_eq_self_of_eq_zero hf (neg_lt_zero.mpr hδ) (by linarith) hbound hfz,
      D.apply_symm_apply]
  · rintro p ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact cylinder_cap_coordinates_mem_cylinder ha hδ hR hδb hδR hx ht
  · intro p hp
    have hq : D.symm p ∉ B := fun hq => hp ⟨D.symm p, hq, D.apply_symm_apply p⟩
    change D (G (D.symm p)) = p
    rw [hGfix hq, id_eq, D.apply_symm_apply]
  · intro p hp
    have hq : D.symm p ∉ B := fun hq => hp ⟨D.symm p, hq, D.apply_symm_apply p⟩
    change D (G.symm (D.symm p)) = p
    rw [hGsymfix hq, id_eq, D.apply_symm_apply]

theorem exists_cylinderCap_flattening [ProperSpace E]
    {a b R : ℝ} (ha : a ≠ 0) (hab : |a| < b) (hR : 1 < R) :
    ∃ H : (E × ℝ) ≃ₜ (E × ℝ),
      (∀ x ∈ closedBall (0 : E) 1, H (EuclideanGeometry.cylinderCap a x) = (x, 0)) ∧
      (∀ p : E × ℝ, ‖p.1‖ = 1 → 0 ≤ a * p.2 → H p = p) ∧
      ∃ C : Set (E × ℝ), IsCompact C ∧ C ⊆ ball (0 : E) R ×ˢ Ioo (-b) b ∧
        EqOn H id Cᶜ ∧ EqOn H.symm id Cᶜ := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · obtain ⟨H, hcap, hwall, C, hC, hCU, hfix, hifix⟩ :=
      exists_cylinderCap_flattening_of_pos (E := E) (neg_pos.mpr ha)
        (by simpa only [abs_of_neg ha] using hab) hR
    let S : (E × ℝ) ≃ₜ (E × ℝ) := (Homeomorph.refl E).prodCongr (Homeomorph.neg ℝ)
    have hSS (p : E × ℝ) : S (S p) = p := Prod.ext rfl (neg_neg p.2)
    have hScap (x : E) : S (EuclideanGeometry.cylinderCap a x) =
        EuclideanGeometry.cylinderCap (-a) x := by
      rw [EuclideanGeometry.cylinderCap_neg]
      rfl
    refine ⟨S.trans (H.trans S), ?_, ?_, S '' C, hC.image S.continuous, ?_, ?_, ?_⟩
    · intro x hx
      change S (H (S (EuclideanGeometry.cylinderCap a x))) = (x, 0)
      rw [hScap, hcap x hx]
      exact Prod.ext rfl neg_zero
    · intro p hp ht
      change S (H (S p)) = p
      rw [hwall (S p) hp (neg_nonneg.mpr (nonpos_of_mul_nonneg_right ht ha)), hSS]
    · rintro p ⟨q, hq, rfl⟩
      have hqU := hCU hq
      refine ⟨hqU.1, ?_, ?_⟩
      · change -b < -q.2
        linarith [hqU.2.2]
      · change -q.2 < b
        linarith [hqU.2.1]
    · intro p hp
      have hq : S p ∉ C := fun hq => hp ⟨S p, hq, hSS p⟩
      change S (H (S p)) = p
      rw [hfix hq, id_eq, hSS]
    · intro p hp
      have hq : S p ∉ C := fun hq => hp ⟨S p, hq, hSS p⟩
      change S (H.symm (S p)) = p
      rw [hifix hq, id_eq, hSS]
  · obtain ⟨H, hcap, hwall, C, hC, hCU, hfix, hifix⟩ :=
      exists_cylinderCap_flattening_of_pos (E := E) ha
        (by simpa only [abs_of_pos ha] using hab) hR
    exact ⟨H, hcap, fun p hp ht => hwall p hp (nonneg_of_mul_nonneg_right ht ha),
      C, hC, hCU, hfix, hifix⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/CylinderCap.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/FlatCapTransport.lean ======
section


open Set Metric

namespace Homeomorph

theorem exists_cylinderCap_replacement_flattening
    {X Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {e f g : X → Y} (Ψ : (E × ℝ) ≃ₜ Y)
    {a b R : ℝ} (ha : a ≠ 0) (hab : |a| < b) (hR : 1 < R)
    {D : Set X} (χ : E → X) (hχD : χ '' closedBall (0 : E) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : E) 1, f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hflat : ∀ x ∈ closedBall (0 : E) 1, g (χ x) = Ψ (x, 0))
    (hfix : EqOn f e Dᶜ) (hgfix : EqOn g e Dᶜ)
    (hside : ∀ p ∈ ball (0 : E) R ×ˢ Ioo (-b) b,
      Ψ p ∈ e '' Dᶜ → ‖p.1‖ = 1 ∧ 0 ≤ a * p.2) :
    ∃ Φ : Y ≃ₜ Y, Φ ∘ f = g ∧ EqOn Φ id (e '' Dᶜ) ∧
      ∃ C : Set Y, IsCompact C ∧ C ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-b) b) ∧
        EqOn Φ id Cᶜ ∧ EqOn Φ.symm id Cᶜ := by
  classical
  obtain ⟨H, hHcap, hHwall, C, hC, hCU, hHfix, hHifix⟩ :=
    exists_cylinderCap_flattening (E := E) ha hab hR
  let Φ := Ψ.symm.trans (H.trans Ψ)
  have hretained : EqOn Φ id (e '' Dᶜ) := by
    rintro z ⟨x, hx, rfl⟩
    let p := Ψ.symm (e x)
    have hHp : H p = p := by
      by_cases hp : p ∈ C
      · have hs := hside p (hCU hp) ⟨x, hx, (Ψ.apply_symm_apply (e x)).symm⟩
        exact hHwall p hs.1 hs.2
      · exact hHfix hp
    change Ψ (H p) = e x
    rw [hHp]
    exact Ψ.apply_symm_apply (e x)
  refine ⟨Φ, ?_, hretained, Ψ '' C, hC.image Ψ.continuous, image_mono hCU, ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ D
    · obtain ⟨y, hy, rfl⟩ := hχD.symm.subset hx
      change Ψ (H (Ψ.symm (f (χ y)))) = g (χ y)
      rw [hcap y hy, Ψ.symm_apply_apply, hHcap y hy, hflat y hy]
    · change Φ (f x) = g x
      rw [hfix hx, hgfix hx]
      exact hretained (mem_image_of_mem e hx)
  · intro y hy
    have hp : Ψ.symm y ∉ C := fun hp => hy ⟨Ψ.symm y, hp, Ψ.apply_symm_apply y⟩
    change Ψ (H (Ψ.symm y)) = y
    rw [hHfix hp, id_eq, Ψ.apply_symm_apply]
  · intro y hy
    have hp : Ψ.symm y ∉ C := fun hp => hy ⟨Ψ.symm y, hp, Ψ.apply_symm_apply y⟩
    change Ψ (H.symm (Ψ.symm y)) = y
    rw [hHifix hp, id_eq, Ψ.apply_symm_apply]

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Embedding/FlatCapTransport.lean ======
