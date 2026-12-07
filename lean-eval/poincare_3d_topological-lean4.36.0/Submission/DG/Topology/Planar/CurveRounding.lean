-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Embedding/PeriodicCurve.lean, DifferentialGeometry/Topology/Planar/InscribedPolygon.lean, DifferentialGeometry/Topology/Planar/CurveRounding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.PolygonalRounding
import Submission.DG.External.Schoenflies.Realization
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Submission.DG.Analysis.Calculus.Periodic.Affine

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Embedding/PeriodicCurve.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PeriodicCurve

theorem exists_uniform_separation
    {E : Type*} [NormedAddCommGroup E] {γ : ℝ → E}
    (hγ : Continuous γ) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      δ ≤ y - x → y - x ≤ 1 - δ → ε < dist (γ x) (γ y) := by
  let K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {q | δ ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ 1 - δ}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      (isClosed_le (continuous_snd.sub continuous_fst) continuous_const))
  have hne : ∀ q ∈ K, γ q.1 - γ q.2 ≠ 0 := by
    intro q hq heq
    have he := sub_eq_zero.mp heq
    have hxy : q.1 < q.2 := by linarith [hq.2.1]
    have hx : q.1 ∈ Ico (0 : ℝ) 1 := ⟨hq.1.1.1, hxy.trans_le hq.1.2.2⟩
    rcases lt_or_eq_of_le hq.1.2.2 with hy | hy
    · exact hxy.ne (hinj hx ⟨hq.1.2.1, hy⟩ he)
    · have hp : γ q.2 = γ 0 := by rw [hy]; simpa using hperiod 0
      have hx0 : q.1 = 0 := hinj hx (by constructor <;> norm_num) (he.trans hp)
      linarith [hq.2.2]
  obtain ⟨ε, hε, hbound⟩ := exists_pos_lt_norm_of_isCompact hK
    ((hγ.comp continuous_fst).sub (hγ.comp continuous_snd)).continuousOn hne
  exact ⟨ε, hε, fun x hx y hy hlow hhigh => by
    simpa only [dist_eq_norm, Pi.sub_apply, Function.comp_apply] using hbound (x, y) ⟨⟨hx, hy⟩, hlow, hhigh⟩⟩


private theorem exists_positive_projection_margin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : ContinuousOn v (Icc 0 2))
    (hne : ∀ x ∈ Icc (0 : ℝ) 2, v x ≠ 0) :
    ∃ c > 0, ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧ ∀ y ∈ Icc x (x + δ), c < L (v y) := by
  obtain ⟨c, hc, d, hd, hproj⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_positive_functionals hv hne
  refine ⟨c, hc, min (d / 2) 1, lt_min (half_pos hd) zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  obtain ⟨L, hL, hpos⟩ := hproj x ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨L, hL, ?_⟩
  intro y hy
  apply hpos y
  · exact ⟨hx.1.trans hy.1, by linarith [hy.2, hx.2, min_le_right (d / 2) (1 : ℝ)]⟩
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1)]
    linarith [hy.2, min_le_left (d / 2) (1 : ℝ)]

theorem exists_pos_forall_injOn_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} (hv : Continuous v) (hd : ∀ x, HasDerivAt γ (v x) x)
    (hne : ∀ x, v x ≠ 0) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) :
    ∃ η > 0, ∀ {g w : ℝ → E}, (∀ x, HasDerivAt g (w x) x) → Function.Periodic g 1 →
      (∀ x, ‖g x - γ x‖ < η) → (∀ x, ‖w x - v x‖ < η) →
      InjOn g (Ico (0 : ℝ) 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, w x ≠ 0 := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨c, hc, δ, hδ, hδ1, hproj⟩ :=
    exists_positive_projection_margin hv.continuousOn (fun x _ => hne x)
  obtain ⟨ε, hε, hsep⟩ := exists_uniform_separation hγ hperiod hinj (half_pos hδ)
  refine ⟨min (c / 2) (ε / 4), lt_min (half_pos hc) (by positivity), ?_⟩
  intro g w hgd hgperiod hclose hdclose
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hgd x).continuousAt
  have hprowg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧ ∀ y ∈ Icc x (x + δ), 0 < L (w y) := by
    obtain ⟨L, hL, hpos⟩ := hproj x hx
    refine ⟨L, hL, ?_⟩
    intro y hy
    have hb := L.le_opNorm (v y - w y)
    rw [hL, one_mul, map_sub, Real.norm_eq_abs, norm_sub_rev] at hb
    have hb' := (le_abs_self (L (v y) - L (w y))).trans hb
    have hsmall := (hdclose y).trans_le (min_le_left _ _)
    linarith [hpos y hy]
  have hmono (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ∃ L : E →L[ℝ] ℝ, StrictMonoOn (fun y => L (g y)) (Icc x (x + δ)) := by
    obtain ⟨L, _, hpos⟩ := hprowg x hx
    refine ⟨L, strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous.comp hg).continuousOn ?_⟩
    intro y hy
    rw [interior_Icc] at hy
    change 0 < deriv (L ∘ g) y
    rw [(L.hasFDerivAt.comp_hasDerivAt y (hgd y)).deriv]
    exact hpos y (Ioo_subset_Icc_self hy)
  have hordered (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
      (y : ℝ) (hy : y ∈ Ico (0 : ℝ) 1) (hxy : x < y) : g x ≠ g y := by
    intro heq
    by_cases hnear : y - x < δ / 2
    · obtain ⟨L, hm⟩ := hmono x ⟨hx.1, hx.2.le⟩
      have hlt := hm (show x ∈ Icc x (x + δ) from ⟨le_rfl, by linarith⟩)
        (show y ∈ Icc x (x + δ) from ⟨hxy.le, by linarith⟩) hxy
      exact hlt.ne (congrArg L heq)
    by_cases hwrap : 1 - δ / 2 < y - x
    · obtain ⟨L, hm⟩ := hmono y ⟨hy.1, hy.2.le⟩
      have hlt := hm (show y ∈ Icc y (y + δ) from ⟨le_rfl, by linarith⟩)
        (show x + 1 ∈ Icc y (y + δ) from ⟨by linarith [hx.1, hy.2], by linarith⟩)
        (by linarith [hx.1, hy.2])
      change L (g y) < L (g (x + 1)) at hlt
      rw [hgperiod x, heq] at hlt
      exact lt_irrefl _ hlt
    · have hdist := hsep x ⟨hx.1, hx.2.le⟩ y ⟨hy.1, hy.2.le⟩
        (le_of_not_gt hnear) (le_of_not_gt hwrap)
      have hxclose : dist (γ x) (g x) < ε / 4 := by
        rw [dist_comm, dist_eq_norm]
        exact (hclose x).trans_le (min_le_right _ _)
      have hyclose : dist (g y) (γ y) < ε / 4 := by
        rw [dist_eq_norm]
        exact (hclose y).trans_le (min_le_right _ _)
      have htri := dist_triangle (γ x) (g x) (γ y)
      rw [heq] at htri
      rw [heq] at hxclose
      linarith
  constructor
  · intro x hx y hy heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact hordered x hx y hy hxy heq
    · exact hordered y hy x hx hyx heq.symm
  · intro x hx
    obtain ⟨L, _, hpos⟩ := hprowg x hx
    have h := hpos x ⟨le_rfl, by linarith⟩
    intro heq
    simp only [heq, map_zero, lt_self_iff_false] at h

end DifferentialGeometry.Topology.PeriodicCurve
end
-- ====== end DifferentialGeometry/Topology/Embedding/PeriodicCurve.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/InscribedPolygon.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.Planar

private theorem exists_uniform_positive_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : ContinuousOn v (Icc 0 2))
    (hne : ∀ x ∈ Icc (0 : ℝ) 2, v x ≠ 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ L : E →L[ℝ] ℝ, ‖L‖ = 1 ∧
        ∀ y ∈ Icc x (x + δ), 0 < L (v y) := by
  obtain ⟨c, hc, d, hd, hproj⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_positive_functionals hv hne
  refine ⟨min (d / 2) 1, lt_min (half_pos hd) zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  obtain ⟨L, hL, hpos⟩ := hproj x ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨L, hL, ?_⟩
  intro y hy
  apply hc.trans (hpos y ?_ ?_)
  · exact ⟨hx.1.trans hy.1, by linarith [hy.2, hx.2, min_le_right (d / 2) (1 : ℝ)]⟩
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1)]
    linarith [hy.2, min_le_left (d / 2) (1 : ℝ)]

private theorem segment_inter_segment_subset_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {a b c d : E}
    (hab : L a < L b) (hbc : L b ≤ L c) (hcd : L c < L d) :
    segment ℝ a b ∩ segment ℝ c d ⊆ {b} ∩ {c} := by
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨u, hu, rfl⟩ := hz.1
  obtain ⟨v, hv, heq⟩ := (segment_eq_image_lineMap ℝ c d) ▸ hz.2
  have heq' := congrArg L heq
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at heq'
  have hleft : (1 - u) * L a + u * L b ≤ L b := by nlinarith [hu.2]
  have hright : L c ≤ (1 - v) * L c + v * L d := by nlinarith [hv.1]
  have hu1 : u = 1 := by nlinarith [hu.2]
  have hv0 : v = 0 := by nlinarith [hv.1]
  rw [hu1, AffineMap.lineMap_apply_one]
  refine ⟨mem_singleton _, ?_⟩
  simpa [hu1, hv0] using heq.symm

private theorem strictMonoOn_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} (hγ : Continuous γ) (hd : ∀ x, HasDerivAt γ (v x) x)
    (L : E →L[ℝ] ℝ) {a b : ℝ} (hpos : ∀ x ∈ Icc a b, 0 < L (v x)) :
    StrictMonoOn (fun x => L (γ x)) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) (L.continuous.comp hγ).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(L.hasFDerivAt.comp_hasDerivAt x (hd x)).deriv]
  exact hpos x (Ioo_subset_Icc_self hx)

private theorem exists_uniform_chord_intersection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ v : ℝ → E} (hγ : Continuous γ) (hv : Continuous v)
    (hd : ∀ x, HasDerivAt γ (v x) x) (hne : ∀ x, v x ≠ 0)
    (hperiod : Function.Periodic γ 1) (hinj : InjOn γ (Ico (0 : ℝ) 1)) :
    ∃ η > 0, η ≤ 1 ∧ ∀ h ∈ Ioo (0 : ℝ) η,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        x + h ≤ y → y + h ≤ 1 →
        segment ℝ (γ x) (γ (x + h)) ∩ segment ℝ (γ y) (γ (y + h)) ⊆
          {γ x, γ (x + h)} ∩ {γ y, γ (y + h)} := by
  obtain ⟨δ, hδ, hδ1, hprojection⟩ :=
    exists_uniform_positive_projection hv.continuousOn (fun x _ => hne x)
  obtain ⟨ε, hε, hsep⟩ := PeriodicCurve.exists_uniform_separation hγ hperiod hinj (half_pos hδ)
  obtain ⟨d, hdpos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hγ.continuousOn : ContinuousOn γ (Icc (0 : ℝ) 2))) (ε / 4) (by positivity)
  refine ⟨min (δ / 4) d, lt_min (by positivity) hdpos, ?_, ?_⟩
  · exact (min_le_left _ _).trans (by linarith)
  intro h hh x hx y hy hxy hyh
  have hhδ : h < δ / 4 := hh.2.trans_le (min_le_left _ _)
  have hhd : h < d := hh.2.trans_le (min_le_right _ _)
  have hxy' : x < y := by linarith [hh.1]
  have hxh : x + h ≤ 1 := hxy.trans hy.2
  have hchord : ∀ a ∈ Icc (0 : ℝ) 1, a + h ≤ 1 →
      segment ℝ (γ a) (γ (a + h)) ⊆ ball (γ a) (ε / 4) := by
    intro a ha hah
    apply (convex_ball (γ a) (ε / 4)).segment_subset
    · exact mem_ball_self (by positivity)
    · have haa : dist (a + h) a < d := by
        simpa [Real.dist_eq, abs_of_pos hh.1] using hhd
      exact hunif (a + h) ⟨by linarith [ha.1, hh.1], by linarith⟩
        a ⟨ha.1, by linarith [ha.2]⟩ haa
  intro z hz
  by_cases hnear : y - x < δ / 2
  · obtain ⟨L, hL, hpos⟩ := hprojection x hx
    have hm := strictMonoOn_projection hγ hd L hpos
    have hxmem : x ∈ Icc x (x + δ) := ⟨le_rfl, by linarith⟩
    have hxhmem : x + h ∈ Icc x (x + δ) := ⟨by linarith [hh.1], by linarith⟩
    have hymem : y ∈ Icc x (x + δ) := ⟨hxy'.le, by linarith⟩
    have hyhmem : y + h ∈ Icc x (x + δ) := ⟨by linarith [hh.1], by linarith⟩
    obtain ⟨hzx, hzy⟩ := segment_inter_segment_subset_endpoints L
      (hm hxmem hxhmem (by linarith [hh.1]))
      (hm.monotoneOn hxhmem hymem hxy)
      (hm hymem hyhmem (by linarith [hh.1])) hz
    exact ⟨Or.inr hzx, Or.inl hzy⟩
  by_cases hwrap : 1 - δ / 2 < y - x
  · obtain ⟨L, hL, hpos⟩ := hprojection y hy
    have hm := strictMonoOn_projection hγ hd L hpos
    have hymem : y ∈ Icc y (y + δ) := ⟨le_rfl, by linarith⟩
    have hyhmem : y + h ∈ Icc y (y + δ) := ⟨by linarith [hh.1], by linarith⟩
    have hxmem : x + 1 ∈ Icc y (y + δ) := ⟨by linarith [hy.2, hx.1], by linarith⟩
    have hxhmem : (x + h) + 1 ∈ Icc y (y + δ) :=
      ⟨by linarith [hy.2, hx.1, hh.1], by linarith⟩
    have hz' : z ∈ segment ℝ (γ y) (γ (y + h)) ∩
        segment ℝ (γ (x + 1)) (γ ((x + h) + 1)) := by
      simpa only [hperiod x, hperiod (x + h), mem_inter_iff] using And.intro hz.2 hz.1
    obtain ⟨hzy, hzx⟩ := segment_inter_segment_subset_endpoints L
      (hm hymem hyhmem (by linarith [hh.1]))
      (hm.monotoneOn hyhmem hxmem (by linarith [hx.1]))
      (hm hxmem hxhmem (by linarith [hh.1])) hz'
    rw [hperiod x] at hzx
    exact ⟨Or.inl hzx, Or.inr hzy⟩
  · have hdist := hsep x hx y hy (le_of_not_gt hnear) (le_of_not_gt hwrap)
    have hzx := hchord x hx hxh hz.1
    have hzy := hchord y hy hyh hz.2
    have htri := dist_triangle (γ x) z (γ y)
    rw [dist_comm (γ x) z] at htri
    exact False.elim (by linarith [mem_ball.mp hzx, mem_ball.mp hzy])

private theorem periodic_mesh_succ
    {E : Type*} {γ : ℝ → E} (hperiod : Function.Periodic γ 1)
    (m : ℕ) (i : ZMod (m + 3)) :
    γ ((↑(i + 1).val : ℝ) / (m + 3)) =
      γ ((i.val : ℝ) / (m + 3) + 1 / (m + 3)) := by
  have hN : 0 < (m : ℝ) + 3 := by positivity
  have hval := ZMod.val_lt i
  rw [ZMod.val_add, ZMod.val_one'' (by omega)]
  by_cases hi : i.val + 1 < m + 3
  · rw [Nat.mod_eq_of_lt hi, Nat.cast_add, Nat.cast_one, add_div]
  · have hi' : i.val + 1 = m + 3 := by omega
    rw [hi', Nat.mod_self, Nat.cast_zero, zero_div]
    have hi'' : (i.val : ℝ) + 1 = (m : ℝ) + 3 := by exact_mod_cast hi'
    rw [← add_div, hi'', div_self hN.ne']
    symm
    simpa using hperiod 0

private theorem mesh_vertex_injective
    {E : Type*} {γ : ℝ → E} (hinj : InjOn γ (Ico (0 : ℝ) 1)) (m : ℕ) :
    Function.Injective (fun i : ZMod (m + 3) => γ ((i.val : ℝ) / (m + 3))) := by
  have hN : 0 < (m : ℝ) + 3 := by positivity
  have hmem (i : ZMod (m + 3)) : (i.val : ℝ) / (m + 3) ∈ Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_lt_one hN).mpr ?_⟩
    exact_mod_cast ZMod.val_lt i
  intro i j hij
  apply ZMod.val_injective (m + 3)
  have heq := hinj (hmem i) (hmem j) hij
  have heq' := (div_left_inj' hN.ne').mp heq
  exact_mod_cast heq'

theorem exists_inscribed_prePolygon
    {γ v : ℝ → Schoenflies.Plane} (hv : Continuous v)
    (hd : ∀ x, HasDerivAt γ (v x) x) (hne : ∀ x, v x ≠ 0)
    (hperiod : Function.Periodic γ 1) (hinj : InjOn γ (Ico (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ P : Schoenflies.PrePolygon m,
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = γ ((i.val : ℝ) / (m + 3))) ∧
      ∀ i : ZMod (m + 3), ∃ L : Schoenflies.Plane →L[ℝ] ℝ,
        ‖L‖ = 1 ∧ ∀ x ∈ Icc ((i.val : ℝ) / (m + 3))
          ((i.val : ℝ) / (m + 3) + 2 / (m + 3)), 0 < L (v x) := by
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨η, hη, hη1, hchords⟩ := exists_uniform_chord_intersection hγ hv hd hne hperiod hinj
  obtain ⟨δ, hδ, hδ1, hprojection⟩ :=
    exists_uniform_positive_projection hv.continuousOn (fun x _ => hne x)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (lt_min hη (lt_min (by positivity : 0 < δ / 3) hε))
  have hN : 0 < (m : ℝ) + 3 := by positivity
  have hmesh : 1 / (m + 3 : ℝ) < min η (min (δ / 3) ε) :=
    (one_div_le_one_div_of_le (by positivity) (by linarith :
      (m : ℝ) + 1 ≤ m + 3)).trans_lt hm
  have hmesha : 1 / (m + 3 : ℝ) < η := hmesh.trans_le (min_le_left _ _)
  have hmeshb : 1 / (m + 3 : ℝ) < δ / 3 :=
    hmesh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hmeshc : 1 / (m + 3 : ℝ) < ε :=
    hmesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let p : ZMod (m + 3) → Schoenflies.Plane := fun i => γ ((i.val : ℝ) / (m + 3))
  have hmem (i : ZMod (m + 3)) : (i.val : ℝ) / (m + 3) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr ?_⟩
    exact_mod_cast (ZMod.val_lt i).le
  have hend (i : ZMod (m + 3)) :
      (i.val : ℝ) / (m + 3) + 1 / (m + 3) ≤ 1 := by
    rw [← add_div, div_le_one hN]
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt i)
  have hsucc (i : ZMod (m + 3)) :
      p (i + 1) = γ ((i.val : ℝ) / (m + 3) + 1 / (m + 3)) :=
    periodic_mesh_succ hperiod m i
  have hordered (i j : ZMod (m + 3)) (hij : i.val < j.val) :
      segment ℝ (p i) (p (i + 1)) ∩ segment ℝ (p j) (p (j + 1)) ⊆
        {p i, p (i + 1)} ∩ {p j, p (j + 1)} := by
    rw [hsucc i, hsucc j]
    apply hchords (1 / (m + 3)) ⟨by positivity, hmesha⟩
      _ (hmem i) _ (hmem j) _ (hend j)
    rw [← add_div, div_le_div_iff_of_pos_right hN]
    exact_mod_cast Nat.succ_le_of_lt hij
  have hedges (i j : ZMod (m + 3)) (hij : i ≠ j) :
      segment ℝ (p i) (p (i + 1)) ∩ segment ℝ (p j) (p (j + 1)) ⊆
        {p i, p (i + 1)} := by
    have hval : i.val ≠ j.val := fun h => hij (ZMod.val_injective (m + 3) h)
    rcases lt_or_gt_of_ne hval with hi | hj
    · exact (hordered i j hi).trans inter_subset_left
    · intro z hz
      exact (hordered j i hj ⟨hz.2, hz.1⟩).2
  refine ⟨m, ⟨p, mesh_vertex_injective hinj m, hedges⟩, hmeshc, fun _ => rfl, ?_⟩
  intro i
  obtain ⟨L, hL, hpos⟩ := hprojection _ (hmem i)
  refine ⟨L, hL, fun x hx => hpos x ⟨hx.1, ?_⟩⟩
  have htwo : 2 / (m + 3 : ℝ) < δ := by
    rw [show 2 / (m + 3 : ℝ) = 2 * (1 / (m + 3)) by ring]
    linarith
  linarith [hx.2]

end DifferentialGeometry.Topology.Planar
end
-- ====== end DifferentialGeometry/Topology/Planar/InscribedPolygon.lean ======

-- ====== begin DifferentialGeometry/Topology/Planar/CurveRounding.lean ======
section


open Set
open scoped ContDiff NNReal

namespace DifferentialGeometry.Topology.Planar

private theorem norm_lineMap_sub_left_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖AffineMap.lineMap x y τ - x‖ ≤ ‖y - x‖ := by
  rw [← dist_eq_norm, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hτ.1,
    dist_comm, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) hτ.2

theorem exists_inscribed_rounding_injOn_interpolation_forall_width
    {γ : ℝ → Schoenflies.Plane} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ P : Schoenflies.PrePolygon m,
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = γ ((i.val : ℝ) / (m + 3))) ∧
      let h := 1 / (m + 3 : ℝ)
      ∀ σ ∈ Ioo (0 : ℝ) (h / 2),
      let g := DifferentialGeometry.Analysis.roundedPolygonalCurve h σ
        (fun k : ℤ => γ (k * h))
      let F := fun q : ℝ × ℝ => AffineMap.lineMap (γ q.2) (g q.2) q.1
      ContDiff ℝ ∞ F ∧ (∀ τ, Function.Periodic (fun t => F (τ, t)) 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (fun t => F (τ, t)) (Ico (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => F (τ, x)) t ≠ 0 := by
  have hd (t : ℝ) : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
  have hv : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hvperiod : Function.Periodic (deriv γ) 1 := by
    intro t
    have heq := congrArg (fun f : ℝ → Schoenflies.Plane => deriv f t) hperiod.funext
    simpa only [deriv_comp_add_const] using heq
  obtain ⟨B, hB, hbound⟩ :=
    DifferentialGeometry.Analysis.exists_bound_of_continuous_unit_periodic hv hvperiod
  have hLip : LipschitzWith ⟨B, hB.le⟩ γ :=
    lipschitzWith_of_nnnorm_deriv_le (hγ.differentiable (by simp)) (fun t => by
      exact_mod_cast hbound t)
  obtain ⟨η, hη, hstable⟩ := PeriodicCurve.exists_pos_forall_injOn_of_periodic
    hv hd hne hperiod hinj
  obtain ⟨δ, hδ, happrox⟩ :=
    DifferentialGeometry.Analysis.roundedPolygonalCurve.exists_uniform_deriv_approximation hd
      (DifferentialGeometry.Analysis.uniformContinuous_of_continuous_unit_periodic hv hvperiod)
      (half_pos hη)
  obtain ⟨m, P, hmesh, hp, _⟩ := exists_inscribed_prePolygon hv hd hne hperiod hinj
    (show 0 < min δ (min (η / (2 * B)) ε) from
      lt_min hδ (lt_min (div_pos hη (mul_pos (by norm_num) hB)) hε))
  let h : ℝ := 1 / (m + 3 : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhδ : h < δ := hmesh.trans_le (min_le_left _ _)
  have hhη : h < η / (2 * B) := hmesh.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hhε : h < ε := hmesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨m, P, hhε, hp, ?_⟩
  dsimp only
  intro σ hσ
  let g := DifferentialGeometry.Analysis.roundedPolygonalCurve h σ
    (fun k : ℤ => γ (k * h))
  have hg : ContDiff ℝ ∞ g := DifferentialGeometry.Analysis.roundedPolygonalCurve.contDiff
    hh hσ.1 hσ.2 _
  have hgperiod : Function.Periodic g 1 := by
    have hpint : Function.Periodic (fun k : ℤ => γ (k * h)) (m + 3 : ℤ) := by
      intro k
      have heq : (((k + (m + 3) : ℤ) : ℝ)) * h = k * h + 1 := by
        dsimp [h]
        push_cast
        field_simp
      change γ ((((k + (m + 3) : ℤ) : ℝ)) * h) = γ (k * h)
      rw [heq]
      exact hperiod _
    have hper := DifferentialGeometry.Analysis.roundedPolygonalCurve.periodic hh.ne' σ hpint
    have hperiod_eq : ((m + 3 : ℤ) : ℝ) * h = 1 := by
      dsimp [h]
      push_cast
      field_simp
    simpa only [hperiod_eq] using hper
  have hclose (t : ℝ) : ‖g t - γ t‖ < η := by
    have hb := DifferentialGeometry.Analysis.roundedPolygonalCurve.norm_sub_le_of_lipschitz
      hh hσ.1 hLip t
    have hhB : h * (2 * B) < η := (lt_div_iff₀ (by positivity)).mp hhη
    exact hb.trans_lt (by change (h + 2 * σ) * B < η; nlinarith [hσ.2])
  have hdclose (t : ℝ) : ‖deriv g t - deriv γ t‖ < η :=
    (happrox h ⟨hh, hhδ⟩ σ hσ t).trans_lt (half_lt_self hη)
  refine ⟨?_, ?_, ?_⟩
  · exact (hγ.comp contDiff_snd).lineMap (hg.comp contDiff_snd) contDiff_fst
  · intro τ t
    change AffineMap.lineMap (γ (t + 1)) (g (t + 1)) τ = _
    rw [hperiod t, hgperiod t]
  · intro τ hτ
    let w := fun t => AffineMap.lineMap (deriv γ t) (deriv g t) τ
    have hderiv (t : ℝ) : HasDerivAt (fun x => AffineMap.lineMap (γ x) (g x) τ) (w t) t := by
      simp only [AffineMap.lineMap_apply_module, w]
      exact ((hd t).const_smul (1 - τ)).add
        (((hg.differentiable (by simp) t).hasDerivAt).const_smul τ)
    have hfperiod : Function.Periodic (fun t => AffineMap.lineMap (γ t) (g t) τ) 1 := by
      intro t
      change AffineMap.lineMap (γ (t + 1)) (g (t + 1)) τ = _
      rw [hperiod t, hgperiod t]
    obtain ⟨hfi, hfn⟩ := hstable hderiv hfperiod
      (fun t => (norm_lineMap_sub_left_le (γ t) (g t) hτ).trans_lt (hclose t))
      (fun t => (norm_lineMap_sub_left_le (deriv γ t) (deriv g t) hτ).trans_lt (hdclose t))
    exact ⟨hfi, fun t ht => (hderiv t).deriv ▸ hfn t ht⟩

theorem exists_inscribed_rounding_injOn_interpolation
    {γ : ℝ → Schoenflies.Plane} (hγ : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hperiod : Function.Periodic γ 1)
    (hinj : InjOn γ (Ico (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ P : Schoenflies.PrePolygon m,
      1 / (m + 3 : ℝ) < ε ∧
      (∀ i, P.vertex i = γ ((i.val : ℝ) / (m + 3))) ∧
      let h := 1 / (m + 3 : ℝ)
      let g := DifferentialGeometry.Analysis.roundedPolygonalCurve h (h / 4)
        (fun k : ℤ => γ (k * h))
      let F := fun q : ℝ × ℝ => AffineMap.lineMap (γ q.2) (g q.2) q.1
      ContDiff ℝ ∞ F ∧ (∀ τ, Function.Periodic (fun t => F (τ, t)) 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, InjOn (fun t => F (τ, t)) (Ico (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => F (τ, x)) t ≠ 0 := by
  obtain ⟨m, P, hmesh, hp, hround⟩ :=
    exists_inscribed_rounding_injOn_interpolation_forall_width hγ hne hperiod hinj hε
  refine ⟨m, P, hmesh, hp, hround _ ?_⟩
  have hh : 0 < 1 / (m + 3 : ℝ) := by positivity
  exact ⟨by positivity, by linarith⟩

end DifferentialGeometry.Topology.Planar
end
-- ====== end DifferentialGeometry/Topology/Planar/CurveRounding.lean ======
