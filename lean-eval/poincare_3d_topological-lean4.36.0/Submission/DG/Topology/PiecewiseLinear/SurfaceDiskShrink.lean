-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskLocalExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskShrink.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.ChartedSpace
import Submission.DG.Topology.PlanarJordan.DiskUnion
import Submission.DG.Topology.PlanarJordan.Transport
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Submission.DG.Topology.PiecewiseLinear.RadialBandPush
import Submission.DG.Topology.Homeomorph.ConjugateFamily

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskLocalExtension.lean ======
section


open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.PlanarJordan

theorem exists_homeomorph_extending_closedBall_embedding
    (g : closedBall (0 : Plane) 1 → Plane) (hg : Continuous g) (hginj : Function.Injective g) :
    ∃ Φ : Plane ≃ₜ Plane, ∀ x : closedBall (0 : Plane) 1, Φ x = g x := by
  classical
  have hBc : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hSc : CompactSpace (sphere (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hemb : IsClosedEmbedding g := hg.isClosedEmbedding hginj
  let gs : sphere (0 : Plane) 1 → Plane := fun s => g ⟨s.1, sphere_subset_closedBall s.2⟩
  have hgsc : Continuous gs := hg.comp (continuous_subtype_val.subtype_mk _)
  have hgsinj : Function.Injective gs := by
    intro s t h
    have h1 := hginj h
    exact Subtype.ext (congrArg (fun x : closedBall (0 : Plane) 1 => x.val) h1)
  obtain ⟨F, hF⟩ := exists_homeomorph_extending_circle_embedding
    (hgsc.isClosedEmbedding hgsinj).isEmbedding
  let φC : range g ≃ₜ closedBall (0 : Plane) 1 := hemb.isEmbedding.toHomeomorph.symm
  have hfr : frontier (range g) = range gs := by
    rw [frontier_eq_image_sphere_of_homeomorphClosedBall φC]
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨⟨b.val, hb⟩, ?_⟩
      change g ⟨b.val, _⟩ = closedBallParam φC b
      change g ⟨b.val, _⟩ = (φC.symm b : Plane)
      rfl
    · rintro ⟨s, rfl⟩
      exact ⟨⟨s.1, sphere_subset_closedBall s.2⟩, s.2, rfl⟩
  have hball : closure (inside (sphere (0 : Plane) 1)) = closedBall 0 1 := by
    have h := closure_inside_frontier_eq_of_homeomorphClosedBall
      (Homeomorph.refl (closedBall (0 : Plane) 1))
    rwa [frontier_closedBall (0 : Plane) one_ne_zero] at h
  have hFS : F '' sphere (0 : Plane) 1 = range gs := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hF ⟨x, hx⟩).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, hF s⟩
  have hFB : F '' closedBall (0 : Plane) 1 = range g := by
    have h1 : F '' closure (inside (sphere (0 : Plane) 1)) = range g := by
      rw [F.image_closure, image_inside, hFS, ← hfr,
        closure_inside_frontier_eq_of_homeomorphClosedBall φC]
    rw [← h1, hball]
  have hFnot : ∀ z, z ∉ closedBall (0 : Plane) 1 → F z ∉ range g := by
    intro z hz hFz
    rw [← hFB] at hFz
    obtain ⟨w, hw, hwz⟩ := hFz
    exact hz (F.injective hwz ▸ hw)
  have hFsymm : ∀ w, w ∉ range g → F.symm w ∉ closedBall (0 : Plane) 1 := by
    intro w hw hFw
    apply hw
    rw [← hFB]
    exact ⟨F.symm w, hFw, F.apply_symm_apply w⟩
  let ginv : range g ≃ₜ closedBall (0 : Plane) 1 := φC
  have hginv : ∀ x : closedBall (0 : Plane) 1, ginv ⟨g x, x, rfl⟩ = x := by
    intro x
    exact hemb.isEmbedding.toHomeomorph_symm_apply x
  have hgginv : ∀ w : range g, g (ginv w) = w.val := by
    intro w
    have h := hemb.isEmbedding.toHomeomorph.apply_symm_apply w
    exact congrArg Subtype.val h
  let Φf : Plane → Plane := fun z => if hz : z ∈ closedBall (0 : Plane) 1 then g ⟨z, hz⟩ else F z
  let Ψf : Plane → Plane := fun w => if hw : w ∈ range g then (ginv ⟨w, hw⟩ : Plane) else F.symm w
  have hΦin : ∀ x : closedBall (0 : Plane) 1, Φf x = g x := fun x => dite_eq_left x.2
  have hΦout : ∀ z, z ∉ closedBall (0 : Plane) 1 → Φf z = F z := fun z hz => dite_eq_right hz
  have hΨin : ∀ w (hw : w ∈ range g), Ψf w = (ginv ⟨w, hw⟩ : Plane) := fun w hw => dite_eq_left hw
  have hΨout : ∀ w, w ∉ range g → Ψf w = F.symm w := fun w hw => dite_eq_right hw
  have hfrontB : ∀ z ∈ frontier (closedBall (0 : Plane) 1), Φf z = F z := by
    intro z hz
    rw [frontier_closedBall (0 : Plane) one_ne_zero] at hz
    rw [hΦin ⟨z, sphere_subset_closedBall hz⟩]
    exact (hF ⟨z, hz⟩).symm
  have hΦc : Continuous Φf := by
    have h1 : ContinuousOn Φf (closedBall (0 : Plane) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg.congr fun x => ?_
      exact (hΦin x).symm
    have h2 : ContinuousOn Φf (closure (closedBall (0 : Plane) 1)ᶜ) := by
      refine F.continuous.continuousOn.congr fun z hz => ?_
      by_cases hzB : z ∈ closedBall (0 : Plane) 1
      · refine hfrontB z ?_
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hzB, hz⟩
      · exact hΦout z hzB
    have h := h1.union_of_isClosed h2 isClosed_closedBall isClosed_closure
    have hcov : closedBall (0 : Plane) 1 ∪ closure (closedBall (0 : Plane) 1)ᶜ = univ := by
      refine eq_univ_of_forall fun z => ?_
      by_cases hz : z ∈ closedBall (0 : Plane) 1
      · exact Or.inl hz
      · exact Or.inr (subset_closure hz)
    rw [hcov] at h
    exact continuousOn_univ.mp h
  have hRc : IsClosed (range g) := hemb.isClosed_range
  have hfrontR : ∀ w ∈ frontier (range g), Ψf w = F.symm w := by
    intro w hw
    rw [hfr] at hw
    obtain ⟨s, rfl⟩ := hw
    have hmem : gs s ∈ range g := ⟨_, rfl⟩
    rw [hΨin _ hmem]
    have h1 : ginv ⟨gs s, hmem⟩ = ⟨s.1, sphere_subset_closedBall s.2⟩ :=
      hginv ⟨s.1, sphere_subset_closedBall s.2⟩
    rw [h1, ← hF s, F.symm_apply_apply]
  have hΨc : Continuous Ψf := by
    have h1 : ContinuousOn Ψf (range g) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp ginv.continuous).congr fun w => ?_
      exact (hΨin w.val w.2).symm
    have h2 : ContinuousOn Ψf (closure (range g)ᶜ) := by
      refine F.symm.continuous.continuousOn.congr fun w hw => ?_
      by_cases hwR : w ∈ range g
      · refine hfrontR w ?_
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hwR, hw⟩
      · exact hΨout w hwR
    have h := h1.union_of_isClosed h2 hRc isClosed_closure
    have hcov : range g ∪ closure (range g)ᶜ = univ := by
      refine eq_univ_of_forall fun w => ?_
      by_cases hw : w ∈ range g
      · exact Or.inl hw
      · exact Or.inr (subset_closure hw)
    rw [hcov] at h
    exact continuousOn_univ.mp h
  have hleft : ∀ z, Ψf (Φf z) = z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : Plane) 1
    · rw [hΦin ⟨z, hz⟩, hΨin _ ⟨⟨z, hz⟩, rfl⟩, hginv]
    · rw [hΦout z hz, hΨout _ (hFnot z hz), F.symm_apply_apply]
  have hright : ∀ w, Φf (Ψf w) = w := by
    intro w
    by_cases hw : w ∈ range g
    · rw [hΨin w hw]
      have h := hΦin (ginv ⟨w, hw⟩)
      rw [h, hgginv]
    · rw [hΨout w hw, hΦout _ (hFsymm w hw), F.apply_symm_apply]
  let Φ : Plane ≃ₜ Plane :=
    { toFun := Φf
      invFun := Ψf
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hΦc
      continuous_invFun := hΨc }
  exact ⟨Φ, fun x => hΦin x⟩

theorem exists_localExtension_of_closedBall_embedding
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e)
    {W : Set S} (hW : IsOpen W) (hDW : range e ⊆ W) (u : Plane) (hu : ‖u‖ = 1) :
    ∃ κ : OpenPartialHomeomorph Plane S, u ∈ κ.source ∧ κ.target ⊆ W ∧
      (∀ v : closedBall (0 : Plane) 1, v.val ∈ κ.source → κ v.val = e v) ∧
      ∀ v : closedBall (0 : Plane) 1, e v ∈ κ.target → v.val ∈ κ.source := by
  classical
  have hBc : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hemb : IsEmbedding e := (he.isClosedEmbedding hinj).isEmbedding
  have hu1 : u ∈ closedBall (0 : Plane) 1 := mem_closedBall_zero_iff.mpr hu.le
  let u' : closedBall (0 : Plane) 1 := ⟨u, hu1⟩
  let φ := chartAt Plane (e u')
  obtain ⟨r₀, hr₀, hr₀sub⟩ : ∃ r₀ > 0, ∀ v : closedBall (0 : Plane) 1,
      dist v.val u < r₀ → e v ∈ φ.source := by
    have hopen : IsOpen (e ⁻¹' φ.source) := φ.open_source.preimage he
    have hmem : u' ∈ e ⁻¹' φ.source := mem_chart_source Plane (e u')
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u' hmem
    exact ⟨ε, hε, fun v hv => hball (by rw [mem_ball, Subtype.dist_eq]; exact hv)⟩
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  let Q : Set Plane := closedBall (0 : Plane) 1 ∩ closedBall u r
  have hQc : Convex ℝ Q := (convex_closedBall 0 1).inter (convex_closedBall u r)
  have hQb : Bornology.IsBounded Q := isBounded_closedBall.subset inter_subset_left
  have hQcl : IsClosed Q := isClosed_closedBall.inter isClosed_closedBall
  have hQi : (interior Q).Nonempty := by
    refine ⟨(1 - r / 2) • u, ?_⟩
    rw [interior_inter, interior_closedBall _ one_ne_zero, interior_closedBall _ hr.ne']
    constructor
    · rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [mem_ball, dist_eq_norm, show (1 - r / 2) • u - u = -((r / 2) • u) by
        rw [sub_smul, one_smul]; abel, norm_neg, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
  obtain ⟨R, -, hRQ, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hQc hQi hQb
  rw [hQcl.closure_eq] at hRQ
  have hRsQ : ∀ x : closedBall (0 : Plane) 1, R.symm x ∈ Q := by
    intro x
    have hx : x.val ∈ R '' Q := by
      rw [hRQ]
      exact x.2
    obtain ⟨q, hq, hqx⟩ := hx
    rw [← hqx, R.symm_apply_apply]
    exact hq
  have hQB : ∀ q ∈ Q, q ∈ closedBall (0 : Plane) 1 := fun q hq => hq.1
  have hQsrc : ∀ q (hq : q ∈ Q), e ⟨q, hQB q hq⟩ ∈ φ.source := by
    intro q hq
    apply hr₀sub
    exact lt_of_le_of_lt (mem_closedBall.mp hq.2) hrr₀
  let g : closedBall (0 : Plane) 1 → Plane := fun x => φ (e ⟨R.symm x, hQB _ (hRsQ x)⟩)
  have hgin : Continuous (fun x : closedBall (0 : Plane) 1 =>
      e ⟨R.symm x, hQB _ (hRsQ x)⟩) :=
    he.comp ((R.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  have hgc : Continuous g :=
    φ.continuousOn.comp_continuous hgin fun x => hQsrc _ (hRsQ x)
  have hginj : Function.Injective g := by
    intro x y hxy
    have h1 := φ.injOn (hQsrc _ (hRsQ x)) (hQsrc _ (hRsQ y)) hxy
    have h2 := hinj h1
    have h3 : R.symm x = R.symm y := congrArg (fun w : closedBall (0 : Plane) 1 => w.val) h2
    exact Subtype.ext (R.symm.injective h3)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_extending_closedBall_embedding g hgc hginj
  let Ψ : Plane ≃ₜ Plane := R.trans Φ
  have hΨQ : ∀ q (hq : q ∈ Q), Ψ q = φ (e ⟨q, hQB q hq⟩) := by
    intro q hq
    have hRq : R q ∈ closedBall (0 : Plane) 1 := by
      rw [← hRQ]
      exact mem_image_of_mem R hq
    change Φ (R q) = _
    rw [hΦ ⟨R q, hRq⟩]
    change φ (e ⟨R.symm (R q), _⟩) = _
    congr 2
    exact Subtype.ext (R.symm_apply_apply q)
  let κ₀ : OpenPartialHomeomorph Plane S := Ψ.toOpenPartialHomeomorph.trans φ.symm
  have hκ₀Q : ∀ q (hq : q ∈ Q), q ∈ κ₀.source ∧ κ₀ q = e ⟨q, hQB q hq⟩ := by
    intro q hq
    have hmap : Ψ q ∈ φ.target := by
      rw [hΨQ q hq]
      exact φ.map_source (hQsrc q hq)
    refine ⟨⟨mem_univ _, hmap⟩, ?_⟩
    change φ.symm (Ψ q) = _
    rw [hΨQ q hq, φ.left_inv (hQsrc q hq)]
  obtain ⟨O, hO, hOe⟩ : ∃ O : Set S, IsOpen O ∧
      e ⁻¹' O = {v : closedBall (0 : Plane) 1 | dist v.val u < r} := by
    have hop : IsOpen {v : closedBall (0 : Plane) 1 | dist v.val u < r} :=
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    exact hemb.isInducing.isOpen_iff.mp hop
  have huQ : u ∈ Q := ⟨hu1, mem_closedBall_self hr.le⟩
  obtain ⟨hu_src, hκ₀u⟩ := hκ₀Q u huQ
  have hWO : κ₀ u ∈ W ∩ O := by
    rw [hκ₀u]
    refine ⟨hDW ⟨_, rfl⟩, ?_⟩
    have h : (⟨u, hQB u huQ⟩ : closedBall (0 : Plane) 1) ∈ e ⁻¹' O := by
      rw [hOe]
      change dist u u < r
      rw [dist_self]
      exact hr
    exact h
  have hnb : κ₀ ⁻¹' (W ∩ O) ∩ κ₀.source ∈ 𝓝 u :=
    Filter.inter_mem ((κ₀.continuousAt hu_src).preimage_mem_nhds ((hW.inter hO).mem_nhds hWO))
      (κ₀.open_source.mem_nhds hu_src)
  obtain ⟨r', hr', hr'sub⟩ := Metric.mem_nhds_iff.mp hnb
  let r'' : ℝ := min r' r
  have hr'' : 0 < r'' := lt_min hr' hr
  have hballsub : ball u r'' ⊆ κ₀ ⁻¹' (W ∩ O) ∩ κ₀.source :=
    (ball_subset_ball (min_le_left _ _)).trans hr'sub
  let κ := κ₀.restrOpen (ball u r'') isOpen_ball
  have hκs : κ.source = κ₀.source ∩ ball u r'' := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hκapp : ∀ x, κ x = κ₀ x := fun x => rfl
  have hsrcQ : ∀ v : closedBall (0 : Plane) 1, v.val ∈ ball u r'' → v.val ∈ Q := by
    intro v hv
    refine ⟨v.2, ?_⟩
    exact mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (mem_ball.mp hv) (min_le_right _ _)))
  have htarget : ∀ y ∈ κ.target, y ∈ W ∩ O := by
    intro y hy
    have hs := κ.map_target hy
    have hy' : κ (κ.symm y) = y := κ.right_inv hy
    rw [hκs] at hs
    have h := (hballsub hs.2).1
    rw [← hy', hκapp]
    exact h
  refine ⟨κ, ?_, fun y hy => (htarget y hy).1, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hκs]
    exact ⟨hu_src, mem_ball_self hr''⟩
  · rw [hκs] at hv
    rw [hκapp]
    have hvQ := hsrcQ v hv.2
    rw [(hκ₀Q v.val hvQ).2]
  · have hO' := (htarget _ hv).2
    have hvO : v ∈ e ⁻¹' O := hO'
    rw [hOe] at hvO
    have hvQ : v.val ∈ Q := ⟨v.2, mem_closedBall.mpr (le_of_lt hvO)⟩
    obtain ⟨hvs, hκv⟩ := hκ₀Q v.val hvQ
    have hw := κ.map_target hv
    have hκw : κ (κ.symm (e v)) = e v := κ.right_inv hv
    rw [hκs] at hw ⊢
    have heq : κ₀ v.val = κ₀ (κ.symm (e v)) := by
      rw [hκv, ← hκapp (κ.symm (e v)), hκw]
    have hveq := κ₀.injOn hvs hw.1 heq
    rw [hveq]
    exact hw

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskLocalExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskShrink.lean ======
section


open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem conjugateMap_localExtension_apply
    {S : Type*} [TopologicalSpace S] {e : closedBall (0 : Plane) 1 → S}
    {κ : OpenPartialHomeomorph Plane S}
    (hκe : ∀ v : closedBall (0 : Plane) 1, v.val ∈ κ.source → κ v.val = e v)
    (hκc : ∀ v : closedBall (0 : Plane) 1, e v ∈ κ.target → v.val ∈ κ.source)
    (σ : Plane ≃ₜ Plane) {C : Set Plane} (hCs : C ⊆ κ.source) (hσ : EqOn σ id Cᶜ)
    (v : closedBall (0 : Plane) 1) (hv : σ v.val ∈ closedBall (0 : Plane) 1) :
    κ.symm.conjugateMap σ (e v) = e ⟨σ v.val, hv⟩ := by
  by_cases h : e v ∈ κ.target
  · have hvs := hκc v h
    have hsymm : κ.symm (e v) = v.val := by
      rw [← hκe v hvs, κ.left_inv hvs]
    have hσs : σ v.val ∈ κ.source := by
      by_contra hn
      have hnC : σ v.val ∉ C := fun hc => hn (hCs hc)
      have heq : σ (σ v.val) = σ v.val := hσ hnC
      rw [σ.injective heq] at hn
      exact hn hvs
    rw [κ.symm.conjugateMap_of_mem _ (by rwa [κ.symm_source]), hsymm]
    change κ (σ v.val) = _
    exact hκe ⟨σ v.val, hv⟩ hσs
  · have hvs : v.val ∉ κ.source := fun hs => h (by rw [← hκe v hs]; exact κ.map_source hs)
    have hσv : σ v.val = v.val := hσ (fun hc => hvs (hCs hc))
    rw [κ.symm.conjugateMap_of_notMem _ (by rwa [κ.symm_source])]
    congr 1
    exact Subtype.ext hσv.symm

theorem exists_isotopy_shrink_closedBall_embedding
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e)
    {W : Set S} (hW : IsOpen W) (hDW : range e ⊆ W) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ G : ℝ → S ≃ₜ S,
      Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧
      G 0 = Homeomorph.refl S ∧
      (∃ K : Set S, IsCompact K ∧ K ⊆ W ∧ ∀ t, EqOn (G t) id Kᶜ) ∧
      G 1 '' range e = e '' {v | ‖v.val‖ ≤ s} := by
  classical
  have hloc : ∀ u : {u : Plane // ‖u‖ = 1}, ∃ κ : OpenPartialHomeomorph Plane S,
      u.val ∈ κ.source ∧ κ.target ⊆ W ∧
      (∀ v : closedBall (0 : Plane) 1, v.val ∈ κ.source → κ v.val = e v) ∧
      ∀ v : closedBall (0 : Plane) 1, e v ∈ κ.target → v.val ∈ κ.source :=
    fun u => exists_localExtension_of_closedBall_embedding e he hinj hW hDW u.val u.2
  choose κ hκu hκW hκe hκc using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : Plane) 1)
    (fun u => (κ u).open_source) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, mem_sphere_zero_iff_norm.mp hx⟩, hκu _⟩)
  set ε : ℝ := min (δ / 4) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  set a : ℝ := 1 - ε with hadef
  set b : ℝ := 1 + ε with hbdef
  set c : ℝ := ε / 2 with hcdef
  have ha : 0 < a := by linarith
  have hc : 0 < c := by linarith
  let β : Plane → Plane → ℝ := fun u y => max 0 (min 1 (2 - 2 * dist y u / ε))
  have hβc : ∀ u, Continuous (β u) := fun u =>
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_const.mul (continuous_id.dist continuous_const)).div_const _)))
  have hβ01 : ∀ u y, 0 ≤ β u y ∧ β u y ≤ 1 := fun u y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hβone : ∀ u y, dist y u < ε / 2 → β u y = 1 := by
    intro u y h
    have h1 : 2 * dist y u / ε ≤ 1 := by
      rw [div_le_one₀ hε]
      linarith
    have h2 : 1 ≤ 2 - 2 * dist y u / ε := by linarith
    change max 0 (min 1 (2 - 2 * dist y u / ε)) = 1
    rw [min_eq_left h2, max_eq_right zero_le_one]
  have hβpos : ∀ u y, 0 < β u y → dist y u < ε := by
    intro u y h
    by_contra hn
    have hn' : ε ≤ dist y u := not_lt.mp hn
    have h1 : 2 ≤ 2 * dist y u / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h0 : β u y = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    linarith
  have hrange : ∀ m : ℝ, 0 ≤ m → m ≤ 1 → a < 1 - c * m ∧ 1 - c * m < b := by
    intro m h0 h1
    constructor <;> nlinarith
  have hdist : ∀ x : Plane, a < ‖x‖ → dist x (radialBandDirection a x) = |‖x‖ - 1| := by
    intro x hx
    have hxpos : 0 < ‖x‖ := ha.trans hx
    have hid : ‖x‖ - 1 = (1 - ‖x‖⁻¹) * ‖x‖ := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hxpos.ne']
    rw [radialBandDirection_of_lt hx, dist_eq_norm,
      show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, hid, abs_mul, abs_of_pos hxpos]
  have key : ∀ L : List Plane, (∀ u ∈ L, ‖u‖ = 1) →
      ∃ M : Plane → ℝ, Continuous M ∧ (∀ y, 0 ≤ M y ∧ M y ≤ 1) ∧
        (∀ u ∈ L, ∀ y, β u y ≤ M y) ∧ ∃ G : ℝ → S ≃ₜ S,
          Continuous (fun p : ℝ × S => G p.1 p.2) ∧
          Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧
          G 0 = Homeomorph.refl S ∧
          (∃ K : Set S, IsCompact K ∧ K ⊆ W ∧ ∀ t, EqOn (G t) id Kᶜ) ∧
          G 1 '' range e =
            e '' {v | ‖v.val‖ ≤ 1 - c * M (radialBandDirection a v.val)} := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun u hu => by simp at hu, fun _ => Homeomorph.refl S, continuous_snd, continuous_snd,
        rfl, ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩, ?_⟩
      ext y
      simp only [mem_range, mem_image, Set.mem_ofPred_eq, mul_zero, sub_zero]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, mem_closedBall_zero_iff.mp v.2, rfl⟩
      · rintro ⟨v, -, rfl⟩
        exact ⟨e v, ⟨v, rfl⟩, rfl⟩
    | cons u L ih =>
      intro hL
      have hu : ‖u‖ = 1 := hL u (by simp)
      obtain ⟨M', hM'c, hM'01, hM'β, G', hG'c, hG'ci, hG'0, ⟨K', hK'c, hK'W, hK'fix⟩,
        hG'img⟩ := ih (fun w hw => hL w (by simp [hw]))
      obtain ⟨w, hw⟩ := hleb u (mem_sphere_zero_iff_norm.mpr hu)
      let P : ℝ × Plane → ℝ := fun z => 1 - c * M' z.2
      let Q : ℝ × Plane → ℝ := fun z => 1 - c * max (M' z.2) (max 0 (min 1 z.1) * β u z.2)
      have hQm : ∀ z : ℝ × Plane, 0 ≤ max (M' z.2) (max 0 (min 1 z.1) * β u z.2) ∧
          max (M' z.2) (max 0 (min 1 z.1) * β u z.2) ≤ 1 := by
        intro z
        have h1 : 0 ≤ max 0 (min 1 z.1) := le_max_left _ _
        have h2 : max 0 (min 1 z.1) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        refine ⟨(hM'01 _).1.trans (le_max_left _ _), max_le (hM'01 _).2 ?_⟩
        nlinarith [hβ01 u z.2]
      have hP : ∀ z, a < P z ∧ P z < b := fun z => hrange _ (hM'01 _).1 (hM'01 _).2
      have hQ : ∀ z, a < Q z ∧ Q z < b := fun z => hrange _ (hQm z).1 (hQm z).2
      have hPc : Continuous P :=
        continuous_const.sub (continuous_const.mul (hM'c.comp continuous_snd))
      have hQc : Continuous Q :=
        continuous_const.sub (continuous_const.mul ((hM'c.comp continuous_snd).max
          ((continuous_const.max (continuous_const.min continuous_fst)).fun_mul
            ((hβc u).comp continuous_snd))))
      obtain ⟨σ, hσc, hσci, hσeq⟩ := exists_radialBandPush_family ha hPc hQc hP hQ
      set C : Set Plane := closedBall u (δ / 2) with hCdef
      have hCs : C ⊆ (κ w).source := (closedBall_subset_ball (by linarith)).trans hw
      have hCc : IsCompact C := isCompact_closedBall _ _
      have hfix : ∀ t, EqOn (σ t) id Cᶜ ∧ EqOn (σ t).symm id Cᶜ := by
        intro t
        have hpt : ∀ x : Plane, x ∉ C →
            radialBandPush a b (fun y => P (t, y)) (fun y => Q (t, y)) x = x ∧
            radialBandPush a b (fun y => Q (t, y)) (fun y => P (t, y)) x = x := by
          intro x hx
          rcases le_or_gt ‖x‖ a with hxa | hxa
          · exact ⟨radialBandPush_of_norm_le (fun y => (hP (t, y)).1) hxa,
              radialBandPush_of_norm_le (fun y => (hQ (t, y)).1) hxa⟩
          rcases le_or_gt b ‖x‖ with hxb | hxb
          · exact ⟨radialBandPush_of_le_norm (fun y => (hP (t, y)).2) hxb,
              radialBandPush_of_le_norm (fun y => (hQ (t, y)).2) hxb⟩
          have hβ0 : β u (radialBandDirection a x) = 0 := by
            by_contra hne
            have hlt := hβpos u _ (lt_of_le_of_ne (hβ01 u _).1 (Ne.symm hne))
            apply hx
            rw [mem_closedBall]
            have h1 := hdist x hxa
            have h2 : |‖x‖ - 1| < ε := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
            calc dist x u ≤ dist x (radialBandDirection a x) +
                  dist (radialBandDirection a x) u := dist_triangle _ _ _
              _ ≤ δ / 2 := by rw [h1]; linarith
          have hPQ : P (t, radialBandDirection a x) = Q (t, radialBandDirection a x) := by
            change 1 - c * M' (radialBandDirection a x) = 1 - c * max (M' (radialBandDirection a x))
              (max 0 (min 1 t) * β u (radialBandDirection a x))
            rw [hβ0, mul_zero, max_eq_left (hM'01 _).1]
          exact ⟨radialBandPush_of_eq hPQ, radialBandPush_of_eq hPQ.symm⟩
        exact ⟨fun x hx => by rw [(hσeq t x).1]; exact (hpt x hx).1,
          fun x hx => by rw [(hσeq t x).2]; exact (hpt x hx).2⟩
      obtain ⟨J, hJc, hJci, hJeq, hJfix⟩ := (κ w).symm.exists_conjugate_homeomorph_family σ
        hσc hσci hCc (by rw [OpenPartialHomeomorph.symm_target]; exact hCs) hfix
      let G : ℝ → S ≃ₜ S := fun t => (G' t).trans (J t)
      have hGc : Continuous (fun p : ℝ × S => G p.1 p.2) :=
        hJc.comp (continuous_fst.prodMk hG'c)
      have hGci : Continuous (fun p : ℝ × S => (G p.1).symm p.2) :=
        hG'ci.comp (continuous_fst.prodMk hJci)
      have hσ0 : ∀ x, σ 0 x = x := by
        intro x
        rw [(hσeq 0 x).1]
        apply radialBandPush_of_eq
        change 1 - c * M' _ = 1 - c * max (M' _) (max 0 (min 1 0) * β u _)
        rw [min_eq_right zero_le_one, max_self, zero_mul, max_eq_left (hM'01 _).1]
      have hG0 : G 0 = Homeomorph.refl S := by
        ext y
        change J 0 (G' 0 y) = y
        rw [hG'0, (hJeq 0 _).1]
        change (κ w).symm.conjugateMap (σ 0) y = y
        by_cases hy : y ∈ (κ w).symm.source
        · rw [(κ w).symm.conjugateMap_of_mem _ hy, hσ0]
          exact (κ w).symm.left_inv hy
        · exact (κ w).symm.conjugateMap_of_notMem _ hy
      have hKc : IsCompact (K' ∪ κ w '' C) :=
        hK'c.union (hCc.image_of_continuousOn ((κ w).continuousOn.mono hCs))
      have hKW : K' ∪ κ w '' C ⊆ W := union_subset hK'W (by
        rintro _ ⟨x, hx, rfl⟩
        exact hκW w ((κ w).map_source (hCs hx)))
      have hKfix : ∀ t, EqOn (G t) id (K' ∪ κ w '' C)ᶜ := by
        intro t y hy
        rw [mem_compl_iff, mem_union, not_or] at hy
        have hyC : y ∉ (κ w).symm.symm '' C := by
          rw [OpenPartialHomeomorph.symm_symm]
          exact hy.2
        change J t (G' t y) = y
        rw [hK'fix t hy.1]
        exact (hJfix t).1 hyC
      have hQ1 : ∀ y, Q (1, y) = 1 - c * max (M' y) (β u y) := by
        intro y
        change 1 - c * max (M' y) (max 0 (min 1 1) * β u y) = _
        rw [min_self, max_eq_right zero_le_one, one_mul]
      have hJ1 : ∀ v : closedBall (0 : Plane) 1, ∀ hv : σ 1 v.val ∈ closedBall (0 : Plane) 1,
          J 1 (e v) = e ⟨σ 1 v.val, hv⟩ := by
        intro v hv
        rw [(hJeq 1 _).1]
        exact conjugateMap_localExtension_apply (hκe w) (hκc w) (σ 1) hCs (hfix 1).1 v hv
      refine ⟨fun y => max (M' y) (β u y), hM'c.max (hβc u), fun y =>
        ⟨(hM'01 y).1.trans (le_max_left _ _), max_le (hM'01 y).2 (hβ01 u y).2⟩, ?_, G, hGc,
        hGci, hG0, ⟨_, hKc, hKW, hKfix⟩, ?_⟩
      · intro u' hu' y
        rcases List.mem_cons.mp hu' with rfl | hu'
        · exact le_max_right _ _
        · exact (hM'β u' hu' y).trans (le_max_left _ _)
      have himg : G 1 '' range e = J 1 '' (G' 1 '' range e) := by
        rw [← image_comp]
        rfl
      rw [himg, hG'img]
      ext y
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hle : Q (1, radialBandDirection a v.val) ≤ P (1, radialBandDirection a v.val) := by
          rw [hQ1]
          change _ ≤ 1 - c * M' _
          nlinarith [le_max_left (M' (radialBandDirection a v.val))
            (β u (radialBandDirection a v.val))]
        have hnorm : ‖σ 1 v.val‖ ≤ ‖v.val‖ := by
          rw [(hσeq 1 _).1]
          exact norm_radialBandPush_le_norm ha (fun y => hP (1, y)) (fun y => hQ (1, y)) hle
        have hv1 : σ 1 v.val ∈ closedBall (0 : Plane) 1 :=
          mem_closedBall_zero_iff.mpr (hnorm.trans (mem_closedBall_zero_iff.mp v.2))
        refine ⟨⟨σ 1 v.val, hv1⟩, ?_, (hJ1 v hv1).symm⟩
        change ‖σ 1 v.val‖ ≤ 1 - c * max (M' (radialBandDirection a (σ 1 v.val)))
          (β u (radialBandDirection a (σ 1 v.val)))
        rw [(hσeq 1 _).1, radialBandDirection_radialBandPush ha (fun y => hP (1, y))
          (fun y => hQ (1, y)), ← hQ1]
        exact norm_radialBandPush_le ha (fun y => hP (1, y)) (fun y => hQ (1, y)) hv
      · rintro ⟨v', hv', rfl⟩
        have hv'Q : ‖v'.val‖ ≤ Q (1, radialBandDirection a v'.val) :=
          le_of_le_of_eq hv' (hQ1 _).symm
        have hxn : ‖(σ 1).symm v'.val‖ ≤ 1 - c * M' (radialBandDirection a v'.val) := by
          rw [(hσeq 1 _).2]
          exact norm_radialBandPush_le ha (fun y => hQ (1, y)) (fun y => hP (1, y)) hv'Q
        have hxd : radialBandDirection a ((σ 1).symm v'.val) =
            radialBandDirection a v'.val := by
          rw [(hσeq 1 _).2]
          exact radialBandDirection_radialBandPush ha (fun y => hQ (1, y)) (fun y => hP (1, y)) _
        have hx1 : (σ 1).symm v'.val ∈ closedBall (0 : Plane) 1 :=
          mem_closedBall_zero_iff.mpr (hxn.trans (by
            nlinarith [hM'01 (radialBandDirection a v'.val)]))
        have hσx : σ 1 ((σ 1).symm v'.val) = v'.val := (σ 1).apply_symm_apply _
        refine ⟨e ⟨(σ 1).symm v'.val, hx1⟩, ⟨⟨(σ 1).symm v'.val, hx1⟩, ?_, rfl⟩, ?_⟩
        · change ‖(σ 1).symm v'.val‖ ≤ 1 - c * M' (radialBandDirection a ((σ 1).symm v'.val))
          rw [hxd]
          exact hxn
        · have hv1 : σ 1 ((σ 1).symm v'.val) ∈ closedBall (0 : Plane) 1 := by
            rw [hσx]
            exact v'.2
          rw [hJ1 ⟨(σ 1).symm v'.val, hx1⟩ hv1]
          congr 1
          exact Subtype.ext hσx
  obtain ⟨T, hTs, hTf, hTcov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : Plane) 1) (half_pos hε)
  obtain ⟨M, -, hM01, hMβ, G, hGc, hGci, hG0, hK, hGimg⟩ := key hTf.toFinset.toList (by
    intro u hu
    rw [Finset.mem_toList, Set.Finite.mem_toFinset] at hu
    exact mem_sphere_zero_iff_norm.mp (hTs hu))
  refine ⟨1 - c, by linarith, by linarith, G, hGc, hGci, hG0, hK, ?_⟩
  rw [hGimg]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    rcases le_or_gt ‖v.val‖ a with hva | hva
    · linarith
    · have hn1 : ‖radialBandDirection a v.val‖ = 1 := by
        rw [radialBandDirection_of_lt hva, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ha.trans hva).ne']
      obtain ⟨u, huT, hud⟩ := mem_iUnion₂.mp (hTcov (mem_sphere_zero_iff_norm.mpr hn1))
      have hM1 : M (radialBandDirection a v.val) = 1 := by
        refine le_antisymm (hM01 _).2 ?_
        calc (1 : ℝ) = β u (radialBandDirection a v.val) :=
              (hβone u _ (mem_ball.mp hud)).symm
          _ ≤ M (radialBandDirection a v.val) := hMβ u (by simpa using huT) _
      rw [hM1, mul_one] at hv
      exact hv
  · intro hv
    have := (hM01 (radialBandDirection a v.val)).2
    nlinarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceDiskShrink.lean ======
