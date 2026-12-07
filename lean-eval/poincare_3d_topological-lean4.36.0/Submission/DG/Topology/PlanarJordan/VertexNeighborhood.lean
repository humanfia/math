-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/MetricSpace/Diameter.lean, DifferentialGeometry/Topology/PlanarJordan/ArcNeighborhood.lean, DifferentialGeometry/Topology/PlanarJordan/ArcSubdivisionStraightening.lean, DifferentialGeometry/Topology/PlanarJordan/EndpointCollarChain.lean, DifferentialGeometry/Topology/PlanarJordan/EndpointAccess.lean, DifferentialGeometry/Topology/PlanarJordan/EndpointStraightening.lean, DifferentialGeometry/Topology/PlanarJordan/VertexStraightening.lean, DifferentialGeometry/Topology/PlanarJordan/VertexNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic
import Submission.DG.External.Schoenflies.MatchedArc
import Submission.DG.Topology.PlanarJordan.LocalArcStraightening
import Submission.DG.Topology.PlanarJordan.ArcFamilyStraightening
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Topology.PlanarJordan.ArcCollar
import Submission.DG.Topology.PlanarJordan.ArcChainLimit
import Submission.DG.Topology.Homeomorph.UniformGluing
import Submission.DG.Topology.PlanarJordan.Transport

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/MetricSpace/Diameter.lean ======
section


open Set Filter Topology

namespace Metric

theorem tendsto_diam_smallSets {X : Type*} [PseudoMetricSpace X] (x : X) :
    Tendsto diam (𝓝 x).smallSets (𝓝 (0 : ℝ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine eventually_smallSets.mpr ⟨closedBall x (ε / 4), closedBall_mem_nhds _ (by positivity), ?_⟩
  intro s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  exact (diam_le_of_subset_closedBall (by positivity) hs).trans_lt (by linarith)

end Metric

theorem ContinuousWithinAt.tendsto_diam_image_Icc
    {α X ι : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [PseudoMetricSpace X] {f : α → X} {K : Set α} {x : α}
    (hf : ContinuousWithinAt f K x) {l : Filter ι} {u v : ι → α}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x))
    (hK : ∀ᶠ i in l, Icc (u i) (v i) ⊆ K) :
    Tendsto (fun i => Metric.diam (f '' Icc (u i) (v i))) l (𝓝 0) := by
  have hsmall : Tendsto (fun i => Icc (u i) (v i)) l (𝓝[K] x).smallSets := by
    rw [nhdsWithin, smallSets_inf, smallSets_principal]
    exact tendsto_inf.mpr ⟨hu.Icc hv, tendsto_principal.mpr hK⟩
  exact (Metric.tendsto_diam_smallSets (f x)).comp (hf.image_smallSets.comp hsmall)
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/Diameter.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcNeighborhood.lean ======
section


open Set Topology

namespace Schoenflies

theorem IsArcBetween.mem_nhdsWithin_of_subarc {A B : Set Plane} {p q r : Plane}
    (hA : IsArcBetween A p q) (hB : IsArcBetween B p r) (hBA : B ⊆ A) :
    B ∈ 𝓝[A] p := by
  obtain ⟨f, hfc, hfi, hfA, hf0, _⟩ := hA
  obtain ⟨t, ht, hft⟩ := hfA.symm ▸ hBA hB.right_mem
  have hpr : p ≠ r := by
    obtain ⟨g, _, hgi, _, hg0, hg1⟩ := hB
    exact fun h => zero_ne_one (hgi zero_mem_I one_mem_I (hg0.trans (h.trans hg1.symm)))
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (fun heq => hpr (hf0.symm.trans (heq ▸ hft)))
  have hsub : f '' Icc 0 t ⊆ A := by
    rw [← hfA]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have harc : IsArcBetween (f '' Icc 0 t) p r := by
    simpa only [uIcc_of_le htpos.le, hf0, hft] using
      isArcBetween_subarc_of_injOn_I hfc hfi zero_mem_I ht htpos.ne
  have heq := hB.eq_of_subset_arc harc ⟨f, hfc, hfi, hfA, hf0, rfl⟩ hBA hsub
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_subset_image hfc hfi
    (U := Iio t) isOpen_Iio ⟨0, ⟨htpos, zero_mem_I⟩, hf0⟩
  apply Filter.mem_of_superset (inter_mem_nhdsWithin A (Metric.ball_mem_nhds p hε))
  intro x hx
  rw [heq]
  obtain ⟨s, hs, rfl⟩ := hball ⟨hx.2, hfA.symm ▸ hx.1⟩
  exact mem_image_of_mem f ⟨hs.2.1, hs.1.le⟩

theorem exists_polygonal_subarcs_of_polygonal_subsets
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {P Q : Set Plane} {p q : Plane}
    (hpArc : IsArcBetween P (f 0) p) (hqArc : IsArcBetween Q (f 1) q)
    (hpPoly : IsPolygonal P) (hqPoly : IsPolygonal Q)
    (hpSub : P ⊆ f '' unitInterval) (hqSub : Q ⊆ f '' unitInterval) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      IsPolygonal (f '' Icc 0 a) ∧ IsPolygonal (f '' Icc b 1) := by
  have hp : f 0 ≠ p := by
    obtain ⟨g, _, hgi, _, hg0, hg1⟩ := hpArc
    exact fun heq => zero_ne_one (hgi zero_mem_I one_mem_I (hg0.trans (heq.trans hg1.symm)))
  have hq : f 1 ≠ q := by
    obtain ⟨g, _, hgi, _, hg0, hg1⟩ := hqArc
    exact fun heq => zero_ne_one (hgi zero_mem_I one_mem_I (hg0.trans (heq.trans hg1.symm)))
  have hA : IsArcBetween (f '' unitInterval) (f 0) (f 1) := ⟨f, hf, hi, rfl, rfl, rfl⟩
  obtain ⟨u, hu, hfu⟩ := hpSub hpArc.right_mem
  obtain ⟨v, hv, hfv⟩ := hqSub hqArc.right_mem
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h => hp (h ▸ hfu)
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun h => hq (h ▸ hfv)
  have hL : f '' Icc 0 u = P := by
    have hLA : IsArcBetween (f '' Icc 0 u) (f 0) p := by
      simpa only [uIcc_of_le hu.1, hfu] using
        isArcBetween_subarc_of_injOn_I hf hi zero_mem_I hu hu0.ne
    exact hLA.eq_of_subset_arc hpArc hA
      (image_mono (Icc_subset_Icc_right hu.2)) hpSub
  have hR : f '' Icc v 1 = Q := by
    have hRA : IsArcBetween (f '' Icc v 1) q (f 1) := by
      simpa only [uIcc_of_le hv.2, hfv] using
        isArcBetween_subarc_of_injOn_I hf hi hv one_mem_I hv1.ne
    exact hRA.reverse.eq_of_subset_arc hqArc hA
      (image_mono (Icc_subset_Icc_left hv.1)) hqSub
  let a := u / 3
  let b := (v + 2) / 3
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hab : a < b := by dsimp [a, b]; linarith [hu.2, hv.1]
  have haI : a ∈ unitInterval := ⟨ha.le, hab.le.trans hb.le⟩
  have hbI : b ∈ unitInterval := ⟨ha.le.trans hab.le, hb.le⟩
  have hau : a ≤ u := by dsimp [a]; linarith
  have hvb : v ≤ b := by dsimp [b]; linarith [hv.2]
  have hla : IsArcBetween (f '' Icc 0 a) (f 0) (f a) := by
    simpa only [uIcc_of_le ha.le] using
      isArcBetween_subarc_of_injOn_I hf hi zero_mem_I haI ha.ne
  have hrb : IsArcBetween (f '' Icc b 1) (f b) (f 1) := by
    simpa only [uIcc_of_le hb.le] using
      isArcBetween_subarc_of_injOn_I hf hi hbI one_mem_I hb.ne
  refine ⟨a, b, ha, hab, hb, ?_, ?_⟩
  · exact hla.isPolygonal_of_subset_arc hpArc hpPoly
      ((image_mono (Icc_subset_Icc_right hau)).trans hL.subset)
  · exact hrb.isPolygonal_of_subset_arc hqArc hqPoly
      ((image_mono (Icc_subset_Icc_left hvb)).trans hR.subset)

theorem exists_polygonal_subarcs_of_segment_subsets
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {p q : Plane} (hp : f 0 ≠ p) (hq : f 1 ≠ q)
    (hl : segment ℝ (f 0) p ⊆ f '' unitInterval)
    (hr : segment ℝ (f 1) q ⊆ f '' unitInterval) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      IsPolygonal (f '' Icc 0 a) ∧ IsPolygonal (f '' Icc b 1) :=
  exists_polygonal_subarcs_of_polygonal_subsets hf hi
    (isArcBetween_segment hp) (isArcBetween_segment hq)
    (isPolygonal_segment _ _) (isPolygonal_segment _ _) hl hr

end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/ArcSubdivisionStraightening.lean ======
section


open Set Filter Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

private theorem exists_polygonal_subarcs_subarc
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {l r a b : ℝ} (hl : l ∈ unitInterval) (hr : r ∈ unitInterval) (hlr : l < r)
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (har : a < r) (hlb : l < b)
    (hleft : IsPolygonal (f '' Icc l b)) (hright : IsPolygonal (f '' Icc a r)) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      IsPolygonal (subarc f l r '' Icc 0 u) ∧
      IsPolygonal (subarc f l r '' Icc v 1) := by
  let p := min b ((l + r) / 2)
  let q := max a ((l + r) / 2)
  have hlp : l < p := lt_min hlb (by linarith)
  have hpr : p < r := (min_le_right _ _).trans_lt (by linarith)
  have hlq : l < q := lt_of_lt_of_le (by linarith : l < (l + r) / 2) (le_max_right _ _)
  have hqr : q < r := max_lt har (by linarith)
  have hpI : p ∈ unitInterval := ⟨hl.1.trans hlp.le, hpr.le.trans hr.2⟩
  have hqI : q ∈ unitInterval := ⟨hl.1.trans hlq.le, hqr.le.trans hr.2⟩
  have hP : IsArcBetween (f '' Icc l p) (f l) (f p) := by
    simpa only [uIcc_of_le hlp.le] using
      isArcBetween_subarc_of_injOn_I hf hi hl hpI hlp.ne
  have hQ : IsArcBetween (f '' Icc q r) (f q) (f r) := by
    simpa only [uIcc_of_le hqr.le] using
      isArcBetween_subarc_of_injOn_I hf hi hqI hr hqr.ne
  have hL : IsArcBetween (f '' Icc l b) (f l) (f b) := by
    simpa only [uIcc_of_le hlb.le] using
      isArcBetween_subarc_of_injOn_I hf hi hl hb hlb.ne
  have hR : IsArcBetween (f '' Icc a r) (f a) (f r) := by
    simpa only [uIcc_of_le har.le] using
      isArcBetween_subarc_of_injOn_I hf hi ha hr har.ne
  apply exists_polygonal_subarcs_of_polygonal_subsets (continuousOn_subarc hf hl hr)
    (injOn_subarc (hi.mono (uIcc_subset_I hl hr)) hlr.ne)
    (by simpa only [subarc_zero] using hP) (by simpa only [subarc_one] using hQ.reverse)
    (hP.isPolygonal_of_subset_arc hL hleft (image_mono (Icc_subset_Icc_right (min_le_left _ _))))
    (hQ.isPolygonal_of_subset_arc hR hright (image_mono (Icc_subset_Icc_left (le_max_left _ _))))
  · rw [subarc_image, uIcc_of_le hlr.le]
    exact image_mono (Icc_subset_Icc_right hpr.le)
  · rw [subarc_image, uIcc_of_le hlr.le]
    exact image_mono (Icc_subset_Icc_left hlq.le)

theorem exists_homeomorph_polygonal_intervals_of_strictAnti
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) (hanti : StrictAnti t)
    (htlim : Tendsto t atTop (𝓝 0)) {U : Set Plane} (hU : IsOpen U)
    (hAU : f '' unitInterval ⊆ U) :
    ∃ e : Plane ≃ₜ Plane,
      (∀ n, IsPolygonal (e '' (f '' Icc (t (n + 1)) (t n))) ∧ e (f (t n)) = f (t n)) ∧
      e (f 0) = f 0 ∧ e (f 1) = f 1 ∧ EqOn e id Uᶜ := by
  have htI (n : ℕ) : t n ∈ unitInterval := ⟨(ht n).1.le, (ht n).2.le⟩
  have hstep (n : ℕ) : t (n + 1) < t n := hanti (Nat.lt_succ_self n)
  obtain ⟨a, b, e₀, hdata, he₀0, he₀1, he₀fix⟩ :=
    exists_homeomorph_polygonal_subarcs_of_strictAnti hf hi ht hanti
      (N := fun _ => U) (fun n => hU.mem_nhds (hAU (mem_image_of_mem f (htI n))))
  have he₀outside : EqOn e₀ id Uᶜ := by simpa only [iUnion_const] using he₀fix
  let F := e₀ ∘ f
  have hF : ContinuousOn F unitInterval := e₀.continuous.comp_continuousOn hf
  have hFi : InjOn F unitInterval := fun x hx y hy hxy => hi hx hy (e₀.injective hxy)
  have hFU : F '' unitInterval ⊆ U := by
    rintro x ⟨v, hv, rfl⟩
    by_contra hx
    have hfix : e₀ (f v) = f v := e₀.injective (he₀outside hx)
    apply hx
    change e₀ (f v) ∈ U
    rw [hfix]
    exact hAU (mem_image_of_mem f hv)
  have hends (n : ℕ) : ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      IsPolygonal (subarc F (t (n + 1)) (t n) '' Icc 0 u) ∧
      IsPolygonal (subarc F (t (n + 1)) (t n) '' Icc v 1) := by
    obtain ⟨han, hatn, _, _, hpln, _, _⟩ := hdata n
    obtain ⟨_, _, htbn, hbn, _, hprn, _⟩ := hdata (n + 1)
    apply exists_polygonal_subarcs_subarc hF hFi (htI (n + 1)) (htI n) (hstep n)
      ⟨han.le, hatn.le.trans (htI n).2⟩ ⟨(htI (n + 1)).1.trans htbn.le, hbn.le⟩ hatn htbn
    · simpa only [F, image_image, Function.comp_def] using hprn
    · simpa only [F, image_image, Function.comp_def] using hpln
  choose u v hu huv hv hleft hright using hends
  let A (n : ℕ) := subarc F (t (n + 1)) (t n)
  have hAc (n : ℕ) : ContinuousOn (A n) unitInterval :=
    continuousOn_subarc hF (htI (n + 1)) (htI n)
  have hAi (n : ℕ) : InjOn (A n) unitInterval :=
    injOn_subarc (hFi.mono (uIcc_subset_I (htI (n + 1)) (htI n))) (hstep n).ne
  have htail (n : ℕ) : Icc 0 (t n) ⊆ unitInterval := Icc_subset_Icc_right (htI n).2
  let R (n : ℕ) := Metric.diam (F '' Icc 0 (t n)) + (1 / 2 : ℝ) ^ n
  have hR (n : ℕ) : 0 < R n := add_pos_of_nonneg_of_pos Metric.diam_nonneg (pow_pos (by norm_num) n)
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have hd := (hF 0 zero_mem_I).tendsto_diam_image_Icc tendsto_const_nhds htlim
      (Eventually.of_forall htail)
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [R, zero_add] using hd.add hp
  have htailBall (n : ℕ) : F '' Icc 0 (t n) ⊆ Metric.ball (F 0) (R n) := by
    intro x hx
    have hbound := (isCompact_Icc.image_of_continuousOn (hF.mono (htail n))).isBounded
    have hdist := Metric.dist_le_diam_of_mem hbound hx
      (mem_image_of_mem F (show 0 ∈ Icc 0 (t n) from ⟨le_rfl, (ht n).1.le⟩))
    exact hdist.trans_lt (lt_add_of_pos_right _ (pow_pos (by norm_num) n))
  obtain ⟨g, hg, hgf⟩ := isCompact_I.exists_continuous_leftInvOn hF hFi
  let V (n : ℕ) := g ⁻¹' Ioo (t (n + 1)) (t n) ∩ (U ∩ Metric.ball (F 0) (R n))
  have hVopen (n : ℕ) : IsOpen (V n) :=
    (isOpen_Ioo.preimage hg).inter (hU.inter Metric.isOpen_ball)
  have hVcore (n : ℕ) : A n '' Icc (u n) (v n) ⊆ V n := by
    rintro x ⟨s, hs, rfl⟩
    have hs0 : 0 < s := (hu n).trans_le hs.1
    have hs1 : s < 1 := hs.2.trans_lt (hv n)
    have hsI : s ∈ unitInterval := ⟨hs0.le, hs1.le⟩
    have hpI : reparam (t (n + 1)) (t n) s ∈ unitInterval :=
      uIcc_subset_I (htI (n + 1)) (htI n) (mapsTo_reparam hsI)
    have hparam : reparam (t (n + 1)) (t n) s ∈ Ioo (t (n + 1)) (t n) := by
      dsimp [reparam]
      constructor <;> nlinarith [hstep n]
    change g (F (reparam (t (n + 1)) (t n) s)) ∈ Ioo (t (n + 1)) (t n) ∧
      F (reparam (t (n + 1)) (t n) s) ∈ U ∩ Metric.ball (F 0) (R n)
    refine ⟨by rwa [hgf hpI], hFU (mem_image_of_mem F hpI), htailBall n ?_⟩
    exact mem_image_of_mem F ⟨hpI.1, hparam.2.le⟩
  have hVdis : Pairwise fun n m => Disjoint (V n) (V m) := by
    intro n m hnm
    refine disjoint_left.mpr fun x hx hy => ?_
    have hn : g x ∈ Ioo (t (n + 1)) (t n) := hx.1
    have hm : g x ∈ Ioo (t (m + 1)) (t m) := hy.1
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have hle := hanti.antitone (Nat.succ_le_of_lt hlt)
      linarith [hn.1, hm.2]
    · have hle := hanti.antitone (Nat.succ_le_of_lt hgt)
      linarith [hm.1, hn.2]
  have hVavoid (n m : ℕ) (hnm : n ≠ m) : Disjoint (V n) (A m '' unitInterval) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rw [show A m = subarc F (t (m + 1)) (t m) from rfl,
      subarc_image, uIcc_of_le (hstep m).le] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hsI : s ∈ unitInterval := ⟨(htI (m + 1)).1.trans hs.1, hs.2.trans (htI m).2⟩
    have hn : s ∈ Ioo (t (n + 1)) (t n) := by simpa only [mem_preimage, hgf hsI] using hx.1
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have hle := hanti.antitone (Nat.succ_le_of_lt hlt)
      linarith [hn.1, hs.2]
    · have hle := hanti.antitone (Nat.succ_le_of_lt hgt)
      linarith [hn.2, hs.1]
  have hVball (n : ℕ) : V n ⊆ Metric.closedBall (F 0) (R n) :=
    fun _ hx => Metric.ball_subset_closedBall hx.2.2
  have hVbounded (n : ℕ) : Bornology.IsBounded (V n) :=
    Metric.isBounded_closedBall.subset (hVball n)
  have hVlim : Tendsto (fun n => Metric.diam (V n)) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hRlim.const_mul 2) (fun _ => Metric.diam_nonneg)
      (fun n => Metric.diam_le_of_subset_closedBall (hR n).le (hVball n))
  obtain ⟨D, e₁, hD, _, _, hepoly, hefix, _⟩ :=
    exists_homeomorph_polygonal_arc_family_of_disjoint_neighborhoods hAc hAi hu huv hv hleft hright
      (fun n => (hVopen n).mem_nhdsSet.mpr (hVcore n)) hVdis hVavoid hVbounded hVlim
  have he₁outside : EqOn e₁ id Uᶜ := by
    intro x hx
    apply hefix
    intro hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    exact hx ((hD n).2.2.1 (interior_subset hn)).2.1
  have he₁param (s : ℝ) (hs : s ∈ unitInterval)
      (hsV : ∀ n, s ∉ Ioo (t (n + 1)) (t n)) : e₁ (F s) = F s := by
    apply hefix
    intro hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    have hx := (hD n).2.2.1 (interior_subset hn)
    exact hsV n (by simpa only [mem_preimage, hgf hs] using hx.1)
  refine ⟨e₀.trans e₁, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · have hp : IsPolygonal (e₁ '' (F '' Icc (t (n + 1)) (t n))) := by
        simpa only [A, subarc_image, uIcc_of_le (hstep n).le] using hepoly n
      simpa only [F, image_image, Function.comp_def, Homeomorph.trans_apply] using hp
    · change e₁ (F (t n)) = f (t n)
      refine (he₁param (t n) (htI n) ?_).trans (hdata n).2.2.2.2.2.2
      intro m hm
      by_cases hnm : n ≤ m
      · have hle := hanti.antitone hnm
        linarith [hm.2]
      · have hle := hanti.antitone (Nat.succ_le_of_lt (not_le.mp hnm))
        linarith [hm.1]
  · change e₁ (F 0) = f 0
    refine (he₁param 0 zero_mem_I ?_).trans he₀0
    intro n hn
    exact (ht n.succ).1.not_gt hn.1
  · change e₁ (F 1) = f 1
    refine (he₁param 1 one_mem_I ?_).trans he₀1
    intro n hn
    exact (ht n).2.not_gt hn.2
  · intro x hx
    change e₁ (e₀ x) = x
    rw [he₀outside hx]
    exact he₁outside hx
private theorem isPolygonal_subarc_of_polygonal_intervals
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioo (0 : ℝ) 1) (hanti : StrictAnti t)
    (htlim : Tendsto t atTop (𝓝 0))
    (hpoly : ∀ n, IsPolygonal (f '' Icc (t (n + 1)) (t n)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ t 0) :
    IsPolygonal (f '' Icc a b) := by
  have htI (n : ℕ) : t n ∈ unitInterval := ⟨(ht n).1.le, (ht n).2.le⟩
  have hfinite (n : ℕ) : IsPolygonal (f '' Icc (t (n + 1)) (t 0)) := by
    induction n with
    | zero => exact hpoly 0
    | succ n hn =>
      have hlt := hanti (Nat.lt_succ_self (n + 1))
      have hle := hanti.antitone (Nat.zero_le (n + 1))
      rw [← Icc_union_Icc_eq_Icc hlt.le hle, image_union]
      exact (hpoly (n + 1)).union hn ⟨f (t (n + 1)),
        mem_image_of_mem f ⟨hlt.le, le_rfl⟩, mem_image_of_mem f ⟨le_rfl, hle⟩⟩
  obtain ⟨n, hn⟩ := (htlim.eventually (Iio_mem_nhds ha)).exists
  have hna : t (n + 1) < a := (hanti (Nat.lt_succ_self n)).trans hn
  have haI : a ∈ unitInterval := ⟨ha.le, hab.le.trans (hb.trans (htI 0).2)⟩
  have hbI : b ∈ unitInterval := ⟨ha.le.trans hab.le, hb.trans (htI 0).2⟩
  have hsmall : IsArcBetween (f '' Icc a b) (f a) (f b) := by
    simpa only [uIcc_of_le hab.le] using isArcBetween_subarc_of_injOn_I hf hi haI hbI hab.ne
  have hlt := hanti (Nat.succ_pos n)
  have hbig : IsArcBetween (f '' Icc (t (n + 1)) (t 0)) (f (t (n + 1))) (f (t 0)) := by
    simpa only [uIcc_of_le hlt.le] using
      isArcBetween_subarc_of_injOn_I hf hi (htI (n + 1)) (htI 0) hlt.ne
  exact hsmall.isPolygonal_of_subset_arc hbig (hfinite n) (image_mono (Icc_subset_Icc hna.le hb))

theorem exists_homeomorph_polygonal_subarcs_away_from_endpoint
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {U : Set Plane} (hU : IsOpen U)
    (hAU : f '' unitInterval ⊆ U) :
    ∃ e : Plane ≃ₜ Plane,
      (∀ a b : ℝ, 0 < a → a < b → b ≤ r → IsPolygonal (e '' (f '' Icc a b))) ∧
      e (f 0) = f 0 ∧ e (f 1) = f 1 ∧ e (f r) = f r ∧ EqOn e id Uᶜ := by
  let t (n : ℕ) := r * (1 / 2 : ℝ) ^ n
  have hpos (n : ℕ) : 0 < t n := mul_pos hr.1 (pow_pos (by norm_num) n)
  have ht (n : ℕ) : t n ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hpos n, ?_⟩
    calc
      t n ≤ r * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hr.1.le
      _ = r := mul_one _
      _ < 1 := hr.2
  have hanti : StrictAnti t := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hp := hpos n
    dsimp [t] at hp ⊢
    rw [pow_succ]
    nlinarith
  have htlim : Tendsto t atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [t, mul_zero] using hp.const_mul r
  obtain ⟨e, he, he0, he1, hefix⟩ :=
    exists_homeomorph_polygonal_intervals_of_strictAnti hf hi ht hanti htlim hU hAU
  refine ⟨e, ?_, he0, he1, ?_, hefix⟩
  · intro a b ha hab hb
    have hpoly (n : ℕ) : IsPolygonal ((e ∘ f) '' Icc (t (n + 1)) (t n)) := by
      simpa only [image_image, Function.comp_def] using (he n).1
    have hresult := isPolygonal_subarc_of_polygonal_intervals (e.continuous.comp_continuousOn hf)
      (fun x hx y hy hxy => hi hx hy (e.injective hxy)) ht hanti htlim hpoly ha hab
      (by simpa only [t, pow_zero, mul_one] using hb)
    simpa only [image_image, Function.comp_def] using hresult
  · simpa only [t, pow_zero, mul_one] using (he 0).2
end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/ArcSubdivisionStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/EndpointCollarChain.lean ======
section


open Set Filter Topology

namespace Schoenflies

theorem exists_shrinking_open_chain_compl_of_polygonal_subarcs
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hpoly : ∀ a b : ℝ, 0 < a → a < b → b ≤ r → IsPolygonal (f '' Icc a b))
    {U : Set Plane} (hU : U ∈ 𝓝 (f 0)) :
    ∃ O : ℕ → Set Plane,
      (∀ n, IsOpen (O n) ∧ IsConnected (O n) ∧ O n ⊆ U \ f '' unitInterval) ∧
      (∀ n, (O n ∩ O (n + 1)).Nonempty) ∧
      (∀ n m, n + 1 < m → Disjoint (O n) (O m)) ∧
      Tendsto O atTop (𝓝 (f 0)).smallSets := by
  obtain ⟨W, hWU, hW, h0W⟩ := mem_nhds_iff.mp hU
  have hpre : f ⁻¹' W ∈ 𝓝[unitInterval] (0 : ℝ) := (hf 0 zero_mem_I) (hW.mem_nhds h0W)
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  let c := min (r / 2) (δ / 2)
  have hc : 0 < c := lt_min (half_pos hr) (half_pos hδ)
  have hcr : c < r := (min_le_left _ _).trans_lt (by linarith)
  have hcδ : c < δ := (min_le_right _ _).trans_lt (by linarith)
  have hc1 : c < 1 := hcr.trans_le hr1
  have hprefixW : f '' Icc 0 c ⊆ W := by
    rintro x ⟨s, hs, rfl⟩
    apply hδW
    refine ⟨?_, hs.1, hs.2.trans hc1.le⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] using hs.2.trans_lt hcδ
  let s (n : ℕ) := c * (1 / 2 : ℝ) ^ n
  have hspos (n : ℕ) : 0 < s n := mul_pos hc (pow_pos (by norm_num) n)
  have hsc (n : ℕ) : s n ≤ c := by
    calc
      s n ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hc.le
      _ = c := mul_one _
  have hsI (n : ℕ) : s n ∈ unitInterval := ⟨(hspos n).le, (hsc n).trans hc1.le⟩
  have hsanti : StrictAnti s := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hp := hspos n
    dsimp [s] at hp ⊢
    rw [pow_succ]
    nlinarith
  have hslim : Tendsto s atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [s, mul_zero] using hp.const_mul c
  let m (n : ℕ) := (s n + s (n + 1)) / 2
  have hm (n : ℕ) : s (n + 1) < m n ∧ m n < s n := by
    have hlt : s (n + 1) < s n := hsanti (Nat.lt_succ_self n)
    dsimp [m]
    constructor <;> linarith
  have hmI (n : ℕ) : m n ∈ unitInterval :=
    ⟨(hspos (n + 1)).le.trans (hm n).1.le, (hm n).2.le.trans (hsI n).2⟩
  have hmstep (n : ℕ) : m (n + 1) < m n := (hm (n + 1)).2.trans (hm n).1
  let K (n : ℕ) := f '' Icc (m (n + 1)) (m n)
  have hKarc (n : ℕ) : IsArcBetween (K n) (f (m (n + 1))) (f (m n)) := by
    simpa only [K, uIcc_of_le (hmstep n).le] using
      isArcBetween_subarc_of_injOn_I hf hi (hmI (n + 1)) (hmI n) (hmstep n).ne
  let R (n : ℕ) := Metric.diam (f '' Icc 0 (s n)) + (1 / 2 : ℝ) ^ n
  have htail (n : ℕ) : Icc 0 (s n) ⊆ unitInterval := Icc_subset_Icc_right (hsI n).2
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have hd := (hf 0 zero_mem_I).tendsto_diam_image_Icc tendsto_const_nhds hslim
      (Eventually.of_forall htail)
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [R, zero_add] using hd.add hp
  have htailBall (n : ℕ) : f '' Icc 0 (s n) ⊆ Metric.ball (f 0) (R n) := by
    intro x hx
    have hbound := (isCompact_Icc.image_of_continuousOn (hf.mono (htail n))).isBounded
    have hdist := Metric.dist_le_diam_of_mem hbound hx
      (mem_image_of_mem f (show 0 ∈ Icc 0 (s n) from ⟨le_rfl, (hspos n).le⟩))
    exact hdist.trans_lt (lt_add_of_pos_right _ (pow_pos (by norm_num) n))
  obtain ⟨g, hg, hgf⟩ := isCompact_I.exists_continuous_leftInvOn hf hi
  let N (n : ℕ) := g ⁻¹' Ioo (s (n + 2)) (s n) ∩ (W ∩ Metric.ball (f 0) (R n))
  have hNopen (n : ℕ) : IsOpen (N n) :=
    (isOpen_Ioo.preimage hg).inter (hW.inter Metric.isOpen_ball)
  have hNP (n : ℕ) : f '' Ioo (s (n + 2)) (s n) ⊆ N n := by
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(hspos (n + 2)).le.trans ht.1.le, ht.2.le.trans (hsI n).2⟩
    refine ⟨?_, hprefixW (mem_image_of_mem f ⟨htI.1, ht.2.le.trans (hsc n)⟩),
      htailBall n (mem_image_of_mem f ⟨htI.1, ht.2.le⟩)⟩
    change g (f t) ∈ Ioo (s (n + 2)) (s n)
    rwa [hgf htI]
  have hne (n : ℕ) : s (n + 2) < s n := hsanti (by omega)
  choose V hV hVN hPV _ hcollar using fun n =>
    exists_hasArcCollars_of_polygonal_subarc hf hi (hsI (n + 2)) (hsI n) (hne n)
      (hpoly _ _ (hspos (n + 2)) (hne n) ((hsc n).trans hcr.le)) (hNopen n) (hNP n)
  have hKP (n : ℕ) : K n ⊆ f '' Ioo (s (n + 2)) (s n) := by
    apply image_mono
    intro t ht
    exact ⟨(hm (n + 1)).1.trans_le ht.1, ht.2.trans_lt (hm n).2⟩
  have hKsub (n : ℕ) : K n ⊆ V n ∩ f '' unitInterval := fun x hx =>
    ⟨hPV n (hKP n hx),
      image_mono (Icc_subset_Icc (hmI (n + 1)).1 (hmI n).2) hx⟩
  have hKnt (n : ℕ) : (K n).Nontrivial :=
    ⟨f (m (n + 1)), (hKarc n).left_mem, f (m n), (hKarc n).right_mem,
      fun heq => (hmstep n).ne (hi (hmI (n + 1)) (hmI n) heq)⟩
  let C (n : ℕ) := Classical.choice (hcollar n (K n) (hKsub n) (hKarc n).isArc.isCompact
    (hKarc n).isArc.isConnected.isPreconnected (hKnt n))
  have hKmeet (n : ℕ) : (K n ∩ K (n + 1)).Nonempty :=
    ⟨f (m (n + 1)), (hKarc n).left_mem, (hKarc (n + 1)).right_mem⟩
  have hAclosed : IsClosed (f '' unitInterval) := (isCompact_I.image_of_continuousOn hf).isClosed
  obtain ⟨O, hO, hOmeet⟩ := ArcCollar.exists_isOpen_connected_chain hAclosed hV C hKmeet
  have hON (n : ℕ) : O n ⊆ N n := fun _ hx => hVN n ((hO n).2.2.1 hx).1
  refine ⟨O, ?_, hOmeet, ?_, ?_⟩
  · intro n
    exact ⟨(hO n).1, (hO n).2.1, fun x hx => ⟨hWU (hON n hx).2.1, ((hO n).2.2.1 hx).2⟩⟩
  · intro n k hnk
    refine disjoint_left.mpr fun x hx hy => ?_
    have hn : g x ∈ Ioo (s (n + 2)) (s n) := (hON n hx).1
    have hk : g x ∈ Ioo (s (k + 2)) (s k) := (hON k hy).1
    have hle := hsanti.antitone (show n + 2 ≤ k by omega)
    linarith [hn.1, hk.2]
  · exact ((tendsto_closedBall_smallSets (f 0)).comp hRlim).smallSets_mono
      (Eventually.of_forall fun n x hx => Metric.ball_subset_closedBall (hON n hx).2.2)

open DifferentialGeometry.Topology.PlanarJordan
  (exists_homeomorph_polygonal_subarcs_away_from_endpoint) in
theorem exists_shrinking_open_chain_compl_arc
    {f : ℝ → Plane} (hf : ContinuousOn f unitInterval) (hi : InjOn f unitInterval)
    {U : Set Plane} (hU : U ∈ 𝓝 (f 0)) :
    ∃ O : ℕ → Set Plane,
      (∀ n, IsOpen (O n) ∧ IsConnected (O n) ∧ O n ⊆ U \ f '' unitInterval) ∧
      (∀ n, (O n ∩ O (n + 1)).Nonempty) ∧
      (∀ n m, n + 1 < m → Disjoint (O n) (O m)) ∧
      Tendsto O atTop (𝓝 (f 0)).smallSets := by
  obtain ⟨e, hpoly, _, _, _, _⟩ :=
    exists_homeomorph_polygonal_subarcs_away_from_endpoint
      hf hi (r := 1 / 2) (by norm_num) isOpen_univ (subset_univ _)
  let F := e ∘ f
  have hF : ContinuousOn F unitInterval := e.continuous.comp_continuousOn hf
  have hFi : InjOn F unitInterval := fun x hx y hy hxy => hi hx hy (e.injective hxy)
  have hFpoly (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2) :
      IsPolygonal (F '' Icc a b) := by
    simpa only [F, image_image, Function.comp_def] using hpoly a b ha hab hb
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (F 0) :=
    (e.symm.continuous.tendsto (F 0)) (by simpa only [F, Function.comp_def, e.symm_apply_apply]
        using hU)
  obtain ⟨O, hO, hmeet, hdis, hlim⟩ := exists_shrinking_open_chain_compl_of_polygonal_subarcs
    hF hFi (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hFpoly hU'
  refine ⟨fun n => e.symm '' O n, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨e.symm.isOpenMap _ (hO n).1,
      (hO n).2.1.image _ e.symm.continuous.continuousOn, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    refine ⟨((hO n).2.2 hy).1, ?_⟩
    rintro ⟨t, ht, heq⟩
    apply ((hO n).2.2 hy).2
    refine ⟨t, ht, ?_⟩
    change e (f t) = y
    rw [heq, e.apply_symm_apply]
  · intro n
    obtain ⟨x, hx, hx'⟩ := hmeet n
    exact ⟨e.symm x, mem_image_of_mem e.symm hx, mem_image_of_mem e.symm hx'⟩
  · intro n m hnm
    refine disjoint_left.mpr ?_
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hyz := e.symm.injective (hyx.trans hzx.symm)
    exact disjoint_left.mp (hdis n m hnm) hy (hyz.symm ▸ hz)
  · simpa only [F, Function.comp_def, e.symm_apply_apply] using
      ((e.symm.continuous.tendsto (F 0)).image_smallSets.comp hlim)
end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/EndpointCollarChain.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/EndpointAccess.lean ======
section


open Set Filter Topology

namespace Schoenflies

open DifferentialGeometry.Topology.PlanarJordan

theorem IsArcBetween.exists_isArcBetween_inter_eq_singleton
    {A : Set Plane} {p q : Plane} (hA : IsArcBetween A p q)
    {U : Set Plane} (hU : U ∈ 𝓝 p) :
    ∃ (B : Set Plane) (r : Plane), IsArcBetween B p r ∧ B ⊆ U ∧ B ∩ A = {p} := by
  obtain ⟨f, hf, hi, himage, hf0, _⟩ := hA
  obtain ⟨O, hO, hmeet, hdis, hlim⟩ :=
    exists_shrinking_open_chain_compl_arc hf hi (hf0.symm ▸ hU)
  obtain ⟨z, B, hB, hBmeet, hBdis, _⟩ :=
    exists_polygonal_arc_chain_of_isOpen_isConnected (fun n => (hO n).1)
      (fun n => (hO n).2.1) hmeet hdis
  have havoid (n : ℕ) : Disjoint (B n) (f '' unitInterval) :=
    disjoint_left.mpr fun x hx => ((hO (n + 1)).2.2 ((hB n).2.2.2 hx)).2
  have hq (n : ℕ) : f 0 ∉ B n := fun hx =>
    disjoint_left.mp (havoid n) hx (mem_image_of_mem f zero_mem_I)
  have hBlim : Tendsto B atTop (𝓝 (f 0)).smallSets :=
    (hlim.comp (tendsto_add_atTop_nat 1)).smallSets_mono
      (Eventually.of_forall fun n => (hB n).2.2.2)
  have hC := isArcBetween_insert_iUnion_of_tendsto (fun n => (hB n).2.1) hBmeet hBdis hq hBlim
  refine ⟨insert (f 0) (⋃ n, B n), z 0, hf0 ▸ hC, ?_, ?_⟩
  · rintro x (rfl | hx)
    · exact hf0.symm ▸ mem_of_mem_nhds hU
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ((hO (n + 1)).2.2 ((hB n).2.2.2 hn)).1
  · apply Subset.antisymm
    · rintro x ⟨hx, hxA⟩
      rcases hx with hx | hx
      · exact hx.trans hf0
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        exact False.elim (disjoint_left.mp (havoid n) hn (himage.symm ▸ hxA))
    · apply singleton_subset_iff.mpr
      exact ⟨Or.inl hf0.symm, hf0 ▸ himage.subset (mem_image_of_mem f zero_mem_I)⟩

end Schoenflies
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/EndpointAccess.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/EndpointStraightening.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem exists_homeomorph_radial_initial_arc
    {A : Set Plane} {v w : Plane} (hA : IsArcBetween A v w)
    {N : Set Plane} (hN : N ∈ 𝓝 v) :
    ∃ (r : ℝ) (B : Set Plane) (p : Plane) (e : Plane ≃ₜ Plane),
      0 < r ∧ Plane.closedSquare v r ⊆ N ∧ B ⊆ A ∧ IsArcBetween B v p ∧
      p ∈ frontier (Plane.closedSquare v r) ∧ B \ {p} ⊆ Plane.openSquare v r ∧
      e '' B = segment ℝ v p ∧ e v = v ∧ EqOn e id (Plane.openSquare v r)ᶜ ∧
      ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  obtain ⟨C, z, hC, _, hCA⟩ := hA.exists_isArcBetween_inter_eq_singleton (U := univ) Filter.univ_mem
  have hZ : IsClosed ({w, z} : Set Plane) := ((finite_singleton z).insert w).isClosed
  have hvZ : v ∉ ({w, z} : Set Plane) := by
    rintro (hv | hv)
    · exact hA.ne hv
    · exact hC.ne hv
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hN (hZ.isOpen_compl.mem_nhds hvZ))
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hsub : Plane.closedSquare v r ⊆ N \ {w, z} :=
    (Plane.closedSquare_subset_ball hρ).trans hball
  have hv : v ∈ Plane.openSquare v r := by
    change Plane.supDist v v < r
    simpa only [Plane.supDist_self] using hr
  have hw : w ∉ Plane.openSquare v r := fun hx =>
    (hsub (Plane.openSquare_subset_closedSquare _ _ hx)).2 (Or.inl rfl)
  have hz : z ∉ Plane.openSquare v r := fun hx =>
    (hsub (Plane.openSquare_subset_closedSquare _ _ hx)).2 (Or.inr rfl)
  obtain ⟨B, hBA, p, hp, hB, hBI⟩ :=
    exists_initial_arc_to_frontier hA (Plane.isOpen_openSquare _ _) hv hw
  obtain ⟨D, hDC, q, hq, hD, hDI⟩ :=
    exists_initial_arc_to_frontier hC (Plane.isOpen_openSquare _ _) hv hz
  have hmeet : ∀ x ∈ B, x ∈ D → x = v :=
    fun x hx hy => hCA.subset ⟨hDC hy, hBA hx⟩
  have hp' := Plane.frontier_openSquare_subset _ _ hp
  have hq' := Plane.frontier_openSquare_subset _ _ hq
  obtain ⟨e, heB, _, hev, hefix, hedist⟩ :=
    exists_homeomorph_image_two_vertex_arcs_radial hr hp' hq' hB hD hmeet hBI hDI
  exact ⟨r, B, p, e, hr, hsub.trans sdiff_subset, hBA, hB, hp', hBI, heB, hev, hefix, hedist⟩

end DifferentialGeometry.Topology.PlanarJordan

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

theorem IsDrawing.exists_homeomorph_radial_vertex_fan_of_nonempty
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {v : Plane} (hincident : (G.incidenceSet v).Nonempty)
    {N : Set Plane} (hN : N ∈ 𝓝 v) :
    ∃ r > 0, Plane.closedSquare v r ⊆ N ∧
      (∀ d ∈ E(G), ¬ G.Inc d v →
        Disjoint (Plane.closedSquare v r) (edgeArc drawing d)) ∧
      ∃ (A : {d // G.Inc d v} → Set Plane) (p : {d // G.Inc d v} → Plane)
        (e : Plane ≃ₜ Plane),
        (∀ d, A d ⊆ edgeArc drawing d ∧ IsArcBetween (A d) v (p d) ∧
          p d ∈ frontier (Plane.closedSquare v r) ∧ A d \ {p d} ⊆ Plane.openSquare v r) ∧
        (∀ d, e '' A d = segment ℝ v (p d)) ∧ e v = v ∧
        EqOn e id (Plane.openSquare v r)ᶜ ∧
        ∀ x, dist (e x) x ≤ Metric.diam (Plane.closedSquare v r) := by
  by_cases htwo : (G.incidenceSet v).Nontrivial
  · exact h.exists_homeomorph_radial_vertex_fan htwo hN
  have hsingle : (G.incidenceSet v).Subsingleton := not_nontrivial_iff.mp htwo
  obtain ⟨a, ha⟩ := hincident
  obtain ⟨w, hw⟩ := ha
  obtain ⟨R, hR, hRN, havoid, _, _, _, _, _⟩ :=
    h.exists_vertex_arcs_in_square hw.left_mem hN
  have hcenter : Plane.openSquare v R ∈ 𝓝 v :=
    (Plane.isOpen_openSquare v R).mem_nhds (by
      change Plane.supDist v v < R
      simpa only [Plane.supDist_self] using hR)
  obtain ⟨r, B, p, e, hr, hsub, hBA, hB, hp, hBI, heB, hev, hefix, hedist⟩ :=
    exists_homeomorph_radial_initial_arc (h.edge_isArcBetween hw) hcenter
  have hsmall : Plane.closedSquare v r ⊆ Plane.closedSquare v R :=
    hsub.trans (Plane.openSquare_subset_closedSquare _ _)
  refine ⟨r, hr, hsmall.trans hRN, fun d hd hnot => (havoid d hd hnot).mono_left hsmall,
    (fun _ => B), (fun _ => p), e, ?_, fun _ => heB, hev, hefix, hedist⟩
  intro d
  have hda : d.1 = a := hsingle d.2 hw.inc_left
  exact ⟨by simpa only [hda] using hBA, hB, hp, hBI⟩

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/EndpointStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/VertexStraightening.lean ======
section


open Set Topology

namespace Graph

open Schoenflies
open scoped Graph

theorem IsDrawing.exists_homeomorph_radial_vertex_fans
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) (s : Finset Plane)
    (hs : ∀ v ∈ s, (G.incidenceSet v).Nonempty)
    {U : Set Plane} (hU : IsOpen U) (hsU : (s : Set Plane) ⊆ U)
    {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x) :
    ∃ (r : {v // v ∈ s} → ℝ)
      (A : (v : {v // v ∈ s}) → {d // G.Inc d v.1} → Set Plane)
      (p : (v : {v // v ∈ s}) → {d // G.Inc d v.1} → Plane) (e : Plane ≃ₜ Plane),
      (∀ v, 0 < r v ∧ Plane.closedSquare v.1 (r v) ⊆ U) ∧
      (Pairwise fun v w => Disjoint (Plane.closedSquare v.1 (r v))
        (Plane.closedSquare w.1 (r w))) ∧
      (∀ v, ∀ d ∈ E(G), ¬ G.Inc d v.1 →
        Disjoint (Plane.closedSquare v.1 (r v)) (edgeArc drawing d)) ∧
      (∀ v d, A v d ⊆ edgeArc drawing d ∧ IsArcBetween (A v d) v.1 (p v d) ∧
        p v d ∈ frontier (Plane.closedSquare v.1 (r v)) ∧
        A v d \ {p v d} ⊆ Plane.openSquare v.1 (r v)) ∧
      (∀ v d, e '' A v d = segment ℝ v.1 (p v d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  classical
  let I := {v // v ∈ s}
  have hv (v : I) : v.1 ∈ V(G) := by
    obtain ⟨a, ha⟩ := hs v.1 v.2
    exact ha.vertex_mem
  obtain ⟨R, hR, hvertices, _, hdis⟩ := h.exists_vertexSquares
  let N (v : I) : Set Plane := U ∩ (Plane.openSquare v.1 R ∩
    (Metric.ball v.1 (ε v.1 / 4) ∩ {x | ε v.1 / 2 < ε x}))
  have hN (v : I) : N v ∈ 𝓝 v.1 := by
    have hsquare : Plane.openSquare v.1 R ∈ 𝓝 v.1 :=
      (Plane.isOpen_openSquare v.1 R).mem_nhds (by
        change Plane.supDist v.1 v.1 < R
        simpa only [Plane.supDist_self] using hR)
    have hcontrol : {x | ε v.1 / 2 < ε x} ∈ 𝓝 v.1 :=
      (isOpen_lt continuous_const hε).mem_nhds (by
        change ε v.1 / 2 < ε v.1
        linarith [hεpos v.1])
    exact Filter.inter_mem (hU.mem_nhds (hsU v.2)) (Filter.inter_mem hsquare
      (Filter.inter_mem (Metric.ball_mem_nhds _ (div_pos (hεpos v.1) (by norm_num))) hcontrol))
  have hlocal (v : I) := h.exists_homeomorph_radial_vertex_fan_of_nonempty (hs v.1 v.2) (hN v)
  choose r hr hsub hedge A p f hA hf hfv hfix hdist using hlocal
  let C (v : I) := Plane.closedSquare v.1 (r v)
  have hCR (v : I) : C v ⊆ Plane.closedSquare v.1 R := fun x hx =>
    Plane.openSquare_subset_closedSquare _ _ (hsub v hx).2.1
  have hCU (v : I) : C v ⊆ U := fun x hx => (hsub v hx).1
  have hCC : Pairwise fun v w => Disjoint (C v) (C w) := by
    intro v w hvw
    exact (hdis v.1 (hv v) w.1 (hv w) (fun heq => hvw (Subtype.ext heq))).mono (hCR v) (hCR w)
  have hfixC (v : I) : EqOn (f v) id (C v)ᶜ := by
    intro x hx
    exact hfix v (fun hxopen => hx (Plane.openSquare_subset_closedSquare _ _ hxopen))
  have hmaps (v : I) : MapsTo (f v) (C v) (C v) := by
    intro x hx
    by_contra hnot
    have heq : f v x = x := (f v).injective (hfixC v hnot)
    exact hnot (heq.symm ▸ hx)
  have hsmall (v : I) (x : Plane) (hx : x ∈ C v) : dist (f v x) x < ε x := by
    have h₁ := Metric.mem_ball.mp (hsub v (hmaps v hx)).2.2.1
    have h₂ := Metric.mem_ball.mp (hsub v hx).2.2.1
    have h₃ := (hsub v hx).2.2.2
    calc
      dist (f v x) x ≤ dist (f v x) v.1 + dist v.1 x := dist_triangle _ _ _
      _ < ε v.1 / 2 := by rw [dist_comm v.1 x]; linarith
      _ < ε x := h₃
  obtain ⟨e, he, hefix, hesmall⟩ :=
    Homeomorph.exists_gluing_dist_lt f C hfixC hCC hεpos hsmall
  have hAC (v : I) (d : {d // G.Inc d v.1}) : A v d ⊆ C v := by
    intro x hx
    by_cases hxp : x = p v d
    · subst x
      exact (Plane.isClosed_closedSquare _ _).frontier_subset (hA v d).2.2.1
    · exact Plane.openSquare_subset_closedSquare _ _ ((hA v d).2.2.2 ⟨hx, hxp⟩)
  refine ⟨r, A, p, e, fun v => ⟨hr v, hCU v⟩, hCC, hedge, hA, ?_, ?_, ?_, hesmall⟩
  · intro v d
    exact ((he v).mono (hAC v d)).image_eq.trans (hf v d)
  · intro x hx
    by_cases hxC : x ∈ ⋃ v, C v
    · obtain ⟨v, hxC⟩ := mem_iUnion.mp hxC
      have hxv : x = v.1 := by
        by_contra hne
        exact hvertices v.1 (hv v) x hx hne (hCR v hxC)
      rw [he v hxC, hxv, hfv v]
      rfl
    · exact hefix hxC
  · exact hefix.mono (compl_subset_compl.mpr (iUnion_subset hCU))

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/VertexStraightening.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/VertexNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

private theorem closedSquare_inter_segment {v p : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hp : Plane.supDist p v = r) :
    Plane.closedSquare v s ∩ segment ℝ v p =
      segment ℝ v (v + (s / r) • (p - v)) := by
  have hratio : 0 < s / r := div_pos hs hr
  have hratiole : s / r ≤ 1 := (div_le_one hr).mpr hsr
  ext x
  rw [segment_eq_image' ℝ v p, segment_eq_image' ℝ v (v + (s / r) • (p - v))]
  constructor
  · rintro ⟨hx, ⟨t, ht, rfl⟩⟩
    have htr : t * r ≤ s := by
      change Plane.supDist (v + t • (p - v)) v ≤ s at hx
      rw [Plane.supDist_add_smul, abs_of_nonneg ht.1, ← Plane.supDist, hp] at hx
      exact hx
    refine ⟨t * r / s, ⟨div_nonneg (mul_nonneg ht.1 hr.le) hs.le,
      (div_le_one hs).mpr htr⟩, ?_⟩
    have hcoeff : (t * r / s) * (s / r) = t := by field_simp
    calc
      v + (t * r / s) • (v + (s / r) • (p - v) - v) =
          v + ((t * r / s) * (s / r)) • (p - v) := by module
      _ = v + t • (p - v) := by rw [hcoeff]
  · rintro ⟨t, ht, rfl⟩
    have heq : v + t • (v + (s / r) • (p - v) - v) =
        v + (t * (s / r)) • (p - v) := by module
    dsimp only
    rw [heq]
    refine ⟨?_, t * (s / r), ⟨mul_nonneg ht.1 hratio.le,
      (mul_le_mul_of_nonneg_left hratiole ht.1).trans (by simpa using ht.2)⟩, rfl⟩
    change Plane.supDist (v + (t * (s / r)) • (p - v)) v ≤ s
    rw [Plane.supDist_add_smul, abs_of_nonneg (mul_nonneg ht.1 hratio.le),
      ← Plane.supDist, hp, mul_assoc, div_mul_cancel₀ s hr.ne']
    exact mul_le_of_le_one_left hs.le ht.2

end DifferentialGeometry.Topology.PlanarJordan

namespace Graph

open Schoenflies DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

open Classical in
theorem IsDrawing.exists_radial_vertex_square
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {v : Plane} (hv : v ∈ V(G))
    (e : Plane ≃ₜ Plane) (hev : e v = v) {R : ℝ} (hR : 0 < R)
    (p : {d // G.Inc d v} → Plane)
    (hp : ∀ d, p d ∈ frontier (Plane.closedSquare v R))
    (hsegment : ∀ d, segment ℝ v (p d) ⊆ e '' edgeArc drawing d)
    {N : Set Plane} (hN : N ∈ 𝓝 v) :
    ∃ r > 0, r < R ∧ Plane.closedSquare v r ⊆ N ∧
      ∃ q : {d // G.Inc d v} → Plane,
        (∀ d, q d ∈ frontier (Plane.closedSquare v r) ∧
          Plane.closedSquare v r ∩ e '' edgeArc drawing d = segment ℝ v (q d)) ∧
        (∀ d ∈ E(G), ¬G.Inc d v →
          Disjoint (Plane.closedSquare v r) (e '' edgeArc drawing d)) := by
  let _ : _root_.Finite {d // G.Inc d v} := (finite_incidenceSet (G := G) v).to_subtype
  have hgerm (d : {d // G.Inc d v}) :
      segment ℝ v (p d) ∈ 𝓝[e '' edgeArc drawing d] v := by
    obtain ⟨w, hw⟩ := d.property
    have hE : IsArcBetween (e '' edgeArc drawing d) v (e w) := by
      simpa only [hev] using isArcBetween_image e (h.edge_isArcBetween hw)
    have hdist : Plane.supDist (p d) v = R := by
      simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using hp d
    have hne : v ≠ p d := by
      intro heq
      rw [← heq, Plane.supDist_self] at hdist
      exact hR.ne' hdist.symm
    exact hE.mem_nhdsWithin_of_subarc (isArcBetween_segment hne) (hsegment d)
  have hO (d : {d // G.Inc d v}) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hgerm d)
  choose O hOnhds hOsub using hO
  let K := ⋃ d ∈ {d ∈ E(G) | ¬G.Inc d v}, e '' edgeArc drawing d
  have hKcompact : IsCompact K :=
    ((finite_edgeSet (G := G)).subset (sep_subset _ _)).isCompact_biUnion
      (fun d hd => (h.isCompact_edgeArc hd.1).image e.continuous)
  have hvK : v ∉ K := by
    intro hvK
    obtain ⟨d, hd⟩ := mem_iUnion.mp hvK
    obtain ⟨hd, x, hx, hxe⟩ := mem_iUnion.mp hd
    have hxv : x = v := e.injective (hxe.trans hev.symm)
    exact h.notMem_edgeArc_of_not_inc hd.1 hv hd.2 (hxv ▸ hx)
  have hU : N ∩ (⋂ d, O d) ∩ Kᶜ ∈ 𝓝 v :=
    Filter.inter_mem (Filter.inter_mem hN (Filter.iInter_mem.mpr hOnhds))
      (hKcompact.isClosed.isOpen_compl.mem_nhds hvK)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r := min (R / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hρ)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hsub : Plane.closedSquare v r ⊆ N ∩ (⋂ d, O d) ∩ Kᶜ :=
    (Plane.closedSquare_mono_center v (min_le_right _ _)).trans
      ((Plane.closedSquare_subset_ball hρ).trans hball)
  let q (d : {d // G.Inc d v}) := v + (r / R) • (p d - v)
  refine ⟨r, hr, hrR, fun x hx => (hsub hx).1.1, q, ?_, ?_⟩
  · intro d
    have hdist : Plane.supDist (p d) v = R := by
      simpa only [Plane.frontier_closedSquare, mem_ofPred_eq] using hp d
    refine ⟨?_, ?_⟩
    · rw [Plane.frontier_closedSquare]
      change Plane.supDist (v + (r / R) • (p d - v)) v = r
      rw [Plane.supDist_add_smul, abs_of_pos (div_pos hr hR),
        ← Plane.supDist, hdist, div_mul_cancel₀ r hR.ne']
    · rw [← closedSquare_inter_segment hR hr hrR.le hdist]
      apply Subset.antisymm
      · intro x hx
        exact ⟨hx.1, hOsub d ⟨mem_iInter.mp (hsub hx.1).1.2 d, hx.2⟩⟩
      · intro x hx
        exact ⟨hx.1, hsegment d hx.2⟩
  · intro d hd hinc
    exact disjoint_left.mpr fun x hx hxe => (hsub hx).2
      (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨hd, hinc⟩, hxe⟩⟩)

open Classical in
theorem IsDrawing.exists_homeomorph_radial_vertex_neighborhoods
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) (s : Finset Plane)
    (hs : ∀ v ∈ s, (G.incidenceSet v).Nonempty)
    {U : Set Plane} (hU : IsOpen U) (hsU : (s : Set Plane) ⊆ U)
    {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x) :
    ∃ (r : {v // v ∈ s} → ℝ)
      (p : (v : {v // v ∈ s}) → {d // G.Inc d v.1} → Plane) (e : Plane ≃ₜ Plane),
      (∀ v, 0 < r v ∧ Plane.closedSquare v.1 (r v) ⊆ U) ∧
      (Pairwise fun v w => Disjoint (Plane.closedSquare v.1 (r v))
        (Plane.closedSquare w.1 (r w))) ∧
      (∀ v d, p v d ∈ frontier (Plane.closedSquare v.1 (r v)) ∧
        Plane.closedSquare v.1 (r v) ∩ e '' edgeArc drawing d = segment ℝ v.1 (p v d)) ∧
      (∀ v, ∀ d ∈ E(G), ¬G.Inc d v.1 →
        Disjoint (Plane.closedSquare v.1 (r v)) (e '' edgeArc drawing d)) ∧
      (∀ v, Plane.closedSquare v.1 (r v) ∩ V(G) = {v.1}) ∧
      (∀ v, Function.Injective (p v)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  let I := {v // v ∈ s}
  have hv (v : I) : v.1 ∈ V(G) := by
    obtain ⟨d, hd⟩ := hs v.1 v.2
    exact hd.vertex_mem
  obtain ⟨R, A, q, e, hR, hdis, _, hA, heA, heV, heU, hesmall⟩ :=
    h.exists_homeomorph_radial_vertex_fans s hs hU hsU hε hεpos
  have hlocal (v : I) : ∃ r > 0, r < R v ∧
      Plane.closedSquare v.1 r ⊆ (V(G) \ {v.1})ᶜ ∧
      ∃ p : {d // G.Inc d v.1} → Plane,
        (∀ d, p d ∈ frontier (Plane.closedSquare v.1 r) ∧
          Plane.closedSquare v.1 r ∩ e '' edgeArc drawing d = segment ℝ v.1 (p d)) ∧
        (∀ d ∈ E(G), ¬G.Inc d v.1 →
          Disjoint (Plane.closedSquare v.1 r) (e '' edgeArc drawing d)) := by
    apply h.exists_radial_vertex_square (hv v) e (heV (hv v)) (hR v).1
      (q v) (fun d => (hA v d).2.2.1)
    · intro d
      rw [← heA v d]
      exact image_mono (hA v d).1
    · have hclosed : IsClosed (V(G) \ {v.1}) :=
        ((finite_vertexSet (G := G)).subset sdiff_subset).isClosed
      exact hclosed.isOpen_compl.mem_nhds (fun hmem => hmem.2 rfl)
  choose r hr hrR hN p hp hnoninc using hlocal
  have hsub (v : I) : Plane.closedSquare v.1 (r v) ⊆ Plane.closedSquare v.1 (R v) :=
    Plane.closedSquare_mono_center v.1 (hrR v).le
  have hvertices (v : I) : Plane.closedSquare v.1 (r v) ∩ V(G) = {v.1} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hne
      exact hN v hx.1 ⟨hx.2, hne⟩
    · exact singleton_subset_iff.mpr ⟨Plane.mem_closedSquare_self v.1 (hr v).le, hv v⟩
  refine ⟨r, p, e, fun v => ⟨hr v, (hsub v).trans (hR v).2⟩,
    fun v w hvw => (hdis hvw).mono (hsub v) (hsub w), hp, hnoninc, hvertices,
    ?_, heV, heU, hesmall⟩
  intro v d f heq
  by_contra hdf
  have hqd : p v d ∈ e '' edgeArc drawing d :=
    ((hp v d).2.symm.subset (right_mem_segment ℝ v.1 (p v d))).2
  have hqf : p v d ∈ e '' edgeArc drawing f := by
    rw [heq]
    exact ((hp v f).2.symm.subset (right_mem_segment ℝ v.1 (p v f))).2
  obtain ⟨x, hxd, hxe⟩ := hqd
  obtain ⟨y, hyf, hye⟩ := hqf
  have hxy := e.injective (hxe.trans hye.symm)
  have hxV := h.arcs_meet_at_vertex d.property.edge_mem f.property.edge_mem
    (fun heq => hdf (Subtype.ext heq)) hxd (hxy ▸ hyf)
  have hqV : p v d ∈ V(G) := by rw [← hxe, heV hxV]; exact hxV
  have hqv : p v d = v.1 := (hvertices v).subset
    ⟨(Plane.isClosed_closedSquare _ _).frontier_subset (hp v d).1, hqV⟩
  have hboundary := (hp v d).1
  rw [Plane.frontier_closedSquare, hqv] at hboundary
  exact (hr v).ne' (by simpa only [mem_ofPred_eq, Plane.supDist_self] using hboundary.symm)

end Graph
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/VertexNeighborhood.lean ======
