-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingArcCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingChartExtrema.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphereReturnDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnDisks.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphereReturnDiskDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceRimFiniteness.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OperationImages.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ReturnDiskBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicVertexTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicPolygonFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicCompressionOperations.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicSeamArcSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLModelArcCuts.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLModelCircleCrosscut.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnCrosscut.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnOperations.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianReturnCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicExcessCrossingsReturn.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicExcessCrossings.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BigonBoundaryCrossing
import Submission.DG.Topology.PiecewiseLinear.TorusMeridianReturn
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutPair
import Submission.DG.Topology.PiecewiseLinear.LocalInnermostDisk
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskContainment
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.PLModelIntersection
import Submission.DG.Topology.PiecewiseLinear.Section34MouthConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34VertexFrontier
import Submission.DG.Topology.PiecewiseLinear.OutermostCircleCrosscut
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallVocabulary
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicVertexCompression
import Submission.DG.Topology.PiecewiseLinear.PLModelCellRestriction
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicSeamCrossing
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceCrossing
import Submission.DG.Topology.PiecewiseLinear.ModelTorusTraceCarrying
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicDiskLocalization
import Submission.DG.Topology.PiecewiseLinear.CrossingCellSeam
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBallUpdate
import Submission.DG.Topology.PiecewiseLinear.CircleDiskSubarc
import Submission.DG.Topology.Connected.FinitePartition
import Submission.DG.Topology.PiecewiseLinear.PLModelTopology
import Submission.DG.Topology.PiecewiseLinear.TorusMeridianReturnLift
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceLongitude

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingArcCharts.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasPLCurveCrossingOnAt.eventually_mem_arc_iff_in_chart
    {M : Type*} [TopologicalSpace M] {S A B C : Set M} {x : M}
    (c : OpenPartialHomeomorph M E3) (hxc : x ∈ c.source)
    (hc : HasPLCurveCrossingOnAt (c '' (S ∩ c.source))
      (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) (c x))
    {γ : ℝ → M} (hγc : ContinuousOn γ (Icc 0 1)) (hγinj : InjOn γ (Icc 0 1))
    (hγimage : γ '' Icc 0 1 = C) (hCB : C ⊆ B)
    (hx : x ∈ C \ {γ 0, γ 1}) : ∀ᶠ y in 𝓝 x, y ∈ C ↔ y ∈ B := by
  classical
  obtain ⟨U, V, φ, T, P, Q, hU, hV, hxU, hφ, -, -, -, hQ, -, -, -, hlocal⟩ := hc
  let e := c.trans (hφ.toOpenPartialHomeomorph hU hV)
  have hxe : x ∈ e.source := ⟨hxc, hxU⟩
  have hγmaps : MapsTo γ (Icc 0 1) C := fun t ht => hγimage ▸ mem_image_of_mem γ ht
  have hmem (Z : Set M) {y : M} (hy : y ∈ c.source) :
      y ∈ Z ↔ c y ∈ c '' (Z ∩ c.source) := by
    refine ⟨fun hyZ => ⟨y, ⟨hyZ, hy⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩
    exact c.injOn hz.2 hy hzy ▸ hz.1
  have hlocal : ∀ᶠ y in 𝓝 x,
      (y ∈ S ↔ e y ∈ T) ∧ (y ∈ A ↔ e y ∈ P) ∧ (y ∈ B ↔ e y ∈ Q) := by
    filter_upwards [(c.continuousAt hxc).tendsto.eventually hlocal,
      c.open_source.mem_nhds hxc] with y hy hyc
    exact ⟨(hmem S hyc).trans hy.1, (hmem A hyc).trans hy.2.1,
      (hmem B hyc).trans hy.2.2⟩
  have hsmall : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ (y ∈ B ↔ e y ∈ Q) := by
    filter_upwards [e.open_source.mem_nhds hxe, hlocal] with y hyU hy
    exact ⟨hyU, hy.2.2⟩
  obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp hsmall
  have hQne : Q ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hQ
    omega
  obtain ⟨v, hvQ, hv0⟩ := Q.ne_bot_iff.mp hQne
  obtain ⟨ℓ, hℓv⟩ := Module.Projective.exists_dual_ne_zero ℝ hv0
  have hspan : Submodule.span ℝ {v} = Q := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hv0, hQ]
  have hℓinj : InjOn ℓ (Q : Set E3) := by
    intro y hy z hz hyz
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Q.sub_mem hy hz)
    have haz : a * ℓ v = 0 := by
      simpa only [map_smul, smul_eq_mul, map_sub, hyz, sub_self] using congrArg ℓ ha
    have ha0 : a = 0 := (mul_eq_zero.mp haz).resolve_right hℓv
    apply sub_eq_zero.mp
    rw [← ha, ha0, zero_smul]
  obtain ⟨t, ht, htx⟩ := hγimage.symm ▸ hx.1
  have ht0 : t ≠ 0 := fun h => hx.2 (Or.inl (htx.symm.trans (congrArg γ h)))
  have ht1 : t ≠ 1 := fun h => hx.2 (Or.inr (htx.symm.trans (congrArg γ h)))
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
    lt_of_le_of_ne ht.2 ht1⟩
  let W := Ioo (0 : ℝ) 1 ∩ γ ⁻¹' O
  have hW : IsOpen W := (hγc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hO
  have htW : t ∈ W := ⟨htI, by change γ t ∈ O; rwa [htx]⟩
  have hγW : MapsTo γ W e.source := fun s hs => (hOO hs.2).1
  have hγQ : ∀ s ∈ W, e (γ s) ∈ Q := fun s hs =>
    (hOO hs.2).2.mp (hCB (hγmaps (Ioo_subset_Icc_self hs.1)))
  let f : M → ℝ := fun y => ℓ (e y)
  have hfc : ContinuousOn f e.source := ℓ.continuous_of_finiteDimensional.comp_continuousOn
    e.continuousOn
  have hcomp : ContinuousOn (f ∘ γ) W := hfc.comp
    (hγc.mono (inter_subset_left.trans Ioo_subset_Icc_self)) hγW
  have hinj : InjOn (f ∘ γ) W := by
    intro s hs r hr heq
    exact hγinj (Ioo_subset_Icc_self hs.1) (Ioo_subset_Icc_self hr.1)
      (e.injOn (hγW hs) (hγW hr) (hℓinj (hγQ s hs) (hγQ r hr) heq))
  have himg : IsOpen ((f ∘ γ) '' W) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl hW hcomp hinj
  have hN : IsOpen (O ∩ f ⁻¹' ((f ∘ γ) '' W)) :=
    (hfc.mono fun y hy => (hOO hy).1).isOpen_inter_preimage hO himg
  have hxN : x ∈ O ∩ f ⁻¹' ((f ∘ γ) '' W) := ⟨hxO, t, htW, congrArg f htx⟩
  filter_upwards [hN.mem_nhds hxN] with y hy
  refine ⟨fun hyC => hCB hyC, fun hyB => ?_⟩
  obtain ⟨s, hs, hsy⟩ := hy.2
  have hφeq : e (γ s) = e y := hℓinj (hγQ s hs) ((hOO hy.1).2.mp hyB) hsy
  have hγeq : γ s = y := e.injOn (hγW hs) (hOO hy.1).1 hφeq
  exact hγeq ▸ hγmaps (Ioo_subset_Icc_self hs.1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingArcCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingChartExtrema.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasPLCurveCrossingOnAt.not_isLocalExtrOn_of_level_in_chart
    {M : Type*} [TopologicalSpace M] {S A B U : Set M} {x : M}
    (c : OpenPartialHomeomorph M E3) (hxc : x ∈ c.source) (hxA : x ∈ A)
    (hc : HasPLCurveCrossingOnAt (c '' (S ∩ c.source))
      (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) (c x))
    {f : M → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f (S ∩ U))
    (hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B)
    (hopen : 𝓝 (f x) ≤ Filter.map f (𝓝[S] x)) : ¬ IsLocalExtrOn f A x := by
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have hxV : c x ∈ V := ⟨c.map_source hxc, by rwa [mem_preimage, c.left_inv hxc]⟩
  have hmem (Z : Set M) {z : E3} (hz : z ∈ c '' (Z ∩ c.source)) :
      c.symm z ∈ Z ∩ c.source := by
    obtain ⟨y, hy, rfl⟩ := hz
    rwa [c.left_inv hy.2]
  have htarget (Z : Set M) : c '' (Z ∩ c.source) ⊆ c.target := by
    rintro z ⟨y, hy, rfl⟩
    exact c.map_source hy.2
  have hfc : ContinuousOn (f ∘ c.symm) ((c '' (S ∩ c.source)) ∩ V) :=
    hf.comp (c.continuousOn_symm.mono (fun _ hz => hz.2.1))
      (fun _ hz => ⟨(hmem S hz.1).1, hz.2.2⟩)
  have hlevelc : ∀ z ∈ (c '' (S ∩ c.source)) ∩ V,
      (f ∘ c.symm) z = (f ∘ c.symm) (c x) ↔ z ∈ c '' (B ∩ c.source) := by
    intro z hz
    simp only [Function.comp_apply, c.left_inv hxc]
    rw [hlevel _ ⟨(hmem S hz.1).1, hz.2.2⟩]
    exact ⟨fun h => ⟨c.symm z, ⟨h, c.map_target hz.2.1⟩, c.right_inv hz.2.1⟩,
      fun h => (hmem B h).1⟩
  have hforward : Filter.map c (𝓝[S] x) = 𝓝[c '' (S ∩ c.source)] (c x) := by
    simpa only [inter_comm] using c.map_nhdsWithin_eq hxc S
  have hback : Filter.map c.symm (𝓝[c '' (S ∩ c.source)] (c x)) = 𝓝[S] x := by
    rw [← hforward, Filter.map_map]
    have hcomp : (c.symm ∘ c) =ᶠ[𝓝[S] x] id :=
      (c.eventually_left_inverse hxc).filter_mono nhdsWithin_le_nhds
    rw [Filter.map_congr hcomp, Filter.map_id]
  have hopenc : 𝓝 ((f ∘ c.symm) (c x)) ≤
      Filter.map (f ∘ c.symm) (𝓝[c '' (S ∩ c.source)] (c x)) := by
    rw [← Filter.map_map, hback, Function.comp_apply, c.left_inv hxc]
    exact hopen
  intro hext
  apply hc.not_isLocalExtrOn_of_level hV hxV hfc hlevelc hopenc
  have hext' : IsLocalExtrOn f A (c.symm (c x)) := by rwa [c.left_inv hxc]
  exact hext'.comp_continuousOn c.symm (fun _ hz => (hmem A hz).1)
    (c.continuousOn_symm.mono (htarget A)) ⟨x, ⟨hxA, hxc⟩, rfl⟩

theorem HasPLCurveCrossingOnAt.not_isLocalExtr_lift_in_chart
    {M : Type u} {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y]
    {S A B : Set M} {p : ℝ → A} {t : ℝ}
    (c : OpenPartialHomeomorph M E3) (hpc : (p t : M) ∈ c.source)
    (hc : HasPLCurveCrossingOnAt (c '' (S ∩ c.source))
      (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) (c (p t)))
    (hAS : A ⊆ S) (ρ : S → Y) (hρ : Continuous ρ) (hρopen : IsOpenMap ρ)
    (hp : IsLocalHomeomorph p) (q : ℝ → Y) (hq : IsLocalHomeomorph q)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hlift : ∀ u, ρ ⟨p u, hAS (p u).property⟩ = q (F u))
    (hB : ∀ y : S, ρ y = q (F t) ↔ (y : M) ∈ B) : ¬ IsLocalExtr F t := by
  classical
  let L := hq.localInverseAt (F t)
  let x : S := ⟨p t, hAS (p t).property⟩
  let f : M → ℝ := Function.extend Subtype.val (fun y : S => L (ρ y)) (fun _ => 0)
  have hfeq (y : S) : f y = L (ρ y) :=
    Subtype.val_injective.extend_apply _ _ y
  have hxρ : ρ x = q (F t) := hlift t
  have hxL : ρ x ∈ L.source := by
    rw [hxρ]
    exact hq.apply_self_mem_localInverseAt_source
  have hxval : f x = F t := by
    rw [hfeq, hxρ]
    exact hq.localInverseAt_apply_self
  have hO : IsOpen (ρ ⁻¹' L.source) := L.open_source.preimage hρ
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hO
  have hUS : ∀ y : S, (y : M) ∈ U ↔ ρ y ∈ L.source := by
    intro y
    exact Set.ext_iff.mp hUeq y
  have hxU : (x : M) ∈ U := (hUS x).mpr hxL
  have hf : ContinuousOn f (S ∩ U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hi : Continuous (fun y : (S ∩ U : Set M) => (⟨y, y.property.1⟩ : S)) :=
      continuous_subtype_val.subtype_mk _
    have hρi := hρ.comp hi
    have hLi := L.continuousOn.comp_continuous hρi
      (fun y => (hUS ⟨y, y.property.1⟩).mp y.property.2)
    convert hLi using 1
    ext y
    exact hfeq ⟨y, y.property.1⟩
  have hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B := by
    intro y hy
    rw [hfeq ⟨y, hy.1⟩, hxval]
    have hyL := (hUS ⟨y, hy.1⟩).mp hy.2
    constructor
    · intro heq
      apply (hB ⟨y, hy.1⟩).mp
      have hqeq := congrArg q heq
      rw [hq.apply_localInverseAt_of_mem hyL] at hqeq
      exact hqeq
    · intro hyB
      rw [(hB ⟨y, hy.1⟩).mpr hyB]
      exact hq.localInverseAt_apply_self
  have hmap : Filter.map f (𝓝[S] (x : M)) = 𝓝 (f x) := by
    rw [← map_nhds_subtype_val x, Filter.map_map]
    have hcomp : f ∘ Subtype.val = L ∘ ρ := funext hfeq
    rw [hcomp, ← Filter.map_map, hρopen.map_nhds_eq hρ.continuousAt,
      L.map_nhds_eq hxL, hfeq]
  have hnot : ¬ IsLocalExtrOn f A (x : M) :=
    HasPLCurveCrossingOnAt.not_isLocalExtrOn_of_level_in_chart c hpc (p t).property hc
      hU hxU hf hlevel hmap.ge
  intro hext
  have hagree : (fun u => f (p u)) =ᶠ[𝓝 t] F := by
    have htarget : L.target ∈ 𝓝 (F t) :=
      L.open_target.mem_nhds hq.self_mem_localInverseAt_target
    filter_upwards [hF.continuousAt.preimage_mem_nhds htarget] with u hu
    rw [hfeq ⟨p u, hAS (p u).property⟩, hlift]
    have hright := L.right_inv hu
    simpa only [L, hq.localInverseAt_symm] using hright
  have hext' : IsLocalExtr (fun u => f (p u)) t := hext.congr hagree.symm
  have hparam : Filter.map (fun u : ℝ => (p u : M)) (𝓝 t) = 𝓝[A] (x : M) := by
    rw [← map_nhds_subtype_val (p t), ← hp.map_nhds_eq t, Filter.map_map]
    rfl
  apply hnot
  rw [IsLocalExtrOn, ← hparam]
  exact hext'

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingChartExtrema.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphereReturnDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsPLSphere.exists_return_disk_avoiding_family
    {S L Lb B : Set E} (hS : IsPLSphere 2 S)
    {p : (Fin 3 → ℝ) → E} (hp : IsPLHomeomorphOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) L)
    (hpLb : p '' stdSimplexBoundary 2 = Lb) (hLS : L ⊆ S)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) B) (hBS : B ⊆ S)
    (hends : ({η 0, η 1} : Set E) ⊆ Lb) (hBL : B ∩ L = {η 0, η 1})
    {ι : Type*} (F : ι → Set E)
    (hconnect : ∀ R : Set E, IsPLSphere 1 (B ∪ R) → R ⊆ Lb →
      ∃ Y : Set E, IsConnected Y ∧ Y ⊆ S \ (B ∪ R) ∧ ∀ i, F i ∩ S ⊆ Y) :
    ∃ (R D : Set E) (q : (Fin 3 → ℝ) → E) (δ : ℝ → E),
      IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = η 0 ∧ δ 1 = η 1 ∧
      R ⊆ Lb ∧ B ∩ R = {η 0, η 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      q '' stdSimplexBoundary 2 = B ∪ R ∧ D ⊆ S ∧ D ∩ L = R ∧
      ∀ i, Disjoint D (F i) := by
  have hη0 : η 0 ∈ B := hη.bijOn.mapsTo (by norm_num)
  have hη1 : η 1 ∈ B := hη.bijOn.mapsTo (by norm_num)
  have hLbL : Lb ⊆ L := by
    rw [← hpLb, ← hp.image_eq]
    exact image_mono fun x hx => hx.1
  have hL : IsPLBall 2 L := ⟨p, hp⟩
  let Q := closure (S \ L)
  have hQS : Q ⊆ S := closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  obtain ⟨r, hr⟩ : IsPLBall 2 Q := hS.isPLBall_closure_sdiff hL hLS
  have hQLb : Q ∩ L = Lb := by
    rw [inter_comm]
    exact (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hp hLS).trans hpLb
  have hrLb : r '' stdSimplexBoundary 2 = Lb :=
    (hS.image_stdSimplexBoundary_complement hL hLS hr).trans hQLb
  have hBQ : B ⊆ Q := by
    change B ⊆ closure (S \ L)
    rw [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hp hLS, hpLb]
    intro x hxB
    exact ⟨hBS hxB, fun hxL => hxL.2 (hends (hBL.subset ⟨hxB, hxL.1⟩))⟩
  have hBLb : B ∩ Lb = {η 0, η 1} := Subset.antisymm
    (fun x hx => hBL.subset ⟨hx.1, hLbL hx.2⟩)
    (fun x hx => ⟨(pair_subset hη0 hη1) hx, hends hx⟩)
  obtain ⟨D₁, D₂, R₁, R₂, q₁, q₂, δ₁, δ₂, hq₁, hq₂, hδ₁, hδ₂,
    hδ₁0, hδ₁1, hδ₂0, hδ₂1, hDunion, hDinter, hq₁B, hq₂B, hD₁R, hD₂R,
    hRunion, -⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hr hη hBQ (by rw [hrLb]; exact hBLb)
  rw [hrLb] at hD₁R hD₂R hRunion
  have hD₁Q : D₁ ⊆ Q := subset_union_left.trans hDunion.subset
  have hD₂Q : D₂ ⊆ Q := subset_union_right.trans hDunion.subset
  have hR₁Lb : R₁ ⊆ Lb := subset_union_left.trans hRunion.subset
  have hJ : IsPLSphere 1 (B ∪ R₁) := hq₁B ▸ hq₁.isPLSphere_image_stdSimplexBoundary
  obtain ⟨Y, hY, hYS, hFY⟩ := hconnect R₁ hJ hR₁Lb
  have hselect : ∀ (D R : Set E) (q : (Fin 3 → ℝ) → E) (δ : ℝ → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      IsPLHomeomorphOn δ (Icc 0 1) R → δ 0 = η 0 → δ 1 = η 1 →
      D ⊆ Q → q '' stdSimplexBoundary 2 = B ∪ R → D ∩ Lb = R → Disjoint D Y →
      ∃ (R D : Set E) (q : (Fin 3 → ℝ) → E) (δ : ℝ → E),
        IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = η 0 ∧ δ 1 = η 1 ∧
        R ⊆ Lb ∧ B ∩ R = {η 0, η 1} ∧
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
        q '' stdSimplexBoundary 2 = B ∪ R ∧ D ⊆ S ∧ D ∩ L = R ∧
        ∀ i, Disjoint D (F i) := by
    intro D R q δ hq hδ hδ0 hδ1 hDQ hqB hDR hDY
    have hDS := hDQ.trans hQS
    have hRLb := hDR.symm.subset.trans inter_subset_right
    have hRends : ({η 0, η 1} : Set E) ⊆ R := by
      rw [← hδ0, ← hδ1]
      exact pair_subset (hδ.bijOn.mapsTo (by norm_num)) (hδ.bijOn.mapsTo (by norm_num))
    have hBR : B ∩ R = {η 0, η 1} := Subset.antisymm
      (fun x hx => hBLb.subset ⟨hx.1, hRLb hx.2⟩)
      (fun x hx => ⟨(pair_subset hη0 hη1) hx, hRends hx⟩)
    have hDL : D ∩ L = R := by
      calc D ∩ L = D ∩ (Q ∩ L) := by
            rw [← inter_assoc, inter_eq_left.mpr hDQ]
        _ = D ∩ Lb := by rw [hQLb]
        _ = R := hDR
    refine ⟨R, D, q, δ, hδ, hδ0, hδ1, hRLb, hBR, hq, hqB, hDS, hDL, ?_⟩
    intro i
    exact disjoint_left.mpr fun x hxD hxF =>
      disjoint_left.mp hDY hxD (hFY i ⟨hxF, hDS hxD⟩)
  have hYJ : Disjoint Y (q₁ '' stdSimplexBoundary 2) := by
    rw [hq₁B]
    exact disjoint_left.mpr fun x hx hxJ => (hYS hx).2 hxJ
  rcases hS.subset_or_disjoint_disk_of_eventually_eq hq₁ (hD₁Q.trans hQS)
      (fun _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl)
      hY.isPreconnected (hYS.trans sdiff_subset) hYJ with hYD₁ | hD₁Y
  · have hD₂Y : Disjoint D₂ Y := by
      apply disjoint_left.mpr
      intro x hxD₂ hxY
      exact (hYS hxY).2 (Or.inl (hDinter.subset ⟨hYD₁ hxY, hxD₂⟩))
    exact hselect D₂ R₂ q₂ δ₂ hq₂ hδ₂ hδ₂0 hδ₂1 hD₂Q hq₂B hD₂R hD₂Y
  · exact hselect D₁ R₁ q₁ δ₁ hq₁ hδ₁ hδ₁0 hδ₁1 hD₁Q hq₁B hD₁R hD₁Y

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphereReturnDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnDisks.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34_model_return_disk_avoiding_split_disks
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (e₀ : Section34EdgeIndex 𝒦 𝒦') {P B : Set E3} {u : E3 → M₂} {η : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P)
    (hVP : section34VertexBallImage src f₁ w ⊆ u '' P)
    (hη : IsPLHomeomorphOn η (Icc 0 1) B) (hBP : B ⊆ P)
    (hBF : B ⊆ u ⁻¹' fblBd s) (hBS : B ⊆ u ⁻¹' section34VertexBallImage srcBd f₁ w)
    (hBN : B ⊆ u ⁻¹' frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hends : ({η 0, η 1} : Set E3) ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e₀)
    (hmeet : B ∩ u ⁻¹' (⋃ e, section34SplitDiskImage src f₁ e) = {η 0, η 1})
    (hfill : ∀ J : Set M₂,
      (∃ (J₀ : Set E3) (v : E3 → M₂), IsPLSphere 1 J₀ ∧
        IsPLHomeomorphInto 3 v J₀ ∧ J = v '' J₀) →
      J ⊆ section34VertexBallImage src f₁ w →
      J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v) →
      ∀ t : Section34SimplexIndex 𝒦 3, Section34Incident w.1 t.1 →
        Disjoint J (fblBd t) →
        (∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
          Disjoint J (section34SplitDiskImage srcBd f₁ e)) →
        ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
          ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
            Disjoint D (section34SplitDiskImage src f₁ e)) :
    ∃ (R D : Set E3) (q : (Fin 3 → ℝ) → E3) (δ : ℝ → E3),
      IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = η 0 ∧ δ 1 = η 1 ∧
      R ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e₀ ∧ B ∩ R = {η 0, η 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      q '' stdSimplexBoundary 2 = B ∪ R ∧ D ⊆ P ∧
      D ⊆ u ⁻¹' (section34VertexBallImage srcBd f₁ w ∩
        frontier (⋃ v, section34VertexBallImage src f₁ v)) ∧
      D ∩ u ⁻¹' section34SplitDiskImage src f₁ e₀ = R ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', e ≠ e₀ →
        Disjoint D (u ⁻¹' section34SplitDiskImage src f₁ e) := by
  classical
  let g := Function.invFunOn u P
  let S := g '' section34VertexBallImage srcBd f₁ w
  let L := g '' section34SplitDiskImage src f₁ e₀
  let Lb := g '' section34SplitDiskImage srcBd f₁ e₀
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hE := hcut.isPLCellOn_splitDiskImage hf₁ e₀
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn g u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hmap : MapsTo g (u '' P) P := hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hSmap : MapsTo u S (section34VertexBallImage srcBd f₁ w) := by
    rintro x ⟨y, hy, rfl⟩
    rwa [hright (hVP (hV.boundary_subset hy))]
  have hSP : S ⊆ P := image_subset_iff.mpr fun y hy => hmap (hVP (hV.boundary_subset hy))
  have hBS' : B ⊆ S := fun x hx => ⟨u x, hBS hx, hleft (hBP hx)⟩
  have hη0 : η 0 ∈ B := hη.bijOn.mapsTo (by norm_num)
  have hwe₀ := hcut.subset_of_mem_splitDiskImage hf₁.injOn
    (hE.boundary_subset (hends (by simp))) (hV.boundary_subset (hBS hη0))
  have he₀s : Section34Incident e₀.1 s.1 := by
    by_contra he
    exact disjoint_left.mp (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ s e₀ he)
      ((hinv.1 s).boundary_subset (hBF hη0)) (hE.boundary_subset (hends (by simp)))
  have hEV := hcut.splitDiskImage_subset_vertexBallBoundary hf₁ w e₀ hwe₀
  have hEP : section34SplitDiskImage src f₁ e₀ ⊆ u '' P :=
    hEV.trans (hV.boundary_subset.trans hVP)
  have hLbP : section34SplitDiskImage srcBd f₁ e₀ ⊆ u '' P := hE.boundary_subset.trans hEP
  obtain ⟨r, hr, hrS⟩ := hV.exists_isPLHomeomorphOn_invFunOn hu hVP
  have hS : IsPLSphere 2 S := by
    change IsPLSphere 2 (g '' section34VertexBallImage srcBd f₁ w)
    rw [hrS]
    exact hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨p, hp, hpLb⟩ := hE.exists_isPLHomeomorphOn_invFunOn hu hEP
  have hLS : L ⊆ S := image_mono hEV
  have hLbL : Lb ⊆ L := image_mono hE.boundary_subset
  have hLbmap : MapsTo u Lb (section34SplitDiskImage srcBd f₁ e₀) := by
    rintro x ⟨y, hy, rfl⟩
    rwa [hright (hLbP hy)]
  have hends' : ({η 0, η 1} : Set E3) ⊆ Lb := by
    intro x hx
    have hxB : x ∈ B := (pair_subset hη0 (hη.bijOn.mapsTo (by norm_num))) hx
    exact ⟨u x, hends hx, hleft (hBP hxB)⟩
  have hBL : B ∩ L = {η 0, η 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxB, y, hy, hyx⟩
      apply hmeet.subset
      refine ⟨hxB, mem_iUnion.mpr ⟨e₀, ?_⟩⟩
      rw [← hyx, hright (hEP hy)]
      exact hy
    · intro x hx
      exact ⟨(pair_subset hη0 (hη.bijOn.mapsTo (by norm_num))) hx, hLbL (hends' hx)⟩
  let F : {e : Section34EdgeIndex 𝒦 𝒦' // e ≠ e₀} → Set E3 :=
    fun e => u ⁻¹' section34SplitDiskImage src f₁ e.1
  have hconnect : ∀ R : Set E3, IsPLSphere 1 (B ∪ R) → R ⊆ Lb →
      ∃ Y : Set E3, IsConnected Y ∧ Y ⊆ S \ (B ∪ R) ∧ ∀ e, F e ∩ S ⊆ Y := by
    intro R hJ hRLb
    have hRP : R ⊆ P := hRLb.trans (hLbL.trans (hLS.trans hSP))
    have hJP : B ∪ R ⊆ P := union_subset hBP hRP
    have hJV : u '' (B ∪ R) ⊆ section34VertexBallImage src f₁ w :=
      image_subset_iff.mpr fun x hx => hV.boundary_subset
        (hSmap ((union_subset hBS' (hRLb.trans (hLbL.trans hLS))) hx))
    have hRγ : R ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e₀ :=
      fun x hx => hLbmap (hRLb hx)
    have hJN : u '' (B ∪ R) ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v) := by
      apply image_subset_iff.mpr
      exact union_subset hBN fun x hx =>
        hcut.splitDiskBoundary_subset_frontier_vertexBallImages hf₁ e₀ (hRγ hx)
    have hJF : u '' (B ∪ R) ⊆ fblBd s ∪ section34SplitDiskImage srcBd f₁ e₀ :=
      image_subset_iff.mpr (union_subset (fun x hx => Or.inl (hBF hx))
        (fun x hx => Or.inr (hRγ hx)))
    have hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', e ≠ e₀ →
        Disjoint (u '' (B ∪ R)) (section34SplitDiskImage src f₁ e) := by
      intro e he
      apply disjoint_left.mpr
      rintro y ⟨x, hx, rfl⟩ hxE
      have hxE₀ : u x ∈ section34SplitDiskImage src f₁ e₀ := by
        rcases hx with hxB | hxR
        · exact hE.boundary_subset (hends (hmeet.subset
            ⟨hxB, mem_iUnion.mpr ⟨e, hxE⟩⟩))
        · exact hE.boundary_subset (hRγ hxR)
      exact disjoint_left.mp (hcut.disjoint_splitDiskImage hf₁.injOn he) hxE hxE₀
    obtain ⟨Y, hY, hYS, hEY⟩ := exists_section34_connected_set_containing_other_split_disks
      hcut hf₁ hinv s w e₀ hwe₀ he₀s hJF hJN hJE
      (hfill (u '' (B ∪ R))
        ⟨B ∪ R, u, hJ, hu.mono_of_polyhedron hJ.isPolyhedron hJP, rfl⟩ hJV hJN)
    have hYP : Y ⊆ u '' P := hYS.trans (sdiff_subset.trans (hV.boundary_subset.trans hVP))
    have hg : ContinuousOn g Y := fun y hy =>
      (hu.isPLOn_inverse hleft y (hYP hy)).continuousWithinAt.mono hYP
    refine ⟨g '' Y, hY.image g hg, ?_, ?_⟩
    · rintro x ⟨y, hy, rfl⟩
      refine ⟨⟨y, (hYS hy).1, rfl⟩, ?_⟩
      intro hyJ
      exact (hYS hy).2 ⟨g y, hyJ, hright (hYP hy)⟩
    · intro e x hx
      have hwe := hcut.subset_of_mem_splitDiskImage hf₁.injOn hx.1
        (hV.boundary_subset (hSmap hx.2))
      exact ⟨u x, hEY e.1 hwe e.2 hx.1, hleft (hSP hx.2)⟩
  obtain ⟨R, D, q, δ, hδ, hδ0, hδ1, hRLb, hBR, hq, hqB, hDS, hDL, hDF⟩ :=
    hS.exists_return_disk_avoiding_family hp hpLb.symm hLS hη hBS' hends' hBL F hconnect
  have hDP : D ⊆ P := hDS.trans hSP
  have hRγ : R ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e₀ := fun x hx => hLbmap (hRLb hx)
  have hDE : D ∩ u ⁻¹' section34SplitDiskImage src f₁ e₀ = R := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxE⟩
      exact hDL.subset ⟨hxD, u x, hxE, hleft (hDP hxD)⟩
    · intro x hx
      have hxD := (hDL.symm.subset hx).1
      exact ⟨hxD, hE.boundary_subset (hRγ hx)⟩
  have hother : ∀ e : Section34EdgeIndex 𝒦 𝒦', e ≠ e₀ →
      Disjoint D (u ⁻¹' section34SplitDiskImage src f₁ e) := fun e he => hDF ⟨e, he⟩
  refine ⟨R, D, q, δ, hδ, hδ0, hδ1, hRγ, hBR, hq, hqB, hDP, ?_, hDE, hother⟩
  intro x hxD
  have hxS := hSmap (hDS hxD)
  refine ⟨hxS, ?_⟩
  by_cases hxE : u x ∈ section34SplitDiskImage src f₁ e₀
  · exact hcut.splitDiskBoundary_subset_frontier_vertexBallImages hf₁ e₀
      (hRγ (hDE.subset ⟨hxD, hxE⟩))
  · apply (hcut.frontier_eventually_eq_vertexBallBoundary hf₁ w
      (hV.boundary_subset hxS) ?_).self_of_nhds.mpr hxS
    intro e hxe
    by_cases he : e = e₀
    · exact hxE (he ▸ hxe)
    · exact disjoint_left.mp (hother e he) hxD hxe

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnDisks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphereReturnDiskDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsPLSphere.exists_clean_return_subdisk
    {S : Set E} (hS : IsPLSphere 2 S) {ι : Type*} (F : ι → Set E) (i₀ : ι)
    {B₀ R₀ D₀ : Set E} {q₀ : (Fin 3 → ℝ) → E} {β₀ δ₀ : ℝ → E}
    (hβ₀ : IsPLHomeomorphOn β₀ (Icc 0 1) B₀) (hBF₀ : B₀ ⊆ F i₀)
    (hδ₀ : IsPLHomeomorphOn δ₀ (Icc 0 1) R₀)
    (hδ₀0 : δ₀ 0 = β₀ 0) (hδ₀1 : δ₀ 1 = β₀ 1)
    (hB₀R₀ : B₀ ∩ R₀ = {β₀ 0, β₀ 1})
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hq₀B : q₀ '' stdSimplexBoundary 2 = B₀ ∪ R₀) (hD₀S : D₀ ⊆ S)
    (hfinite : (R₀ ∩ ⋃ i, F i).Finite)
    (hcross : ∀ (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E),
      IsPLHomeomorphOn β (Icc 0 1) B → B ⊆ F i →
      IsPLHomeomorphOn δ (Icc 0 1) R → δ 0 = β 0 → δ 1 = β 1 →
      R ⊆ R₀ → B ∩ R = {β 0, β 1} →
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      q '' stdSimplexBoundary 2 = B ∪ R → D ⊆ D₀ → D ∩ R₀ = R →
      ((D \ (B ∪ R)) ∩ ⋃ j, F j).Nonempty →
      ∃ (j : ι) (A : Set E) (α : ℝ → E), IsPLHomeomorphOn α (Icc 0 1) A ∧
        A ⊆ F j ∧ A ⊆ D ∧ A ∩ (B ∪ R) = {α 0, α 1} ∧
        ({α 0, α 1} : Set E) ⊆ R \ {β 0, β 1}) :
    ∃ (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E),
      IsPLHomeomorphOn β (Icc 0 1) B ∧ B ⊆ F i ∧
      IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = β 0 ∧ δ 1 = β 1 ∧
      R ⊆ R₀ ∧ B ∩ R = {β 0, β 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      q '' stdSimplexBoundary 2 = B ∪ R ∧ D ⊆ D₀ ∧ D ∩ R₀ = R ∧
      ∀ j, Disjoint (D \ (B ∪ R)) (F j) := by
  classical
  let P := fun (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E) =>
    IsPLHomeomorphOn β (Icc 0 1) B ∧ B ⊆ F i ∧
    IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = β 0 ∧ δ 1 = β 1 ∧
    R ⊆ R₀ ∧ B ∩ R = {β 0, β 1} ∧
    IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
    q '' stdSimplexBoundary 2 = B ∪ R ∧ D ⊆ D₀ ∧ D ∩ R₀ = R
  have hR₀D₀ : R₀ ⊆ D₀ := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hq₀B.symm.subset (Or.inr hx)
    exact hzx ▸ hq₀.bijOn.mapsTo hz.1
  have hinit : P i₀ B₀ R₀ D₀ q₀ β₀ δ₀ :=
    ⟨hβ₀, hBF₀, hδ₀, hδ₀0, hδ₀1, Subset.rfl, hB₀R₀, hq₀, hq₀B,
      Subset.rfl, inter_eq_right.mpr hR₀D₀⟩
  have hex : ∃ n, ∃ (i : ι) (B R D : Set E) (q : (Fin 3 → ℝ) → E) (β δ : ℝ → E),
      P i B R D q β δ ∧ (R ∩ ⋃ j, F j).ncard = n :=
    ⟨_, i₀, B₀, R₀, D₀, q₀, β₀, δ₀, hinit, rfl⟩
  obtain ⟨i, B, R, D, q, β, δ, hdata, hn⟩ := Nat.find_spec hex
  obtain ⟨hβ, hBF, hδ, hδ0, hδ1, hRR₀, hBR, hq, hqB, hDD₀, hDR₀⟩ := hdata
  refine ⟨i, B, R, D, q, β, δ, hβ, hBF, hδ, hδ0, hδ1, hRR₀, hBR,
    hq, hqB, hDD₀, hDR₀, ?_⟩
  intro j
  apply disjoint_left.mpr
  intro x hxD hxF
  obtain ⟨a, A, α, hα, hAF, hAD, hAL, hαends⟩ :=
    hcross i B R D q β δ hβ hBF hδ hδ0 hδ1 hRR₀ hBR hq hqB hDD₀ hDR₀
      ⟨x, hxD, mem_iUnion.mpr ⟨j, hxF⟩⟩
  have hαne : α 0 ≠ α 1 := fun heq => zero_ne_one
    (hα.bijOn.injOn (by norm_num) (by norm_num) heq)
  have hαR : ({α 0, α 1} : Set E) ⊆ R \ {δ 0, δ 1} := by
    simpa only [hδ0, hδ1] using hαends
  obtain ⟨R', δ', hδ', hδ'0, hδ'1, hR'⟩ :=
    exists_subarc_between_interior_points hδ (hαR (by simp)) (hαR (by simp)) hαne
  rw [hδ0, hδ1] at hR'
  have hR'R : R' ⊆ R := hR'.trans sdiff_subset
  have hendsR' : ({α 0, α 1} : Set E) ⊆ R' := by
    rw [← hδ'0, ← hδ'1]
    exact pair_subset (hδ'.bijOn.mapsTo (by norm_num)) (hδ'.bijOn.mapsTo (by norm_num))
  obtain ⟨D', q', hq', hD'D, hq'A, hD'J⟩ :=
    hS.exists_disk_between_proper_arc_and_boundary_arc hq (hDD₀.trans hD₀S)
      hα hδ' hδ'0 hδ'1 hAD
      (hR'R.trans (subset_union_right.trans hqB.symm.subset)) (by rw [hqB]; exact hAL)
  rw [hqB] at hD'J
  have hD'R : D' ∩ R = R' := Subset.antisymm
    (fun y hy => hD'J.subset ⟨hy.1, Or.inr hy.2⟩)
    (fun y hy => ⟨(hD'J.symm.subset hy).1, hR'R hy⟩)
  have hD'R₀ : D' ∩ R₀ = R' := Subset.antisymm
    (fun y hy => hD'R.subset ⟨hy.1, hDR₀.subset ⟨hD'D hy.1, hy.2⟩⟩)
    (fun y hy => ⟨(hD'R.symm.subset hy).1, hRR₀ (hR'R hy)⟩)
  have hAR' : A ∩ R' = {α 0, α 1} := Subset.antisymm
    (fun y hy => hAL.subset ⟨hy.1, Or.inr (hR'R hy.2)⟩)
    (fun y hy => ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy, hendsR' hy⟩)
  have hnew : P a A R' D' q' α δ' :=
    ⟨hα, hAF, hδ', hδ'0, hδ'1, hR'R.trans hRR₀, hAR', hq', hq'A,
      hD'D.trans hDD₀, hD'R₀⟩
  have hfin : (R ∩ ⋃ j, F j).Finite :=
    hfinite.subset fun y hy => ⟨hRR₀ hy.1, hy.2⟩
  have hcorners : ({β 0, β 1} : Set E) ⊆ R ∩ ⋃ j, F j := by
    intro y hy
    exact ⟨(hBR.symm.subset hy).2, mem_iUnion.mpr ⟨i, hBF ((pair_subset
      (hβ.bijOn.mapsTo (by norm_num)) (hβ.bijOn.mapsTo (by norm_num))) hy)⟩⟩
  have hβne : β 0 ≠ β 1 := fun heq => zero_ne_one
    (hβ.bijOn.injOn (by norm_num) (by norm_num) heq)
  have hdrop := Set.ncard_sdiff_add_ncard_of_subset hcorners hfin
  rw [Set.ncard_pair hβne] at hdrop
  have hcount : (R' ∩ ⋃ j, F j).ncard ≤ ((R ∩ ⋃ j, F j) \ {β 0, β 1}).ncard :=
    Set.ncard_le_ncard (fun y hy => ⟨⟨hR'R hy.1, hy.2⟩, (hR' hy.1).2⟩) hfin.sdiff
  have hmin := Nat.find_min' hex ⟨a, A, R', D', q', α, δ', hnew, rfl⟩
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphereReturnDiskDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceRimFiniteness.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem finite_section34Trace_inter_vertex_rim
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦') {R : Set M₂}
    (hRV : R ⊆ section34VertexBallImage src f₁ w)
    (hRE : R ⊆ section34SplitDiskImage srcBd f₁ e) :
    (R ∩ ⋃ t : Section34SimplexIndex 𝒦 3, fblBd t).Finite := by
  have hfaces := finite_setOf_section34Faces_incident_vertex hcut.2.1 w 3
  have hfinite := hinv.2.2.2.2.2.2.2.1
  have hfin : (⋃ t ∈ {t : Section34SimplexIndex 𝒦 3 | Section34Incident w.1 t.1},
      fblBd t ∩ ⋃ d : Section34EdgeIndex 𝒦 𝒦', section34SplitDiskImage srcBd f₁ d).Finite :=
    hfaces.biUnion fun t _ => hfinite t
  apply hfin.subset
  rintro x ⟨hxR, hxF⟩
  obtain ⟨t, hxt⟩ := mem_iUnion.mp hxF
  have hwt : Section34Incident w.1 t.1 := by
    by_contra hnot
    exact notMem_empty x (hinv.2.2.1 t w hnot ▸
      ⟨(hinv.1 t).boundary_subset hxt, hRV hxR⟩)
  exact mem_iUnion₂.mpr ⟨t, hwt, hxt, mem_iUnion.mpr ⟨e, hRE hxR⟩⟩

omit [FiniteDimensional ℝ Ea] in
theorem finite_section34Trace_inter_model_vertex_rim
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
    {P R : Set E3} {u : E3 → M₂} (hu : InjOn u P) (hRP : R ⊆ P)
    (hRV : R ⊆ u ⁻¹' section34VertexBallImage src f₁ w)
    (hRE : R ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e) :
    (R ∩ ⋃ t : Section34SimplexIndex 𝒦 3, u ⁻¹' fblBd t).Finite := by
  have hfin := finite_section34Trace_inter_vertex_rim hcut hinv w e
    (image_subset_iff.mpr hRV) (image_subset_iff.mpr hRE)
  apply Set.Finite.of_finite_image (f := u) (hfin.subset ?_)
    (hu.mono (inter_subset_left.trans hRP))
  rintro y ⟨x, hx, rfl⟩
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  obtain ⟨t, hxt⟩ := mem_iUnion.mp hx.2
  exact mem_iUnion.mpr ⟨t, hxt⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceRimFiniteness.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OperationImages.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe v

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type v} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34Compression_of_pl_model
    {u : E3 → M₂} {P : Set E3} (hu : IsPLHomeomorphInto 3 u P)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {D J : Set E3} (hD : IsPLCellOn 2 D J) (hDP : D ⊆ P)
    (hDV : D ⊆ u ⁻¹' tgtVBd w) (hJF : J ⊆ u ⁻¹' fblBd s)
    (hDF : D ∩ u ⁻¹' fblBd s = J)
    (hDE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint D (u ⁻¹' tgtE e))
    (hclean : ∀ t : Section34SimplexIndex 𝒦 3, t ≠ s →
      Disjoint (D \ J) (u ⁻¹' fbl t)) :
    Section34Compression 𝒦 𝒦' tgtVBd tgtE fbl fblBd s := by
  refine ⟨w, u '' D, u '' J, hD.image (hu.mono_of_model_cell hD hDP),
    image_subset_iff.mpr hDV, image_subset_iff.mpr hJF, ?_, ?_, ?_⟩
  · rw [← image_inter_preimage, hDF]
  · intro e
    exact disjoint_image_left.mpr (hDE e)
  · intro t hts
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x, hxD, rfl⟩, hxJ⟩ hxF
    exact Set.disjoint_left.mp (hclean t hts)
      ⟨hxD, fun hx => hxJ ⟨x, hx, rfl⟩⟩ hxF

theorem exists_section34BigonSlide_of_pl_model
    {u : E3 → M₂} {P : Set E3} (hu : IsPLHomeomorphInto 3 u P)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (e : Section34EdgeIndex 𝒦 𝒦') {B B' Bb D J : Set E3}
    (hB : IsPLCellOn 1 B Bb) (hBP : B ⊆ P)
    (hBF : B ⊆ u ⁻¹' fblBd s) (hBV : B ⊆ u ⁻¹' tgtVBd w)
    (hBbE : Bb ⊆ u ⁻¹' tgtEBd e)
    (hBE : B ∩ u ⁻¹' (⋃ d : Section34EdgeIndex 𝒦 𝒦', tgtE d) = Bb)
    (hB' : IsPLCellOn 1 B' Bb) (hB'P : B' ⊆ P) (hB'E : B' ⊆ u ⁻¹' tgtEBd e)
    (hBB' : B ∩ B' = Bb) (hD : IsPLCellOn 2 D J) (hDP : D ⊆ P)
    (hDN : D ⊆ u ⁻¹' (tgtVBd w ∩ frontier (⋃ v : Section34VertexIndex 𝒦 𝒦', tgtV v)))
    (hJ : J = B ∪ B')
    (hclean : ∀ t : Section34SimplexIndex 𝒦 3, Disjoint (D \ J) (u ⁻¹' fblBd t)) :
    Section34BigonSlide 𝒦 𝒦' tgtV tgtVBd tgtE tgtEBd fblBd s := by
  refine ⟨w, e, u '' B, u '' B', u '' Bb, u '' D, u '' J,
    hB.image (hu.mono_of_model_cell hB hBP), image_subset_iff.mpr hBF,
    image_subset_iff.mpr hBV, image_subset_iff.mpr hBbE, ?_,
    hB'.image (hu.mono_of_model_cell hB' hB'P), image_subset_iff.mpr hB'E, ?_,
    hD.image (hu.mono_of_model_cell hD hDP), image_subset_iff.mpr hDN, ?_, ?_⟩
  · rw [← image_inter_preimage, hBE]
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      have heq : y = x := hu.injOn (hB'P hy) (hBP hx) hyx
      subst y
      exact ⟨x, hBB'.subset ⟨hx, hy⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h := hBB'.symm.subset hx
      exact ⟨⟨x, h.1, rfl⟩, ⟨x, h.2, rfl⟩⟩
  · rw [hJ, image_union]
  · intro t
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x, hxD, rfl⟩, hxJ⟩ hxF
    exact Set.disjoint_left.mp (hclean t)
      ⟨hxD, fun hx => hxJ ⟨x, hx, rfl⟩⟩ hxF

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OperationImages.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {H : Finset Ea → Set M₂} {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem exists_section34BigonSlide_of_model_return_disk_crosscuts
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (e : Section34EdgeIndex 𝒦 𝒦') {P S B₀ R₀ D₀ : Set E3} {u : E3 → M₂}
    {q₀ : (Fin 3 → ℝ) → E3} {β₀ δ₀ : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hS : IsPLSphere 2 S)
    (hβ₀ : IsPLHomeomorphOn β₀ (Icc 0 1) B₀) (hBF₀ : B₀ ⊆ u ⁻¹' fblBd s)
    (hδ₀ : IsPLHomeomorphOn δ₀ (Icc 0 1) R₀)
    (hδ₀0 : δ₀ 0 = β₀ 0) (hδ₀1 : δ₀ 1 = β₀ 1)
    (hR₀ : R₀ ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e)
    (hB₀R₀ : B₀ ∩ R₀ = {β₀ 0, β₀ 1})
    (hq₀ : IsPLHomeomorphOn q₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hq₀B : q₀ '' stdSimplexBoundary 2 = B₀ ∪ R₀) (hD₀S : D₀ ⊆ S) (hD₀P : D₀ ⊆ P)
    (hD₀loc : D₀ ⊆ u ⁻¹' (section34VertexBallImage srcBd f₁ w ∩
      frontier (⋃ v, section34VertexBallImage src f₁ v)))
    (hD₀E : D₀ ∩ u ⁻¹' section34SplitDiskImage src f₁ e = R₀)
    (hother : ∀ d : Section34EdgeIndex 𝒦 𝒦', d ≠ e →
      Disjoint D₀ (u ⁻¹' section34SplitDiskImage src f₁ d))
    (hcross : ∀ (t : Section34SimplexIndex 𝒦 3) (B R D : Set E3)
      (q : (Fin 3 → ℝ) → E3) (β δ : ℝ → E3),
      IsPLHomeomorphOn β (Icc 0 1) B → B ⊆ u ⁻¹' fblBd t →
      IsPLHomeomorphOn δ (Icc 0 1) R → δ 0 = β 0 → δ 1 = β 1 →
      R ⊆ R₀ → B ∩ R = {β 0, β 1} →
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      q '' stdSimplexBoundary 2 = B ∪ R → D ⊆ D₀ → D ∩ R₀ = R →
      ((D \ (B ∪ R)) ∩ ⋃ a : Section34SimplexIndex 𝒦 3, u ⁻¹' fblBd a).Nonempty →
      ∃ (a : Section34SimplexIndex 𝒦 3) (A : Set E3) (α : ℝ → E3),
        IsPLHomeomorphOn α (Icc 0 1) A ∧ A ⊆ u ⁻¹' fblBd a ∧ A ⊆ D ∧
        A ∩ (B ∪ R) = {α 0, α 1} ∧ ({α 0, α 1} : Set E3) ⊆ R \ {β 0, β 1}) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
        (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
        (section34SplitDiskImage srcBd f₁) fblBd t := by
  have hR₀D₀ : R₀ ⊆ D₀ := hD₀E.symm.subset.trans inter_subset_left
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hfinite := finite_section34Trace_inter_model_vertex_rim hcut hinv w e hu.injOn
    (hR₀D₀.trans hD₀P)
    (fun x hx => hV.boundary_subset (hD₀loc (hR₀D₀ hx)).1) hR₀
  obtain ⟨t, B, R, D, q, β, δ, hβ, hBF, hδ, hδ0, hδ1, hRR₀, hBR,
    hq, hqB, hDD₀, hDR₀, hclean⟩ :=
    hS.exists_clean_return_subdisk (fun t => u ⁻¹' fblBd t) s hβ₀ hBF₀ hδ₀
      hδ₀0 hδ₀1 hB₀R₀ hq₀ hq₀B hD₀S hfinite hcross
  have hboundaryD : B ∪ R ⊆ D := by
    rw [← hqB, ← hq.image_eq]
    exact image_mono fun x hx => hx.1
  have hBD : B ⊆ D := subset_union_left.trans hboundaryD
  have hRD : R ⊆ D := subset_union_right.trans hboundaryD
  have hDP : D ⊆ P := hDD₀.trans hD₀P
  have hRγ : R ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e := hRR₀.trans hR₀
  have hendsR : ({β 0, β 1} : Set E3) ⊆ R := hBR.symm.subset.trans inter_subset_right
  have hBE : B ∩ u ⁻¹' (⋃ d, section34SplitDiskImage src f₁ d) = {β 0, β 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxE⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hxE
      by_cases hde : d = e
      · have hxR₀ := hD₀E.subset ⟨hDD₀ (hBD hxB), hde ▸ hxd⟩
        exact hBR.subset ⟨hxB, hDR₀.subset ⟨hBD hxB, hxR₀⟩⟩
      · exact (disjoint_left.mp (hother d hde) (hDD₀ (hBD hxB)) hxd).elim
    · intro x hx
      exact ⟨(pair_subset (hβ.bijOn.mapsTo (by norm_num))
        (hβ.bijOn.mapsTo (by norm_num))) hx, mem_iUnion.mpr
        ⟨e, (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset (hRγ (hendsR hx))⟩⟩
  have hDcell : IsPLCellOn 2 D (B ∪ R) := by
    rw [← hqB]
    exact isPLCellOn_id_of_isPLBall hq
  have hRcell : IsPLCellOn 1 R {β 0, β 1} := by
    rw [← hδ0, ← hδ1]
    exact isPLCellOn_one_of_isPLHomeomorphOn_Icc hδ
  refine ⟨t, exists_section34BigonSlide_of_pl_model hu t w e
    (isPLCellOn_one_of_isPLHomeomorphOn_Icc hβ) (hBD.trans hDP) hBF
    (fun x hx => (hD₀loc (hDD₀ (hBD hx))).1) (hendsR.trans hRγ) hBE
    hRcell (hRD.trans hDP) hRγ hBR hDcell hDP (hDD₀.trans hD₀loc) rfl hclean⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ReturnDiskBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

theorem Section34CutFrame.inter_closure_frontier_sdiff_return_disk
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
    (hwe : w.1 ⊆ e.1) {D Db : Set M₂} (hD : IsPLCellOn 2 D Db)
    (hDloc : D ⊆ section34VertexBallImage srcBd f₁ w ∩
      frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hother : ∀ d : Section34EdgeIndex 𝒦 𝒦', d ≠ e →
      Disjoint D (section34SplitDiskImage src f₁ d)) :
    D ∩ closure (frontier (⋃ v, section34VertexBallImage src f₁ v) \ D) = Db := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hends, -, -⟩ :=
    id hcut
  obtain ⟨v, hends, hinter⟩ : ∃ v : Section34VertexIndex 𝒦 𝒦',
      (e.1 : Set Ea) = (w.1 : Set Ea) ∪ (v.1 : Set Ea) ∧
      src (.vertexBall w) ∩ src (.vertexBall v) = src (.splitDisk e) := by
    obtain ⟨a, b, -, heab, heq⟩ := hends e
    rcases eq_or_eq_of_section34VertexIndex_subset e heab hwe with rfl | rfl
    · exact ⟨b, heab, heq.symm⟩
    · exact ⟨a, heab.trans (union_comm _ _), (inter_comm _ _).trans heq.symm⟩
  obtain ⟨S, hpair⟩ := hcut.exists_vertex_pair_cell hf₁ w v e hinter
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hlocal : ∀ x ∈ D, ∀ᶠ y in 𝓝 x,
      y ∈ frontier (⋃ z, section34VertexBallImage src f₁ z) ↔ y ∈ S := by
    intro x hx
    have hloc := hcut.frontier_eventually_eq_vertex_pair hf₁ w v
      (mem_iUnion.mpr ⟨w, hV.boundary_subset (hDloc hx).1⟩) (by
        intro z hzw hzv hxz
        obtain ⟨d, hxd⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn hzw hxz
          (hV.boundary_subset (hDloc hx).1)
        by_cases hde : d = e
        · rw [hde] at hxd
          rcases eq_or_eq_of_section34VertexIndex_subset e hends
              (hcut.subset_of_mem_splitDiskImage hf₁.injOn hxd hxz) with hz | hz
          · exact hzw hz
          · exact hzv hz
        · exact disjoint_left.mp (hother d hde) hx hxd)
    simpa only [hpair.boundary_eq_frontier] using hloc
  exact hpair.inter_closure_sdiff_of_eventually_eq hD
    (fun x hx => (hlocal x hx).self_of_nhds.mp (hDloc hx).2) hlocal

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ReturnDiskBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicVertexTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem Section34FaceBallInvariants.disjoint_splitDiskImage_of_circle_subset_vertexBall
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {J : Set M₂} (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34VertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (e : Section34EdgeIndex 𝒦 𝒦') :
    Disjoint J (section34SplitDiskImage src f₁ e) := by
  apply disjoint_left.mpr
  intro x hxJ hxE
  have hxγ : x ∈ section34SplitDiskImage srcBd f₁ e := by
    by_contra hnot
    exact (hJN hxJ).2
      (hcut.splitDiskImage_sdiff_subset_interior_vertexBallImages hgraph.2.2.1 e ⟨hxE, hnot⟩)
  obtain ⟨c, -, hxc, hc⟩ := hinv.curve_crossing_trace_circle_in_chart hcut hgraph s hJ
    (subset_inter hJP hJN) e ⟨hxJ, hxγ⟩
  exact hcut.not_subset_vertexBall_of_splitDiskBoundary_crossing hgraph.2.2.1 w e c hxc hc hJV

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicVertexTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicPolygonFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34_vertex_disk_of_disjoint_face_trace_model
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (t : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (hwt : Section34Incident w.1 t.1) {J : Set M₂}
    (hJ : ∃ (J₀ : Set E3) (v : E3 → M₂), IsPLSphere 1 J₀ ∧
      IsPLHomeomorphInto 3 v J₀ ∧ J = v '' J₀)
    (hJV : J ⊆ section34VertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJF : Disjoint J (fblBd t))
    (hJγ : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
      Disjoint J (section34SplitDiskImage srcBd f₁ e)) :
    ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
        Disjoint D (section34SplitDiskImage src f₁ e) := by
  classical
  have hf₁ := hgraph.2.2.1
  obtain ⟨P, u, hP, hu, hUP, hfront⟩ := exists_section34FaceTorus_intrinsic_model hcut hgraph t
  let T := section34FaceTorus (section34VertexBallImage src f₁) t
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hVT : section34VertexBallImage src f₁ w ⊆ T :=
    fun x hx => mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hx⟩
  have hTN : T ⊆ ⋃ v, section34VertexBallImage src f₁ v := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  have hJT : J ⊆ T := hJV.trans hVT
  have hJΘ : J ⊆ frontier T := fun x hx =>
    ⟨subset_closure (hJT hx), fun hi => (hJN hx).2 (interior_mono hTN hi)⟩
  have hright : ∀ y ∈ T, u (g y) = y := by
    intro y hy
    apply hu.injOn.bijOn_image.invOn_invFunOn.2
    rwa [hUP]
  have hmodelJ : IsPLSphere 1 (g '' J) := by
    obtain ⟨J₀, v, hJ₀, hv, hJv⟩ := hJ
    have hsub : v '' J₀ ⊆ u '' P := by rwa [← hJv, hUP]
    have hcomp := hv.isPLHomeomorphOn_invFunOn_comp hJ₀.isPolyhedron hu hsub
    rw [hJv, ← image_comp]
    exact hJ₀.of_isPLHomeomorphOn hcomp
  have hmodelΘ : g '' J ⊆ frontier P := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hfront.symm.subset (hJΘ hy)
    rw [← hzy, hleft (hP.isPolyhedron.isClosed.frontier_subset hz)]
    exact hz
  have himageJ : u '' (g '' J) = J := by
    rw [image_image]
    calc
      (u ∘ g) '' J = id '' J := image_congr fun y hy => hright y (hJT hy)
      _ = J := image_id J
  have htop : IsTopologicalSolidTorus T := by
    change IsTopologicalSolidTorus (section34FaceTorus (section34VertexBallImage src f₁) t)
    rw [← hUP]
    exact hP.isTopologicalSolidTorus_image hu
  let eH := htop.integralSingularHomologyOneEquivInt
  let _ : Nontrivial (integralSingularHomology 1 T) :=
    ⟨⟨eH.symm 0, eH.symm 1, fun heq => zero_ne_one (eH.symm.injective heq)⟩⟩
  obtain ⟨ι, hι, F, hF, hdis, hmodeltrace, -, -, -, htrace⟩ :=
    exists_finite_section34Trace_model_circles hcut hf₁ hinv t hP hu hUP hfront
  let _ := hι
  have hFΘ : ∀ i, F i ⊆ frontier P := fun i x hx =>
    (hmodeltrace.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hcarry : CarriesFirstHomologyOnto (u '' ⋃ i, F i) T := by
    rw [image_iUnion, ← htrace]
    exact hinv.2.2.2.2.2.2.1 t
  have hdisF : ∀ i, Disjoint (g '' J) (F i) := by
    intro i
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ hxF
    have hxtrace := hmodeltrace.symm.subset (mem_iUnion.mpr ⟨i, hxF⟩)
    have hux : u x = y := by rw [← hyx, hright y (hJT hy)]
    exact disjoint_left.mp hJF hy (hux ▸ hxtrace.2)
  have hΘT : u '' frontier P ⊆ T :=
    (image_mono hP.isPolyhedron.isClosed.frontier_subset).trans hUP.subset
  have hnull : (⟨inclusion ((image_mono hmodelΘ).trans hΘT),
      continuous_inclusion _⟩ : C(u '' (g '' J), T)).Nullhomotopic := by
    exact (hcut.isPLCellOn_vertexBallImage hf₁ w).nullhomotopic_inclusion
      (himageJ.subset.trans hJV) hVT
  obtain ⟨D, q, hq, hDΘ, hJq⟩ :=
    hP.isPLTorus_frontier.exists_disk_of_nullhomotopic_image_circle_disjoint_carrier
      hF hFΘ hdis (hu.continuousOn.mono hP.isPolyhedron.isClosed.frontier_subset)
      (hu.injOn.mono hP.isPolyhedron.isClosed.frontier_subset) hΘT hcarry hmodelJ
      hmodelΘ hdisF hnull
  have hJdis : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
      Disjoint (g '' J) (g '' section34SplitDiskImage srcBd f₁ e) := by
    intro e he
    have heT := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset.trans
      (hcut.splitDiskImage_subset_faceTorus hf₁ t e he)
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have hzy : z = y := by
      rw [← hright z (heT hz), ← hright y (hJT hy), hzx, hyx]
    exact disjoint_left.mp (hJγ e he) hy (hzy ▸ hz)
  obtain ⟨hDV, hDE⟩ := hcut.intrinsic_disk_subset_vertexBall_of_boundary_subset hf₁
    t w hwt hP hu hUP hq hDΘ (by rw [← hJq]; exact image_mono hJV)
      (by simpa only [← hJq] using hJdis)
  have hDP : D ⊆ P := hDΘ.trans hP.isPolyhedron.isClosed.frontier_subset
  have hDpoly : IsPolyhedron D := (IsPLBall.isPolyhedron ⟨q, hq⟩)
  refine ⟨u '' D, ⟨D, q, u, hq, hu.mono_of_polyhedron hDpoly hDP, rfl, ?_⟩, ?_, ?_⟩
  · rw [← hJq, himageJ]
  · rintro x ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hDV hz
    rw [← hyz, hright y (hVT ((hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_subset hy))]
    exact hy
  · intro e he
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hxE
    apply disjoint_left.mp (hDE e he) hz
    exact ⟨u z, hxE, hu.injOn.leftInvOn_invFunOn (hDP hz)⟩

theorem exists_section34_vertex_disk_of_disjoint_face_trace
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (t : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (hwt : Section34Incident w.1 t.1) {J : Set M₂}
    (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJV : J ⊆ section34VertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJF : Disjoint J (fblBd t))
    (hJγ : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
      Disjoint J (section34SplitDiskImage srcBd f₁ e)) :
    ∃ D : Set M₂, IsPLCellOn 2 D J ∧ D ⊆ section34VertexBallImage srcBd f₁ w ∧
      ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 t.1 →
        Disjoint D (section34SplitDiskImage src f₁ e) := by
  obtain ⟨P, u, hP, hu, hUP, -⟩ := exists_section34FaceTorus_intrinsic_model hcut hgraph t
  have hJT : J ⊆ u '' P := by
    rw [hUP]
    exact fun x hx => mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hJV hx⟩
  let C := Function.invFunOn u P '' J
  have hC : IsPLSphere 1 C := hu.isPLSphere_invFunOn_image hJ hJT
  have hCP : C ⊆ P := by
    rintro x ⟨y, hy, rfl⟩
    exact hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hJT hy)
  have hJC : J = u '' C := by
    rw [image_image]
    exact ((image_congr fun y hy =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hJT hy)).trans (image_id J)).symm
  exact exists_section34_vertex_disk_of_disjoint_face_trace_model hinv hcut hgraph t w hwt
    ⟨C, u, hC, hu.mono_of_polyhedron hC.isPolyhedron hCP, hJC⟩ hJV hJN hJF hJγ

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicPolygonFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicCompressionOperations.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34_compression_of_vertex_circle_avoiding_split_disks
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {J : Set M₂} (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJP : J ⊆ fblBd s) (hJV : J ⊆ section34VertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Disjoint J (section34SplitDiskImage src f₁ e)) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
        (section34SplitDiskImage src f₁) fbl fblBd t := by
  apply exists_section34_compression_of_vertex_trace_circle hinv hcut hgraph.2.2.1
    (fun t => ?_) s w hJ hJP hJV hJN hJE
  · intro t hwt hJF hJγ
    exact exists_section34_vertex_disk_of_disjoint_face_trace hinv hcut hgraph t w hwt
      hJ hJV hJN hJF hJγ
  · obtain ⟨ι, hι, F, hF, hdis, hN, -⟩ :=
      exists_finite_section34Trace_circles_of_crossings hcut hgraph hinv t
    exact ⟨ι, hι, F, hF, hdis, hN⟩

theorem exists_section34_compression_of_vertex_contained_trace
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {J : Set M₂} (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hJV : J ⊆ section34VertexBallImage src f₁ w) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
        (section34SplitDiskImage src f₁) fbl fblBd t := by
  exact exists_section34_compression_of_vertex_circle_avoiding_split_disks hinv hcut hgraph
    s w hJ (fun x hx => (hJT hx).1) hJV (fun x hx => (hJT hx).2)
      (hinv.disjoint_splitDiskImage_of_circle_subset_vertexBall hcut hgraph s w hJ
        (fun x hx => (hJT hx).1) hJV (fun x hx => (hJT hx).2))

theorem Section34FaceBallInvariants.not_circle_subset_vertexBall_of_no_compression
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    {J : Set M₂} (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v)) :
    ¬ J ⊆ section34VertexBallImage src f₁ w := by
  intro hJV
  obtain ⟨t, ht⟩ :=
    exists_section34_compression_of_vertex_contained_trace hinv hcut hgraph s w hJ hJT hJV
  exact hnc t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicCompressionOperations.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicSeamArcSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem Section34CutFrame.not_model_arc_interior_on_split_disk_boundary
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
    {P A : Set E3} {u : E3 → M₂} {J : Set M₂} {α : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hα : IsPLHomeomorphOn α (Icc 0 1) A)
    (hAP : A ⊆ P) (hAJ : A ⊆ u ⁻¹' J)
    (hAV : A ⊆ u ⁻¹' section34VertexBallImage src f₁ w) {x : E3}
    (hxγ : u x ∈ section34SplitDiskImage srcBd f₁ e)
    {c : OpenPartialHomeomorph M₂ E3} (hxc : u x ∈ c.source)
    (hc : HasPLCurveCrossingOnAt
      (c '' (frontier (⋃ v, section34VertexBallImage src f₁ v) ∩ c.source))
      (c '' (J ∩ c.source))
      (c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source)) (c (u x))) :
    x ∉ A \ {α 0, α 1} := by
  intro hx
  have hxE := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset hxγ
  have hwe := hcut.subset_of_mem_splitDiskImage hf₁.injOn hxE (hAV hx.1)
  obtain ⟨v, hends, heq⟩ : ∃ v : Section34VertexIndex 𝒦 𝒦',
      (e.1 : Set Ea) = (w.1 : Set Ea) ∪ (v.1 : Set Ea) ∧
      section34SplitDiskImage src f₁ e = section34VertexBallImage src f₁ w ∩
        section34VertexBallImage src f₁ v := by
    obtain ⟨a, b, -, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
    rcases eq_or_eq_of_section34VertexIndex_subset e heab hwe with rfl | rfl
    · exact ⟨b, heab, heq⟩
    · exact ⟨a, heab.trans (union_comm _ _), heq.trans (inter_comm _ _)⟩
  have hlocal := hcut.frontier_eventually_eq_vertex_pair hf₁ w v
    (mem_iUnion.mpr ⟨w, hAV hx.1⟩) (by
      intro z hzw hzv hxz
      rcases eq_or_eq_of_section34VertexIndex_subset e hends
        (hcut.subset_of_mem_splitDiskImage hf₁.injOn hxE hxz) with hz | hz
      · exact hzw hz
      · exact hzv hz)
  have hparam : (u ∘ α) '' Icc 0 1 = u '' A := by
    calc
      (u ∘ α) '' Icc 0 1 = u '' (α '' Icc 0 1) := (image_image u α _).symm
      _ = u '' A := by rw [hα.image_eq]
  have hximage : u x ∈ u '' A \ {u (α 0), u (α 1)} := by
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro (h0 | h1)
    · exact hx.2 (Or.inl (hu.injOn (hAP hx.1)
        (hAP (hα.bijOn.mapsTo (by norm_num))) h0))
    · exact hx.2 (Or.inr (hu.injOn (hAP hx.1)
        (hAP (hα.bijOn.mapsTo (by norm_num))) h1))
  have hlocalA := hc.swap.eventually_mem_arc_iff_in_chart c hxc
    ((hu.continuousOn.mono hAP).comp hα.isPiecewiseAffineOn.continuousOn hα.bijOn.mapsTo)
    ((hu.injOn.mono hAP).comp hα.bijOn.injOn hα.bijOn.mapsTo)
    hparam (image_subset_iff.mpr hAJ) hximage
  have hpush {F G : Set M₂} (hFG : ∀ᶠ y in 𝓝 (u x), y ∈ F ↔ y ∈ G) :
      ∀ᶠ y in 𝓝 (c (u x)), y ∈ c '' (F ∩ c.source) ↔
        y ∈ c '' (G ∩ c.source) := by
    obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp hFG
    have hOeq : F ∩ O = G ∩ O := by
      ext y
      exact and_congr_left fun hy => hOO hy
    exact eventually_mem_image_inter_source_iff hO hOeq hxO hxc
  have hc' := hc.congr (hpush hlocal)
    (hpush (by filter_upwards [hlocalA] with y hy using hy.symm))
    (Filter.Eventually.of_forall fun _ => Iff.rfl)
  have hD := hcut.isPLCellOn_splitDiskImage hf₁ e
  rw [heq] at hD
  exact hc'.not_subset_of_cell_seam_in_chart (hcut.isPLCellOn_vertexBallImage hf₁ w)
    (hcut.isPLCellOn_vertexBallImage hf₁ v) hD c hxc (image_subset_iff.mpr hAV)

omit [FiniteDimensional ℝ Ea] in
theorem Section34CutFrame.ne_initial_points_of_model_arcs_in_vertex_ball
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
    {P A B : Set E3} {u : E3 → M₂} {J : Set M₂} {α β : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P)
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hAP : A ⊆ P) (hBP : B ⊆ P) (hAJ : A ⊆ u ⁻¹' J) (hBJ : B ⊆ u ⁻¹' J)
    (hAV : A ⊆ u ⁻¹' section34VertexBallImage src f₁ w)
    (hBV : B ⊆ u ⁻¹' section34VertexBallImage src f₁ w)
    (hAB : A ∩ B ⊆ {α 0, α 1})
    (hxγ : u (α 0) ∈ section34SplitDiskImage srcBd f₁ e)
    {c : OpenPartialHomeomorph M₂ E3} (hxc : u (α 0) ∈ c.source)
    (hc : HasPLCurveCrossingOnAt
      (c '' (frontier (⋃ v, section34VertexBallImage src f₁ v) ∩ c.source))
      (c '' (J ∩ c.source))
      (c '' (section34SplitDiskImage srcBd f₁ e ∩ c.source)) (c (u (α 0)))) :
    α 0 ≠ β 0 := by
  intro hp
  have ha : IsPLHomeomorphOn (fun t => α ((1 / 2 : ℝ) * t)) (Icc 0 1) (α '' Icc 0 (1 / 2)) := by
    simpa only [sub_zero, add_zero] using isPLHomeomorphOn_comp_mul_add_Icc hα
      (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have hb : IsPLHomeomorphOn (fun t => β ((1 / 2 : ℝ) * t)) (Icc 0 1) (β '' Icc 0 (1 / 2)) := by
    simpa only [sub_zero, add_zero] using isPLHomeomorphOn_comp_mul_add_Icc hβ
      (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have hasub : α '' Icc 0 (1 / 2) ⊆ A :=
    (image_mono (Icc_subset_Icc le_rfl (by norm_num))).trans hα.image_eq.subset
  have hbsub : β '' Icc 0 (1 / 2) ⊆ B :=
    (image_mono (Icc_subset_Icc le_rfl (by norm_num))).trans hβ.image_eq.subset
  have hinter : α '' Icc 0 (1 / 2) ∩ β '' Icc 0 (1 / 2) = {α 0} := by
    apply Subset.antisymm
    · rintro x ⟨hxA, hxB⟩
      rcases hAB ⟨hasub hxA, hbsub hxB⟩ with h0 | h1
      · exact h0
      · obtain ⟨t, ht, htx⟩ := hxA
        have ht1 : t = 1 := hα.bijOn.injOn ⟨ht.1, ht.2.trans (by norm_num)⟩
          (by norm_num) (htx.trans h1)
        norm_num [ht1] at ht
    · rintro x rfl
      exact ⟨⟨0, by norm_num, rfl⟩, ⟨0, by norm_num, hp.symm⟩⟩
  obtain ⟨γ, hγ, _, hγmid, _⟩ := exists_isPLHomeomorphOn_Icc_concat
    (isPLHomeomorphOn_comp_one_sub ha) hb (by simpa only [mul_zero, sub_self] using hp.symm)
    (by simpa only [sub_self, mul_zero] using hinter)
  have hmid : γ (1 / 2) = α 0 := by simpa only [sub_self, mul_zero] using hγmid
  have hxC : α 0 ∈ (α '' Icc 0 (1 / 2) ∪ β '' Icc 0 (1 / 2)) \ {γ 0, γ 1} := by
    refine ⟨hmid ▸ hγ.bijOn.mapsTo (by norm_num), ?_⟩
    rintro (h0 | h1)
    · have hm0 := hγ.bijOn.injOn (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
        (by norm_num) (hmid.trans h0)
      norm_num at hm0
    · have hm1 := hγ.bijOn.injOn (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
        (by norm_num) (hmid.trans h1)
      norm_num at hm1
  exact hcut.not_model_arc_interior_on_split_disk_boundary hf₁ w e hu hγ
    (union_subset (hasub.trans hAP) (hbsub.trans hBP))
    (union_subset (hasub.trans hAJ) (hbsub.trans hBJ))
    (union_subset (hasub.trans hAV) (hbsub.trans hBV)) hxγ hxc hc hxC

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicSeamArcSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLModelArcCuts.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_model_subarc_of_finite_boundary_intersection
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u v : E3 → M} {P Q A D : Set E3} {T J : Set M} {η : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hv : IsPLHomeomorphInto 3 v Q)
    (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAQ : A ⊆ Q)
    (hAT : v '' A ⊆ T) (hD : IsPolyhedron D) (hDP : D ⊆ P)
    (hboundary : u '' D ∩ closure (T \ u '' D) = J)
    (hfinite : (v '' A ∩ J).Finite)
    (h0 : v (η 0) ∈ J ∨ v (η 0) ∉ u '' D)
    (h1 : v (η 1) ∈ J ∨ v (η 1) ∉ u '' D)
    (hmeet : (v '' A ∩ (u '' D \ J)).Nonempty) :
    ∃ (B : Set E3) (γ : ℝ → E3), IsPLHomeomorphOn γ (Icc 0 1) B ∧
      B ⊆ D ∧ u '' B ⊆ v '' A ∧
      u (γ 0) ∈ J ∧ u (γ 1) ∈ J ∧ B ∩ u ⁻¹' J = {γ 0, γ 1} := by
  classical
  obtain ⟨x, ⟨y, hyA, hyx⟩, hxD, hxJ⟩ := hmeet
  obtain ⟨t, ht, hty⟩ := hη.bijOn.surjOn hyA
  have hηt : v (η t) = x := congrArg v hty |>.trans hyx
  have ht0 : t ≠ 0 := by
    intro heq
    have htx : v (η 0) = x := heq ▸ hηt
    exact h0.elim (fun h => hxJ (htx ▸ h)) (fun h => h (htx.symm ▸ hxD))
  have ht1 : t ≠ 1 := by
    intro heq
    have htx : v (η 1) = x := heq ▸ hηt
    exact h1.elim (fun h => hxJ (htx ▸ h)) (fun h => h (htx.symm ▸ hxD))
  have hηQ : MapsTo η (Icc 0 1) Q := fun s hs => hAQ (hη.bijOn.mapsTo hs)
  have hc : ContinuousOn (v ∘ η) (Icc 0 1) :=
    hv.continuousOn.comp hη.isPiecewiseAffineOn.continuousOn hηQ
  have hi : InjOn (v ∘ η) (Icc 0 1) := hv.injOn.comp hη.bijOn.injOn hηQ
  have hM : (Icc (0 : ℝ) 1 ∩ (v ∘ η) ⁻¹' J).Finite := by
    apply Set.Finite.of_finite_image (f := v ∘ η) (hfinite.subset ?_)
      (hi.mono inter_subset_left)
    rintro z ⟨r, hr, rfl⟩
    exact ⟨⟨η r, hη.bijOn.mapsTo hr.1, rfl⟩, hr.2⟩
  have hDc : IsClosed (u '' D) :=
    (hD.isCompact.image_of_continuousOn (hu.continuousOn.mono hDP)).isClosed
  obtain ⟨a, b, ha0, hat, htb, hb1, haJ, hbJ, hinside⟩ :=
    exists_subinterval_of_finite_boundary_preimage hc
      (fun r hr => hAT ⟨η r, hη.bijOn.mapsTo hr, rfl⟩) hDc hboundary hM h0 h1
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      (by change v (η t) ∈ u '' D \ J; rw [hηt]; exact ⟨hxD, hxJ⟩)
  have hab : a < b := hat.trans htb
  have hIcc : Icc a b ⊆ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨ha0.trans hr.1, hr.2.trans hb1⟩
  have hIoo : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans hIcc
  have hclosed : ∀ r ∈ Icc a b, v (η r) ∈ u '' D := by
    intro r hr
    have hrcl : r ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hr
    have hcl := ((hc r (hIcc hr)).mono hIoo).mem_closure_image hrcl
    have hsub : (v ∘ η) '' Ioo a b ⊆ u '' D := by
      rintro z ⟨s, hs, rfl⟩
      exact (hinside hs).1
    exact closure_minimal hsub hDc hcl
  let C := η '' Icc a b
  have hηab : IsPLHomeomorphOn η (Icc a b) C :=
    hη.restrict (isPLBall_Icc hab).isPolyhedron hIcc
  have hCA : C ⊆ A := (image_mono hIcc).trans hη.image_eq.subset
  have hC : IsPolyhedron C := ((isPLBall_Icc hab).of_isPLHomeomorphOn hηab).isPolyhedron
  have hCD : v '' C ⊆ u '' D := by
    rintro _ ⟨z, ⟨r, hr, rfl⟩, rfl⟩
    exact hclosed r hr
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn g u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hcomp : IsPLHomeomorphOn (g ∘ v) C ((g ∘ v) '' C) :=
    (hv.mono_of_polyhedron hC (hCA.trans hAQ)).isPLHomeomorphOn_invFunOn_comp hC hu
      (hCD.trans (image_mono hDP))
  have hval : ∀ z ∈ C, u (g (v z)) = v z :=
    fun z hz => hright (image_mono hDP (hCD ⟨z, hz, rfl⟩))
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (by norm_num : (0 : ℝ) < 1) hab
  let γ := (g ∘ v) ∘ η ∘ φ
  have hγ : IsPLHomeomorphOn γ (Icc 0 1) ((g ∘ v) '' C) :=
    (hφ.trans hηab).trans hcomp
  have hγ0 : γ 0 = g (v (η a)) := by simp only [γ, Function.comp_apply, hφ0]
  have hγ1 : γ 1 = g (v (η b)) := by simp only [γ, Function.comp_apply, hφ1]
  have haC : η a ∈ C := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hbC : η b ∈ C := ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  have h0J : u (γ 0) ∈ J := by rw [hγ0, hval _ haC]; exact haJ
  have h1J : u (γ 1) ∈ J := by rw [hγ1, hval _ hbC]; exact hbJ
  refine ⟨(g ∘ v) '' C, γ, hγ, ?_, ?_, h0J, h1J, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hCD ⟨y, hy, rfl⟩
    change g (v y) ∈ D
    rw [← hzy, hleft (hDP hz)]
    exact hz
  · rintro z ⟨y, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hCA hr, (hval r hr).symm⟩
  · apply Subset.antisymm
    · rintro z ⟨⟨y, ⟨r, hr, rfl⟩, rfl⟩, hzJ⟩
      by_cases hra : r = a
      · exact Or.inl (by rw [hra]; exact hγ0.symm)
      by_cases hrb : r = b
      · exact Or.inr (by rw [hrb]; exact hγ1.symm)
      have hr' : r ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hr.1 (Ne.symm hra), lt_of_le_of_ne hr.2 hrb⟩
      have hrJ : (v ∘ η) r ∈ J := by
        change u (g (v (η r))) ∈ J at hzJ
        rwa [hval _ ⟨r, hr, rfl⟩] at hzJ
      exact ((hinside hr').2 hrJ).elim
    · intro z hz
      refine ⟨(pair_subset (hγ.bijOn.mapsTo (by norm_num))
        (hγ.bijOn.mapsTo (by norm_num))) hz, ?_⟩
      rcases hz with rfl | rfl
      · exact h0J
      · exact h1J

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLModelArcCuts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLModelCircleCrosscut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_model_circle_crosscut_ending_on_boundary_arc
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
    {u v : E3 → M} {P Q D B R : Set E3} {T : Set M} {β : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hv : IsPLHomeomorphInto 3 v Q)
    (hQ : IsPLSphere 1 Q) (hQT : v '' Q ⊆ T)
    (hD : IsPolyhedron D) (hDP : D ⊆ P)
    (hboundary : u '' D ∩ closure (T \ u '' D) = u '' (B ∪ R))
    (hβ : IsPLHomeomorphOn β (Icc 0 1) B) (hBP : B ⊆ P) (hRP : R ⊆ P)
    (hBR : B ∩ R = {β 0, β 1})
    (hrel : Disjoint (v '' Q) (u '' B) ∨ u '' B ⊆ v '' Q)
    (hfinite : (v '' Q ∩ u '' R).Finite) (hnot : ¬ v '' Q ⊆ u '' D)
    (hmeet : (v '' Q ∩ (u '' D \ u '' (B ∪ R))).Nonempty) :
    ∃ (A : Set E3) (α : ℝ → E3), IsPLHomeomorphOn α (Icc 0 1) A ∧
      u '' A ⊆ v '' Q ∧ A ⊆ D ∧
      A ∩ (B ∪ R) = {α 0, α 1} ∧ ({α 0, α 1} : Set E3) ⊆ R := by
  classical
  obtain ⟨x, ⟨z, hzQ, hzx⟩, hxD, hxJ⟩ := hmeet
  have hDc : IsClosed (u '' D) :=
    (hD.isCompact.image_of_continuousOn (hu.continuousOn.mono hDP)).isClosed
  have hsource : ∃ (C : Set E3) (η : ℝ → E3), IsPLHomeomorphOn η (Icc 0 1) C ∧
      C ⊆ Q ∧ x ∈ v '' C ∧ (v '' C ∩ u '' (B ∪ R)) ⊆ u '' R ∧
      (v (η 0) ∈ u '' (B ∪ R) ∨ v (η 0) ∉ u '' D) ∧
      (v (η 1) ∈ u '' (B ∪ R) ∨ v (η 1) ∉ u '' D) := by
    rcases hrel with hdis | hBF
    · obtain ⟨K, hK, hKeq⟩ := continuousOn_iff_isClosed.mp hv.continuousOn _ hDc
      have hnotK : ¬ Q ⊆ K := by
        intro hQK
        apply hnot
        rintro y ⟨r, hr, rfl⟩
        exact (hKeq.symm.subset ⟨hQK hr, hr⟩).1
      obtain ⟨C, η, hη, hCQ, hzC, hη0, hη1⟩ :=
        exists_arc_through_point_with_endpoints_outside hQ hK hnotK hzQ
      refine ⟨C, η, hη, hCQ, ⟨z, hzC, hzx⟩, ?_, Or.inr ?_, Or.inr ?_⟩
      · rintro y ⟨hyC, hy⟩
        rw [image_union] at hy
        exact hy.resolve_left fun hyB => disjoint_left.mp hdis (image_mono hCQ hyC) hyB
      · intro h
        exact hη0 (hKeq.subset ⟨h, hCQ (hη.bijOn.mapsTo (by norm_num))⟩).1
      · intro h
        exact hη1 (hKeq.subset ⟨h, hCQ (hη.bijOn.mapsTo (by norm_num))⟩).1
    · let g := Function.invFunOn v Q
      let K := (g ∘ u) '' B
      have hBpoly : IsPolyhedron B :=
        ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hβ).isPolyhedron
      have hcomp : IsPLHomeomorphOn (g ∘ u) B K :=
        (hu.mono_of_polyhedron hBpoly hBP).isPLHomeomorphOn_invFunOn_comp hBpoly hv hBF
      have hright : RightInvOn g v (v '' Q) := hv.injOn.bijOn_image.invOn_invFunOn.2
      have hKQ : K ⊆ Q := by
        rintro y ⟨r, hr, rfl⟩
        exact hv.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hBF ⟨r, hr, rfl⟩)
      have hval : ∀ r ∈ B, v (g (u r)) = u r :=
        fun r hr => hright (hBF ⟨r, hr, rfl⟩)
      have hβ0 : v (((g ∘ u) ∘ β) 0) = u (β 0) :=
        hval _ (hβ.bijOn.mapsTo (by norm_num))
      have hβ1 : v (((g ∘ u) ∘ β) 1) = u (β 1) :=
        hval _ (hβ.bijOn.mapsTo (by norm_num))
      have hKimage : v '' K = u '' B := by
        rw [image_image]
        exact image_congr fun r hr => hval r hr
      obtain ⟨C, η, hη, hη0, hη1, hcover, hinter⟩ :=
        exists_complementary_arc_of_isPLSphere_one hQ (hβ.trans hcomp) hKQ
      have hCQ : C ⊆ Q := subset_union_right.trans hcover.subset
      have hzC : z ∈ C := (hcover.symm.subset hzQ).resolve_left fun hzK =>
        hxJ ((image_mono subset_union_left) (hKimage ▸ ⟨z, hzK, hzx⟩))
      have hBC : u '' B ∩ v '' C = {u (β 0), u (β 1)} := by
        rw [← hKimage, ← hv.injOn.image_inter hKQ hCQ, hinter, image_pair, hβ0, hβ1]
      have hendsR : ({u (β 0), u (β 1)} : Set M) ⊆ u '' R := by
        rw [← image_pair]
        exact image_mono (hBR.symm.subset.trans inter_subset_right)
      refine ⟨C, η, hη, hCQ, ⟨z, hzC, hzx⟩, ?_, Or.inl ?_, Or.inl ?_⟩
      · rintro y ⟨hyC, hy⟩
        rw [image_union] at hy
        exact hy.elim (fun hyB => hendsR (hBC.subset ⟨hyB, hyC⟩)) id
      · rw [hη0, hβ0]
        exact image_mono subset_union_right (hendsR (by simp))
      · rw [hη1, hβ1]
        exact image_mono subset_union_right (hendsR (by simp))
  obtain ⟨C, η, hη, hCQ, hxC, hCJ, h0, h1⟩ := hsource
  have hCfin : (v '' C ∩ u '' (B ∪ R)).Finite := hfinite.subset fun y hy =>
    ⟨image_mono hCQ hy.1, hCJ hy⟩
  obtain ⟨A, α, hα, hAD, hAC, hα0, hα1, hAL⟩ :=
    exists_model_subarc_of_finite_boundary_intersection hu hv hη hCQ
      ((image_mono hCQ).trans hQT) hD hDP hboundary hCfin h0 h1 ⟨x, hxC, hxD, hxJ⟩
  have hAP : A ⊆ P := hAD.trans hDP
  have hαR : ({α 0, α 1} : Set E3) ⊆ R := by
    intro y hy
    have hyA := (pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy
    have huyJ : u y ∈ u '' (B ∪ R) := by
      rcases hy with rfl | rfl
      · exact hα0
      · exact hα1
    have huyR := hCJ ⟨hAC ⟨y, hyA, rfl⟩, huyJ⟩
    obtain ⟨z, hz, hzy⟩ := huyR
    exact hu.injOn (hRP hz) (hAP hyA) hzy ▸ hz
  refine ⟨A, α, hα, hAC.trans (image_mono hCQ), hAD, ?_, hαR⟩
  apply Subset.antisymm
  · rintro y ⟨hyA, hy⟩
    exact hAL.subset ⟨hyA, ⟨y, hy, rfl⟩⟩
  · intro y hy
    exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy, Or.inr (hαR hy)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLModelCircleCrosscut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnCrosscut.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34_model_trace_crosscut_in_return_disk
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (e : Section34EdgeIndex 𝒦 𝒦') {P B R D : Set E3} {u : E3 → M₂}
    {β : ℝ → E3} {q : (Fin 3 → ℝ) → E3}
    (hu : IsPLHomeomorphInto 3 u P) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hBF : B ⊆ u ⁻¹' fblBd s) (hR : R ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e)
    (hBR : B ∩ R = {β 0, β 1})
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hqB : q '' stdSimplexBoundary 2 = B ∪ R) (hDP : D ⊆ P)
    (hDloc : D ⊆ u ⁻¹' (section34VertexBallImage srcBd f₁ w ∩
      frontier (⋃ v, section34VertexBallImage src f₁ v)))
    (hother : ∀ d : Section34EdgeIndex 𝒦 𝒦', d ≠ e →
      Disjoint D (u ⁻¹' section34SplitDiskImage src f₁ d))
    (hdirty : ((D \ (B ∪ R)) ∩ ⋃ t : Section34SimplexIndex 𝒦 3,
      u ⁻¹' fblBd t).Nonempty) :
    ∃ (t : Section34SimplexIndex 𝒦 3) (A : Set E3) (α : ℝ → E3),
      IsPLHomeomorphOn α (Icc 0 1) A ∧ A ⊆ u ⁻¹' fblBd t ∧ A ⊆ D ∧
      A ∩ (B ∪ R) = {α 0, α 1} ∧ ({α 0, α 1} : Set E3) ⊆ R \ {β 0, β 1} := by
  classical
  have hf₁ := hgraph.2.2.1
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hDpoly : IsPolyhedron D := (IsPLBall.isPolyhedron ⟨q, hq⟩)
  have hboundaryD : B ∪ R ⊆ D := by
    rw [← hqB, ← hq.image_eq]
    exact image_mono fun x hx => hx.1
  have hBD : B ⊆ D := subset_union_left.trans hboundaryD
  have hRD : R ⊆ D := subset_union_right.trans hboundaryD
  have hBP : B ⊆ P := hBD.trans hDP
  have hRP : R ⊆ P := hRD.trans hDP
  have hBN : B ⊆ u ⁻¹' frontier (⋃ v, section34VertexBallImage src f₁ v) :=
    fun x hx => (hDloc (hBD hx)).2
  obtain ⟨x, hxD, hxF⟩ := hdirty
  obtain ⟨t, hxt⟩ := mem_iUnion.mp hxF
  obtain ⟨Q, v, hQ, hv, himageQ, hfrontQ⟩ :=
    exists_section34FaceTorus_intrinsic_model hcut hgraph t
  obtain ⟨ι, hι, F, hF, -, hmodeltrace, hactual, hdis, htrace, -⟩ :=
    exists_finite_section34Trace_model_circles hcut hf₁ hinv t hQ hv himageQ hfrontQ
  let _ := hι
  have hFQ : ∀ i, F i ⊆ Q := fun i y hy => hQ.isPolyhedron.isClosed.frontier_subset
    ((hmodeltrace.symm.subset (mem_iUnion.mpr ⟨i, hy⟩)).1)
  have hFT : ∀ i, v '' F i ⊆ fblBd t ∩
      frontier (⋃ z, section34VertexBallImage src f₁ z) :=
    fun i y hy => htrace.symm.subset (mem_iUnion.mpr ⟨i, hy⟩)
  obtain ⟨j, hxj⟩ := mem_iUnion.mp (htrace.subset ⟨hxt, (hDloc hxD.1).2⟩)
  have hjno : ¬ v '' F j ⊆ u '' D := by
    intro hjD
    exact hinv.not_circle_subset_vertexBall_of_no_compression hcut hgraph hnc t w
      (hactual j) (hFT j)
      (hjD.trans (image_subset_iff.mpr fun y hy => hV.boundary_subset (hDloc hy).1))
  have hrel : Disjoint (v '' F j) (u '' B) ∨ u '' B ⊆ v '' F j := by
    by_cases hts : t = s
    · have hBU : u '' B ⊆ ⋃ i, v '' F i := by
        rintro y ⟨z, hz, rfl⟩
        exact htrace.subset ⟨hts.symm ▸ hBF hz, hBN hz⟩
      have hpair : (range (fun i => v '' F i)).PairwiseDisjoint id := by
        rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hik
        exact hdis (fun heq => hik (congrArg (fun i => v '' F i) heq))
      have hBconn : IsConnected B :=
        ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hβ).isConnected
      have hBc : IsConnected (u '' B) := hBconn.image u (hu.continuousOn.mono hBP)
      obtain ⟨G, ⟨hGF, hBG⟩, -⟩ :=
        existsUnique_subset_of_isConnected_of_finite_closed_partition hBc
          (finite_range (fun i => v '' F i))
          (by rintro _ ⟨i, rfl⟩; exact (hactual i).isCompact.isClosed) hpair
          (by simpa only [sUnion_range] using hBU)
      obtain ⟨i, rfl⟩ := hGF
      by_cases hji : j = i
      · exact Or.inr (hji.symm ▸ hBG)
      · exact Or.inl ((hdis hji).mono_right hBG)
    · refine Or.inl (disjoint_left.mpr ?_)
      rintro y hyF ⟨z, hz, rfl⟩
      exact (hFT j hyF).2.2 (hinv.2.2.2.1 t s hts
        ⟨(hinv.1 t).boundary_subset (hFT j hyF).1,
          (hinv.1 s).boundary_subset (hBF hz)⟩)
  have hfinite : (v '' F j ∩ u '' R).Finite :=
    (hinv.2.2.2.2.2.2.2.1 t).subset (by
      rintro y ⟨hyF, z, hz, rfl⟩
      exact ⟨(hFT j hyF).1, mem_iUnion.mpr ⟨e, hR hz⟩⟩)
  have hcell : IsPLCellOn 2 (u '' D) (u '' (B ∪ R)) :=
    ⟨D, q, u, hq, hu.mono_of_polyhedron hDpoly hDP, rfl, by rw [hqB]⟩
  have hβ0 : β 0 ∈ B := hβ.bijOn.mapsTo (by norm_num)
  have hβ0R : β 0 ∈ R := (hBR.symm.subset (by simp : β 0 ∈ {β 0, β 1})).2
  have hwe : w.1 ⊆ e.1 := hcut.subset_of_mem_splitDiskImage hf₁.injOn
    ((hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset (hR hβ0R))
    (hV.boundary_subset (hDloc (hBD hβ0)).1)
  have hboundary : u '' D ∩ closure
      (frontier (⋃ z, section34VertexBallImage src f₁ z) \ u '' D) = u '' (B ∪ R) :=
    hcut.inter_closure_frontier_sdiff_return_disk hf₁ w e hwe hcell
      (image_subset_iff.mpr hDloc) (fun d hd => disjoint_left.mpr (by
        rintro y ⟨z, hz, rfl⟩ hy
        exact disjoint_left.mp (hother d hd) hz hy))
  have hxnot : u x ∉ u '' (B ∪ R) := by
    rintro ⟨z, hz, hzx⟩
    exact hxD.2 (hu.injOn (hboundaryD.trans hDP hz) (hDP hxD.1) hzx ▸ hz)
  obtain ⟨A, α, hα, hAF, hAD, hAL, hαR⟩ :=
    exists_model_circle_crosscut_ending_on_boundary_arc hu
      (hv.mono_of_polyhedron (hF j).isPolyhedron (hFQ j)) (hF j)
      (fun y hy => (hFT j hy).2) hDpoly hDP hboundary hβ hBP hRP hBR hrel hfinite
      hjno ⟨u x, hxj, ⟨x, hxD.1, rfl⟩, hxnot⟩
  have hAP : A ⊆ P := hAD.trans hDP
  have hcorner : ∀ γ : ℝ → E3, IsPLHomeomorphOn γ (Icc 0 1) A →
      ({γ 0, γ 1} : Set E3) = {α 0, α 1} → γ 0 ∉ ({β 0, β 1} : Set E3) := by
    intro γ hγ hγends hp
    have hpA : γ 0 ∈ A := hγ.bijOn.mapsTo (by norm_num)
    have hpF : u (γ 0) ∈ v '' F j := hAF ⟨γ 0, hpA, rfl⟩
    have hpB : γ 0 ∈ B := (pair_subset (hβ.bijOn.mapsTo (by norm_num))
      (hβ.bijOn.mapsTo (by norm_num))) hp
    have hBFj : u '' B ⊆ v '' F j := hrel.resolve_left fun hd =>
      disjoint_left.mp hd hpF ⟨γ 0, hpB, rfl⟩
    have hpγ := hR (hαR (hγends.subset (by simp : γ 0 ∈ {γ 0, γ 1})))
    obtain ⟨c, -, hpc, hc⟩ := hinv.2.2.2.2.2.1 t e (u (γ 0))
      ⟨(hFT j hpF).1, hpγ⟩
    have hAB : A ∩ B ⊆ {γ 0, γ 1} :=
      fun y hy => hγends.symm.subset (hAL.subset ⟨hy.1, Or.inl hy.2⟩)
    have hAJ : A ⊆ u ⁻¹' (fblBd t ∩
        frontier (⋃ z, section34VertexBallImage src f₁ z)) :=
      fun y hy => hFT j (hAF ⟨y, hy, rfl⟩)
    have hBJ : B ⊆ u ⁻¹' (fblBd t ∩
        frontier (⋃ z, section34VertexBallImage src f₁ z)) :=
      fun y hy => hFT j (hBFj ⟨y, hy, rfl⟩)
    have hAV : A ⊆ u ⁻¹' section34VertexBallImage src f₁ w :=
      fun y hy => hV.boundary_subset (hDloc (hAD hy)).1
    have hBV : B ⊆ u ⁻¹' section34VertexBallImage src f₁ w :=
      fun y hy => hV.boundary_subset (hDloc (hBD hy)).1
    rcases hp with hp0 | hp1
    · exact hcut.ne_initial_points_of_model_arcs_in_vertex_ball hf₁ w e hu hγ hβ
        hAP hBP hAJ hBJ hAV hBV hAB hpγ hpc hc hp0
    · exact hcut.ne_initial_points_of_model_arcs_in_vertex_ball hf₁ w e hu hγ
        (isPLHomeomorphOn_comp_one_sub hβ) hAP hBP hAJ hBJ hAV hBV hAB hpγ hpc hc
        (by simpa only [sub_zero, mem_singleton_iff] using hp1)
  have h0 := hcorner α hα rfl
  have h1 : α 1 ∉ ({β 0, β 1} : Set E3) := by
    have hr := hcorner (fun t => α (1 - t)) (isPLHomeomorphOn_comp_one_sub hα)
      (by simp only [sub_zero, sub_self, pair_comm])
    simpa only [sub_zero] using hr
  exact ⟨t, A, α, hα, (fun y hy => (hFT j (hAF ⟨y, hy, rfl⟩)).1), hAD, hAL,
    pair_subset ⟨hαR (by simp), h0⟩ ⟨hαR (by simp), h1⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnCrosscut.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnOperations.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34BigonSlide_of_returning_model_trace_arc
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (s : Section34SimplexIndex 𝒦 3) (w : Section34VertexIndex 𝒦 𝒦')
    (e : Section34EdgeIndex 𝒦 𝒦') {P B : Set E3} {u : E3 → M₂} {β : ℝ → E3}
    (hu : IsPLHomeomorphInto 3 u P)
    (hVP : section34VertexBallImage src f₁ w ⊆ u '' P)
    (hβ : IsPLHomeomorphOn β (Icc 0 1) B) (hBP : B ⊆ P)
    (hBF : B ⊆ u ⁻¹' fblBd s) (hBS : B ⊆ u ⁻¹' section34VertexBallImage srcBd f₁ w)
    (hBN : B ⊆ u ⁻¹' frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hends : ({β 0, β 1} : Set E3) ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e)
    (hmeet : B ∩ u ⁻¹' (⋃ d, section34SplitDiskImage src f₁ d) = {β 0, β 1}) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
        (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
        (section34SplitDiskImage srcBd f₁) fblBd t := by
  have hf₁ := hgraph.2.2.1
  obtain ⟨R₀, D₀, q₀, δ₀, hδ₀, hδ₀0, hδ₀1, hR₀, hBR₀, hq₀, hq₀B,
    hD₀P, hD₀loc, hD₀E, hother⟩ :=
    exists_section34_model_return_disk_avoiding_split_disks hcut hf₁ hinv s w e hu hVP
      hβ hBP hBF hBS hBN hends hmeet (fun J hJ hJV hJN t hwt hJF hJE =>
        exists_section34_vertex_disk_of_disjoint_face_trace_model hinv hcut hgraph
          t w hwt hJ hJV hJN hJF hJE)
  let g := Function.invFunOn u P
  let S := g '' section34VertexBallImage srcBd f₁ w
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  obtain ⟨r, hr, hrS⟩ := hV.exists_isPLHomeomorphOn_invFunOn hu hVP
  have hS : IsPLSphere 2 S := by
    change IsPLSphere 2 (g '' section34VertexBallImage srcBd f₁ w)
    rw [hrS]
    exact hr.isPLSphere_image_stdSimplexBoundary
  have hD₀S : D₀ ⊆ S := fun x hx => ⟨u x, (hD₀loc hx).1, hleft (hD₀P hx)⟩
  apply exists_section34BigonSlide_of_model_return_disk_crosscuts hcut hf₁ hinv s w e
    hu hS hβ hBF hδ₀ hδ₀0 hδ₀1 hR₀ hBR₀ hq₀ hq₀B hD₀S hD₀P hD₀loc hD₀E hother
  intro t B R D q β δ hβ hBF _ _ _ hRR₀ hBR hq hqB hDD₀ _ hdirty
  exact exists_section34_model_trace_crosscut_in_return_disk hcut hgraph hinv hnc t w e
    hu hβ hBF (hRR₀.trans hR₀) hBR hq hqB (hDD₀.trans hD₀P) (hDD₀.trans hD₀loc)
    (fun d hd => (hother d hd).mono_left hDD₀) hdirty

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicReturnOperations.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianReturnCharts.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem surjective_fundamentalGroup_map_homeomorph
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (y : Y) :
    Function.Surjective (FundamentalGroup.map (e : C(Y, Z)) y) := by
  have h := (fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv y (e y) rfl).2
  change Function.Surjective (FundamentalGroup.mapOfEq (e : C(Y, Z))
    (rfl : e y = e y)) at h
  have heq : FundamentalGroup.mapOfEq (e : C(Y, Z)) (rfl : e y = e y) =
      FundamentalGroup.map (e : C(Y, Z)) y := by
    ext u
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [heq] at h

private theorem product_fiber_mem_iff
    {E : Type*} [TopologicalSpace E] {M Q X : Set E}
    (φ : (M × Q) ≃ₜ X) (q : Q) (x : X) :
    (x : E) ∈ range (fun m : M => (φ (m, q) : E)) ↔ (φ.symm x).2 = q := by
  constructor
  · rintro ⟨m, hm⟩
    have hmx : φ (m, q) = x := Subtype.ext hm
    rw [← hmx, φ.symm_apply_apply]
  · intro hx
    refine ⟨(φ.symm x).1, ?_⟩
    have heq : ((φ.symm x).1, q) = φ.symm x := Prod.ext rfl hx.symm
    change (φ ((φ.symm x).1, q) : E) = (x : E)
    rw [heq, φ.apply_symm_apply]

private theorem surjective_fundamentalGroup_circle_conjugate
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (eY : loopCircle ≃ₜ Y) (eZ : loopCircle ≃ₜ Z) (f : C(Y, Z))
    (hf : ∀ y, Function.Surjective (FundamentalGroup.map f y)) :
    Function.Surjective (FundamentalGroup.map
      ((eZ.symm : C(Z, loopCircle)).comp (f.comp (eY : C(loopCircle, Y)))) 0) := by
  intro u
  obtain ⟨v, hv⟩ := surjective_fundamentalGroup_map_homeomorph eZ.symm (f (eY 0)) u
  obtain ⟨w, hw⟩ := hf (eY 0) v
  obtain ⟨z, hz⟩ := surjective_fundamentalGroup_map_homeomorph eY 0 w
  refine ⟨z, ?_⟩
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.map z.toPath
    ((eZ.symm : C(Z, loopCircle)).comp (f.comp (eY : C(loopCircle, Y))))) = u
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  change FundamentalGroup.map (eZ.symm : C(Z, loopCircle)) (f (eY 0))
    (FundamentalGroup.map f (eY 0) (FundamentalGroup.map (eY : C(loopCircle, Y)) 0 z)) = u
  rw [hz, hw, hv]

theorem exists_returning_arc_of_primitive_longitude_in_charts
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
    {ι : Type*} [Finite ι] {J M Q X P : Set E3} {u : E3 → N}
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q) (hX : IsPolyhedron X)
    (hu : IsPLHomeomorphInto 3 u P) (hXP : X ⊆ P)
    (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    (hcross : ∀ i x, x ∈ (u '' J) ∩
      (u '' range (fun m : M => (φ (m, q i) : E3))) →
      ∃ c : OpenPartialHomeomorph N E3, x ∈ c.source ∧
        HasPLCurveCrossingOnAt (c '' ((u '' X) ∩ c.source))
          (c '' ((u '' J) ∩ c.source))
          (c '' ((u '' range (fun m : M => (φ (m, q i) : E3))) ∩ c.source)) (c x))
    (honto : ∀ x : J, Function.Surjective (FundamentalGroup.map
      (ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
        (⟨inclusion hJX, continuous_inclusion hJX⟩ : C(J, X)))) x))
    (hmore : ∃ i, (J ∩ range (fun m : M => (φ (m, q i) : E3))).Nontrivial) :
    ∃ (i : ι) (B : Set E3) (γ : ℝ → E3), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E3) ⊆ range (fun m : M => (φ (m, q i) : E3)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E3))) = {γ 0, γ 1} := by
  obtain ⟨eJ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  obtain ⟨eQ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hQ
  let π : C(J, Q) := ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
    ⟨inclusion hJX, continuous_inclusion hJX⟩)
  let ρ : C(loopCircle, loopCircle) :=
    (eQ.symm : C(Q, loopCircle)).comp (π.comp (eJ : C(loopCircle, J)))
  have hρonto : Function.Surjective (FundamentalGroup.map ρ 0) :=
    surjective_fundamentalGroup_circle_conjugate eJ eQ π honto
  obtain ⟨F, hlift, hperiod⟩ := exists_primitive_real_lift ρ hρonto
  have hproj (t : ℝ) : eQ (F t : loopCircle) = π (eJ (t : loopCircle)) := by
    rw [hlift]
    exact eQ.apply_symm_apply _
  have huX : IsPLHomeomorphInto 3 u X :=
    (hu.isPLOn.mono_of_isPolyhedron hX hXP).isPLHomeomorphInto_of_isCompact
      hX.isCompact (hu.injOn.mono hXP)
  have huJpl := hu.isPLOn.mono_of_isPolyhedron hJ.isPolyhedron (hJX.trans hXP)
  have huJ : IsPLHomeomorphInto 3 u J :=
    huJpl.isPLHomeomorphInto_of_isCompact hJ.isPolyhedron.isCompact
      (hu.injOn.mono (hJX.trans hXP))
  let v := huX.compactModelHomeomorph hX.isCompact
  let w := huJ.compactModelHomeomorph hJ.isPolyhedron.isCompact
  let p : ℝ → u '' J := fun t => w (eJ (t : loopCircle))
  let ψ : (u '' X) → Q := fun y => (φ.symm (v.symm y)).2
  have hp : IsLocalHomeomorph p := w.isLocalHomeomorph.comp
    (eJ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
  have hψ : Continuous ψ := continuous_snd.comp (φ.symm.continuous.comp v.symm.continuous)
  have hψopen : IsOpenMap ψ := isOpenMap_snd.comp
    (φ.symm.isOpenMap.comp v.symm.isOpenMap)
  have hactualproj (t : ℝ) :
      ψ ⟨p t, (image_mono hJX) (p t).property⟩ = eQ (F t : loopCircle) := by
    change (φ.symm (v.symm
      (v ⟨eJ (t : loopCircle), hJX (eJ (t : loopCircle)).property⟩))).2 = _
    rw [v.symm_apply_apply]
    exact (hproj t).symm
  have hno : ∀ t i, eQ (F t : loopCircle) = q i → ¬ IsLocalExtr F t := by
    intro t i ht
    have hpoint : (eJ (t : loopCircle) : E3) ∈
        range (fun m : M => (φ (m, q i) : E3)) :=
      (product_fiber_mem_iff φ (q i) _).mpr ((hproj t).symm.trans ht)
    obtain ⟨c, hpc, hc⟩ := hcross i (p t)
      ⟨(p t).property, mem_image_of_mem u hpoint⟩
    apply HasPLCurveCrossingOnAt.not_isLocalExtr_lift_in_chart c hpc hc (image_mono hJX)
      ψ hψ hψopen hp (fun r : ℝ => eQ (r : loopCircle))
      (eQ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
      F F.continuous hactualproj
    intro y
    rw [ht]
    constructor
    · intro hy
      let m := (φ.symm (v.symm y)).1
      have hφ : φ (m, q i) = v.symm y := by
        rw [← hy]
        exact φ.apply_symm_apply _
      refine ⟨(φ (m, q i) : E3), ⟨m, rfl⟩, ?_⟩
      exact congrArg Subtype.val ((congrArg v hφ).trans (v.apply_symm_apply y))
    · rintro ⟨z, ⟨m, hm⟩, hzy⟩
      have hv : v (φ (m, q i)) = y := Subtype.ext ((congrArg u hm).trans hzy)
      have hcoord := congrArg (fun z : u '' X => (φ.symm (v.symm z)).2) hv
      simpa only [v.symm_apply_apply, φ.symm_apply_apply] using hcoord.symm
  exact exists_returning_arc_of_periodic_longitude_lift hJ φ hJX q eJ eQ F hproj
    hperiod hno hmore

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianReturnCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicExcessCrossingsReturn.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_intrinsic_returning_arc_of_excess_meridian_crossings
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hJ : IsPLSphere 1 J) (hJΘ : J ⊆ frontier P)
    (hJu : IsPolyhedralSphere (n := 3) 1 (u '' J))
    (hJT : u '' J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hcarry : CarriesFirstHomologyOnto (u '' J)
      (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hmore : ∃ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 ∧
      ((u '' J) ∩ section34SplitDiskImage srcBd f₁ e).Nontrivial) :
    ∃ (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
      (B : Set E3) (α : ℝ → E3),
      Section34Incident w.1 s.1 ∧ Section34Incident e.1 s.1 ∧
      IsPLHomeomorphOn α (Icc 0 1) B ∧ B ⊆ J ∧
      B ⊆ u ⁻¹' section34VertexBallImage srcBd f₁ w ∧
      ({α 0, α 1} : Set E3) ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e ∧
      B ∩ u ⁻¹' (⋃ d, section34SplitDiskImage src f₁ d) = {α 0, α 1} := by
  classical
  have hf₁ := hgraph.2.2.1
  let I := {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1}
  have hIfin : ({e : Section34EdgeIndex 𝒦 𝒦' | Section34Incident e.1 s.1}).Finite :=
    finite_setOf_section34Incident_graphIndex hcut.2.1 (graphSkeletonSpace 𝒦) 2 s.2.1
  let _ : Finite I := hIfin.to_subtype
  have hΘP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  have hJP : J ⊆ P := hJΘ.trans hΘP
  have hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
    rw [hu.image_frontier_of_isCompact hP.isPolyhedron.isCompact, hUP]
  obtain ⟨M, Q, f, hf, p, _, _, _, hQ, _, hmarked, honto, -⟩ :=
    exists_primitive_intrinsic_marked_meridian_coordinates hcut hf₁ s hP hu hUP
      hJ hJΘ hcarry
  let φ := (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hfiber (i : I) : range (fun m : M => (φ (m, p i) : E3)) =
      g '' section34SplitDiskImage srcBd f₁ i.1 := by
    rw [hmarked i]
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨((m : E3), (p i : E3)), ⟨m.property, rfl⟩, rfl⟩
    · rintro ⟨⟨m, q⟩, ⟨hm, hq⟩, rfl⟩
      have hq' : q = (p i : E3) := mem_singleton_iff.mp hq
      subst q
      exact ⟨⟨m, hm⟩, rfl⟩
  have hrimP (i : I) : section34SplitDiskImage srcBd f₁ i.1 ⊆ u '' P := by
    rw [hUP]
    exact (hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset.trans
      (hcut.splitDiskImage_subset_faceTorus hf₁ s i.1 i.2)
  have himage (i : I) : u '' range (fun m : M => (φ (m, p i) : E3)) =
      section34SplitDiskImage srcBd f₁ i.1 := by
    rw [hfiber]
    apply Subset.antisymm
    · rintro _ ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      rwa [hu.injOn.bijOn_image.invOn_invFunOn.2 (hrimP i hy)]
    · intro y hy
      exact ⟨g y, ⟨y, hy, rfl⟩, hu.injOn.bijOn_image.invOn_invFunOn.2 (hrimP i hy)⟩
  have hcross : ∀ i : I, ∀ x ∈ (u '' J) ∩
      (u '' range (fun m : M => (φ (m, p i) : E3))),
      ∃ c : OpenPartialHomeomorph M₂ E3, x ∈ c.source ∧
        HasPLCurveCrossingOnAt (c '' ((u '' frontier P) ∩ c.source))
          (c '' ((u '' J) ∩ c.source))
          (c '' ((u '' range (fun m : M => (φ (m, p i) : E3))) ∩ c.source)) (c x) := by
    intro i x hx
    rw [himage i] at hx ⊢
    rw [hfront]
    obtain ⟨c, -, hxc, hc⟩ :=
      hinv.curve_crossing_face_torus_in_chart hcut hgraph s hJu hJT i.1 hx
    exact ⟨c, hxc, hc⟩
  have hmore' : ∃ i : I,
      (J ∩ range (fun m : M => (φ (m, p i) : E3))).Nontrivial := by
    obtain ⟨e, he, a, ha, b, hb, hab⟩ := hmore
    obtain ⟨x, hx, rfl⟩ := ha.1
    obtain ⟨y, hy, rfl⟩ := hb.1
    refine ⟨⟨e, he⟩, x, ⟨hx, ?_⟩, y, ⟨hy, ?_⟩, fun hxy => hab (congrArg u hxy)⟩
    · rw [hfiber]
      exact ⟨u x, ha.2, hleft (hJP hx)⟩
    · rw [hfiber]
      exact ⟨u y, hb.2, hleft (hJP hy)⟩
  obtain ⟨i, B, α, hα, hBJ, hends, hmeet⟩ :=
    exists_returning_arc_of_primitive_longitude_in_charts hJ hQ
      hP.isPLTorus_frontier.1 hu hΘP φ hJΘ p hcross honto hmore'
  have hends' : ({α 0, α 1} : Set E3) ⊆
      u ⁻¹' section34SplitDiskImage srcBd f₁ i.1 := by
    intro x hx
    exact (himage i).subset (mem_image_of_mem u (hends hx))
  have hBtrace : B ⊆ u ⁻¹' (fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v)) :=
    fun x hx => hJT (mem_image_of_mem u (hBJ hx))
  have hBE : B ∩ u ⁻¹' (⋃ d, section34SplitDiskImage src f₁ d) = {α 0, α 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxE⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hxE
      have hinc : Section34Incident d.1 s.1 := by
        by_contra hd
        exact disjoint_left.mp (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ s d hd)
          ((hinv.1 s).boundary_subset (hBtrace hxB).1) hxd
      have hbd : u x ∈ section34SplitDiskImage srcBd f₁ d := by
        by_contra hx
        exact (hBtrace hxB).2.2
          (hcut.splitDiskImage_sdiff_subset_interior_vertexBallImages hf₁ d ⟨hxd, hx⟩)
      apply hmeet.subset
      refine ⟨hxB, mem_iUnion.mpr ⟨⟨d, hinc⟩, ?_⟩⟩
      rw [hfiber]
      exact ⟨u x, hbd, hleft (hJP (hBJ hxB))⟩
    · intro x hx
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hx,
        mem_iUnion.mpr ⟨i.1, (hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset
          (hends' hx)⟩⟩
  obtain ⟨w, hwinc, hw⟩ := hcut.exists_vertex_boundary_of_model_arc_avoiding_split_disks
    hf₁ s hu hUP hα (hBJ.trans hJP) (fun x hx => (hBtrace hx).2) (by
      intro d
      apply disjoint_left.mpr
      rintro x ⟨hxB, hxends⟩ hxd
      exact hxends (hBE.subset ⟨hxB, mem_iUnion.mpr ⟨d, hxd⟩⟩))
  exact ⟨w, i.1, B, α, hwinc, i.2, hα, hBJ, hw, hends', hBE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicExcessCrossingsReturn.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicExcessCrossings.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem exists_section34BigonSlide_of_excess_meridian_crossings
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hnc : ∀ t, ¬ Section34Compression 𝒦 𝒦' (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) fbl fblBd t)
    (s : Section34SimplexIndex 𝒦 3) {P J : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hJ : IsPLSphere 1 J) (hJΘ : J ⊆ frontier P)
    (hJu : IsPolyhedralSphere (n := 3) 1 (u '' J))
    (hJT : u '' J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v))
    (hcarry : CarriesFirstHomologyOnto (u '' J)
      (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hmore : ∃ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 ∧
      ((u '' J) ∩ section34SplitDiskImage srcBd f₁ e).Nontrivial) :
    ∃ t : Section34SimplexIndex 𝒦 3,
      Section34BigonSlide 𝒦 𝒦' (section34VertexBallImage src f₁)
        (section34VertexBallImage srcBd f₁) (section34SplitDiskImage src f₁)
        (section34SplitDiskImage srcBd f₁) fblBd t := by
  obtain ⟨w, e, B, α, hwinc, _, hα, hBJ, hBS, hends, hmeet⟩ :=
    exists_intrinsic_returning_arc_of_excess_meridian_crossings hinv hcut hgraph s
      hP hu hUP hJ hJΘ hJu hJT hcarry hmore
  have hVP : section34VertexBallImage src f₁ w ⊆ u '' P := by
    rw [hUP]
    exact fun x hx => mem_section34FaceTorus_iff.mpr ⟨w, hwinc, hx⟩
  have hBP : B ⊆ P := hBJ.trans (hJΘ.trans hP.isPolyhedron.isClosed.frontier_subset)
  have hBtrace : B ⊆ u ⁻¹' (fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v)) :=
    fun x hx => hJT (mem_image_of_mem u (hBJ hx))
  exact exists_section34BigonSlide_of_returning_model_trace_arc hcut hgraph hinv hnc s w e
    hu hVP hα hBP (fun x hx => (hBtrace hx).1) hBS (fun x hx => (hBtrace hx).2) hends hmeet

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicExcessCrossings.lean ======
