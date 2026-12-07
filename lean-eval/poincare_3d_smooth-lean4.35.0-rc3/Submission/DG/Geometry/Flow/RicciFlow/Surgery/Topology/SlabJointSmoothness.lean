-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabTimeTranslation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ClosedSlabProducer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabJointSmoothness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import Submission.DG.Geometry.Flow.RicciFlow.Solution.IntervalTransport
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.Compact
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedOrientedStage
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import Submission.DG.Geometry.Metric.Sphere.Round.Metric
import Submission.DG.Topology.Manifold.SphereOrientation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabTimeTranslation.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}}

private local instance : IsManifold ThreeModel 1 P.Carrier :=
  IsManifold.of_le (I := ThreeModel) (M := P.Carrier) (n := ∞) (by decide)

theorem MetricSmoothUpTo.timeTranslate {g : ℝ → P.Metric} {J J' : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) (a : ℝ)
    (hJ : MapsTo (fun t => t - a) J' J) :
    P.MetricSmoothUpTo (fun t => g (t - a)) J' := by
  intro p t ht
  obtain ⟨U, hU, hp, hUb, V, hV, htV, A, hA, hEq⟩ := hg p (t - a) (hJ ht)
  refine ⟨U, hU, hp, hUb, (fun s : ℝ => s - a) ⁻¹' V,
    hV.preimage (continuous_id.sub continuous_const), htV,
    (fun z i j => A (z.1 - a, z.2) i j), ?_, ?_⟩
  · intro i j
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod ThreeModel) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
        (fun z : ℝ × P.Carrier => (z.1 - a, z.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    exact (hA i j).comp hmap.contMDiffOn (fun z hz => ⟨hz.1, hz.2⟩)
  · intro s hs x hx i j
    exact hEq (s - a) ⟨hs.1, hJ hs.2⟩ x hx i j

private def translatedFlow {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    (a : ℝ) (D' : RealTimeInterval) :
    SolutionOn (I := ThreeModel) (M := P.Carrier) D' :=
  (S.timeShift (-a)).cast D'

private theorem translatedFlow_metric_eq {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) D)
    (a : ℝ) (D' : RealTimeInterval) :
    (translatedFlow S a D').base.metric = fun t => S.base.metric (t - a) := rfl

private theorem translatedFlow_equation {D D' : RealTimeInterval}
    {S : SolutionOn (I := ThreeModel) (M := P.Carrier) D}
    (hS : IsSolutionOn S) (a : ℝ)
    (hcarrier : D'.carrier = {t | t - a ∈ D.carrier})
    (hregular : D'.regular = {t | t - a ∈ D.regular}) :
    IsSolutionOn (translatedFlow S a D') := by
  apply isSolutionOn_cast (isSolutionOn_timeShift hS (-a))
  · rw [hcarrier]
    ext t
    simp only [RealTimeInterval.timeShift_carrier, mem_ofPred_eq, sub_eq_add_neg]
  · rw [hregular]
    ext t
    simp only [RealTimeInterval.timeShift_regular, mem_ofPred_eq, sub_eq_add_neg]

private theorem preimage_Ico_translate (s e a : ℝ) :
    Ico (s + a) (e + a) = {t | t - a ∈ Ico s e} := by
  ext t
  simp only [mem_Ico, mem_ofPred_eq]
  constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]

private theorem preimage_Ioo_translate (s e a : ℝ) :
    Ioo (s + a) (e + a) = {t | t - a ∈ Ioo s e} := by
  ext t
  simp only [mem_Ioo, mem_ofPred_eq]
  constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]

private theorem preimage_Icc_translate (s e a : ℝ) :
    Icc (s + a) (e + a) = {t | t - a ∈ Icc s e} := by
  ext t
  simp only [mem_Icc, mem_ofPred_eq]
  constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]

def IncomingSlab.timeTranslate {s e : ℝ} (G : P.IncomingSlab s e) (a : ℝ) :
    P.IncomingSlab (s + a) (e + a) where
  lt := add_lt_add_left G.lt a
  flow := translatedFlow G.flow a _
  equation := translatedFlow_equation G.equation a
    (preimage_Ico_translate s e a) (preimage_Ioo_translate s e a)
  smoothUpTo := by
    simpa only [translatedFlow_metric_eq] using G.smoothUpTo.timeTranslate a
      (show MapsTo (fun t => t - a) (Ico (s + a) (e + a)) (Ico s e) from
        fun t ht => by rwa [preimage_Ico_translate s e a] at ht)

def ClosedSlab.timeTranslate {s e : ℝ} (G : P.ClosedSlab s e) (a : ℝ) :
    P.ClosedSlab (s + a) (e + a) where
  lt := add_lt_add_left G.lt a
  flow := translatedFlow G.flow a _
  equation := translatedFlow_equation G.equation a
    (preimage_Icc_translate s e a) (preimage_Ioo_translate s e a)
  smoothUpTo := by
    simpa only [translatedFlow_metric_eq] using G.smoothUpTo.timeTranslate a
      (show MapsTo (fun t => t - a) (Icc (s + a) (e + a)) (Icc s e) from
        fun t ht => by rwa [preimage_Icc_translate s e a] at ht)

@[simp] theorem IncomingSlab.timeTranslate_metric {s e : ℝ}
    (G : P.IncomingSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric t = G.flow.base.metric (t - a) := rfl

@[simp] theorem ClosedSlab.timeTranslate_metric {s e : ℝ}
    (G : P.ClosedSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric t = G.flow.base.metric (t - a) := rfl

theorem IncomingSlab.timeTranslate_metric_add {s e : ℝ}
    (G : P.IncomingSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric (t + a) = G.flow.base.metric t := by
  rw [timeTranslate_metric, add_sub_cancel_right]

theorem ClosedSlab.timeTranslate_metric_add {s e : ℝ}
    (G : P.ClosedSlab s e) (a t : ℝ) :
    (G.timeTranslate a).flow.base.metric (t + a) = G.flow.base.metric t := by
  rw [timeTranslate_metric, add_sub_cancel_right]

theorem IncomingSlab.timeTranslate_initial_metric {s e : ℝ}
    (G : P.IncomingSlab s e) (a : ℝ) :
    (G.timeTranslate a).flow.base.metric (s + a) = G.flow.base.metric s :=
  G.timeTranslate_metric_add a s

theorem ClosedSlab.timeTranslate_initial_metric {s e : ℝ}
    (G : P.ClosedSlab s e) (a : ℝ) :
    (G.timeTranslate a).flow.base.metric (s + a) = G.flow.base.metric s :=
  G.timeTranslate_metric_add a s

@[simp] theorem IncomingSlab.timeTranslate_riemannNorm {s e : ℝ}
    (G : P.IncomingSlab s e) (a t : ℝ) (x : P.Carrier) :
    (G.timeTranslate a).riemannNorm t x = G.riemannNorm (t - a) x := rfl

theorem IncomingSlab.timeTranslate_singularEndpoint_iff {s e : ℝ}
    (G : P.IncomingSlab s e) (a : ℝ) :
    (G.timeTranslate a).SingularEndpoint ↔ G.SingularEndpoint := by
  constructor
  · intro h L hL d hd
    have hd' : d + a ∈ Ico (s + a) (e + a) :=
      ⟨add_le_add_left hd.1 a, add_lt_add_left hd.2 a⟩
    obtain ⟨t, ht, x, hx⟩ := h L hL (d + a) hd'
    refine ⟨t - a, ⟨?_, ?_⟩, x, ?_⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · simpa only [timeTranslate_riemannNorm] using hx
  · intro h L hL d hd
    have hd' : d - a ∈ Ico s e := by
      constructor <;> linarith [hd.1, hd.2]
    obtain ⟨t, ht, x, hx⟩ := h L hL (d - a) hd'
    refine ⟨t + a, ⟨?_, ?_⟩, x, ?_⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · simpa only [timeTranslate_riemannNorm, add_sub_cancel_right] using hx

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabTimeTranslation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ClosedSlabProducer.lean ======
section


noncomputable section
open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

variable {P : OrientedThreeStage.{u}}

theorem chartVector_contMDiffOn (P : OrientedThreeStage.{u}) (p : P.Carrier) (i : Fin 3) :
    ContMDiffOn ThreeModel (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x : P.Carrier => TotalSpace.mk' ThreeSpace x (P.chartVector p x i))
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet := by
  have hiff :=
    ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p)).contMDiffOn_section_baseSet_iff
      (IB := ThreeModel) (n := ∞) (s := fun x => P.chartVector p x i)
  refine hiff.mpr ?_
  have hconst : ContMDiffOn ThreeModel 𝓘(ℝ, ThreeSpace) ∞
      (fun _ : P.Carrier => EuclideanSpace.single i (1 : ℝ))
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet := contMDiffOn_const
  refine hconst.congr ?_
  intro x hx
  have h := (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).apply_mk_symm hx
    (EuclideanSpace.single i (1 : ℝ))
  rw [chartVector, Trivialization.symmL_apply _ hx]
  exact congrArg Prod.snd h

theorem chartVector_metric_contMDiffOn (P : OrientedThreeStage.{u}) (g : ℝ → P.Metric)
    {K : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (K ×ˢ (Set.univ : Set P.Carrier)))
    (p : P.Carrier) (i j : Fin 3) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × P.Carrier =>
        (g q.1).inner q.2 (P.chartVector p q.2 i) (P.chartVector p q.2 j))
      (K ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet) := by
  have hmetric := hg.mono (fun q hq => ⟨hq.1, Set.mem_univ q.2⟩ :
    K ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet ⊆
      K ×ˢ (Set.univ : Set P.Carrier))
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun q : ℝ × P.Carrier => TotalSpace.mk' ThreeSpace q.2 (P.chartVector p q.2 i))
      (K ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet) :=
    (P.chartVector_contMDiffOn p i).comp contMDiffOn_snd (fun _ hq => hq.2)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun q : ℝ × P.Carrier => TotalSpace.mk' ThreeSpace q.2 (P.chartVector p q.2 j))
      (K ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet) :=
    (P.chartVector_contMDiffOn p j).comp contMDiffOn_snd (fun _ hq => hq.2)
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := ThreeSpace) (F₂ := ThreeSpace)
    (F₃ := ℝ)
    (E₁ := TangentSpace ThreeModel (M := P.Carrier))
    (E₂ := TangentSpace ThreeModel (M := P.Carrier))
    (E₃ := Bundle.Trivial P.Carrier ℝ) (b := fun q : ℝ × P.Carrier => q.2) hmetric hv hw
  intro q hq
  have h := happ q hq
  rw [Bundle.contMDiffWithinAt_totalSpace] at h
  exact h.2

theorem MetricSmoothUpTo.of_contMDiffOn (P : OrientedThreeStage.{u}) (g : ℝ → P.Metric)
    {J K : Set ℝ} (hK : IsOpen K) (hJK : J ⊆ K)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (K ×ˢ (Set.univ : Set P.Carrier))) :
    P.MetricSmoothUpTo g J := by
  intro p t ht
  refine ⟨(trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet,
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).open_baseSet,
    FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace ThreeModel) p, subset_rfl,
    K, hK, hJK ht,
    fun q i j => (g q.1).inner q.2 (P.chartVector p q.2 i) (P.chartVector p q.2 j), ?_, ?_⟩
  · exact fun i j => P.chartVector_metric_contMDiffOn g hg p i j
  · intro s hs x hx i j
    rfl

theorem MetricSmoothUpTo.of_contMDiffOn_Ico (P : OrientedThreeStage.{u}) (g : ℝ → P.Metric)
    {a b d : ℝ} (hab : a < b) (hbd : b < d)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (Ico a d ×ˢ (Set.univ : Set P.Carrier))) :
    P.MetricSmoothUpTo g (Icc a b) := by
  classical
  intro p t ht
  have hpiece : ∀ i j : Fin 3, ∃ (U : Set P.Carrier) (A : ℝ × P.Carrier → ℝ),
      IsOpen U ∧ p ∈ U ∧
      U ⊆ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞ (fun q => A q)
        ((Set.univ : Set ℝ) ×ˢ U) ∧
      ∀ s ∈ Icc a b, ∀ x ∈ U,
        A (s, x) = (g s).inner x (P.chartVector p x i) (P.chartVector p x j) := by
    intro i j
    let c : OpenPartialHomeomorph P.Carrier ThreeSpace :=
      { toPartialEquiv := extChartAt ThreeModel p
        open_source := isOpen_extChartAt_source p
        open_target := isOpen_extChartAt_target p
        continuousOn_toFun := continuousOn_extChartAt p
        continuousOn_invFun := continuousOn_extChartAt_symm p }
    have hp : p ∈ c.source := mem_extChartAt_source p
    have hcsymm : ContMDiffOn 𝓘(ℝ, ThreeSpace) ThreeModel ∞ (fun z => c.symm z) c.target :=
      contMDiffOn_extChartAt_symm p
    let hh : ℝ → ThreeSpace → ℝ := fun r z =>
      (g (a + r)).inner (c.symm z) (P.chartVector p (c.symm z) i)
        (P.chartVector p (c.symm z) j)
    have hf : ContDiffOn ℝ ∞ (Function.uncurry hh) (Icc 0 (b - a) ×ˢ c.target) := by
      rw [← contMDiffOn_iff_contDiffOn]
      have hmap : ContMDiffOn (𝓘(ℝ, ℝ × ThreeSpace)) (𝓘(ℝ, ℝ).prod ThreeModel) ∞
          (fun z : ℝ × ThreeSpace => (a + z.1, c.symm z.2)) (Icc 0 (b - a) ×ˢ c.target) :=
        (((contDiff_const (c := a)).add contDiff_fst).contMDiff.contMDiffOn).prodMk
          (hcsymm.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2))
      exact (P.chartVector_metric_contMDiffOn g hg p i j).comp hmap (fun z hz => by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · linarith [hz.1.1]
        · linarith [hz.1.2, hbd]
        · change c.symm z.2 ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet
          rw [TangentBundle.trivializationAt_baseSet,
            ← extChartAt_source (I := ThreeModel) (x := p)]
          exact c.map_target hz.2)
    obtain ⟨fext, V₀, hV₀, hfext, heq⟩ :=
      DifferentialGeometry.Analysis.borel_interval_extend_param hh (b - a) (sub_pos.mpr hab)
        c.target (c p) (by rw [c.open_target.interior_eq]; exact c.map_source hp) hf
    obtain ⟨V, hVV₀, hVopen, hpV⟩ := mem_nhds_iff.mp hV₀
    refine ⟨c.source ∩ c ⁻¹' V, fun q => fext (q.1 - a) (c q.2),
      c.isOpen_inter_preimage hVopen, ⟨hp, hpV⟩, ?_, ?_, ?_⟩
    · intro x hx
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := ThreeModel) (x := p)]
      exact hx.1
    · have hfe : ContMDiffOn (𝓘(ℝ, ℝ × ThreeSpace)) 𝓘(ℝ, ℝ) ∞
          (Function.uncurry fext) ((Set.univ : Set ℝ) ×ˢ V) :=
        hfext.contMDiffOn.mono (Set.prod_mono Subset.rfl hVV₀)
      have hct : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ThreeSpace) ∞
          (fun q : ℝ × P.Carrier => c q.2)
          ((Set.univ : Set ℝ) ×ˢ (c.source ∩ c ⁻¹' V)) :=
        (contMDiffOn_extChartAt (I := ThreeModel) (x := p)).comp contMDiff_snd.contMDiffOn
          (fun _ hq => by
            rw [← extChartAt_source (I := ThreeModel) (x := p)]
            exact hq.2.1)
      have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ × ThreeSpace) ∞
          (fun q : ℝ × P.Carrier => (q.1 - a, c q.2))
          ((Set.univ : Set ℝ) ×ˢ (c.source ∩ c ⁻¹' V)) :=
        ((contMDiff_fst.sub contMDiff_const).contMDiffOn).prodMk_space hct
      exact hfe.comp hc (fun q hq => ⟨mem_univ _, hq.2.2⟩)
    · intro s hs x hx
      have hsV : s - a ∈ Icc 0 (b - a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h1 : fext (s - a) (c x) = (g (a + (s - a))).inner (c.symm (c x))
          (P.chartVector p (c.symm (c x)) i) (P.chartVector p (c.symm (c x)) j) :=
        heq (s - a) hsV (c x) (hVV₀ hx.2)
      change fext (s - a) (c x) =
        (g s).inner x (P.chartVector p x i) (P.chartVector p x j)
      rw [h1, show a + (s - a) = s by ring, c.left_inv hx.1]
  choose U A hUopen hpU hUbase hA hAeq using hpiece
  have hWopen : IsOpen (⋂ i : Fin 3, ⋂ j : Fin 3, U i j) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hUopen i j
  have hpW : p ∈ ⋂ i : Fin 3, ⋂ j : Fin 3, U i j :=
    mem_iInter.mpr fun i => mem_iInter.mpr fun j => hpU i j
  have hWsub : ∀ i j : Fin 3, (⋂ i : Fin 3, ⋂ j : Fin 3, U i j) ⊆ U i j := by
    intro i j x hx
    exact (mem_iInter.mp (mem_iInter.mp hx i)) j
  refine ⟨⋂ i : Fin 3, ⋂ j : Fin 3, U i j, hWopen, hpW,
    fun x hx => hUbase 0 0 (hWsub 0 0 hx), Set.univ, isOpen_univ, mem_univ t,
    fun q i j => A i j q, ?_, ?_⟩
  · intro i j
    exact (hA i j).mono (Set.prod_mono Subset.rfl (hWsub i j))
  · intro s hs x hx i j
    exact hAeq i j s hs.2 x (hWsub i j hx)

end OrientedThreeStage

namespace OrientedThreeStage.ClosedSlab

variable {P : OrientedThreeStage.{u}}

def ofClosedOpen (P : OrientedThreeStage.{u}) {a b d : ℝ} (had : a < d)
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) (RealTimeInterval.closedOpen a d had))
    (hS : IsSolutionOn (I := ThreeModel) S)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (Ico a d ×ˢ (Set.univ : Set P.Carrier)))
    (hab : a < b) (hbd : b < d) : P.ClosedSlab a b := by
  refine ⟨hab, S.timeRestrict (RealTimeInterval.closed a b hab.le), ?_, ?_⟩
  · exact isSolutionOn_timeRestrict hS
      (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hbd⟩)
      (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hbd.le⟩)
  · exact MetricSmoothUpTo.of_contMDiffOn_Ico P S.base.metric hab hbd hg

end OrientedThreeStage.ClosedSlab

namespace OrientedThreeStage.IncomingSlab

def ofClosedOpen (P : OrientedThreeStage.{u}) {a s d : ℝ} (had : a < d)
    (S : SolutionOn (I := ThreeModel) (M := P.Carrier) (RealTimeInterval.closedOpen a d had))
    (hS : IsSolutionOn (I := ThreeModel) S)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (S.base.metric q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (Ico a d ×ˢ (Set.univ : Set P.Carrier)))
    (has : a < s) (hsd : s < d) : P.IncomingSlab a s := by
  refine ⟨has, S.timeRestrict (RealTimeInterval.closedOpen a s has), ?_, ?_⟩
  · exact isSolutionOn_timeRestrict hS
      (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hsd.le⟩)
      (fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hsd.le⟩)
  · exact MetricSmoothUpTo.mono (MetricSmoothUpTo.of_contMDiffOn_Ico P S.base.metric has hsd hg)
      (fun t ht => ⟨ht.1, ht.2.le⟩)

end OrientedThreeStage.IncomingSlab

theorem exists_closedSlab_of_metric (P : OrientedThreeStage.{u}) (g : P.Metric) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ ∃ S : P.ClosedSlab a b, S.flow.base.metric a = g := by
  obtain ⟨d, had, Q, hinit, -, hjoint, -⟩ :=
    exists_completeBoundedCurvatureSolutionOn_from_time_of_compact (I := ThreeModel)
      (M := P.Carrier) g a
  obtain ⟨b, hab, hbd⟩ := exists_between had
  exact ⟨b, hab,
    OrientedThreeStage.ClosedSlab.ofClosedOpen P had Q.solution Q.isSolution hjoint hab hbd,
    hinit⟩

theorem exists_closedSlab_duration_uniform_start_time
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ,
      ∃ S : P.ClosedSlab a (a + δ), S.flow.base.metric a = g := by
  obtain ⟨δ, hδ, S, hS⟩ := exists_closedSlab_of_metric P g 0
  refine ⟨δ, hδ, fun a => ?_⟩
  have h : ∃ S' : P.ClosedSlab (0 + a) (δ + a),
      S'.flow.base.metric a = g := by
    refine ⟨S.timeTranslate a, ?_⟩
    rw [OrientedThreeStage.ClosedSlab.timeTranslate_metric, sub_self]
    exact hS
  rw [zero_add, add_comm δ a] at h
  exact h


theorem exists_incomingSlab_of_metric (P : OrientedThreeStage.{u}) (g : P.Metric) (a : ℝ) :
    ∃ s : ℝ, a < s ∧ Nonempty (P.IncomingSlab a s) := by
  obtain ⟨d, had, Q, -, -, hjoint, -⟩ :=
    exists_completeBoundedCurvatureSolutionOn_from_time_of_compact (I := ThreeModel)
      (M := P.Carrier) g a
  obtain ⟨s, has, hsd⟩ := exists_between had
  exact ⟨s, has,
    ⟨OrientedThreeStage.IncomingSlab.ofClosedOpen P had Q.solution Q.isSolution hjoint has
      hsd⟩⟩

def threeSphereStage : OrientedThreeStage where
  Carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation :=
    TangentOrientationSection.ofManifoldOrientation (sphereOrientation 3 (by decide))

theorem nonempty_threeSphereStage : Nonempty threeSphereStage.Carrier := by
  change Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  refine Set.nonempty_coe_sort.mpr ?_
  exact (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4))) (r := 1)).mpr
    (by norm_num)

theorem exists_closedSlab_threeSphere (a : ℝ) :
    ∃ b : ℝ, a < b ∧ Nonempty (threeSphereStage.ClosedSlab a b) := by
  obtain ⟨b, hab, S, -⟩ := exists_closedSlab_of_metric threeSphereStage
    (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) a
  exact ⟨b, hab, ⟨S⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ClosedSlabProducer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabJointSmoothness.lean ======
section


noncomputable section
open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}}

private theorem inner_chartVector_sum (g : P.Metric) (p y : P.Carrier) (v w : ThreeSpace) :
    g.inner y ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ y v)
      ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ y w) =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * w j *
        g.inner y (P.chartVector p y i) (P.chartVector p y j) := by
  classical
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v).symm
    convert h using 1; ext; simp
  have hw : w = ∑ i : Fin 3, w i • EuclideanSpace.single i (1 : ℝ) := by
    have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr w).symm
    convert h using 1; ext; simp
  have hev : e.symmL ℝ y v = ∑ i : Fin 3, v i • P.chartVector p y i := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, chartVector, e]
  have hew : e.symmL ℝ y w = ∑ i : Fin 3, w i • P.chartVector p y i := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, chartVector, e]
  rw [hev, hew]
  have hL : g.inner y (∑ i : Fin 3, v i • P.chartVector p y i) =
      ∑ i : Fin 3, v i • g.inner y (P.chartVector p y i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hL, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  ring

private theorem inCoordinates_metric_eq_chartVector_sum
    (g : P.Metric) (p : P.Carrier) {y : P.Carrier}
    (hy : y ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)
    (v w : ThreeSpace) :
    ContinuousLinearMap.inCoordinates ThreeSpace (TangentSpace ThreeModel)
      (ThreeSpace →L[ℝ] ℝ) (fun y : P.Carrier => TangentSpace ThreeModel y →L[ℝ] ℝ)
      p y p y (g.inner y) v w =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * w j *
        g.inner y (P.chartVector p y i) (P.chartVector p y j) := by
  have hyR : y ∈ (trivializationAt ℝ (Bundle.Trivial P.Carrier ℝ) p).baseSet := mem_univ y
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
    (F₁ := ThreeSpace) (F₂ := ThreeSpace) (F₃ := ℝ)
    (E₁ := TangentSpace ThreeModel) (E₂ := TangentSpace ThreeModel)
    (E₃ := Bundle.Trivial P.Carrier ℝ)
    (x₀ := p) (x := y) (ϕ := g.inner y) (v := v) (w := w) hy hy hyR]
  rw [(trivializationAt ℝ (Bundle.Trivial P.Carrier ℝ) p).coe_linearMapAt_of_mem hyR]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy v, ← Trivialization.symmL_apply (R := ℝ) _ hy w]
  exact inner_chartVector_sum g p y v w

theorem MetricSmoothUpTo.jointContMDiffOn {g : ℝ → P.Metric} {J : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.Carrier => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set P.Carrier)) := by
  classical
  intro q hq
  obtain ⟨U, hU, hxU, hUb, V, hV, htV, A, hA, heq⟩ := hg q.2 q.1 hq.1
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise
  intro v
  apply contMDiffWithinAt_clm_of_pointwise
  intro w
  have hs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ) ∞
      (fun z : ℝ × P.Carrier => ∑ i : Fin 3, ∑ j : Fin 3, v i * w j * A z i j)
      (J ×ˢ univ) q := by
    have hlocal : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ) ∞
        (fun z : ℝ × P.Carrier => ∑ i : Fin 3, ∑ j : Fin 3, v i * w j * A z i j)
        (V ×ˢ U) :=
      fun z hz => ContMDiffWithinAt.sum fun i _ =>
        ContMDiffWithinAt.sum fun j _ => contMDiffWithinAt_const.mul (hA i j z hz)
    exact (hlocal q ⟨htV, hxU⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((hV.prod hU).mem_nhds ⟨htV, hxU⟩))
  apply hs.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hV.prod hU).mem_nhds ⟨htV, hxU⟩)] with z hz hzu
    rw [inCoordinates_metric_eq_chartVector_sum (g z.1) q.2 (hUb hzu.2)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [heq z.1 ⟨hzu.1, hz.1⟩ z.2 hzu.2 i j]
  · rw [inCoordinates_metric_eq_chartVector_sum (g q.1) q.2 (hUb hxU)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [heq q.1 ⟨htV, hq.1⟩ q.2 hxU i j]

theorem MetricSmoothUpTo.restrictOpen_jointContMDiffOn
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (U : TopologicalSpace.Opens P.Carrier) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × U => (⟨q.2, ((g q.1).restrictOpen U).inner q.2⟩ :
        TotalSpace (ThreeSpace →L[ℝ] ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set U)) := by
  let _ : IsManifold ThreeModel 1 U := IsManifold.of_le (n := ∞) (by decide)
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on (I := ThreeModel)
    (fun t => (g t).restrictOpen U) J
  intro p i j
  refine chartGramMatrix_joint_contMDiffOn_of_parametric_pullback (I := ThreeModel)
    (J := ThreeModel) g J hg.jointContMDiffOn
    (fun t => (g t).restrictOpen U) (fun _ y => (y : P.Carrier))
    (contMDiff_subtype_val.comp contMDiff_snd) ?_ p i j
  intro t _ x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner,
    DifferentialGeometry.mfderiv_subtype_val_apply, DifferentialGeometry.mfderiv_subtype_val_apply]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabJointSmoothness.lean ======
