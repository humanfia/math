-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabSpatialJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabTerminalConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.IteratedComponents
import Submission.DG.Geometry.Metric.Restriction
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabEndpoints
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Restriction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabSpatialJets.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable (P : OrientedThreeStage.{u})

theorem spatialLift_contMDiffOn {U : Set P.Carrier} {V : Set ℝ}
    (X : (x : P.Carrier) → TangentSpace ThreeModel x)
    (hX : ContMDiffOn ThreeModel (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => TotalSpace.mk' ThreeSpace x (X x)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      ((𝓘(ℝ, ℝ).prod ThreeModel).prod 𝓘(ℝ, ℝ × ThreeSpace)) ∞
      (fun q : ℝ × P.Carrier =>
        (⟨q, (0, X q.2)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod ThreeModel) (ℝ × P.Carrier)))
      (V ×ˢ U) := by
  have hzero : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × P.Carrier =>
        (⟨q.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (V ×ˢ U) :=
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp
      contMDiff_fst).contMDiffOn
  have hspace : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
      (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun q : ℝ × P.Carrier => TotalSpace.mk' ThreeSpace q.2 (X q.2)) (V ×ˢ U) :=
    hX.comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2)
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hzero.prodMk hspace)

theorem spatialDerivative_contMDiffOn {U : Set P.Carrier} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (f : ℝ × P.Carrier → ℝ)
    (X : (x : P.Carrier) → TangentSpace ThreeModel x)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞ f (V ×ˢ U))
    (hX : ContMDiffOn ThreeModel (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => TotalSpace.mk' ThreeSpace x (X x)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × P.Carrier =>
        mvfderiv (I := ThreeModel) (fun x => f (q.1, x)) q.2 (X q.2)) (V ×ˢ U) := by
  have hlift := P.spatialLift_contMDiffOn (V := V) X hX
  have hderiv : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × P.Carrier =>
        mvfderiv (I := 𝓘(ℝ, ℝ).prod ThreeModel) f q (0, X q.2)) (V ×ˢ U) :=
    fun q hq => (contMDiffAt_mvfderiv_apply (hV.prod hU) hq hf hlift).contMDiffWithinAt
  apply hderiv.congr
  intro q hq
  have hdf := (hf.contMDiffAt ((hV.prod hU).mem_nhds hq)).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply q.2 hdf
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (X q.2)
  simp only [id_eq, mfderiv_prod_right] at hchain
  exact hchain

theorem spatialIterCovComp_contMDiffOn {U : Set P.Carrier} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) {r : ℕ}
    (frame : Fin 3 → (x : P.Carrier) → TangentSpace ThreeModel x)
    (chr : P.Carrier → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (base : ℝ × P.Carrier → (Fin r → Fin 3) → ℝ)
    (hframe : ∀ d, ContMDiffOn ThreeModel (ThreeModel.prod 𝓘(ℝ, ThreeSpace)) ∞
      (fun x => TotalSpace.mk' ThreeSpace x (frame d x)) U)
    (hchr : ∀ d i j, ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞ (fun x => chr x d i j) U)
    (hbase : ∀ m, ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q => base q m) (V ×ˢ U)) (a : ℕ) :
    ∀ n : Fin (r + a) → Fin 3,
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × P.Carrier => iterCovComp (I := ThreeModel) frame chr
          (fun x => base (q.1, x)) a q.2 n) (V ×ˢ U) := by
  induction a with
  | zero => exact hbase
  | succ a ih =>
    intro n
    change ContMDiffOn _ _ ∞
      (fun q : ℝ × P.Carrier =>
        mvfderiv (I := ThreeModel)
          (fun x => iterCovComp (I := ThreeModel) frame chr
            (fun y => base (q.1, y)) a x (Fin.tail n)) q.2 (frame (n 0) q.2) -
        ∑ s : Fin (r + a), ∑ p : Fin 3,
          chr q.2 (n 0) (Fin.tail n s) p *
            iterCovComp (I := ThreeModel) frame chr (fun y => base (q.1, y))
              a q.2 (Function.update (Fin.tail n) s p)) (V ×ˢ U)
    refine (P.spatialDerivative_contMDiffOn hU hV _ _
      (ih (Fin.tail n)) (hframe (n 0))).sub ?_
    intro q hq
    refine ContMDiffWithinAt.sum fun s _ => ContMDiffWithinAt.sum fun p _ => ?_
    have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × P.Carrier => chr q.2 (n 0) (Fin.tail n s) p) (V ×ˢ U) :=
      (hchr (n 0) (Fin.tail n s) p).comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2)
    exact (hc.mul (ih (Function.update (Fin.tail n) s p))) q hq

theorem localFrame_christoffel_contMDiffOn (p : P.Carrier) (gRef : P.Metric)
    (b : Module.Basis (Fin 3) ℝ ThreeSpace) :
    let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
    ∀ i j k : Fin 3, ContMDiffOn ThreeModel 𝓘(ℝ, ℝ) ∞
      (fun x => christoffelSymbolInFrame (leviCivitaConnectionOfMetric gRef)
        (e.localFrame b) (e.isLocalFrameOn_localFrame_baseSet ThreeModel 1 b) x i j k)
      e.baseSet := by
  intro e i j k
  have hf := e.isLocalFrameOn_localFrame_baseSet ThreeModel ∞ b
  have hcov := leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally gRef
  have hD := (hcov e.open_baseSet).contMDiff (by
    simpa using hf.contMDiffOn j)
  have hA := hD.clm_bundle_apply (hf.contMDiffOn i)
  exact contMDiffOn_baseSet_localFrameCoeff (e := e) b hA k

private theorem localFrame_euclidean_eq_chartVector (p x : P.Carrier)
    (hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)
    (i : Fin 3) :
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i x = P.chartVector p x i := by
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  change _ = (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ x _
  rw [Trivialization.symmL_apply _ hx]
  simp [Trivialization.basisAt]

theorem MetricSmoothUpTo.exists_covariantComponent_extension
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (gRef : P.Metric) (p : P.Carrier) {t : ℝ} (ht : t ∈ J) (a : ℕ) :
    let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let frame := e.localFrame b
    let chr := fun x => christoffelSymbolInFrame (leviCivitaConnectionOfMetric gRef)
      frame (e.isLocalFrameOn_localFrame_baseSet ThreeModel 1 b) x
    ∃ U : Set P.Carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ e.baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∃ A : ℝ × P.Carrier → (Fin (2 + a) → Fin 3) → ℝ,
          (∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q => A q n) (V ×ˢ U)) ∧
          ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ n,
            A (s, x) n = iterCovComp (I := ThreeModel) frame chr
              (frameComp0S (metricTensorField (g s)) frame) a x n := by
  intro e b frame chr
  obtain ⟨U, hU, hpU, hUb, V, hV, htV, B, hB, heq⟩ := hg p t ht
  let base : ℝ × P.Carrier → (Fin 2 → Fin 3) → ℝ :=
    fun q n => B q (n 0) (n 1)
  let A : ℝ × P.Carrier → (Fin (2 + a) → Fin 3) → ℝ :=
    fun q n => iterCovComp (I := ThreeModel) frame chr (fun x => base (q.1, x)) a q.2 n
  refine ⟨U, hU, hpU, hUb, V, hV, htV, A, ?_, ?_⟩
  · exact P.spatialIterCovComp_contMDiffOn hU hV frame chr base
      (fun i => ((e.isLocalFrameOn_localFrame_baseSet ThreeModel ∞ b).contMDiffOn i).mono hUb)
      (fun i j k => (P.localFrame_christoffel_contMDiffOn p gRef b i j k).mono hUb)
      (fun n => hB (n 0) (n 1)) a
  · intro s hs x hx n
    apply congrFun (iterCovComp_congr_on (I := ThreeModel) hU frame chr (fun y hy => ?_) a x hx) n
    funext m
    change B (s, y) (m 0) (m 1) =
      (g s).inner y (frame (m 0) y) (frame (m 1) y)
    rw [heq s hs y hy]
    dsimp only [frame, e, b]
    rw [localFrame_euclidean_eq_chartVector P p y (hUb hy),
      localFrame_euclidean_eq_chartVector P p y (hUb hy)]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabSpatialJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabTerminalConvergence.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable (P : OrientedThreeStage.{u})

private theorem metricCovDeriv_frame_eq (g gRef : P.Metric) (a : ℕ)
    (frame : Fin 3 → (x : P.Carrier) → TangentSpace ThreeModel x)
    {U : Set P.Carrier} (hframe : IsLocalFrameOn ThreeModel ThreeSpace 1 frame U)
    (hU : IsOpen U) {x : P.Carrier} (hx : x ∈ U) (n : Fin (a + 2) → Fin 3) :
    metricCovDeriv g gRef a x (fun k => frame (n k) x) =
      iterCovComp (I := ThreeModel) frame
        (fun y => christoffelSymbolInFrame (leviCivitaConnectionOfMetric gRef) frame hframe y)
        (frameComp0S (metricTensorField g) frame) a x (fun k => n (acEquiv a k)) := by
  rw [metricCovDeriv_eq_covDerivOfField, covDerivOfField_eq_iterCov,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  exact (iterCovComp_eq_iterCov gRef (metricTensorField g) frame hframe hU a hx _).symm

theorem MetricSmoothUpTo.metricDerivNorm_continuousOn
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (gInf gRef : P.Metric) (a : ℕ) :
    ContinuousOn (fun q : ℝ × P.Carrier => metricDerivNorm a (g q.1) gInf gRef q.2)
      (J ×ˢ univ) := by
  intro q hq
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) q.2
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let frame := e.localFrame b
  obtain ⟨U, hU, hqU, hUb, V, hV, hqV, A, hA, hEq⟩ :=
    hg.exists_covariantComponent_extension P gRef q.2 hq.1 a
  have hRef : tensor0SFamilyContinuousOnSet 2 (V ∩ J)
      (fun _ x => metricTensorField gRef x) :=
    (metricTensorField gRef).contMDiff.continuous.comp continuous_snd
  have hInf : tensor0SFamilyContinuousOnSet (a + 2) (V ∩ J)
      (fun _ x => metricCovDeriv gInf gRef a x) :=
    (metricCovDeriv gInf gRef a).contMDiff.continuous.comp continuous_snd
  have hlocal : ContinuousOn
      (fun z : ℝ × P.Carrier => metricDerivNorm a (g z.1) gInf gRef z.2)
      ((V ∩ J) ×ˢ U) := by
    have hc : Continuous (fun z : ↥((V ∩ J) ×ˢ U) =>
        normSq0S gRef z.1.2 (a + 2) (metricDiffCovDerivAt a (g z.1.1) gInf gRef z.1.2)) := by
      refine P.normSq_continuous_in_frame (Q := ↥((V ∩ J) ×ˢ U)) q.2 b
        (fun z => z.1.2) (fun _ => gRef) (fun z => metricDiffCovDerivAt a (g z.1.1) gInf gRef z.1.2)
        (fun z => hUb z.2.2) ?_ ?_
      · intro i j
        have h := continuousOn_iff_continuous_domRestrict.mp
          ((P.tensorFamily_frame_continuousOn hRef q.2 b ![i, j]).mono
            (show (V ∩ J) ×ˢ U ⊆ (V ∩ J) ×ˢ e.baseSet from fun _ hz => ⟨hz.1, hUb hz.2⟩))
        simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h
      · intro n
        have hFirst := (hA (fun k => n (acEquiv a k))).continuousOn.mono
          (show (V ∩ J) ×ˢ U ⊆ V ×ˢ U from fun _ hz => ⟨hz.1.1, hz.2⟩)
        have hSecond := (P.tensorFamily_frame_continuousOn hInf q.2 b n).mono
          (show (V ∩ J) ×ˢ U ⊆ (V ∩ J) ×ˢ e.baseSet from fun _ hz => ⟨hz.1, hUb hz.2⟩)
        have hComp : ContinuousOn
            (fun z : ℝ × P.Carrier => metricDiffCovDerivAt a (g z.1) gInf gRef z.2
              (fun k => frame (n k) z.2)) ((V ∩ J) ×ˢ U) := by
          apply (hFirst.sub hSecond).congr
          intro z hz
          change metricCovDeriv (g z.1) gRef a z.2 (fun k => frame (n k) z.2) -
            metricCovDeriv gInf gRef a z.2 (fun k => frame (n k) z.2) = _
          rw [metricCovDeriv_frame_eq P (g z.1) gRef a frame
            (e.isLocalFrameOn_localFrame_baseSet ThreeModel 1 b) e.open_baseSet (hUb hz.2)]
          exact congrArg (fun c => c - metricCovDeriv gInf gRef a z.2
            (fun k => frame (n k) z.2)) (hEq z.1 hz.1 z.2 hz.2 _).symm
        exact continuousOn_iff_continuous_domRestrict.mp hComp
    exact continuousOn_iff_continuous_domRestrict.mpr hc.sqrt
  have hn : (V ∩ J) ×ˢ U ∈ 𝓝[J ×ˢ (univ : Set P.Carrier)] q := by
    rw [mem_nhdsWithin]
    refine ⟨V ×ˢ U, hV.prod hU, ⟨hqV, hqU⟩, ?_⟩
    intro z hz
    exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
  exact (hlocal q ⟨⟨hqV, hq.1⟩, hqU⟩).mono_of_mem_nhdsWithin hn

theorem MetricSmoothUpTo.terminal_convergence {g : ℝ → P.Metric} {u v : ℝ}
    (hg : P.MetricSmoothUpTo g (Icc u v)) (huv : u < v)
    {K : Set P.Carrier} (hK : IsCompact K) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico u v, ∀ t ∈ Ioo d v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε := by
  have he (x : P.Carrier) :
      {q : ℝ × P.Carrier | metricDerivNorm a (g q.1) (g v) (g v) q.2 < ε} ∈
        𝓝[Icc u v] v ×ˢ 𝓝 x := by
    have h := (hg.metricDerivNorm_continuousOn P (g v) (g v) a
      (v, x) ⟨⟨huv.le, le_rfl⟩, mem_univ x⟩).eventually_lt_const
        (by simpa only [metricDerivNorm_self] using hε)
    simp only [nhdsWithin_prod_eq, nhdsWithin_univ] at h
    exact h
  have hprod : ∀ᶠ q in 𝓝[Icc u v] v ×ˢ 𝓝ˢ K,
      metricDerivNorm a (g q.1) (g v) (g v) q.2 < ε :=
    hK.mem_prod_nhdsSet_of_forall (fun x _ => he x)
  have htime : ∀ᶠ t in 𝓝[Icc u v] v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε :=
    hprod.curry.mono (fun _ ht => ht.self_of_nhdsSet)
  have hleft : ∀ᶠ t in 𝓝[<] v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε := by
    have h := htime.filter_mono (nhdsWithin_mono v Ico_subset_Icc_self)
    simpa only [nhdsWithin_Ico_eq_nhdsLT huv] using h
  exact (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset huv).mp hleft

theorem ClosedSlab.terminalRegularRegion_eq_univ {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularRegion = univ := by
  obtain ⟨K, hK, hbound⟩ := G.curvature_bound P
  apply eq_univ_of_forall
  intro x
  refine ⟨univ, isOpen_univ, mem_univ x, u, ⟨le_rfl, G.lt⟩, K, hK, ?_⟩
  intro y _ t ht
  exact hbound t ⟨ht.1, ht.2.le⟩ y

theorem ClosedSlab.endpoint_terminalMetricConverges {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).TerminalMetricConverges
      ((G.flow.base.metric v).restrictOpen
        (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularOpen) := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  let F := G.restrictIncoming le_rfl G.lt le_rfl
  let : LocallyCompactSpace F.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace F.terminalRegularOpen
  intro K hK a ε hε
  have hc : IsCompact (Subtype.val '' K : Set P.Carrier) := hK.image continuous_subtype_val
  obtain ⟨d, hd, hbound⟩ := G.smoothUpTo.terminal_convergence P G.lt hc a hε
  refine ⟨d, hd, fun t ht x hx => ?_⟩
  rw [metricDerivNorm_restrictOpen]
  exact hbound t ht x.1 ⟨x, hx, rfl⟩

def ClosedSlab.endpointTerminalLimitMetric {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).TerminalLimitMetric where
  metric := (G.flow.base.metric v).restrictOpen
    (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularOpen
  converges := G.endpoint_terminalMetricConverges P

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}}

theorem ClosedSlab.endpointTerminalLimitMetric_extendedMetric_of_le
    {a b : ℝ} (S : P.ClosedSlab a b) {v : ℝ} (hv : v ≤ b) :
    (S.endpointTerminalLimitMetric P).extendedMetric v =
      (S.flow.base.metric v).restrictOpen
        (S.restrictIncoming le_rfl S.lt le_rfl).terminalRegularOpen := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · rw [IncomingSlab.TerminalLimitMetric.extendedMetric_before _ hlt]
    rfl
  · rw [IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
    rfl


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

end

section

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem ClosedSlab.riemannianEDistOf_endpointTerminalLimitMetric
    (A : P.ClosedSlab a s)
    (x y : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    riemannianEDistOf (A.endpointTerminalLimitMetric P).metric x y =
      riemannianEDistOf (A.flow.base.metric s) x.val y.val := by
  exact riemannianEDistOf_restrictOpen_of_isClosed (A.flow.base.metric s)
    (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen
    (by
      change IsClosed (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
      rw [A.terminalRegularRegion_eq_univ P]
      exact isClosed_univ) x y

theorem ClosedSlab.mem_scaled_endpoint_closedBall_iff
    (A : P.ClosedSlab a s) (Q : ℝ) (hQ : 0 < Q)
    (x y : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (R : ℝ) :
    y ∈ riemannianClosedBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x R ↔
      y.val ∈ riemannianClosedBallOf (A.flow.base.metric s) x.val (R / Real.sqrt Q) := by
  have hr : Real.sqrt Q * (R / Real.sqrt Q) = R := by
    rw [mul_div_cancel₀ R (Real.sqrt_pos.mpr hQ).ne']
  have hball := riemannianClosedBallOf_scaleMetric Q hQ
    (A.endpointTerminalLimitMetric P).metric x (R / Real.sqrt Q)
  rw [hr] at hball
  rw [hball]
  change riemannianEDistOf (A.endpointTerminalLimitMetric P).metric x y ≤ _ ↔ _
  rw [A.riemannianEDistOf_endpointTerminalLimitMetric x y]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabTerminalConvergence.lean ======
