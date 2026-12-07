-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/TimeJet/Seam.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Seam.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Seam.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.Piecewise
import Submission.DG.Analysis.Calculus.TimeJet.JetPDE
import Submission.DG.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
import Submission.DG.Analysis.Calculus.IteratedDerivative.Families
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Solution.JointRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/TimeJet/Seam.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ E] in
private theorem continuousOn_ite_le_seam {Y : Type*} [TopologicalSpace Y]
    {a c b : ℝ} {V : Set E}
    (fL fR : ℝ × E → Y)
    (hL : ContinuousOn fL (Icc a c ×ˢ V))
    (hR : ContinuousOn fR (Icc c b ×ˢ V))
    (hmatch : ∀ x ∈ V, fL (c, x) = fR (c, x)) :
    ContinuousOn (fun p : ℝ × E => if p.1 ≤ c then fL p else fR p) (Icc a b ×ˢ V) := by
  apply ContinuousOn.if
  · intro p hp
    have heq : p.1 = c :=
      frontier_le_subset_eq continuous_fst continuous_const hp.2
    simpa only [← heq] using hmatch p.2 hp.1.2
  · apply hL.mono
    intro p hp
    have hpc : p.1 ≤ c := by
      have hh : IsClosed {p : ℝ × E | p.1 ≤ c} :=
        isClosed_le continuous_fst continuous_const
      have hx := hp.2
      rw [hh.closure_eq] at hx
      exact hx
    exact ⟨⟨hp.1.1.1, hpc⟩, hp.1.2⟩
  · apply hR.mono
    intro p hp
    have hpc : c ≤ p.1 := by
      exact closure_lt_subset_le
        (continuous_const : Continuous (fun _ : ℝ × E => c)) continuous_fst
        (by simpa only [not_le] using hp.2)
    exact ⟨⟨hpc, hp.1.1.2⟩, hp.1.2⟩


omit [CompleteSpace F] in
private theorem jet2_eq_of_eqOn {f g : E → F} {V : Set E}
    (hV : IsOpen V) (hfg : EqOn f g V) {x : E} (hx : x ∈ V) :
    jet2 f x = jet2 g x := by
  have hev : f =ᶠ[𝓝 x] g := eventuallyEq_of_mem (hV.mem_nhds hx) hfg
  exact Prod.ext (hfg hx) (Prod.ext hev.fderiv_eq hev.fderiv.fderiv_eq)

omit [CompleteSpace F] in
private theorem continuousOn_spatial_ite
    {gL gR : ℝ → E → F} {a c b : ℝ} {V : Set E}
    (ha : a < c) (hb : c < b) (hV : IsOpen V)
    (hL : ContDiffOn ℝ ∞ (Function.uncurry gL) (Icc a c ×ˢ V))
    (hR : ContDiffOn ℝ ∞ (Function.uncurry gR) (Icc c b ×ˢ V))
    (hmatch : EqOn (gL c) (gR c) V) (m : ℕ) :
    ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ m
      (if q.1 ≤ c then gL q.1 else gR q.1) q.2) (Icc a b ×ˢ V) := by
  have hGL := continuousOn_iteratedFDeriv_spatial_Icc ha hV hL m
    (by exact_mod_cast le_top)
  have hGR := continuousOn_iteratedFDeriv_spatial_Icc hb hV hR m
    (by exact_mod_cast le_top)
  have hh := continuousOn_ite_le_seam
    (fun q : ℝ × E => iteratedFDeriv ℝ m (gL q.1) q.2)
    (fun q : ℝ × E => iteratedFDeriv ℝ m (gR q.1) q.2) hGL hGR
    (fun x hx => ((eventuallyEq_of_mem (hV.mem_nhds hx) hmatch).iteratedFDeriv ℝ m).self_of_nhds)
  exact hh.congr fun q _ => by
    dsimp only
    split_ifs <;> rfl

omit [CompleteSpace F] in
private theorem continuousOn_jet2_time
    {glued : ℝ → E → F} {a b : ℝ} {V : Set E}
    (hab : a < b) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry glued) (Icc a b ×ˢ V)) {x : E} (hx : x ∈ V) :
    ContinuousOn (fun t => jet2 (glued t) x) (Icc a b) := by
  have hjets (m : ℕ) : ContinuousOn (fun t => iteratedFDeriv ℝ m (glued t) x) (Icc a b) :=
    (continuousOn_iteratedFDeriv_spatial_Icc hab hV hG m (by exact_mod_cast le_top)).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hx⟩)
  exact jet2_contOn (hjets 0) (hjets 1) (hjets 2)

theorem contDiffOn_ite_of_jet_pde
    {gL gR : ℝ → E → F} {a c b : ℝ} {V : Set E}
    {Ω : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    {Φ : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) → F}
    (ha : a < c) (hb : c < b) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hL : ContDiffOn ℝ ∞ (Function.uncurry gL) (Icc a c ×ˢ V))
    (hR : ContDiffOn ℝ ∞ (Function.uncurry gR) (Icc c b ×ˢ V))
    (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hmapL : MapsTo (fun q : ℝ × E => jet2 (gL q.1) q.2) (Icc a c ×ˢ V) Ω)
    (hmapR : MapsTo (fun q : ℝ × E => jet2 (gR q.1) q.2) (Icc c b ×ˢ V) Ω)
    (hpdeL : ∀ t ∈ Ioo a c, ∀ x ∈ V,
      HasDerivAt (fun u => gL u x) (Φ (jet2 (gL t) x)) t)
    (hpdeR : ∀ t ∈ Ioo c b, ∀ x ∈ V,
      HasDerivAt (fun u => gR u x) (Φ (jet2 (gR t) x)) t)
    (hmatch : EqOn (gL c) (gR c) V) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => if q.1 ≤ c then gL q.1 q.2 else gR q.1 q.2)
      (Icc a b ×ˢ V) := by
  let glued := fun t => if t ≤ c then gL t else gR t
  have hGL (t : ℝ) (ht : t ∈ Icc a c) : ContDiffOn ℝ ∞ (gL t) V :=
    hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨ht, hx⟩)
  have hGR (t : ℝ) (ht : t ∈ Icc c b) : ContDiffOn ℝ ∞ (gR t) V :=
    hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨ht, hx⟩)
  have hmap : MapsTo (fun q : ℝ × E => jet2 (glued q.1) q.2) (Icc a b ×ˢ V) Ω := by
    intro q hq
    by_cases hqc : q.1 ≤ c
    · change jet2 (glued q.1) q.2 ∈ Ω
      rw [show glued q.1 = gL q.1 from ite_eq_left hqc]
      exact hmapL ⟨⟨hq.1.1, hqc⟩, hq.2⟩
    · change jet2 (glued q.1) q.2 ∈ Ω
      rw [show glued q.1 = gR q.1 from ite_eq_right hqc]
      exact hmapR ⟨⟨(lt_of_not_ge hqc).le, hq.1.2⟩, hq.2⟩
  have hGs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (glued t) V := by
    intro t ht
    by_cases htc : t ≤ c
    · change ContDiffOn ℝ ∞ (if t ≤ c then gL t else gR t) V
      rw [ite_eq_left htc]
      exact hGL t ⟨ht.1, htc⟩
    · change ContDiffOn ℝ ∞ (if t ≤ c then gL t else gR t) V
      rw [ite_eq_right htc]
      exact hGR t ⟨(lt_of_not_ge htc).le, ht.2⟩
  have htime : ∀ t ∈ Ioo a b, ∀ x ∈ V,
      HasDerivAt (fun u => glued u x) (Φ (jet2 (glued t) x)) t := by
    intro t ht x hx
    rcases lt_trichotomy t c with htc | heq | hct
    · have heq : (fun u => glued u x) =ᶠ[𝓝 t] (fun u => gL u x) :=
        eventuallyEq_of_mem (Iio_mem_nhds htc) fun u hu => by simp only [glued, ite_eq_left (show u ≤ c from (mem_Iio.mp hu).le)]
      simpa only [glued, ite_eq_left htc.le] using
        (hpdeL t ⟨ht.1, htc⟩ x hx).congr_of_eventuallyEq heq
    · subst t
      have hcL : ContinuousOn (fun u => gL u x) (Icc a c) :=
        hL.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu => ⟨hu, hx⟩)
      have hcR : ContinuousOn (fun u => gR u x) (Icc c b) :=
        hR.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu => ⟨hu, hx⟩)
      have hFL : ContinuousOn (fun u => Φ (jet2 (gL u) x)) (Icc a c) :=
        hΦ.continuousOn.comp (continuousOn_jet2_time ha hV hL hx)
          (fun u hu => hmapL (x := (u, x)) ⟨hu, hx⟩)
      have hFR : ContinuousOn (fun u => Φ (jet2 (gR u) x)) (Icc c b) :=
        hΦ.continuousOn.comp (continuousOn_jet2_time hb hV hR hx)
          (fun u hu => hmapR (x := (u, x)) ⟨hu, hx⟩)
      have hd := Calculus.SmoothExtension.hasDerivAt_ite_of_continuous_derivatives ha hb
        (hcL c ⟨ha.le, le_rfl⟩) (hcR c ⟨le_rfl, hb.le⟩)
        (fun u hu => hpdeL u hu x hx) (fun u hu => hpdeR u hu x hx) (hmatch hx)
        (hFL c ⟨ha.le, le_rfl⟩) (hFR c ⟨le_rfl, hb.le⟩)
        (congrArg Φ (jet2_eq_of_eqOn hV hmatch hx))
      simpa only [glued, ite_apply, ite_eq_left le_rfl] using hd
    · have heq : (fun u => glued u x) =ᶠ[𝓝 t] (fun u => gR u x) :=
        eventuallyEq_of_mem (Ioi_mem_nhds hct) fun u hu => by simp only [glued, ite_eq_right (not_le.mpr (mem_Ioi.mp hu))]
      simpa only [glued, ite_eq_right (not_le.mpr hct)] using
        (hpdeR t ⟨hct, ht.2⟩ x hx).congr_of_eventuallyEq heq
  have hh := contDiffOn_of_closed_jet_pde
    (ha.trans hb) hV hΩ hGs hΦ hmap (continuousOn_spatial_ite ha hb hV hL hR hmatch) htime
  exact hh.congr fun q _ => by
    dsimp only [Function.uncurry, glued]
    split_ifs <;> rfl

omit [CompleteSpace F] in
private theorem iteratedDerivWithin_eq_of_contDiffOn_ite
    {gL gR : ℝ → E → F} {a c b : ℝ} {V : Set E}
    (ha : a < c) (hb : c < b) (hV : IsOpen V)
    (hmatch : EqOn (gL c) (gR c) V)
    (hglue : ContDiffOn ℝ ∞
      (fun q : ℝ × E => if q.1 ≤ c then gL q.1 q.2 else gR q.1 q.2) (Icc a b ×ˢ V))
    (m : ℕ) {x : E} (hx : x ∈ V) :
    iteratedDerivWithin m (fun t => gL t x) (Icc a c) c =
      iteratedDerivWithin m (fun t => gR t x) (Icc c b) c := by
  let f := fun t => if t ≤ c then gL t x else gR t x
  have hfc : ContDiffAt ℝ ∞ f c :=
    (hglue.contDiffAt (prod_mem_nhds (Icc_mem_nhds ha hb) (hV.mem_nhds hx))).comp c
      (contDiffAt_id.prodMk contDiffAt_const)
  have hleft : EqOn f (fun t => gL t x) (Icc a c) := fun t ht => ite_eq_left ht.2
  have hright : EqOn f (fun t => gR t x) (Icc c b) := by
    intro t ht
    by_cases htc : t ≤ c
    · have htEq : t = c := le_antisymm htc ht.1
      subst t
      exact (ite_eq_left le_rfl).trans (hmatch hx)
    · exact ite_eq_right htc
  rw [← iteratedDerivWithin_congr hleft ⟨ha.le, le_rfl⟩,
    ← iteratedDerivWithin_congr hright ⟨le_rfl, hb.le⟩]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
      (hfc.of_le (by exact_mod_cast le_top)) ⟨ha.le, le_rfl⟩,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      (hfc.of_le (by exact_mod_cast le_top)) ⟨le_rfl, hb.le⟩]


theorem iteratedDerivWithin_eq_of_jet_pde
    {gL gR : ℝ → E → F} {a c b : ℝ} {V : Set E}
    {Ω : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    {Φ : (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) → F}
    (ha : a < c) (hb : c < b) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hL : ContDiffOn ℝ ∞ (Function.uncurry gL) (Icc a c ×ˢ V))
    (hR : ContDiffOn ℝ ∞ (Function.uncurry gR) (Icc c b ×ˢ V))
    (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hmapL : MapsTo (fun q : ℝ × E => jet2 (gL q.1) q.2) (Icc a c ×ˢ V) Ω)
    (hmapR : MapsTo (fun q : ℝ × E => jet2 (gR q.1) q.2) (Icc c b ×ˢ V) Ω)
    (hpdeL : ∀ t ∈ Ioo a c, ∀ x ∈ V,
      HasDerivAt (fun u => gL u x) (Φ (jet2 (gL t) x)) t)
    (hpdeR : ∀ t ∈ Ioo c b, ∀ x ∈ V,
      HasDerivAt (fun u => gR u x) (Φ (jet2 (gR t) x)) t)
    (hmatch : EqOn (gL c) (gR c) V) (m : ℕ) {x : E} (hx : x ∈ V) :
    iteratedDerivWithin m (fun t => gL t x) (Icc a c) c =
      iteratedDerivWithin m (fun t => gR t x) (Icc c b) c :=
  iteratedDerivWithin_eq_of_contDiffOn_ite ha hb hV hmatch
    (contDiffOn_ite_of_jet_pde ha hb hV hΩ hL hR hΦ hmapL hmapR hpdeL hpdeR hmatch) m hx

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/TimeJet/Seam.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Seam.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

private theorem chartGramPi_hasDerivAt_of_metricPDE
    (g : ℝ → SmoothRiemannianMetric I M) (p : M) {t : ℝ}
    (hpde : ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (I := I) (g t) x v w) t)
    {y : E} (hy : y ∈ (extChartAt I p).target) :
    HasDerivAt (fun s => chartGramPi (I := I) (g s) p y)
      (jetRicciFlow (chartModelBasis E) (jet2 (chartGramPi (I := I) (g t) p) y)) t := by
  have hstatic : ContDiffOn ℝ ∞ (chartGramPi (I := I) (g t) p) (extChartAt I p).target :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      chartGramOnE_contDiffOn (I := I) (g t) p i j
  have hopen := isOpen_extChartAt_target (I := I) p
  have hyint : y ∈ interior (extChartAt I p).target := hopen.interior_eq.symm ▸ hy
  have hsrc := (extChartAt I p).map_target hy
  have hxy := (extChartAt I p).right_inv hy
  have hbase : (extChartAt I p).symm y ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source, ← extChartAt_source_eq_chartAt_source (I := I)]
    exact hsrc
  have hgood : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p :=
    mem_chartLeviCivitaGoodSet_iff.mpr ⟨hsrc, hbase, by simpa only [hxy] using hyint⟩
  have hAt := hstatic.contDiffAt (hopen.mem_nhds hy)
  have hG1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (chartGramPi (I := I) (g t) p) z := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact (hstatic.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hG2 : DifferentiableAt ℝ (fun z => fderiv ℝ (chartGramPi (I := I) (g t) p) z) y :=
    (hAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  have hmetric := hpde ((extChartAt I p).symm y)
    (chartBasisVecFiber (I := I) p i ((extChartAt I p).symm y))
    (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm y))
  have hentry := chartGramEntryPDE_of_metricPDE (I := I) g p hgood hxy i j
    (sL := univ) hmetric.hasDerivWithinAt
  have hflow := jetRicciFlow_chartGram (I := I) (g t) p hyint
    (hAt.differentiableAt (by simp)) hG1 hG2 i j
  exact (hentry.hasDerivAt (univ_mem : univ ∈ 𝓝 t)).congr_deriv hflow.symm

omit [I.Boundaryless] [T2Space M] in
private theorem chartGramPi_det_ne_zero
    (g : SmoothRiemannianMetric I M) (p : M) {y : E}
    (hy : y ∈ (extChartAt I p).target) :
    (Matrix.of (jet2 (chartGramPi (I := I) g p) y).1).det ≠ 0 := by
  have hbase : (extChartAt I p).symm y ∈
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    have hs := (extChartAt I p).map_target hy
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hs
  have heq : Matrix.of (jet2 (chartGramPi (I := I) g p) y).1 =
      chartGramMatrix (I := I) g p ((extChartAt I p).symm y) := by
    ext i j
    rfl
  rw [heq]
  exact (chartGramMatrix_det_pos (I := I) g p hbase).ne'

theorem metricCLMSection_jointContMDiffOn_ite_of_ricciFlow
    (gL gR : ℝ → SmoothRiemannianMetric I M) {a c b : ℝ} (ha : a < c) (hb : c < b)
    (hL : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (gL q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a c ×ˢ (univ : Set M)))
    (hR : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (gR q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hpdeL : ∀ t ∈ Ioo a c, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (gL s).inner x v w) (-2 * ricciTensor (I := I) (gL t) x v w) t)
    (hpdeR : ∀ t ∈ Ioo c b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (gR s).inner x v w) (-2 * ricciTensor (I := I) (gR t) x v w) t)
    (hmatch : gL c = gR c) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, ((if q.1 ≤ c then gL q.1 else gR q.1)).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ (univ : Set M)) := by
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on
    (fun t => if t ≤ c then gL t else gR t) (Icc a b)
  intro p i j
  let Ω : Set (MatJet E (Module.finrank ℝ E)) := {z | (Matrix.of z.1).det ≠ 0}
  have hdet : Continuous (fun z : MatJet E (Module.finrank ℝ E) => (Matrix.of z.1).det) :=
    (contDiff_det_of_entries (fun z : MatJet E (Module.finrank ℝ E) => Matrix.of z.1)
      (fun i j => contDiff_jetVal i j)).continuous
  have hΩ : IsOpen Ω := by
    simpa only [Ω, Set.mem_ofPred_eq] using
      (isOpen_ne_fun hdet (continuous_const : Continuous
        (fun _ : MatJet E (Module.finrank ℝ E) => (0 : ℝ))))
  have hΦ : ContDiffOn ℝ ∞ (jetRicciFlow (chartModelBasis E)) Ω :=
    fun z hz => (contDiffAt_jetRicciFlow (chartModelBasis E) hz).contDiffWithinAt
  have hGL : ContDiffOn ℝ ∞ (Function.uncurry (fun t => chartGramPi (I := I) (gL t) p))
      (Icc a c ×ˢ (extChartAt I p).target) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      chartGramOnE_joint_contDiffOn gL (Icc a c) hL p i j
  have hGR : ContDiffOn ℝ ∞ (Function.uncurry (fun t => chartGramPi (I := I) (gR t) p))
      (Icc c b ×ˢ (extChartAt I p).target) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      chartGramOnE_joint_contDiffOn gR (Icc c b) hR p i j
  have hG := contDiffOn_ite_of_jet_pde ha hb (isOpen_extChartAt_target p) hΩ hGL hGR hΦ
    (fun q hq => chartGramPi_det_ne_zero (gL q.1) p hq.2)
    (fun q hq => chartGramPi_det_ne_zero (gR q.1) p hq.2)
    (fun t ht y hy => chartGramPi_hasDerivAt_of_metricPDE gL p (hpdeL t ht) hy)
    (fun t ht y hy => chartGramPi_hasDerivAt_of_metricPDE gR p (hpdeR t ht) hy)
    (fun y _ => congrArg (fun g => chartGramPi (I := I) g p y) hmatch)
  have hentry := contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j
  have hsource {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
      y ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source, ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
  have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I p q.2))
      (Icc a b ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt (I := I) (x := p)).comp contMDiffOn_snd
      (fun q hq => by
        simpa only [Set.mem_preimage, trivializationAt_baseSet_eq_chartAt_source] using hq.2))
  have hh := hentry.contMDiffOn.comp harg (fun q hq => ⟨hq.1,
    (extChartAt I p).map_source (hsource hq.2)⟩)
  apply hh.congr
  intro q hq
  dsimp only [Function.comp_apply]
  split_ifs with hqc
  · change chartGramMatrix (gL q.1) p q.2 i j =
      chartGramMatrix (gL q.1) p ((extChartAt I p).symm (extChartAt I p q.2)) i j
    rw [(extChartAt I p).left_inv (hsource hq.2)]
  · change chartGramMatrix (gR q.1) p q.2 i j =
      chartGramMatrix (gR q.1) p ((extChartAt I p).symm (extChartAt I p q.2)) i j
    rw [(extChartAt I p).left_inv (hsource hq.2)]

theorem metricTensorField_iteratedDerivWithin_eq_of_ricciFlow
    (gL gR : ℝ → SmoothRiemannianMetric I M) {a c b : ℝ} (ha : a < c) (hb : c < b)
    (hL : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (gL q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a c ×ˢ (univ : Set M)))
    (hR : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (gR q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hpdeL : ∀ t ∈ Ioo a c, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (gL s).inner x v w) (-2 * ricciTensor (I := I) (gL t) x v w) t)
    (hpdeR : ∀ t ∈ Ioo c b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (gR s).inner x v w) (-2 * ricciTensor (I := I) (gR t) x v w) t)
    (hmatch : gL c = gR c) (m : ℕ) (x : M) :
    iteratedDerivWithin m (fun t => Tensor0SBundle.metricTensorField (gL t) x) (Icc a c) c =
      iteratedDerivWithin m (fun t => Tensor0SBundle.metricTensorField (gR t) x) (Icc c b) c := by
  let g := fun t => if t ≤ c then gL t else gR t
  have hg := metricCLMSection_jointContMDiffOn_ite_of_ricciFlow gL gR ha hb hL hR hpdeL hpdeR hmatch
  have htime := metricTensorField_contDiffOn_time g (Icc a b) hg x
  have htc : ContDiffAt ℝ ∞ (fun t => Tensor0SBundle.metricTensorField (g t) x) c :=
    htime.contDiffAt (Icc_mem_nhds ha hb)
  have heqL : EqOn (fun t => Tensor0SBundle.metricTensorField (g t) x)
      (fun t => Tensor0SBundle.metricTensorField (gL t) x) (Icc a c) := by
    intro t ht
    simp only [g, ite_eq_left ht.2]
  have heqR : EqOn (fun t => Tensor0SBundle.metricTensorField (g t) x)
      (fun t => Tensor0SBundle.metricTensorField (gR t) x) (Icc c b) := by
    intro t ht
    by_cases htc : t ≤ c
    · have he : t = c := le_antisymm htc ht.1
      subst t
      simp only [g, ite_eq_left le_rfl, hmatch]
    · simp only [g, ite_eq_right htc]
  rw [← iteratedDerivWithin_congr heqL ⟨ha.le, le_rfl⟩,
    ← iteratedDerivWithin_congr heqR ⟨le_rfl, hb.le⟩,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
      (htc.of_le (by exact_mod_cast le_top)) ⟨ha.le, le_rfl⟩,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      (htc.of_le (by exact_mod_cast le_top)) ⟨le_rfl, hb.le⟩]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Metric/Seam.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Seam.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private theorem metric_inner_hasDerivWithinAt_of_joint_ricciFlow
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (hab : a < b)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (g q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ (univ : Set M)))
    (hpde : ∀ s ∈ Ioo a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun u => (g u).inner x v w) (-2 * ricciTensor (I := I) (g s) x v w) s)
    (ht : t ∈ Icc a b) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := I) (g t) x v w) (Icc a b) t := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S :=
    isSolutionOn_of_joint_metric (RealTimeInterval.closed a b hab.le) (uniqueDiffOn_Icc hab)
      g hg (fun s hs x v w => (hpde s hs x v w).hasDerivWithinAt)
  have hd := metric_inner_hasDerivWithinAt_on_closed_interval S hS hab subset_rfl subset_rfl ht x v w
  simpa only [S, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor] using hd

variable (gL gR : ℝ → SmoothRiemannianMetric I M) {a c b : ℝ} (ha : a < c) (hb : c < b)
    (hL : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (gL q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a c ×ˢ (univ : Set M)))
    (hR : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => (⟨q.2, (gR q.1).inner q.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (univ : Set M)))
    (hpdeL : ∀ t ∈ Ioo a c, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (gL s).inner x v w) (-2 * ricciTensor (I := I) (gL t) x v w) t)
    (hpdeR : ∀ t ∈ Ioo c b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (gR s).inner x v w) (-2 * ricciTensor (I := I) (gR t) x v w) t)
    (hmatch : gL c = gR c)

include ha hb hL hR hpdeL hpdeR hmatch in
theorem metric_inner_hasDerivAt_ite_of_ricciFlow {t : ℝ} (ht : t ∈ Ioo a b)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (if s ≤ c then gL s else gR s).inner x v w)
      (-2 * ricciTensor (I := I) (if t ≤ c then gL t else gR t) x v w) t := by
  rcases lt_trichotomy t c with htc | heq | hct
  · have hd := hpdeL t ⟨ht.1, htc⟩ x v w
    rw [ite_eq_left htc.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds htc] with s hs
    rw [ite_eq_left (mem_Iio.mp hs).le]
  · subst t
    have hdL := metric_inner_hasDerivWithinAt_of_joint_ricciFlow gL ha hL hpdeL
      ⟨ha.le, le_rfl⟩ x v w
    have hdR := metric_inner_hasDerivWithinAt_of_joint_ricciFlow gR hb hR hpdeR
      ⟨le_rfl, hb.le⟩ x v w
    have heqL : EqOn (fun s => (if s ≤ c then gL s else gR s).inner x v w)
        (fun s => (gL s).inner x v w) (Icc a c) := by
      intro s hs
      dsimp only
      rw [ite_eq_left hs.2]
    have heqR : EqOn (fun s => (if s ≤ c then gL s else gR s).inner x v w)
        (fun s => (gR s).inner x v w) (Icc c b) := by
      intro s hs
      dsimp only
      by_cases hsc : s ≤ c
      · have he : s = c := le_antisymm hsc hs.1
        subst s
        rw [ite_eq_left le_rfl, hmatch]
      · rw [ite_eq_right hsc]
    have hdL' := hdL.congr_of_mem heqL ⟨ha.le, le_rfl⟩
    have hdR' := hdR.congr_of_mem heqR ⟨le_rfl, hb.le⟩
    rw [← hmatch] at hdR'
    have hd := hdL'.union hdR'
    rw [Icc_union_Icc_eq_Icc ha.le hb.le] at hd
    rw [ite_eq_left le_rfl]
    exact hd.hasDerivAt (Icc_mem_nhds ha hb)
  · have hd := hpdeR t ⟨hct, ht.2⟩ x v w
    rw [ite_eq_right (not_le.mpr hct)]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hct] with s hs
    rw [ite_eq_right (not_le.mpr (mem_Ioi.mp hs))]

include ha hb hL hR hpdeL hpdeR hmatch in
theorem isSolutionOn_ite_of_ricciFlow :
    IsSolutionOn ({ base := { metric := fun t => if t ≤ c then gL t else gR t } } :
      SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b (ha.trans hb).le)) := by
  apply isSolutionOn_of_joint_metric (RealTimeInterval.closed a b (ha.trans hb).le)
    (uniqueDiffOn_Icc (ha.trans hb)) (fun t => if t ≤ c then gL t else gR t)
    (metricCLMSection_jointContMDiffOn_ite_of_ricciFlow gL gR ha hb hL hR hpdeL hpdeR hmatch)
  intro t ht x v w
  exact (metric_inner_hasDerivAt_ite_of_ricciFlow gL gR ha hb hL hR hpdeL hpdeR hmatch ht x v w).hasDerivWithinAt

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Seam.lean ======
