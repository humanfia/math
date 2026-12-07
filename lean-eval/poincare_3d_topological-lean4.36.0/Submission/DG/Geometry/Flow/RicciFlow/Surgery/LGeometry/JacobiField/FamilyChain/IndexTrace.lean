-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/PartialMfderiv/Regularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/LocalRepresentation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/Defs.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/SectionOperations.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/VariationFields.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/IndexTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.SmoothFamily
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.WindowChain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.AdaptedField.Existence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/PartialMfderiv/Regularity.lean ======
section


open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {m n : WithTop ℕ∞}

theorem ContMDiffAt.tangentMap_const_apply
    {f : N → M → M'} {x : N} (y : M) (v : TangentSpace I y)
    (hf : ContMDiffAt (J.prod I) I' n (Function.uncurry f) (x, y))
    (hmn : m + 1 ≤ n) :
    ContMDiffAt J I'.tangent m
      (fun z => (⟨f z y, mfderiv I I' (f z) y v⟩ : TangentBundle I' M')) x := by
  have hbase : ContMDiffAt J I' m (fun z => f z y) x := by
    have h := (hf.of_le (le_trans (le_add_of_nonneg_right zero_le_one) hmn)).comp
      x (contMDiffAt_id.prodMk contMDiffAt_const)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using h
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hbase, ?_⟩
  have hs := ContMDiffAt.mfderiv_apply (I := I) (I' := I') (J := J) (J' := J)
    (f := f) (g := fun _ : N => y) (g₁ := id) (g₂ := fun _ : N => v)
    (x₀ := x) hf contMDiffAt_const contMDiffAt_id contMDiffAt_const hmn
  apply hs.congr_of_eventuallyEq
  have hsrc := hbase.continuousAt.preimage_mem_nhds
    ((chartAt H' (f x y)).open_source.mem_nhds (mem_chart_source H' (f x y)))
  filter_upwards [hsrc] with z hz
  simp only [id_eq]
  rw [inTangentCoordinates_eq (I := I) (I' := I')
    (fun _ : N => y) (fun z => f z y)
    (fun z => mfderiv I I' (f z) y) (mem_chart_source H y) hz]
  change (trivializationAt E' (TangentSpace I') (f x y)
      (⟨f z y, mfderiv I I' (f z) y v⟩ : TangentBundle I' M')).2 =
    (tangentBundleCore I' M').coordChange (achart H' (f z y)) (achart H' (f x y))
      (f z y) (mfderiv I I' (f z) y
        ((tangentBundleCore I M).coordChange (achart H y) (achart H y) y v))
  rw [(tangentBundleCore I M).coordChange_self (achart H y) y (mem_chart_source H y) v]
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I')
    (b₀ := f x y) (b := f z y) hz]
  have hval : (trivializationAt E' (TangentSpace I') (f x y)).continuousLinearMapAt 𝕜
      (f z y) (mfderiv I I' (f z) y v) =
      (trivializationAt E' (TangentSpace I') (f x y)
        (⟨f z y, mfderiv I I' (f z) y v⟩ : TangentBundle I' M')).2 := by
    rw [(trivializationAt E' (TangentSpace I') (f x y)).continuousLinearMapAt_apply (R := 𝕜),
      (trivializationAt E' (TangentSpace I') (f x y)).coe_linearMapAt_of_mem hz]
  exact hval.symm

theorem ContMDiff.tangentMap_const_apply
    {f : N → M → M'} (hf : ContMDiff (J.prod I) I' n (Function.uncurry f))
    (y : M) (v : TangentSpace I y) (hmn : m + 1 ≤ n) :
    ContMDiff J I'.tangent m
      (fun z => (⟨f z y, mfderiv I I' (f z) y v⟩ : TangentBundle I' M')) := by
  intro x
  exact hf.contMDiffAt.tangentMap_const_apply y v hmn
end
-- ====== end DifferentialGeometry/Bundle/PartialMfderiv/Regularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/LocalRepresentation.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)

universe u
variable {H : ObservedHistory.{u}}

variable {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {T v : ℝ}
  {p : (H.stage last).Carrier} {Z₀ : H.historyLExpDomain hle T v p}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_window_historyLJacobianDensity_eq_lJacobianDensity (hv : 0 < v)
    (hZ₀ : Z₀.1 ∈ H.historyLExpOpenDomain hle T v p) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 v) :
    ∃ (lo hi : Fin (H.eventCount + 1)) (hlo : first ≤ lo) (hhi : hi ≤ last)
      (W : H.LWindow lo hi T) (K : Set ℝ) (β : ThreeSpace × ℝ → W.X),
      IsOpen K ∧ s₀ ∈ K ∧ K ⊆ Ioo W.a W.b ∧
      IsLRegularizedGeodesicOn W.S T (fun r => β (Z₀.1, r)) K ∧
      (∀ (j : H.StageInterval lo hi) {D' : RealTimeInterval}
        (S' : SolutionOn (I := ThreeModel) (M := (H.stage j.val).Carrier) D') {K' : Set ℝ},
        IsOpen K' →
        K' ⊆ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val) →
        (∀ s ∈ K', S'.base.metric (T - s ^ 2) = H.stageMetric j.val (T - s ^ 2)) →
        ∀ i : Fin (Module.finrank ℝ ThreeSpace),
        IsLRegularizedJacobi S' T (fun r => H.historyLCurveMap hle T v p Z₀
            ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r Z₀.1)
          (fun r => H.historyLJacobiField hle T v p Z₀
            ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ i r) K') ∧
      (∀ (j : H.StageInterval lo hi) {τ : ℝ}, Real.sqrt τ ∈
        K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val) →
        H.historyLGram hle T v p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩
            (Real.sqrt τ) =
          lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
            (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
              (chartModelBasis ThreeSpace i)) τ) ∧
      (∀ (j : H.StageInterval lo hi) {τ : ℝ}, Real.sqrt τ ∈
        K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val) →
        H.historyLJacobianDensity hle T v p Z₀
            ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ (Real.sqrt τ) =
          lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
            (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
              (chartModelBasis ThreeSpace i)) τ) ∧
      (∀ (j : H.StageInterval lo hi) {τ : ℝ}, Real.sqrt τ ∈
        K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val) →
        0 < (lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
          (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
            (chartModelBasis ThreeSpace i)) τ).det →
        HasDerivAt (fun τ' => H.historyLJacobianDensity hle T v p Z₀
            ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ (Real.sqrt τ'))
          ((1 / 2) * trace ((lGram W.S T (fun q => β (Z₀.1, Real.sqrt q))
              (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
                (chartModelBasis ThreeSpace i)) τ)⁻¹ *
            lGramDeriv W.S T (fun q => β (Z₀.1, Real.sqrt q))
              (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
                (chartModelBasis ThreeSpace i)) τ) *
            lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
              (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
                (chartModelBasis ThreeSpace i)) τ) τ) ∧
      ∀ (j : H.StageInterval lo hi) {s₁ : ℝ}, s₁ ∈ K → ∀ {l : Filter ℝ}, l ≤ 𝓝 s₁ →
        (∀ᶠ r in l,
          r ∈ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) →
        Tendsto (H.historyLJacobianDensity hle T v p Z₀
            ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩) l
          (𝓝 (lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
            (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
              (chartModelBasis ThreeSpace i)) (s₁ ^ 2))) := by
  obtain ⟨V, hV, hZ₀V, -, hVdom, lo, hi, hlo, hhi, W, K, hK, hs₀K, hKW, β, hβ, hgeo, hrep⟩ :=
    exists_contMDiffOn_window_family_historyLCurve hv hZ₀ hs₀
  exact ⟨lo, hi, hlo, hhi, W, K, β, hK, hs₀K, hKW, hgeo _ hZ₀V,
    fun j _ S' _ hK' hK'sub hS' i => isLRegularizedJacobi_historyLJacobiField (hlo := hlo)
      (hhi := hhi) (Z₀ := Z₀) hV hZ₀V hVdom hK hβ hgeo hrep j S' hK' hK'sub hS' i,
    fun j _ hτ => historyLGram_eq_lGram (hlo := hlo) (hhi := hhi) (Z₀ := Z₀) hV hZ₀V hVdom hK
      hKW hβ hrep j hτ,
    fun j _ hτ => historyLJacobianDensity_eq_lJacobianDensity (hlo := hlo) (hhi := hhi)
      (Z₀ := Z₀) hV hZ₀V hVdom hK hKW hβ hrep j hτ,
    fun j _ hτ hpos => hasDerivAt_historyLJacobianDensity (hlo := hlo) (hhi := hhi) (Z₀ := Z₀)
      hV hZ₀V hVdom hK hKW hβ hgeo hrep j hτ hpos,
    fun j _ hs₁ _ hl hpiece => tendsto_historyLJacobianDensity (hlo := hlo) (hhi := hhi)
      (Z₀ := Z₀) hV hZ₀V hVdom hK hKW hβ hgeo hrep j hs₁ hl hpiece⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_seam_window_tendsto_historyLJacobianDensity (hv : 0 < v)
    (hZ₀ : Z₀.1 ∈ H.historyLExpOpenDomain hle T v p) (i : Fin H.eventCount)
    (hlo : first ≤ i.castSucc) (hhi : i.succ ≤ last)
    (hw : Real.sqrt (T - H.time i.succ) ∈ Ioo 0 v) :
    ∃ (W : H.LWindow i.castSucc i.succ T) (K : Set ℝ) (β : ThreeSpace × ℝ → W.X),
      IsOpen K ∧ Real.sqrt (T - H.time i.succ) ∈ K ∧ K ⊆ Ioo W.a W.b ∧
      IsLRegularizedGeodesicOn W.S T (fun r => β (Z₀.1, r)) K ∧
      (∀ (j : H.StageInterval i.castSucc i.succ) {τ : ℝ}, Real.sqrt τ ∈
        K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val) →
        H.historyLJacobianDensity hle T v p Z₀
            ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ (Real.sqrt τ) =
          lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
            (fun k q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
              (chartModelBasis ThreeSpace k)) τ) ∧
      Tendsto (H.historyLJacobianDensity hle T v p Z₀
          ⟨i.succ, hlo.trans i.castSucc_lt_succ.le, hhi⟩)
          (𝓝[<] Real.sqrt (T - H.time i.succ))
          (𝓝 (lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
            (fun k q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
              (chartModelBasis ThreeSpace k)) (Real.sqrt (T - H.time i.succ) ^ 2))) ∧
      Tendsto (H.historyLJacobianDensity hle T v p Z₀
          ⟨i.castSucc, hlo, i.castSucc_lt_succ.le.trans hhi⟩)
          (𝓝[>] Real.sqrt (T - H.time i.succ))
          (𝓝 (lJacobianDensity W.S T (fun q => β (Z₀.1, Real.sqrt q))
            (fun k q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
              (chartModelBasis ThreeSpace k)) (Real.sqrt (T - H.time i.succ) ^ 2))) := by
  obtain ⟨V, hV, hZ₀V, -, hVdom, W, K, hK, hwK, hKW, β, hβ, hgeo, hrep⟩ :=
    exists_contMDiffOn_seam_window_family_historyLCurve hv hZ₀ i hlo hhi hw
  exact ⟨W, K, β, hK, hwK, hKW, hgeo _ hZ₀V,
    fun j _ hτ => historyLJacobianDensity_eq_lJacobianDensity (hlo := hlo) (hhi := hhi)
      (Z₀ := Z₀) hV hZ₀V hVdom hK hKW hβ hrep j hτ,
    tendsto_historyLJacobianDensity_seam (hlo := hlo) (hhi := hhi) (Z₀ := Z₀) hV hZ₀V hVdom hK
      hKW hβ hgeo hrep hwK⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/LocalRepresentation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/Defs.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

universe u

variable {H : ObservedHistory.{u}}

structure LFamilyChain (H : ObservedHistory.{u}) {first last fst : Fin (H.eventCount + 1)}
    (hle : first ≤ last) (hfst : first ≤ fst) (T w v : ℝ) (p : (H.stage last).Carrier)
    (Z₀ : H.historyLExpDomain hle T w p) extends
    H.LWindowChain T v (fun j : H.StageInterval fst last =>
      H.historyLCurve hle T w p Z₀ ⟨j.val, hfst.trans j.property.1, j.property.2⟩) where
  V : ℕ → Set ThreeSpace
  K : ℕ → Set ℝ
  β : (k : ℕ) → ThreeSpace × ℝ → (W k).X
  isOpen_V : ∀ k, IsOpen (V k)
  mem_V : ∀ k, Z₀.1 ∈ V k
  V_sub : ∀ k, ∀ Z ∈ V k, (Z : TangentSpace ThreeModel p) ∈ H.historyLExpDomain hle T w p
  isOpen_K : ∀ k, IsOpen (K k)
  piece_K : ∀ k < n, Icc (c k) (c (k + 1)) ⊆ K k
  K_W : ∀ k, K k ∩ Ioi 0 ⊆ Ioo (W k).a (W k).b
  smooth : ∀ k, ContMDiffOn (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ThreeModel ∞ (β k) (V k ×ˢ K k)
  family : ∀ k, ∀ Z ∈ V k, IsLRegularizedGeodesicOn (W k).S T (fun r => β k (Z, r)) (K k)
  curve : ∀ k, ∀ s ∈ K k, β k (Z₀.1, s) = γ k s
  rep : ∀ k, ∀ Z (hZ : Z ∈ V k) (j : H.StageInterval (lo k) (hi k)),
    ∀ r ∈ K k ∩ Ioo (H.regularizedStageStart T (W k).a j.val)
      (H.regularizedStageEnd T (W k).b j.val),
      H.historyLCurve hle T w p ⟨Z, V_sub k Z hZ⟩
        ⟨j.val, hfst.trans ((first_le k).trans j.property.1), j.property.2.trans (le_last k)⟩ r =
        (W k).f j (β k (Z, r))
  base : ∃ (x : (W 0).X) (L : ThreeSpace →L[ℝ] ThreeSpace), Function.Injective L ∧
    ∀ Z ∈ V 0, ∀ s ∈ K 0, s ∈ lRegularizedDomain (W 0).S T x (L Z) ∧
      β 0 (Z, s) = lRegularizedCurve (W 0).S T x (L Z) s

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/Defs.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/SectionOperations.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

section Along

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] {n : WithTop ℕ∞} {α : ℝ → X} {t₀ : ℝ}

private theorem coord_eq_clm {t : ℝ}
    (ht : α t ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).baseSet)
    (w : TangentSpace ThreeModel (α t)) :
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
        (TotalSpace.mk' ThreeSpace (α t) w)).2 =
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).continuousLinearMapAt ℝ
        (α t) w := by
  rw [(trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).continuousLinearMapAt_apply
    (R := ℝ), (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).coe_linearMapAt_of_mem
    ht]

private theorem eventually_baseSet (hα : ContinuousAt α t₀) : ∀ᶠ t in 𝓝 t₀,
    α t ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).baseSet :=
  hα.preimage_mem_nhds
    ((trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)))

theorem contMDiffAt_totalSpace_add {V W : ∀ t, TangentSpace ThreeModel (α t)}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (V t) : TangentBundle ThreeModel X)) t₀)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (W t) : TangentBundle ThreeModel X)) t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (V t + W t) : TangentBundle ThreeModel X))
      t₀ := by
  rw [Bundle.contMDiffAt_totalSpace] at hV hW ⊢
  refine ⟨hV.1, (hV.2.add hW.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_baseSet hV.1.continuousAt] with t ht
  change (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
    (TotalSpace.mk' ThreeSpace (α t) (V t + W t))).2 =
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
      (TotalSpace.mk' ThreeSpace (α t) (V t))).2 +
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
      (TotalSpace.mk' ThreeSpace (α t) (W t))).2
  rw [coord_eq_clm ht, coord_eq_clm ht, coord_eq_clm ht, map_add]

theorem contMDiffAt_totalSpace_smul {ρ : ℝ → ℝ} {V : ∀ t, TangentSpace ThreeModel (α t)}
    (hρ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n ρ t₀)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (V t) : TangentBundle ThreeModel X)) t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (ρ t • V t) : TangentBundle ThreeModel X))
      t₀ := by
  rw [Bundle.contMDiffAt_totalSpace] at hV ⊢
  refine ⟨hV.1, (hρ.smul hV.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_baseSet hV.1.continuousAt] with t ht
  change (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
    (TotalSpace.mk' ThreeSpace (α t) (ρ t • V t))).2 =
    ρ t • (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
      (TotalSpace.mk' ThreeSpace (α t) (V t))).2
  rw [coord_eq_clm ht, coord_eq_clm ht, map_smul]

theorem contMDiffAt_totalSpace_zero (hα : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel n α t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (0 : TangentSpace ThreeModel (α t)) :
        TangentBundle ThreeModel X)) t₀ := by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hα, (contMDiffAt_const (c := (0 : ThreeSpace))).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_baseSet hα.continuousAt] with t ht
  change (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
    (TotalSpace.mk' ThreeSpace (α t) (0 : TangentSpace ThreeModel (α t)))).2 = 0
  rw [coord_eq_clm ht, map_zero]

end Along

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/SectionOperations.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/VariationFields.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u

theorem exists_bump_eq_one {K : Set ℝ} (hK : IsOpen K) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ K) :
    ∃ ρ : ℝ → ℝ, ∃ δ > 0, ContDiff ℝ ∞ ρ ∧ (∀ s ∈ Ioo (a - δ) (b + δ), ρ s = 1) ∧
      (∀ s, s ∉ K → ∀ᶠ r in 𝓝 s, ρ r = 0) ∧ Ioo (a - δ) (b + δ) ⊆ K := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hK a (hsub (left_mem_Icc.2 hab))
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hK b (hsub (right_mem_Icc.2 hab))
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have hIoo : Ioo (a - ε) (b + ε) ⊆ K := by
    intro s hs
    by_cases hsa : s < a
    · apply h₁
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, min_le_left ε₁ ε₂]
    by_cases hsb : b < s
    · apply h₂
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2, min_le_right ε₁ ε₂]
    exact hsub ⟨not_lt.1 hsa, not_lt.1 hsb⟩
  set m := (a + b) / 2 with hm
  let χ : ContDiffBump m := ⟨(b - a) / 2 + ε / 3, (b - a) / 2 + 2 * ε / 3, by linarith,
    by linarith⟩
  refine ⟨χ, ε / 3, by positivity, χ.contDiff, fun s hs => ?_, fun s hs => ?_,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans hIoo⟩
  · apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |s - m| ≤ (b - a) / 2 + ε / 3
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · have hfar : (b - a) / 2 + ε ≤ |s - m| := by
      by_contra h
      apply hs
      apply hIoo
      rw [not_le, abs_lt] at h
      constructor <;> linarith [h.1, h.2]
    filter_upwards [Metric.ball_mem_nhds s (show 0 < ε / 3 by positivity)] with r hr
    apply χ.zero_of_le_dist
    rw [Metric.mem_ball, Real.dist_eq] at hr
    rw [Real.dist_eq]
    have h3 := abs_sub_abs_le_abs_sub (s - m) (r - m)
    have h4 : |s - m - (r - m)| = |r - s| := by rw [abs_sub_comm]; ring_nf
    change (b - a) / 2 + 2 * ε / 3 ≤ |r - m|
    linarith

theorem natCast_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by
  change (↑(m : ENat) : WithTop ENat) ≤ ↑(⊤ : ENat)
  exact WithTop.coe_le_coe.mpr le_top

private theorem totalSpace_mk_eq_of_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    {x y : X} (h : x = y) (v : ThreeSpace) :
    (TotalSpace.mk' ThreeSpace x v : TangentBundle ThreeModel X) =
      TotalSpace.mk' ThreeSpace y v := by
  subst h
  rfl

private theorem mfderiv_apply_congr_point {X N : Type*} [TopologicalSpace X]
    [ChartedSpace ThreeSpace X]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] {F : X → N} {x y : X} (h : x = y)
    (a : TangentSpace ThreeModel x) (b : TangentSpace ThreeModel y)
    (hab : (a : ThreeSpace) = b) :
    (mfderiv ThreeModel ThreeModel F x a : ThreeSpace) = mfderiv ThreeModel ThreeModel F y b := by
  subst h
  rw [show a = b from hab]

private theorem isLAdaptedAt_congr {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := ThreeModel) (M := X) D} {T : ℝ} {γ : ℝ → X}
    {P Q : ∀ s, TangentSpace ThreeModel (γ s)} {s : ℝ}
    (h : ∀ᶠ r in 𝓝 s, (P r : ThreeSpace) = Q r) (hP : IsLAdaptedAt S T γ P s) :
    IsLAdaptedAt S T γ Q s := by
  have hc := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve (I := ThreeModel)
    (S.base.metric (T - s ^ 2)) Q P (Filter.EventuallyEq.refl _ _) (h.mono fun r hr => hr.symm)
  unfold IsLAdaptedAt at hP ⊢
  rw [show covDerivAlong (I := ThreeModel) (S.base.metric (T - s ^ 2)) γ Q s =
    covDerivAlong (I := ThreeModel) (S.base.metric (T - s ^ 2)) γ P s from hc, hP,
    show P s = Q s from h.self_of_nhds]

variable {H : ObservedHistory.{u}} {first last fst : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {hfst : first ≤ fst} {T w v : ℝ} {p : (H.stage last).Carrier} {Z₀ : H.historyLExpDomain hle T w p}

namespace LFamilyChain

variable (ch : H.LFamilyChain hle hfst T w v p Z₀)

open Classical in
def bump (k : ℕ) : ℝ → ℝ :=
  if hk : k < ch.n then
    Classical.choose (exists_bump_eq_one (ch.isOpen_K k) (ch.lt k hk).le (ch.piece_K k hk))
  else 0

theorem bump_spec {k : ℕ} (hk : k < ch.n) : ∃ δ > 0, ContDiff ℝ ∞ (ch.bump k) ∧
    (∀ s ∈ Ioo (ch.c k - δ) (ch.c (k + 1) + δ), ch.bump k s = 1) ∧
    (∀ s, s ∉ ch.K k → ∀ᶠ r in 𝓝 s, ch.bump k r = 0) ∧
    Ioo (ch.c k - δ) (ch.c (k + 1) + δ) ⊆ ch.K k := by
  have h := Classical.choose_spec
    (exists_bump_eq_one (ch.isOpen_K k) (ch.lt k hk).le (ch.piece_K k hk))
  simp only [bump, dite_eq_left hk]
  exact h

def familyDeriv (k : ℕ) (B : ThreeSpace) (s : ℝ) : ThreeSpace :=
  mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, s)) Z₀.1 B

def jacobiField (i : Fin (Module.finrank ℝ ThreeSpace)) : ch.toLWindowChain.Field :=
  fun k s => ch.bump k s • ch.familyDeriv k (chartModelBasis ThreeSpace i) s

theorem contMDiffAt_familyDeriv {k : ℕ} (B : ThreeSpace) {s : ℝ} (hs : s ∈ ch.K k) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent ∞ (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t)
      (ch.familyDeriv k B t : TangentSpace ThreeModel (ch.γ k t)) :
        TangentBundle ThreeModel (ch.W k).X)) s := by
  have hβ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ThreeSpace)) ThreeModel ∞
      (Function.uncurry fun (t : ℝ) (Z : ThreeSpace) => ch.β k (Z, t))
        (s, (show ThreeSpace from Z₀.1)) := by
    have hat : ContMDiffAt (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ThreeModel ∞ (ch.β k)
        ((show ThreeSpace from Z₀.1), s) :=
      (ch.smooth k (Z₀.1, s) ⟨ch.mem_V k, hs⟩).contMDiffAt
        (((ch.isOpen_V k).prod (ch.isOpen_K k)).mem_nhds ⟨ch.mem_V k, hs⟩)
    exact hat.comp (s, (show ThreeSpace from Z₀.1)) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have h := ContMDiffAt.tangentMap_const_apply (m := ∞) (I := 𝓘(ℝ, ThreeSpace))
    (J := 𝓘(ℝ, ℝ)) (I' := ThreeModel) (M := ThreeSpace) (N := ℝ)
    (f := fun (t : ℝ) (Z : ThreeSpace) => ch.β k (Z, t)) (x := s) (show ThreeSpace from Z₀.1) B
    hβ (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(ch.isOpen_K k).mem_nhds hs] with t ht
  exact totalSpace_mk_eq_of_eq (ch.curve k t ht).symm _

theorem contMDiff_jacobiField (i : Fin (Module.finrank ℝ ThreeSpace)) {k : ℕ} (hk : k < ch.n) :
    ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞ (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t)
      (ch.jacobiField i k t) : TangentBundle ThreeModel (ch.W k).X)) := by
  obtain ⟨δ, -, hρ, -, hzero, -⟩ := ch.bump_spec hk
  intro t
  by_cases ht : t ∈ ch.K k
  · exact contMDiffAt_totalSpace_smul
      (V := fun t => (ch.familyDeriv k (chartModelBasis ThreeSpace i)
        t : TangentSpace ThreeModel (ch.γ k t))) hρ.contMDiff.contMDiffAt
      (ch.contMDiffAt_familyDeriv _ ht)
  · refine (contMDiffAt_totalSpace_zero (ch.contMDiff k).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hzero t ht] with r hr
    simp only [jacobiField, hr, zero_smul]
    rfl

theorem isLRegularizedJacobi_jacobiField (i : Fin (Module.finrank ℝ ThreeSpace)) {k : ℕ}
    (hk : k < ch.n) : ∃ a b, a < ch.c k ∧ ch.c (k + 1) < b ∧
      IsLRegularizedJacobi (ch.W k).S T (ch.γ k) (ch.jacobiField i k) (Ioo a b) := by
  obtain ⟨δ, hδ, -, hone, -, hsub⟩ := ch.bump_spec hk
  refine ⟨ch.c k - δ, ch.c (k + 1) + δ, by linarith, by linarith, fun s hs => ?_⟩
  have hJ := isLRegularizedJacobi_mfderiv_of_contMDiffOn (ch.W k).S T (ch.isOpen_V k)
    (ch.isOpen_K k) (ch.smooth k) (ch.family k) (ch.mem_V k) (chartModelBasis ThreeSpace i) s
    (hsub hs)
  refine HasLRegularizedJacobiAt.congr_of_eqOn _ _ _ _ s _ isOpen_Ioo hs
    (fun r hr => ch.curve k r (hsub hr)) (fun r hr => ?_) hJ
  change _ = ch.bump k r • ch.familyDeriv k (chartModelBasis ThreeSpace i) r
  rw [hone r hr, one_smul]
  rfl

private theorem bump_zero (hn : 0 < ch.n) : ch.bump 0 0 = 1 := by
  obtain ⟨δ, hδ, -, hone, -, -⟩ := ch.bump_spec hn
  refine hone 0 ⟨?_, ?_⟩
  · rw [ch.c_zero]; linarith
  · have := ch.lt 0 hn
    rw [ch.c_zero] at this
    linarith

theorem jacobiField_zero (hn : 0 < ch.n) (i : Fin (Module.finrank ℝ ThreeSpace)) :
    ch.jacobiField i 0 0 = 0 := by
  obtain ⟨x, L, -, hbase⟩ := ch.base
  have h0K : (0 : ℝ) ∈ ch.K 0 := by
    have h := ch.piece_K 0 hn (left_mem_Icc.2 (ch.lt 0 hn).le)
    rwa [ch.c_zero] at h
  have hconst : (fun Z : ThreeSpace => ch.β 0 (Z, 0)) =ᶠ[𝓝 (show ThreeSpace from Z₀.1)]
      fun _ => x := by
    filter_upwards [(ch.isOpen_V 0).mem_nhds (ch.mem_V 0)] with Z hZ
    exact (hbase Z hZ 0 h0K).2.trans (lRegularizedCurve_zero _ _ _ _)
  have h0 : mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z : ThreeSpace => ch.β 0 (Z, 0))
      (show ThreeSpace from Z₀.1) = 0 :=
    hconst.mfderiv_eq.trans (mfderiv_const (x := show ThreeSpace from Z₀.1) (c := x))
  change ch.bump 0 0 • ch.familyDeriv 0 (chartModelBasis ThreeSpace i) 0 = 0
  simp only [familyDeriv, h0]
  change ch.bump 0 0 • (0 : ThreeSpace) = 0
  exact smul_zero _

private theorem familyDeriv_eq_historyLJacobiField {k : ℕ} (j : H.StageInterval (ch.lo k) (ch.hi k))
    (i : Fin (Module.finrank ℝ ThreeSpace)) {r : ℝ} (hrK : r ∈ ch.K k) (hr0 : 0 < r)
    (hr : r ∈ Ioo (H.regularizedStageStart T (ch.W k).a j.val)
      (H.regularizedStageEnd T (ch.W k).b j.val)) :
    (H.historyLJacobiField hle T w p Z₀ ⟨j.val, (hfst.trans (ch.first_le k)).trans j.property.1,
        j.property.2.trans (ch.le_last k)⟩ i r : ThreeSpace) =
      mfderiv ThreeModel ThreeModel ((ch.W k).f j) (ch.β k (Z₀.1, r))
        (ch.familyDeriv k (chartModelBasis ThreeSpace i) r) :=
  historyLJacobiField_eq_mfderiv (hlo := hfst.trans (ch.first_le k)) (hhi := ch.le_last k)
    (K := ch.K k ∩ Ioi 0) (ch.isOpen_V k) (ch.mem_V k) (ch.V_sub k)
    ((ch.isOpen_K k).inter isOpen_Ioi)
    ((ch.smooth k).mono (prod_mono subset_rfl inter_subset_left))
    (fun Z hZ j r hr => ch.rep k Z hZ j r ⟨hr.1.1, hr.2⟩) j i ⟨⟨hrK, hr0⟩, hr⟩

theorem mfderiv_jacobiField_eq {k : ℕ} (j : H.StageInterval (ch.lo k) (ch.hi k))
    (i : Fin (Module.finrank ℝ ThreeSpace)) {r : ℝ} (hrK : r ∈ ch.K k) (hr0 : 0 < r)
    (hr : r ∈ Ioo (H.regularizedStageStart T (ch.W k).a j.val)
      (H.regularizedStageEnd T (ch.W k).b j.val)) (hone : ch.bump k r = 1) :
    (mfderiv ThreeModel ThreeModel ((ch.W k).f j) (ch.γ k r) (ch.jacobiField i k r) :
      ThreeSpace) =
    H.historyLJacobiField hle T w p Z₀ ⟨j.val, (hfst.trans (ch.first_le k)).trans j.property.1,
        j.property.2.trans (ch.le_last k)⟩ i r := by
  rw [ch.familyDeriv_eq_historyLJacobiField j i hrK hr0 hr]
  refine mfderiv_apply_congr_point (ch.curve k r hrK).symm _ _ ?_
  change ch.bump k r • ch.familyDeriv k (chartModelBasis ThreeSpace i) r = _
  rw [hone, one_smul]

theorem node_facts {k : ℕ} (hk : k + 1 < ch.n) :
    ch.c (k + 1) ∈ ch.K k ∧ ch.c (k + 1) ∈ ch.K (k + 1) ∧ 0 < ch.c (k + 1) ∧
      (∀ᶠ s in 𝓝 (ch.c (k + 1)), ch.bump k s = 1) ∧
      (∀ᶠ s in 𝓝 (ch.c (k + 1)), ch.bump (k + 1) s = 1) := by
  have hk' : k < ch.n := Nat.lt_of_succ_lt hk
  obtain ⟨δ, hδ, -, hone, -, -⟩ := ch.bump_spec hk'
  obtain ⟨δ', hδ', -, hone', -, -⟩ := ch.bump_spec hk
  have hlt := ch.lt k hk'
  have hlt' := ch.lt (k + 1) hk
  refine ⟨ch.piece_K k hk' (right_mem_Icc.2 hlt.le), ch.piece_K (k + 1) hk
    (left_mem_Icc.2 hlt'.le), (ch.c_nonneg hk').trans_lt hlt, ?_, ?_⟩
  · exact Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hone
  · exact Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) hone'

theorem isGlued_jacobiField (i : Fin (Module.finrank ℝ ThreeSpace)) :
    ch.toLWindowChain.IsGlued (ch.jacobiField i) := by
  intro k hk
  obtain ⟨hK, hK', h0, hone, hone'⟩ := ch.node_facts hk
  have hk' : k < ch.n := Nat.lt_of_succ_lt hk
  change (mfderiv ThreeModel ThreeModel ((ch.W k).f (ch.bottom hk')) (ch.γ k (ch.c (k + 1)))
      (ch.jacobiField i k (ch.c (k + 1))) : ThreeSpace) =
    mfderiv ThreeModel ThreeModel ((ch.W (k + 1)).f (ch.top hk)) (ch.γ (k + 1) (ch.c (k + 1)))
      (ch.jacobiField i (k + 1) (ch.c (k + 1)))
  rw [ch.mfderiv_jacobiField_eq (ch.bottom hk') i hK h0 (ch.node k hk).1 hone.self_of_nhds,
    ch.mfderiv_jacobiField_eq (ch.top hk) i hK' h0 (ch.node k hk).2 hone'.self_of_nhds]
  rfl

private theorem mfderiv_covDerivAlong_jacobiField {k : ℕ} (hk : k < ch.n)
    (j : H.StageInterval (ch.lo k) (ch.hi k)) (i : Fin (Module.finrank ℝ ThreeSpace)) {r : ℝ}
    (hrK : r ∈ ch.K k) (hr0 : 0 < r)
    (hr : r ∈ Ioo (H.regularizedStageStart T (ch.W k).a j.val)
      (H.regularizedStageEnd T (ch.W k).b j.val)) (hone : ∀ᶠ s in 𝓝 r, ch.bump k s = 1) :
    (mfderiv ThreeModel ThreeModel ((ch.W k).f j) (ch.γ k r)
        (covDerivAlong (I := ThreeModel) ((ch.W k).S.base.metric (T - r ^ 2)) (ch.γ k)
          (ch.jacobiField i k) r) : ThreeSpace) =
      covDerivAlong (I := ThreeModel) (H.stageMetric j.val (T - r ^ 2))
        (fun s => H.historyLCurveMap hle T w p Z₀ ⟨j.val,
          (hfst.trans (ch.first_le k)).trans j.property.1, j.property.2.trans (ch.le_last k)⟩ s
            Z₀.1)
        (fun s => H.historyLJacobiField hle T w p Z₀ ⟨j.val,
          (hfst.trans (ch.first_le k)).trans j.property.1, j.property.2.trans (ch.le_last k)⟩
            i s) r := by
  have hmet : ∀ x (a b : TangentSpace ThreeModel x),
      (H.stageMetric j.val (T - r ^ 2)).inner ((ch.W k).f j x)
        (mfderiv ThreeModel ThreeModel ((ch.W k).f j) x a)
        (mfderiv ThreeModel ThreeModel ((ch.W k).f j) x b) =
      ((ch.W k).S.base.metric (T - r ^ 2)).inner x a b := by
    intro x a b
    rw [(ch.W k).metric j r hr, localPullMetric_inner]
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ThreeModel (ch.γ k) r :=
    (ch.contMDiff k).mdifferentiableAt (by simp)
  have hV := differentiableAt_chartRepAt_of_contMDiff_two (I := ThreeModel)
    ((ch.contMDiff_jacobiField i hk).of_le (natCast_le_infty 2)) r
  rw [mfderiv_covDerivAlong_of_isLocalDiffeomorph _ _ ((ch.W k).localDiffeomorph j) hmet (ch.γ k)
    (ch.jacobiField i k) hγ hV]
  have hU : ∀ᶠ s in 𝓝 r, s ∈ ch.K k ∧ 0 < s ∧ s ∈ Ioo (H.regularizedStageStart T (ch.W k).a j.val)
      (H.regularizedStageEnd T (ch.W k).b j.val) :=
    ((ch.isOpen_K k).inter (isOpen_Ioi.inter isOpen_Ioo)).mem_nhds ⟨hrK, Set.mem_Ioi.mpr hr0, hr⟩
  refine DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve (I := ThreeModel) _
    _ _ ?_ ?_
  · filter_upwards [hU] with s hs
    rw [← ch.curve k s hs.1, historyLCurveMap_self]
    exact (ch.rep k Z₀.1 (ch.mem_V k) j s ⟨hs.1, hs.2.2⟩).symm
  · filter_upwards [hU, hone] with s hs hs1
    exact ch.mfderiv_jacobiField_eq j i hs.1 hs.2.1 hs.2.2 hs1

theorem isGlued_covDerivField_jacobiField (i : Fin (Module.finrank ℝ ThreeSpace)) :
    ch.toLWindowChain.IsGlued (ch.toLWindowChain.covDerivField (ch.jacobiField i)) := by
  intro k hk
  obtain ⟨hK, hK', h0, hone, hone'⟩ := ch.node_facts hk
  have hk' : k < ch.n := Nat.lt_of_succ_lt hk
  change (mfderiv ThreeModel ThreeModel ((ch.W k).f (ch.bottom hk')) (ch.γ k (ch.c (k + 1)))
      (covDerivAlong (I := ThreeModel) ((ch.W k).S.base.metric (T - ch.c (k + 1) ^ 2)) (ch.γ k)
        (ch.jacobiField i k) (ch.c (k + 1))) : ThreeSpace) =
    mfderiv ThreeModel ThreeModel ((ch.W (k + 1)).f (ch.top hk)) (ch.γ (k + 1) (ch.c (k + 1)))
      (covDerivAlong (I := ThreeModel) ((ch.W (k + 1)).S.base.metric (T - ch.c (k + 1) ^ 2))
        (ch.γ (k + 1)) (ch.jacobiField i (k + 1)) (ch.c (k + 1)))
  rw [ch.mfderiv_covDerivAlong_jacobiField hk' (ch.bottom hk') i hK h0 (ch.node k hk).1 hone,
    ch.mfderiv_covDerivAlong_jacobiField hk (ch.top hk) i hK' h0 (ch.node k hk).2 hone']
  rfl

private theorem exists_adapted_piece {k : ℕ} (hk : k < ch.n) {b : ℝ} (hb : ch.c (k + 1) = b)
    (V : TangentSpace ThreeModel (ch.γ k b)) :
    ∃ (P : ∀ s, TangentSpace ThreeModel (ch.γ k s)) (Ω : Set ℝ), IsOpen Ω ∧
      Icc (ch.c k) b ⊆ Ω ∧ ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
        (fun s => (TotalSpace.mk' ThreeSpace (ch.γ k s) (P s) :
          TangentBundle ThreeModel (ch.W k).X)) Ω ∧
      P b = V ∧ IsLAdapted (ch.W k).S T (ch.γ k) P Ω := by
  subst hb
  have : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨a, b, ha, hb, hgeo⟩ := ch.geodesic k hk
  obtain ⟨P, Ω, hΩ, hsub, -, hP, hPb, hPad⟩ := exists_lAdaptedField_on_Icc (ch.W k).S
    (ch.W k).solution T (ch.γ k) (ch.contMDiff k) (ch.lt k hk).le isOpen_Ioo
    (fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩) (fun s hs => (hgeo s hs).1) V
  exact ⟨P, Ω, hΩ, hsub, hP, hPb, hPad⟩

private theorem exists_adaptedFrame_aux (hn : 0 < ch.n) : ∀ d, d < ch.n →
    ∃ P : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field,
      (∀ l k, ch.n - 1 - d ≤ k → k < ch.n → ∃ Ω : Set ℝ, IsOpen Ω ∧
        Icc (ch.c k) (ch.c (k + 1)) ⊆ Ω ∧ ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
          (fun s => (TotalSpace.mk' ThreeSpace (ch.γ k s) (P l k s) :
            TangentBundle ThreeModel (ch.W k).X)) Ω ∧
        IsLAdapted (ch.W k).S T (ch.γ k) (P l k) Ω) ∧
      (∀ l k (hk : k + 1 < ch.n), ch.n - 1 - d ≤ k → ch.toLWindowChain.GluedAt (P l) hk) ∧
      ∀ l l', ((ch.W (ch.n - 1)).S.base.metric (T - ch.c ch.n ^ 2)).inner
        (ch.γ (ch.n - 1) (ch.c ch.n)) (P l (ch.n - 1) (ch.c ch.n))
          (P l' (ch.n - 1) (ch.c ch.n)) = if l = l' then 1 else 0 := by
  classical
  intro d
  induction d with
  | zero =>
    intro _
    have hk : ch.n - 1 < ch.n := Nat.sub_lt hn one_pos
    have hb : ch.c (ch.n - 1 + 1) = ch.c ch.n := by rw [Nat.sub_add_cancel hn]
    obtain ⟨basis, hbasis⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
      (I := ThreeModel) ((ch.W (ch.n - 1)).S.base.metric (T - ch.c ch.n ^ 2))
      (ch.γ (ch.n - 1) (ch.c ch.n))
    have hex := fun l : Fin (Module.finrank ℝ ThreeSpace) => ch.exists_adapted_piece hk hb
      (basis l)
    choose Q Ω hΩ hsub hQ hQb hQad using hex
    refine ⟨fun l => Function.update (fun _ _ => 0) (ch.n - 1) (Q l), fun l k hk1 hk2 => ?_,
      fun l k hk hk1 => absurd hk (by omega), fun l l' => ?_⟩
    · obtain rfl : k = ch.n - 1 := by omega
      refine ⟨Ω l, hΩ l, by rw [hb]; exact hsub l, ?_, ?_⟩ <;> simp only [Function.update_self]
      · exact hQ l
      · exact hQad l
    · simp only [Function.update_self, hQb]
      exact hbasis l l'
  | succ d ih =>
    intro hd
    obtain ⟨P, hP, hPg, hPon⟩ := ih (Nat.lt_of_succ_lt hd)
    set m := ch.n - 1 - (d + 1) with hmdef
    have hm1 : m + 1 < ch.n := by omega
    have hm : m < ch.n := Nat.lt_of_succ_lt hm1
    have hmeq : ch.n - 1 - d = m + 1 := by omega
    let e := ((ch.W m).localDiffeomorph (ch.bottom hm)).mfderivToContinuousLinearEquiv
      (by simp) (ch.γ m (ch.c (m + 1)))
    have hex := fun l : Fin (Module.finrank ℝ ThreeSpace) => ch.exists_adapted_piece hm rfl
      (e.symm (mfderiv ThreeModel ThreeModel ((ch.W (m + 1)).f (ch.top hm1))
        (ch.γ (m + 1) (ch.c (m + 1))) (P l (m + 1) (ch.c (m + 1)))))
    choose Q Ω hΩ hsub hQ hQb hQad using hex
    refine ⟨fun l => Function.update (P l) m (Q l), fun l k hk1 hk2 => ?_,
      fun l k hk hk1 => ?_, fun l l' => ?_⟩
    · rcases eq_or_ne k m with rfl | hkm
      · refine ⟨Ω l, hΩ l, hsub l, ?_, ?_⟩ <;> simp only [Function.update_self]
        · exact hQ l
        · exact hQad l
      · simp only [Function.update_of_ne hkm]
        exact hP l k (by omega) hk2
    · rcases eq_or_ne k m with rfl | hkm
      · have h1 : m + 1 ≠ m := by omega
        change (mfderiv ThreeModel ThreeModel ((ch.W m).f (ch.bottom (Nat.lt_of_succ_lt hk)))
            (ch.γ m (ch.c (m + 1))) (Function.update (P l) m (Q l) m (ch.c (m + 1))) :
            ThreeSpace) = mfderiv ThreeModel ThreeModel ((ch.W (m + 1)).f (ch.top hk))
            (ch.γ (m + 1) (ch.c (m + 1))) (Function.update (P l) m (Q l) (m + 1) (ch.c (m + 1)))
        rw [Function.update_self, Function.update_of_ne h1, hQb l]
        exact e.apply_symm_apply _
      · have h1 : k + 1 ≠ m := by omega
        have hg := hPg l k hk (by omega)
        change (mfderiv ThreeModel ThreeModel ((ch.W k).f (ch.bottom (Nat.lt_of_succ_lt hk)))
            (ch.γ k (ch.c (k + 1))) (Function.update (P l) m (Q l) k (ch.c (k + 1))) :
            ThreeSpace) = mfderiv ThreeModel ThreeModel ((ch.W (k + 1)).f (ch.top hk))
            (ch.γ (k + 1) (ch.c (k + 1))) (Function.update (P l) m (Q l) (k + 1) (ch.c (k + 1)))
        rw [Function.update_of_ne hkm, Function.update_of_ne h1]
        exact hg
    · have h1 : ch.n - 1 ≠ m := by omega
      simp only [Function.update_of_ne h1]
      exact hPon l l'

theorem exists_adaptedFrame (hn : 0 < ch.n) :
    ∃ P : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field,
      (∀ l, ∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
          (fun s => (TotalSpace.mk' ThreeSpace (ch.γ k s) (P l k s) :
            TangentBundle ThreeModel (ch.W k).X)) ∧
        ∃ a b, a < ch.c k ∧ ch.c (k + 1) < b ∧ IsLAdapted (ch.W k).S T (ch.γ k) (P l k) (Ioo a b)) ∧
      (∀ l, ch.toLWindowChain.IsGlued (P l)) ∧
      ∀ l l', ((ch.W (ch.n - 1)).S.base.metric (T - ch.c ch.n ^ 2)).inner
        (ch.γ (ch.n - 1) (ch.c ch.n)) (P l (ch.n - 1) (ch.c ch.n))
          (P l' (ch.n - 1) (ch.c ch.n)) = if l = l' then 1 else 0 := by
  classical
  obtain ⟨P, hP, hPg, hPon⟩ := ch.exists_adaptedFrame_aux hn (ch.n - 1) (Nat.sub_lt hn one_pos)
  have hex : ∀ l k, k < ch.n → ∃ ρ : ℝ → ℝ, ∃ δ > 0,
      (∀ s ∈ Ioo (ch.c k - δ) (ch.c (k + 1) + δ), ρ s = 1) ∧
      ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞ (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t)
        (ρ t • P l k t) : TangentBundle ThreeModel (ch.W k).X)) ∧
      IsLAdapted (ch.W k).S T (ch.γ k) (P l k) (Ioo (ch.c k - δ) (ch.c (k + 1) + δ)) := by
    intro l k hk
    obtain ⟨Ω, hΩ, hsub, hsm, had⟩ := hP l k (by omega) hk
    obtain ⟨ρ, δ, hδ, hρ, hone, hzero, hIoo⟩ := exists_bump_eq_one hΩ (ch.lt k hk).le hsub
    refine ⟨ρ, δ, hδ, hone, fun t => ?_, fun s hs => had s (hIoo hs)⟩
    by_cases ht : t ∈ Ω
    · exact contMDiffAt_totalSpace_smul hρ.contMDiff.contMDiffAt
        ((hsm t ht).contMDiffAt (hΩ.mem_nhds ht))
    · refine (contMDiffAt_totalSpace_zero (ch.contMDiff k).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hzero t ht] with r hr
      simp only [hr, zero_smul]
  choose ρ δ hδ hone hsm had using hex
  let P' : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field := fun l k s =>
    if hk : k < ch.n then ρ l k hk s • P l k s else 0
  have hP' : ∀ l k (hk : k < ch.n), ∀ s ∈ Ioo (ch.c k - δ l k hk) (ch.c (k + 1) + δ l k hk),
      P' l k s = P l k s := by
    intro l k hk s hs
    simp only [P', dite_eq_left hk, hone l k hk s hs, one_smul]
  have hnode : ∀ l k (hk : k < ch.n), P' l k (ch.c (k + 1)) = P l k (ch.c (k + 1)) :=
    fun l k hk => hP' l k hk _ ⟨by linarith [ch.lt k hk, hδ l k hk], by linarith [hδ l k hk]⟩
  have hnode' : ∀ l k (hk : k < ch.n), P' l k (ch.c k) = P l k (ch.c k) :=
    fun l k hk => hP' l k hk _ ⟨by linarith [hδ l k hk], by linarith [ch.lt k hk, hδ l k hk]⟩
  refine ⟨P', fun l k hk => ⟨?_, ch.c k - δ l k hk, ch.c (k + 1) + δ l k hk, by
    linarith [hδ l k hk], by linarith [hδ l k hk], fun s hs => ?_⟩, fun l k hk => ?_, ?_⟩
  · simp only [P', dite_eq_left hk]
    exact hsm l k hk
  · refine isLAdaptedAt_congr ?_ (had l k hk s hs)
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    rw [hP' l k hk r hr]
  · have hk' : k < ch.n := Nat.lt_of_succ_lt hk
    change (mfderiv ThreeModel ThreeModel ((ch.W k).f (ch.bottom hk')) (ch.γ k (ch.c (k + 1)))
        (P' l k (ch.c (k + 1))) : ThreeSpace) = mfderiv ThreeModel ThreeModel
        ((ch.W (k + 1)).f (ch.top hk)) (ch.γ (k + 1) (ch.c (k + 1)))
        (P' l (k + 1) (ch.c (k + 1)))
    rw [hnode l k hk', hnode' l (k + 1) hk]
    exact hPg l k hk (by omega)
  · have hk : ch.n - 1 < ch.n := Nat.sub_lt hn one_pos
    have hcn : ch.c ch.n = ch.c (ch.n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
    intro l l'
    have e1 : P' l (ch.n - 1) (ch.c ch.n) = P l (ch.n - 1) (ch.c ch.n) := by
      rw [hcn]; exact hnode l _ hk
    have e2 : P' l' (ch.n - 1) (ch.c ch.n) = P l' (ch.n - 1) (ch.c ch.n) := by
      rw [hcn]; exact hnode l' _ hk
    rw [e1, e2]
    exact hPon l l'

end LFamilyChain

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/VariationFields.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/IndexTrace.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u

theorem inner_congr_point' {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] (g : SmoothRiemannianMetric ThreeModel N) {p q : N} (h : p = q)
    (a b : TangentSpace ThreeModel p) (a' b' : TangentSpace ThreeModel q)
    (ha : (a : ThreeSpace) = a') (hb : (b : ThreeSpace) = b') :
    g.inner p a b = g.inner q a' b' := by
  subst h
  rw [show a = a' from ha, show b = b' from hb]

private theorem finrank_threeSpace : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]

private theorem lVelocity_congr_eventually {N : Type*} [TopologicalSpace N]
    [ChartedSpace ThreeSpace N] {γ δ : ℝ → N} {t : ℝ} (h : γ =ᶠ[𝓝 t] δ) :
    (lVelocity (I := ThreeModel) γ t : ThreeSpace) = lVelocity (I := ThreeModel) δ t := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := ThreeModel) h
  with_unfolding_all exact congrArg (fun L => L (1 : ℝ)) hmf

variable {H : ObservedHistory.{u}} {first last fst : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {hfst : first ≤ fst} {T w v : ℝ} {p : (H.stage last).Carrier}
  {Z₀ : H.historyLExpDomain hle T w p}

namespace LFamilyChain

variable (ch : H.LFamilyChain hle hfst T w v p Z₀)

def IsAdaptedFrame (P : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field) : Prop :=
  (∀ l, ∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
      (fun s => (TotalSpace.mk' ThreeSpace (ch.γ k s) (P l k s) :
        TangentBundle ThreeModel (ch.W k).X)) ∧
    ∃ a b, a < ch.c k ∧ ch.c (k + 1) < b ∧ IsLAdapted (ch.W k).S T (ch.γ k) (P l k) (Ioo a b)) ∧
  (∀ l, ch.toLWindowChain.IsGlued (P l)) ∧
  ∀ l l', ((ch.W (ch.n - 1)).S.base.metric (T - ch.c ch.n ^ 2)).inner
    (ch.γ (ch.n - 1) (ch.c ch.n)) (P l (ch.n - 1) (ch.c ch.n))
      (P l' (ch.n - 1) (ch.c ch.n)) = if l = l' then 1 else 0

theorem exists_isAdaptedFrame (hn : 0 < ch.n) : ∃ P, ch.IsAdaptedFrame P :=
  ch.exists_adaptedFrame hn

private theorem inner_node {A B : ch.toLWindowChain.Field} {k : ℕ} (hk : k + 1 < ch.n)
    (hA : ch.toLWindowChain.GluedAt A hk) (hB : ch.toLWindowChain.GluedAt B hk) :
    ((ch.W k).S.base.metric (T - ch.c (k + 1) ^ 2)).inner (ch.γ k (ch.c (k + 1)))
        (A k (ch.c (k + 1))) (B k (ch.c (k + 1))) =
      ((ch.W (k + 1)).S.base.metric (T - ch.c (k + 1) ^ 2)).inner
        (ch.γ (k + 1) (ch.c (k + 1))) (A (k + 1) (ch.c (k + 1))) (B (k + 1) (ch.c (k + 1))) := by
  rw [(ch.W k).metric (ch.bottom (Nat.lt_of_succ_lt hk)) _ (ch.node k hk).1,
    (ch.W (k + 1)).metric (ch.top hk) _ (ch.node k hk).2, localPullMetric_inner,
    localPullMetric_inner]
  exact inner_congr_point' _ (ch.toLWindowChain.bottom_eq_top hk) _ _ _ _ hA hB

theorem regular_of_mem_piece {k : ℕ} (hk : k < ch.n) :
    ∃ a b, a < ch.c k ∧ ch.c (k + 1) < b ∧ ∀ s ∈ Ioo a b, T - s ^ 2 ∈ (ch.W k).D.regular := by
  obtain ⟨a, b, ha, hb, hgeo⟩ := ch.geodesic k hk
  exact ⟨a, b, ha, hb, fun s hs => (hgeo s hs).1⟩

variable {ch}

private theorem IsAdaptedFrame.inner_eq
    {P : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field}
    (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) : ∀ k < ch.n, ∀ s ∈ Icc (ch.c k) (ch.c (k + 1)),
      ∀ l l', ((ch.W k).S.base.metric (T - s ^ 2)).inner (ch.γ k s) (P l k s) (P l' k s) =
        if l = l' then 1 else 0 := by
  obtain ⟨hPs, hPg, hPon⟩ := hP
  have step : ∀ k (hk : k < ch.n), ∀ s ∈ Icc (ch.c k) (ch.c (k + 1)), ∀ l l',
      ((ch.W k).S.base.metric (T - s ^ 2)).inner (ch.γ k s) (P l k s) (P l' k s) =
        ((ch.W k).S.base.metric (T - ch.c (k + 1) ^ 2)).inner (ch.γ k (ch.c (k + 1)))
          (P l k (ch.c (k + 1))) (P l' k (ch.c (k + 1))) := by
    intro k hk s hs l l'
    obtain ⟨a, b, ha, hb, hreg⟩ := ch.regular_of_mem_piece hk
    obtain ⟨a₁, b₁, ha₁, hb₁, had₁⟩ := (hPs l k hk).2
    obtain ⟨a₂, b₂, ha₂, hb₂, had₂⟩ := (hPs l' k hk).2
    have hsub : ∀ r ∈ Icc s (ch.c (k + 1)), r ∈ Icc (ch.c k) (ch.c (k + 1)) :=
      fun r hr => ⟨hs.1.trans hr.1, hr.2⟩
    exact metric_inner_eq_of_isLAdapted (ch.W k).S (ch.W k).solution T (ch.γ k) (P l k) (P l' k)
      hs.2 (fun r hr => hreg r ⟨ha.trans_le (hsub r hr).1, (hsub r hr).2.trans_lt hb⟩)
      (fun r _ => (ch.contMDiff k).mdifferentiableAt (by simp))
      (fun r _ => differentiableAt_chartRepAt_of_contMDiff_two (I := ThreeModel)
        ((hPs l k hk).1.of_le (natCast_le_infty 2)) r)
      (fun r _ => differentiableAt_chartRepAt_of_contMDiff_two (I := ThreeModel)
        ((hPs l' k hk).1.of_le (natCast_le_infty 2)) r)
      (fun r hr => had₁ r ⟨ha₁.trans_le (hsub r hr).1, (hsub r hr).2.trans_lt hb₁⟩)
      (fun r hr => had₂ r ⟨ha₂.trans_le (hsub r hr).1, (hsub r hr).2.trans_lt hb₂⟩)
  have key : ∀ d, d < ch.n → ∀ l l', ((ch.W (ch.n - 1 - d)).S.base.metric
      (T - ch.c (ch.n - 1 - d + 1) ^ 2)).inner (ch.γ (ch.n - 1 - d) (ch.c (ch.n - 1 - d + 1)))
        (P l (ch.n - 1 - d) (ch.c (ch.n - 1 - d + 1)))
        (P l' (ch.n - 1 - d) (ch.c (ch.n - 1 - d + 1))) = if l = l' then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro _ l l'
      have h : ch.n - 1 - 0 + 1 = ch.n := by omega
      simp only [Nat.sub_zero]
      rw [show ch.n - 1 + 1 = ch.n by omega]
      exact hPon l l'
    | succ d ih =>
      intro hd l l'
      set k := ch.n - 1 - (d + 1) with hkdef
      have hk1 : k + 1 < ch.n := by omega
      have hkd : ch.n - 1 - d = k + 1 := by omega
      have h := ih (Nat.lt_of_succ_lt hd)
      rw [hkd] at h
      rw [ch.inner_node hk1 (hPg l k hk1) (hPg l' k hk1),
        step (k + 1) hk1 _ (left_mem_Icc.2 (ch.lt (k + 1) hk1).le)]
      exact h l l'
  intro k hk s hs l l'
  rw [step k hk s hs]
  have h := key (ch.n - 1 - k) (by omega) l l'
  rwa [show ch.n - 1 - (ch.n - 1 - k) = k by omega] at h

variable (ch) in
def energy (k : ℕ) (s : ℝ) : ℝ :=
  s * lRegularizedLagrangian (ch.W k).S T (ch.γ k) s / 4 -
    s ^ 3 * (ch.W k).S.scalar (T - s ^ 2) (ch.γ k s)

private theorem isLRegularizedCurveOn_of_geodesic {X : Type*} [TopologicalSpace X]
    [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X] {D : RealTimeInterval}
    {S : SolutionOn (I := ThreeModel) (M := X) D} {γ : ℝ → X} {J : Set ℝ}
    (h : IsLRegularizedGeodesicOn S T γ J) :
    IsLRegularizedCurveOn S T γ J (γ 0)
      ((2 : ℝ)⁻¹ • lVelocity (I := ThreeModel) γ 0) := by
  refine ⟨rfl, ?_, h⟩
  rw [two_nsmul, ← add_smul]
  norm_num

theorem sum_ricciAt_eq_scalar {X : Type*} [TopologicalSpace X]
    [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X]
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := X) D) (t : ℝ) (x : X)
    (B : Fin (Module.finrank ℝ ThreeSpace) → TangentSpace ThreeModel x)
    (hB : ∀ i j, (S.base.metric t).inner x (B i) (B j) = if i = j then 1 else 0) :
    ∑ i, S.ricciAt t x (vec2 (B i) (B i)) = S.scalar t x := by
  have : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  calc ∑ i, S.ricciAt t x (vec2 (B i) (B i)) =
        ∑ i, ricciTensor (I := ThreeModel) (S.base.metric t) x (B i) (B i) :=
          Finset.sum_congr rfl fun i _ => metricRicciAt_apply_eq_ricciTensor (I := ThreeModel)
            (S.base.metric t) x (B i) (B i)
    _ = scalarCurv (I := ThreeModel) (S.base.metric t) x :=
      (scalarCurv_eq_orthonormal_trace (I := ThreeModel) (S.base.metric t) x B hB).symm
    _ = metricScalarAt (I := ThreeModel) (S.base.metric t) x :=
      (metricScalar_eq_scal (I := ThreeModel) (S.base.metric t) x).symm

variable {P : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field}

private theorem IsAdaptedFrame.isLAdaptedAt (hP : ch.IsAdaptedFrame P)
    (l : Fin (Module.finrank ℝ ThreeSpace))
    {k : ℕ} (hk : k < ch.n) {s : ℝ} (hs : s ∈ Icc (ch.c k) (ch.c (k + 1))) :
    IsLAdaptedAt (ch.W k).S T (ch.γ k) (P l k) s := by
  obtain ⟨a, b, ha, hb, had⟩ := (hP.1 l k hk).2
  exact had s ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩

private theorem sum_integrand_eq (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) {k : ℕ} (hk : k < ch.n)
    {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : s ∈ Icc (ch.c k) (ch.c (k + 1))) :
    ∑ l, lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k) (fun r => (r / b) • P l k r)
        (fun r => (r / b) • P l k r) s =
      (s / b) ^ 2 * ∑ l, lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k) (P l k) (P l k) s +
        3 / (2 * b ^ 2) - (2 * s ^ 2 / b ^ 2) * (ch.W k).S.scalar (T - s ^ 2) (ch.γ k s) := by
  have hON := hP.inner_eq hn k hk s hs
  have hf : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r / b) (1 / b) r := fun r => by
    simpa using (hasDerivAt_id r).div_const b
  have hterm : ∀ l, lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k) (fun r => (r / b) • P l k r)
      (fun r => (r / b) • P l k r) s =
      (s / b) ^ 2 * lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k) (P l k) (P l k) s +
        1 / (2 * b ^ 2) - 2 * s * (s / b) * (1 / b) *
          (ch.W k).S.ricciAt (T - s ^ 2) (ch.γ k s) (vec2 (P l k s) (P l k s)) := by
    intro l
    rw [lRegularizedIndexIntegrand_smul_function_self_of_isLAdaptedAt (ch.W k).S T (ch.γ k)
      (P l k) (fun r => r / b) s (hf s).differentiableAt
      (differentiableAt_chartRepAt_of_contMDiff_two (I := ThreeModel)
        ((hP.1 l k hk).1.of_le (natCast_le_infty 2)) s) (hP.isLAdaptedAt l hk hs),
      (hf s).deriv, hON l l, ite_eq_left rfl]
    field_simp
  rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ricciAt_eq_scalar (ch.W k).S _ _ (fun l => P l k s) hON, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have h3 : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by exact_mod_cast finrank_threeSpace
  simp only [nsmul_eq_mul]
  rw [h3]
  ring

private theorem hasDerivAt_energy (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) {k : ℕ} (hk : k < ch.n)
    {s : ℝ} (hs : s ∈ Icc (ch.c k) (ch.c (k + 1))) :
    HasDerivAt (ch.energy k) (lRegularizedLagrangian (ch.W k).S T (ch.γ k) s / 4 +
      (s ^ 2 * ∑ l, lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k) (P l k) (P l k) s -
        2 * s ^ 2 * (ch.W k).S.scalar (T - s ^ 2) (ch.γ k s))) s := by
  have : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨a, b, ha, hb, hgeo⟩ := ch.geodesic k hk
  have hsab : s ∈ Ioo a b := ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hL := (lLagMul_deriv (ch.W k).S (ch.W k).solution T
    (isLRegularizedCurveOn_of_geodesic hgeo) hsab).div_const 4
  have hR := lTrace_deriv (ch.W k).S (ch.W k).solution T (ch.γ k) (fun l => P l k) s
    (hgeo s hsab).1 ((ch.contMDiff k).mdifferentiableAt (by simp))
    (fun l => hP.isLAdaptedAt l hk hs) (hP.inner_eq hn k hk s hs)
  refine (hL.sub hR).congr_deriv ?_
  ring

theorem contMDiff_scaled (hP : ch.IsAdaptedFrame P) (l : Fin (Module.finrank ℝ ThreeSpace))
    {k : ℕ} (hk : k < ch.n) (b : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞ (fun r => (TotalSpace.mk' ThreeSpace (ch.γ k r)
      ((r / b) • P l k r) : TangentBundle ThreeModel (ch.W k).X)) := fun t =>
  contMDiffAt_totalSpace_smul (contDiff_id.div_const b).contMDiff.contMDiffAt
    ((hP.1 l k hk).1 t)

private theorem intervalIntegrable_lagrangian {k : ℕ} (hk : k < ch.n) :
    IntervalIntegrable (lRegularizedLagrangian (ch.W k).S T (ch.γ k)) MeasureTheory.volume
      (ch.c k) (ch.c (k + 1)) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 (ch.γ k) := (ch.contMDiff k).of_le (by decide)
  have hc := lRegularizedLagrangian_continuousOn_carrier (ch.W k).S (ch.W k).solution (ch.γ k) hγ
  have hh := hc.comp (s := Icc (ch.c k) (ch.c (k + 1)))
    (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => (ch.W k).mem_carrier (ch.piece k hk ht))
  exact hh.intervalIntegrable_of_Icc (ch.lt k hk).le

private theorem sum_lRegularizedIndex_piece (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) {k : ℕ}
    (hk : k < ch.n) {b : ℝ} (hb : 0 < b) :
    ∑ l, lRegularizedIndex (ch.W k).S T (ch.γ k) (fun r => (r / b) • P l k r)
        (fun r => (r / b) • P l k r) (ch.c k) (ch.c (k + 1)) =
      (ch.energy k (ch.c (k + 1)) - ch.energy k (ch.c k) -
          lRegularizedAction (ch.W k).S T (ch.γ k) (ch.c k) (ch.c (k + 1)) / 4) / b ^ 2 +
        3 * (ch.c (k + 1) - ch.c k) / (2 * b ^ 2) := by
  have hlt := ch.lt k hk
  have huIcc : uIcc (ch.c k) (ch.c (k + 1)) = Icc (ch.c k) (ch.c (k + 1)) := uIcc_of_le hlt.le
  obtain ⟨a, a', ha, ha', hreg⟩ := ch.regular_of_mem_piece hk
  have hreg' : ∀ s ∈ uIcc (ch.c k) (ch.c (k + 1)), T - s ^ 2 ∈ (ch.W k).D.regular := by
    intro s hs
    rw [huIcc] at hs
    exact hreg s ⟨ha.trans_le hs.1, hs.2.trans_lt ha'⟩
  have hInt : ∀ l, IntervalIntegrable (lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k)
      (fun r => (r / b) • P l k r) (fun r => (r / b) • P l k r)) MeasureTheory.volume
      (ch.c k) (ch.c (k + 1)) := fun l =>
    intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (ch.W k).S (ch.W k).solution T
      _ _ (ch.γ k) _ _ ((ch.contMDiff_scaled hP l hk b).of_le (natCast_le_infty 2))
      ((ch.contMDiff_scaled hP l hk b).of_le (natCast_le_infty 2)) hreg'
  have hLag := ch.intervalIntegrable_lagrangian hk
  set F : ℝ → ℝ := fun s => ∑ l, lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k)
    (fun r => (r / b) • P l k r) (fun r => (r / b) • P l k r) s with hF
  set L : ℝ → ℝ := lRegularizedLagrangian (ch.W k).S T (ch.γ k) with hL
  set D' : ℝ → ℝ := fun s => L s / 4 +
    (s ^ 2 * ∑ l, lRegularizedIndexIntegrand (ch.W k).S T (ch.γ k) (P l k) (P l k) s -
      2 * s ^ 2 * (ch.W k).S.scalar (T - s ^ 2) (ch.γ k s)) with hD'
  have hpt : ∀ s ∈ uIcc (ch.c k) (ch.c (k + 1)),
      F s = (D' s - L s / 4) / b ^ 2 + 3 / (2 * b ^ 2) := by
    intro s hs
    rw [huIcc] at hs
    simp only [hF, hD']
    rw [ch.sum_integrand_eq hP hn hk hb hs]
    field_simp
    ring
  have hFint : IntervalIntegrable F MeasureTheory.volume (ch.c k) (ch.c (k + 1)) := by
    have h := IntervalIntegrable.sum Finset.univ fun l _ => hInt l
    rw [Finset.sum_fn] at h
    exact h
  have hD'int : IntervalIntegrable D' MeasureTheory.volume (ch.c k) (ch.c (k + 1)) := by
    refine (intervalIntegrable_congr (fun s hs => ?_)).mp
      (((hFint.sub (intervalIntegrable_const : IntervalIntegrable (fun _ => (3 / (2 * b ^ 2) : ℝ))
        MeasureTheory.volume (ch.c k) (ch.c (k + 1)))).const_mul (b ^ 2)).add (hLag.div_const 4))
    have h := hpt s (uIoc_subset_uIcc hs)
    rw [h]
    field_simp
    ring
  have hFTC : ∫ s in (ch.c k)..(ch.c (k + 1)), D' s =
      ch.energy k (ch.c (k + 1)) - ch.energy k (ch.c k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => ch.hasDerivAt_energy hP hn hk (huIcc ▸ hs)) hD'int
  have hsum : ∑ l, lRegularizedIndex (ch.W k).S T (ch.γ k) (fun r => (r / b) • P l k r)
      (fun r => (r / b) • P l k r) (ch.c k) (ch.c (k + 1)) =
      ∫ s in (ch.c k)..(ch.c (k + 1)), F s := by
    simp only [lRegularizedIndex, hF]
    exact (intervalIntegral.integral_finsetSum fun l _ => hInt l).symm
  rw [hsum, intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add ((hD'int.sub (hLag.div_const 4)).div_const _)
      intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_sub hD'int (hLag.div_const 4),
    intervalIntegral.integral_div, hFTC, intervalIntegral.integral_const, smul_eq_mul]
  simp only [lRegularizedAction, hL]
  ring

private theorem comp_eventuallyEq_node {k : ℕ} (hk : k + 1 < ch.n) :
    (fun r => (ch.W k).f (ch.bottom (Nat.lt_of_succ_lt hk)) (ch.γ k r)) =ᶠ[𝓝 (ch.c (k + 1))]
      fun r => (ch.W (k + 1)).f (ch.top hk) (ch.γ (k + 1) r) := by
  filter_upwards [isOpen_Ioo.mem_nhds (ch.node k hk).1, isOpen_Ioo.mem_nhds (ch.node k hk).2]
    with r h1 h2
  exact (ch.eqOn k (Nat.lt_of_succ_lt hk) (ch.bottom (Nat.lt_of_succ_lt hk))
    (Ioo_subset_Icc_self h1)).trans
    (ch.eqOn (k + 1) hk (ch.top hk) (Ioo_subset_Icc_self h2)).symm

private theorem energy_node {k : ℕ} (hk : k + 1 < ch.n) :
    ch.energy k (ch.c (k + 1)) = ch.energy (k + 1) (ch.c (k + 1)) := by
  have hk' : k < ch.n := Nat.lt_of_succ_lt hk
  set c := ch.c (k + 1) with hc
  have hR : (ch.W k).S.scalar (T - c ^ 2) (ch.γ k c) =
      (ch.W (k + 1)).S.scalar (T - c ^ 2) (ch.γ (k + 1) c) := by
    change metricScalarAt ((ch.W k).S.base.metric (T - c ^ 2)) (ch.γ k c) =
      metricScalarAt ((ch.W (k + 1)).S.base.metric (T - c ^ 2)) (ch.γ (k + 1) c)
    rw [(ch.W k).metric (ch.bottom hk') _ (ch.node k hk).1,
      (ch.W (k + 1)).metric (ch.top hk) _ (ch.node k hk).2, metricScalarAt_localPull,
      metricScalarAt_localPull]
    exact congrArg _ (ch.toLWindowChain.bottom_eq_top hk)
  have hvel := (lVelocity_comp_of_isLocalDiffeomorph ((ch.W k).localDiffeomorph (ch.bottom hk'))
    ((ch.contMDiff k).mdifferentiableAt (by simp) (x := c))).symm.trans
    ((lVelocity_congr_eventually (ch.comp_eventuallyEq_node hk)).trans
      (lVelocity_comp_of_isLocalDiffeomorph ((ch.W (k + 1)).localDiffeomorph (ch.top hk))
        ((ch.contMDiff (k + 1)).mdifferentiableAt (by simp) (x := c))))
  have hI : ((ch.W k).S.base.metric (T - c ^ 2)).inner (ch.γ k c)
      (lVelocity (I := ThreeModel) (ch.γ k) c) (lVelocity (I := ThreeModel) (ch.γ k) c) =
      ((ch.W (k + 1)).S.base.metric (T - c ^ 2)).inner (ch.γ (k + 1) c)
        (lVelocity (I := ThreeModel) (ch.γ (k + 1)) c)
        (lVelocity (I := ThreeModel) (ch.γ (k + 1)) c) := by
    rw [(ch.W k).metric (ch.bottom hk') _ (ch.node k hk).1,
      (ch.W (k + 1)).metric (ch.top hk) _ (ch.node k hk).2, localPullMetric_inner,
      localPullMetric_inner]
    exact inner_congr_point' _ (ch.toLWindowChain.bottom_eq_top hk) _ _ _ _ hvel hvel
  simp only [energy, lRegularizedLagrangian]
  rw [hI, hR]

private theorem energy_zero_zero : ch.energy 0 (ch.c 0) = 0 := by
  simp [energy, ch.c_zero]

private theorem sum_range_energy :
    ∑ k ∈ Finset.range ch.n, (ch.energy k (ch.c (k + 1)) - ch.energy k (ch.c k)) =
      ch.energy (ch.n - 1) (ch.c ch.n) := by
  let G : ℕ → ℝ := fun m => ch.energy (m - 1) (ch.c m)
  have hstep : ∀ k < ch.n, ch.energy k (ch.c (k + 1)) - ch.energy k (ch.c k) = G (k + 1) - G k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      change _ = ch.energy (j + 1) (ch.c (j + 1 + 1)) - ch.energy j (ch.c (j + 1))
      rw [ch.energy_node (k := j) hk]
  rw [Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.1 hk), Finset.sum_range_sub]
  change ch.energy (ch.n - 1) (ch.c ch.n) - ch.energy 0 (ch.c 0) = _
  rw [ch.energy_zero_zero, sub_zero]

private theorem sum_range_sub_c : ∑ k ∈ Finset.range ch.n, (ch.c (k + 1) - ch.c k) = v := by
  rw [Finset.sum_range_sub, ch.c_n, ch.c_zero, sub_zero]

theorem sum_historyLIndex (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) {b : ℝ} (hb : 0 < b) :
    ∑ l, ch.toLWindowChain.historyLIndex (fun k s => (s / b) • P l k s)
        (fun k s => (s / b) • P l k s) =
      (ch.energy (ch.n - 1) (ch.c ch.n) - (∑ k ∈ Finset.range ch.n,
          lRegularizedAction (ch.W k).S T (ch.γ k) (ch.c k) (ch.c (k + 1))) / 4) / b ^ 2 +
        3 * v / (2 * b ^ 2) := by
  simp only [LWindowChain.historyLIndex]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k hk =>
    ch.sum_lRegularizedIndex_piece hP hn (Finset.mem_range.1 hk) hb]
  have hc : ∑ k ∈ Finset.range ch.n, 3 * (ch.c (k + 1) - ch.c k) / (2 * b ^ 2) =
      3 * v / (2 * b ^ 2) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, ch.sum_range_sub_c]
  rw [Finset.sum_add_distrib, hc, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    ch.sum_range_energy]

end LFamilyChain

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/IndexTrace.lean ======
