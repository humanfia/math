-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorphForward.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorphReverse.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Defs
import Submission.DG.Geometry.Metric.Convergence.Metric.TensorError
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
import Submission.DG.Geometry.Metric.Pullback.CovariantDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorphForward.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff

theorem ratio_div_one_sub_bounds_of_le_half {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < 1 - ε ∧ 0 ≤ ε / (1 - ε) ∧ ε / (1 - ε) ≤ 1 ∧
      ε ≤ ε / (1 - ε) ∧ ε / (1 - ε) ≤ 2 * ε := by
  have h1ε : 0 < 1 - ε := by linarith
  refine ⟨h1ε, (div_nonneg hε0.le h1ε.le), ?_, ?_, ?_⟩
  · rw [div_le_one h1ε]
    linarith
  · rw [le_div_iff₀ h1ε]
    nlinarith
  · rw [div_le_iff₀ h1ε]
    nlinarith

theorem metric_equiv_of_one_sub_bounds
    {ε ε₀ a b : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hε₀def : ε₀ = ε / (1 - ε)) (ha : 0 ≤ a)
    (hE : (1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a) :
    (1 + ε₀)⁻¹ * b ≤ a ∧ a ≤ (1 + ε₀) * b := by
  obtain ⟨h1ε, hε₀0, _, hεε₀, _⟩ := ratio_div_one_sub_bounds_of_le_half hε0 hε2
  rw [← hε₀def] at hε₀0
  have h1ε₀ : 0 < 1 + ε₀ := by linarith
  constructor
  · rw [inv_mul_le_iff₀ h1ε₀]
    exact hE.2.trans (mul_le_mul_of_nonneg_right (by
      rw [hε₀def]
      nlinarith [hεε₀]) ha)
  · have hmul : (1 + ε₀) * ((1 - ε) * a) ≤ (1 + ε₀) * b :=
      mul_le_mul_of_nonneg_left hE.1 h1ε₀.le
    have hfactor : 1 ≤ (1 + ε₀) * (1 - ε) := by
      rw [hε₀def]
      field_simp
      ring_nf
      norm_num
    have hone : a ≤ (1 + ε₀) * ((1 - ε) * a) := by
      nlinarith
    exact hone.trans hmul

theorem metric_equiv_of_div_one_sub_le
    {c q a b : ℝ} (hc2 : c ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hqc : c / (1 - c) ≤ q) (ha : 0 ≤ a)
    (hE : (1 - c) * a ≤ b ∧ b ≤ (1 + c) * a) :
    (1 + q)⁻¹ * b ≤ a ∧ a ≤ (1 + q) * b := by
  have hden : 0 < 1 - c := by linarith
  have hc_le_frac : c ≤ c / (1 - c) := by
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg c]
  have hcq : c ≤ q := hc_le_frac.trans hqc
  have hqden : c ≤ q * (1 - c) := by
    rwa [div_le_iff₀ hden] at hqc
  have h1q : 0 < 1 + q := by linarith
  constructor
  · rw [inv_mul_le_iff₀ h1q]
    exact hE.2.trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  · have hmul : (1 + q) * ((1 - c) * a) ≤ (1 + q) * b :=
      mul_le_mul_of_nonneg_left hE.1 h1q.le
    have hfactor : 1 ≤ (1 + q) * (1 - c) := by
      calc
        1 = (1 - c) + c := by ring
        _ ≤ (1 - c) + q * (1 - c) := add_le_add (le_refl _) hqden
        _ = (1 + q) * (1 - c) := by ring
    have hone : a ≤ (1 + q) * ((1 - c) * a) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hfactor ha
    exact hone.trans hmul
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Composition

open TopologicalSpace

theorem PartialDiffeomorphMetricApproximation.trans_forward
    {P : Type u} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space N] [hSigmaCompactN : SigmaCompactSpace N] [T2Space P]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Φ' : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {U₁ : Opens M} (hU₁ : (U₁ : Set M) ⊆ Φ.source)
    {K₂ : Opens N} (hK₂ : (K₂ : Set N) ⊆ Φ'.source)
    (himg : (Φ : M → N) '' (U₁ : Set M) ⊆ (K₂ : Set N))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U₁ : Set M))
    {ε ε' : ℝ} {p : ℕ} (hε2 : ε ≤ 1 / 2)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
      [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
      [IsManifold I 1 M'] [IsManifold I 2 M']
      [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
      {u : Set M'}, IsOpen u →
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : Real), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + j)
            (iterCov (I := I) g₁ 2
              (Tensor0SBundle.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x)) ≤ eps0 + eps1 * C)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (h' : SmoothRiemannianMetric I P)
    (D₁ : PartialDiffeomorphMetricApproximation (I := I) (U₁ : Set M) ε p Φ g h)
    (D₂ : PartialDiffeomorphMetricApproximation (I := I) (K₂ : Set N) ε' p Φ' h h') :
    ∀ ε'' : ℝ,
      ε / (1 - ε) + ε' * max C 2 ≤ ε'' →
      ε'' < 1 →
      Nonempty (MapMetricApproximationOn (I := I) K ε'' p
        (_root_.PartialDiffeomorph.trans (I := I) Φ Φ' : M → P) g h') := by
  let _ := hSigmaCompactN
  classical
  set Ψ := _root_.PartialDiffeomorph.trans (I := I) Φ Φ' with hΨdef
  have hsrcU : (U₁ : Set M) ⊆ Ψ.source := by
    intro y hy
    exact ⟨hU₁ hy, hK₂ (himg (Set.mem_image_of_mem _ hy))⟩
  have hKsrc : K ⊆ Ψ.source := fun y hy => hsrcU (hKU hy)
  have hΨcoe : ∀ y : M, (Ψ : M → P) y = (Φ' : N → P) ((Φ : M → N) y) := fun _ => rfl
  have hchain : ∀ y ∈ (U₁ : Set M), ∀ v : TangentSpace I y,
      mfderiv I I (Ψ : M → P) y v
        = mfderiv I I (Φ' : N → P) ((Φ : M → N) y) (mfderiv I I (Φ : M → N) y v) := by
    intro y hy v
    have hΦd : MDifferentiableAt I I (Φ : M → N) y :=
      (Φ.contMDiffOn_toFun.contMDiffAt
        (Φ.open_source.mem_nhds (hU₁ hy))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦ'd : MDifferentiableAt I I (Φ' : N → P) ((Φ : M → N) y) :=
      (Φ'.contMDiffOn_toFun.contMDiffAt
        (Φ'.open_source.mem_nhds (hK₂ (himg (Set.mem_image_of_mem _ hy))))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h := mfderiv_comp y hΦ'd hΦd
    have happ := DFunLike.congr_fun h v
    rw [hΨdef]
    change mfderiv I I ((Φ' : N → P) ∘ (Φ : M → N)) y v = _
    exact happ
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨KG, hKGcpt, hKKG, hKGU⟩ := exists_compact_between hK U₁.2 hKU
  set V : Opens M := ⟨interior KG, isOpen_interior⟩ with hVdef
  have hKV : K ⊆ (V : Set M) := hKKG
  have hVKG : (V : Set M) ⊆ KG := interior_subset
  obtain ⟨P₁, G₁, hPG₁, hG₁inner, hP₁apply⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := I) Φ hKGcpt
      (fun y hy => hU₁ (hKGU hy)) h g
  obtain ⟨P'', G'', hPG'', hG''inner, hP''apply⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := I) Ψ hKGcpt
      (fun y hy => hsrcU (hKGU hy)) h' g
  have hc0T : ∀ x ∈ KG, metricTensorErrorNorm (I := I) P₁ g x ≤ ε := by
    intro x hxKG
    have hval : P₁ x = D₁.forward.pullback x := by
      apply (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
      apply ContinuousMultilinearMap.ext
      intro w
      change Tensor0SBundle.Tensor0SSpace.eval (P₁ x) w =
        Tensor0SBundle.Tensor0SSpace.eval (D₁.forward.pullback x) w
      have hleft := hP₁apply x hxKG w
      change Tensor0SBundle.Tensor0SSpace.eval (P₁ x) w = _ at hleft
      have hright := D₁.forward.pullback_apply x (hKGU hxKG) w
      change Tensor0SBundle.Tensor0SSpace.eval (D₁.forward.pullback x) w = _ at hright
      rw [hleft, hright]
    unfold metricTensorErrorNorm
    rw [hval]
    exact D₁.forward.c0_small x (hKGU hxKG)
  have hG₁c0 : ∀ x ∈ KG, metricTensorErrorNorm (I := I)
      (Tensor0SBundle.metricTensorField (I := I) G₁) g x ≤ ε := by
    intro x hx
    rw [← hPG₁]
    exact hc0T x hx
  have hEqG₁ := inner_bounds_of_metricTensorErrorNorm_le (I := I) G₁ g hG₁c0
  set δ₀ := D₁.forward.pullback - Tensor0SBundle.metricTensorField (I := I) g with hδ₀def
  set δ₁ := P'' - P₁ with hδ₁def
  set δN₂ := D₂.forward.pullback - Tensor0SBundle.metricTensorField (I := I) h with hδN₂def
  have : SecondCountableTopology H := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace (V : Set M) := V.2.locallyCompactSpace
  have : SigmaCompactSpace (V : Set M) := inferInstance
  have hδ₁pt : ∀ x ∈ (V : Set M), ∀ v : Fin 2 → TangentSpace I x,
      δ₁ x v = δN₂ ((Φ : M → N) x)
        (fun q => mfderiv I I (Φ : M → N) x (v q)) := by
    intro x hxV v
    have hxKG : x ∈ KG := hVKG hxV
    have hxU : x ∈ (U₁ : Set M) := hKGU hxKG
    have hΦxK₂ : (Φ : M → N) x ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ hxU)
    have hL : δ₁ x v = P'' x v - P₁ x v := by
      simp [hδ₁def, ContMDiffSection.coe_sub, Pi.sub_apply]
    have hR : δN₂ ((Φ : M → N) x) (fun q => mfderiv I I (Φ : M → N) x (v q))
        = D₂.forward.pullback ((Φ : M → N) x) (fun q => mfderiv I I (Φ : M → N) x (v q))
          - Tensor0SBundle.metricTensorField (I := I) h ((Φ : M → N) x)
              (fun q => mfderiv I I (Φ : M → N) x (v q)) := by
      simp [hδN₂def, ContMDiffSection.coe_sub, Pi.sub_apply]
    rw [hL, hR, hP''apply x hxKG v, hP₁apply x hxKG v,
      D₂.forward.pullback_apply ((Φ : M → N) x) hΦxK₂
        (fun q => mfderiv I I (Φ : M → N) x (v q)),
      Tensor0SBundle.metricTensorField_apply]
    rw [hchain x hxU (v 0), hchain x hxU (v 1)]
    rfl
  have hG₁V : ∀ x ∈ (V : Set M), ∀ v w : TangentSpace I x,
      G₁.inner x v w = h.inner ((Φ : M → N) x)
        (mfderiv I I (Φ : M → N) x v) (mfderiv I I (Φ : M → N) x w) :=
    fun x hx v w => hG₁inner x (hVKG hx) v w
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have : LocallyCompactSpace ((Φ : M → N) '' (V : Set M) : Set N) :=
    (image_opens_isOpen (I := I) Φ
      (fun y hy => hU₁ (hKGU (hVKG hy)))).locallyCompactSpace
  have : SigmaCompactSpace ((Φ : M → N) '' (V : Set M) : Set N) := inferInstance
  have hδ₁tow : ∀ (hNV : Nonempty V) (a : ℕ) (x : M) (hx : x ∈ (V : Set M)),
      tensor02CovDerivNormWith (I := I) a δ₁ G₁ G₁ x
        = tensor02CovDerivNormWith (I := I) a δN₂ h h ((Φ : M → N) x) := by
    intro hNV a x hx
    exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ (V := V)
      (fun y hy => hU₁ (hKGU (hVKG hy))) h δN₂ δ₁ G₁ hδ₁pt hG₁V a x hx
  have hgpt : ∀ x ∈ (V : Set M), ∀ v : Fin 2 → TangentSpace I x,
      Tensor0SBundle.metricTensorField (I := I) g x v
        = D₁.reverse.pullback ((Φ : M → N) x)
            (fun q => mfderiv I I (Φ : M → N) x (v q)) := by
    intro x hxV v
    have hxU : x ∈ (U₁ : Set M) := hKGU (hVKG hxV)
    have hxs : x ∈ Φ.source := hU₁ hxU
    have hΦxImage : (Φ : M → N) x ∈ (Φ : M → N) '' (U₁ : Set M) :=
      Set.mem_image_of_mem _ hxU
    have hfg : (Φ.symm : N → M) ∘ (Φ : M → N) =ᶠ[nhds x] id := by
      filter_upwards [Φ.open_source.mem_nhds hxs] with y hy
      exact Φ.left_inv' hy
    have hΦd : MDifferentiableAt I I (Φ : M → N) x :=
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hxs))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦsd : MDifferentiableAt I I (Φ.symm : N → M) ((Φ : M → N) x) :=
      ((Φ.symm.contMDiffOn_toFun.contMDiffAt
        (Φ.symm.open_source.mem_nhds (Φ.map_source' hxs)))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : (mfderiv I I (Φ.symm : N → M) ((Φ : M → N) x)).comp
        (mfderiv I I (Φ : M → N) x) = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
      rw [← mfderiv_comp x hΦsd hΦd, hfg.mfderiv_eq]
      exact mfderiv_id
    have happ : ∀ w : TangentSpace I x,
        mfderiv I I (Φ.symm : N → M) ((Φ : M → N) x)
          (mfderiv I I (Φ : M → N) x w) = w := by
      intro w
      have hw := DFunLike.congr_fun hcomp w
      rw [ContinuousLinearMap.comp_apply] at hw
      change mfderiv I I (Φ.symm : N → M) ((Φ : M → N) x)
        (mfderiv I I (Φ : M → N) x w) = w at hw
      exact hw
    rw [D₁.reverse.pullback_apply ((Φ : M → N) x) hΦxImage
        (fun q => mfderiv I I (Φ : M → N) x (v q))]
    rw [Tensor0SBundle.metricTensorField_apply]
    have hl : (Φ.symm : N → M) ((Φ : M → N) x) = x := Φ.left_inv' hxs
    rw [happ (v 0), happ (v 1), hl]
  have hgKtow : ∀ (hNV : Nonempty V) (a : ℕ) (x : M) (hx : x ∈ (V : Set M)),
      tensor02CovDerivNormWith (I := I) a
          (Tensor0SBundle.metricTensorField (I := I) g) G₁ G₁ x
        = tensor02CovDerivNormWith (I := I) a D₁.reverse.pullback h h ((Φ : M → N) x) := by
    intro hNV a x hx
    exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ (V := V)
      (fun y hy => hU₁ (hKGU (hVKG hy))) h D₁.reverse.pullback
      (Tensor0SBundle.metricTensorField (I := I) g) G₁ hgpt hG₁V a x hx
  have hε0 : 0 < ε := D₁.forward.eps_pos
  set ε₀ : ℝ := ε / (1 - ε) with hε₀def
  obtain ⟨h1ε, hε₀0', hε₀1', hεε₀', hε₀2ε'⟩ :=
    ratio_div_one_sub_bounds_of_le_half hε0 hε2
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀def]; exact hε₀0'
  have hε₀1 : ε₀ ≤ 1 := by rw [hε₀def]; exact hε₀1'
  have hεε₀ : ε ≤ ε₀ := by rw [hε₀def]; exact hεε₀'
  have hequivF5 : ∀ x ∈ (V : Set M), ∀ v : TangentSpace I x,
      (1 + ε₀)⁻¹ * G₁.inner x v v ≤ g.inner x v v ∧
        g.inner x v v ≤ (1 + ε₀) * G₁.inner x v v := by
    intro x hxV v
    have hE := hEqG₁ x (hVKG hxV) v
    have hgnn : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) g x v
    exact metric_equiv_of_one_sub_bounds hε0 hε2 hε₀def hgnn hE
  have hδ₀F5 : ∀ x ∈ (V : Set M), ∀ r : ℕ, 0 < r → r ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x (2 + r)
        (iterCov (I := I) g 2 δ₀ r x)) ≤ ε₀ := by
    intro x hxV r hr0 hrp
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hsub := iterCov_sub (I := I) g 2 D₁.forward.pullback
      (Tensor0SBundle.metricTensorField (I := I) g) (r' + 1)
    rw [hδ₀def, hsub, iterCov_metric_zero, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) g basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I) D₁.forward.pullback g (r' + 1) basis hinv]
    calc tensor02CovDerivNormWith (I := I) (r' + 1) D₁.forward.pullback g g x
        ≤ ε := D₁.forward.cov_deriv_small (r' + 1) (by omega) hrp x (hKGU (hVKG hxV))
      _ ≤ ε₀ := hεε₀
  have hgKF5 : ∀ (hNV : Nonempty V), ∀ x ∈ (V : Set M), ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₁ x (2 + j)
        (iterCov (I := I) G₁ 2 (Tensor0SBundle.metricTensorField (I := I) g) j x)) ≤ ε₀ := by
    intro hNV x hxV j hj1 hjp
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) G₁ x
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) G₁ basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I)
      (Tensor0SBundle.metricTensorField (I := I) g) G₁ j basis hinv]
    rw [hgKtow hNV j x hxV]
    calc tensor02CovDerivNormWith (I := I) j D₁.reverse.pullback h h ((Φ : M → N) x)
        ≤ ε := D₁.reverse.cov_deriv_small j hj1 hjp ((Φ : M → N) x)
          (Set.mem_image_of_mem _ (hKGU (hVKG hxV)))
      _ ≤ ε₀ := hεε₀
  have hδ₁F5 : ∀ (hNV : Nonempty V), ∀ x ∈ (V : Set M), ∀ k : ℕ, k ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₁ x (2 + k)
        (iterCov (I := I) G₁ 2 δ₁ k x)) ≤ ε' := by
    intro hNV x hxV k hkp
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) G₁ x
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) G₁ basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I) δ₁ G₁ k basis hinv]
    rw [hδ₁tow hNV k x hxV]
    have hΦxK₂ : (Φ : M → N) x ∈ (K₂ : Set N) :=
      himg (Set.mem_image_of_mem _ (hKGU (hVKG hxV)))
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      have hc0 := D₂.forward.c0_small ((Φ : M → N) x) hΦxK₂
      calc tensor02CovDerivNormWith (I := I) 0 δN₂ h h ((Φ : M → N) x)
          = metricTensorErrorNorm (I := I) D₂.forward.pullback h ((Φ : M → N) x) := by
            unfold tensor02CovDerivNormWith metricTensorErrorNorm
            congr 1
        _ ≤ ε' := hc0
    · calc tensor02CovDerivNormWith (I := I) k δN₂ h h ((Φ : M → N) x)
          = tensor02CovDerivNormWith (I := I) k D₂.forward.pullback h h ((Φ : M → N) x) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hfield : tensor02CovDeriv (I := I) δN₂ h (k' + 1)
                = tensor02CovDeriv (I := I) D₂.forward.pullback h (k' + 1) := by
              rw [hδN₂def, tensor02_cov_deriv_eq_cov_deriv_of_field, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_sub,
                covDerivOfField_eq_iterCov (I := I) h
                  (Tensor0SBundle.metricTensorField (I := I) h) (k' + 1),
                iterCov_metric_zero]
              simp
            unfold tensor02CovDerivNormWith
            rw [hfield]
        _ ≤ ε' := D₂.forward.cov_deriv_small k hk1 hkp ((Φ : M → N) x) hΦxK₂
  have hCp := hC (M' := M) (u := (V : Set M)) V.2 g G₁ δ₀ δ₁ ε₀ ε'
    hε₀0 hε₀1 (le_of_lt D₂.forward.eps_pos)
    hequivF5
    (fun x hx j hj1 hjp => hgKF5 ⟨⟨x, hx⟩⟩ x hx j hj1 hjp)
    hδ₀F5
    (fun x hx k hkp => hδ₁F5 ⟨⟨x, hx⟩⟩ x hx k hkp)
  have hgermz : ∀ (a : ℕ) (x : M), x ∈ (V : Set M) →
      ∀ slots : Fin (a + 2) → TangentSpace I x,
      covDerivOfField (I := I) g (P₁ - D₁.forward.pullback) a x slots = 0 := by
    intro a x hxV slots
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have hA0 : ∀ (q : V) (w : Fin 2 → TangentSpace I q),
        (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := V) (n := (∞ : WithTop ℕ∞)) 2) q w
          = (P₁ - D₁.forward.pullback) (q : M) w := by
      intro q w
      have hv : P₁ (q : M) w = D₁.forward.pullback (q : M) w := by
        with_unfolding_all
          rw [hP₁apply _ (hVKG q.2) w,
            D₁.forward.pullback_apply _ (hKGU (hVKG q.2)) w]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
      with_unfolding_all
        change 0 = P₁ (q : M) w - D₁.forward.pullback (q : M) w
      rw [hv, sub_self]
    have hres := covDerivOfField_restrictOpen (I := I) g V
      (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := V) (n := (∞ : WithTop ℕ∞)) 2)
      (P₁ - D₁.forward.pullback) hA0 a ⟨x, hxV⟩ slots
    rw [← hres, covDerivOfField_zero_tensor]
    with_unfolding_all rfl
  have hcovP'' : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) a P'' g g x ≤ ε₀ + ε' * C := by
    intro a ha1 hap x hxK
    have hxV : x ∈ (V : Set M) := hKV hxK
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hgermzI : ∀ slots : Fin (2 + (a' + 1)) → TangentSpace I x,
        iterCov (I := I) g 2 (P₁ - D₁.forward.pullback) (a' + 1) x slots = 0 := by
      intro slots
      have hfe := covDerivOfField_eq_iterCov (I := I) g
        (P₁ - D₁.forward.pullback) (a' + 1)
      have hx1 := DFunLike.congr_fun hfe x
      have hx2 := DFunLike.congr_fun hx1
        (fun q => slots ((acEquiv (a' + 1)).symm q))
      change _ = (ContinuousMultilinearMap.domDomCongr
        (acEquiv (a' + 1)) _) _ at hx2
      rw [ContinuousMultilinearMap.domDomCongr_apply] at hx2
      have hslots : (fun q => slots ((acEquiv (a' + 1)).symm
          ((acEquiv (a' + 1)) q))) = slots := by
        funext q
        rw [Equiv.symm_apply_apply]
      rw [hslots] at hx2
      exact hx2.symm.trans (hgermz (a' + 1) x hxV _)
    have hdecI : iterCov (I := I) g 2 P'' (a' + 1) x
        = iterCov (I := I) g 2 (δ₀ + δ₁) (a' + 1) x := by
      have hsplit : (δ₀ + δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E)
          (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
          = (P'' - Tensor0SBundle.metricTensorField (I := I) g)
            - (P₁ - D₁.forward.pullback) := by
        rw [hδ₀def, hδ₁def]
        abel
      apply (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv
        (I := I) (2 + (a' + 1)) x).injective
      apply ContinuousMultilinearMap.ext
      intro slots
      change Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) g 2 P'' (a' + 1) x) slots =
        Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) g 2 (δ₀ + δ₁) (a' + 1) x) slots
      rw [hsplit, iterCov_sub, iterCov_sub, iterCov_metric_zero]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_zero,
        Pi.zero_apply]
      rw [Tensor0SBundle.Tensor0SSpace.eval_sub, Tensor0SBundle.Tensor0SSpace.eval_sub,
        Tensor0SBundle.Tensor0SSpace.eval_zero, sub_zero]
      have hz := hgermzI slots
      change Tensor0SBundle.Tensor0SSpace.eval
        (iterCov (I := I) g 2 (P₁ - D₁.forward.pullback) (a' + 1) x) slots = 0 at hz
      rw [hz, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) g basis hON
    rw [tensor02CovDerivNormWith_eq_iterCov (I := I) P'' g (a' + 1) basis hinv, hdecI]
    exact hCp x hxV (a' + 1) (by omega) hap
  have hc0P'' : ∀ x ∈ K,
      metricTensorErrorNorm (I := I) P'' g x ≤ ε + ε' * (1 + ε₀) := by
    intro x hxK
    have hxV : x ∈ (V : Set M) := hKV hxK
    have hxKG : x ∈ KG := hVKG hxV
    have h3 : P₁ x = D₁.forward.pullback x := by
      apply (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
      apply ContinuousMultilinearMap.ext
      intro w
      change Tensor0SBundle.Tensor0SSpace.eval (P₁ x) w =
        Tensor0SBundle.Tensor0SSpace.eval (D₁.forward.pullback x) w
      have hleft := hP₁apply x hxKG w
      change Tensor0SBundle.Tensor0SSpace.eval (P₁ x) w = _ at hleft
      have hright := D₁.forward.pullback_apply x (hKGU hxKG) w
      change Tensor0SBundle.Tensor0SSpace.eval (D₁.forward.pullback x) w = _ at hright
      rw [hleft, hright]
    have hval : P'' x - Tensor0SBundle.metricTensorField (I := I) g x
        = δ₀ x + δ₁ x := by
      simp only [hδ₀def, hδ₁def, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [h3]
      abel
    unfold metricTensorErrorNorm
    rw [hval]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) g basis hON
    have htri := sqrt_normSq0S_add_le (I := I) g (δ₀ x) (δ₁ x) basis hinv
    have ht0 : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (δ₀ x)) ≤ ε := by
      have hc := D₁.forward.c0_small x (hKGU hxKG)
      unfold metricTensorErrorNorm at hc
      have h1 : δ₀ x = D₁.forward.pullback x
          - Tensor0SBundle.metricTensorField (I := I) g x := by
        simp [hδ₀def, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [h1]
      exact hc
    have ht1 : Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (δ₁ x))
        ≤ (1 + ε₀) * ε' := by
      have hMUE : MetricUniformEquivalentOn (I := I) (V : Set M) G₁ g (1 + ε₀) :=
        ⟨by linarith, fun y hy v => hequivF5 y hy v⟩
      have hcompn := MetricUniformEquivalentOn.sqrt_normSq0S_le (I := I) hMUE hxV (δ₁ x)
      have hG₁δ : Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₁ x 2 (δ₁ x)) ≤ ε' := by
        have h := hδ₁F5 ⟨⟨x, hxV⟩⟩ x hxV 0 (Nat.zero_le p)
        change Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₁ x 2 (δ₁ x)) ≤ ε' at h
        exact h
      have hsq : Real.sqrt ((1 + ε₀) ^ 2) = 1 + ε₀ := by
        rw [Real.sqrt_sq (by linarith)]
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (δ₁ x))
          ≤ Real.sqrt ((1 + ε₀) ^ 2)
            * Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₁ x 2 (δ₁ x)) := hcompn
        _ = (1 + ε₀) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₁ x 2 (δ₁ x)) := by
            rw [hsq]
        _ ≤ (1 + ε₀) * ε' := mul_le_mul_of_nonneg_left hG₁δ (by linarith)
    calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (δ₀ x + δ₁ x))
        ≤ Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (δ₀ x))
          + Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2 (δ₁ x)) := htri
      _ ≤ ε + (1 + ε₀) * ε' := add_le_add ht0 ht1
      _ = ε + ε' * (1 + ε₀) := by ring
  have hε₀2ε : ε₀ ≤ 2 * ε := by rw [hε₀def]; exact hε₀2ε'
  have hε'0 : 0 ≤ ε' := le_of_lt D₂.forward.eps_pos
  intro ε'' hlb hub
  have hCm0 : (0 : ℝ) ≤ max C 2 := le_trans hC0 (le_max_left _ _)
  have hC_le : C ≤ max C 2 := le_max_left _ _
  have h1ε₀le : 1 + ε₀ ≤ max C 2 := by
    have htwo : 1 + ε₀ ≤ 2 := by nlinarith [hε₀2ε, hε2]
    exact htwo.trans (le_max_right _ _)
  have hlb' : ε₀ + ε' * max C 2 ≤ ε'' := by
    rw [hε₀def]
    exact hlb
  have harithc0 : ε + ε' * (1 + ε₀) ≤ ε'' :=
    (add_le_add hεε₀ (mul_le_mul_of_nonneg_left h1ε₀le hε'0)).trans hlb'
  have harithcov : ε₀ + ε' * C ≤ ε'' :=
    (add_le_add (le_refl ε₀) (mul_le_mul_of_nonneg_left hC_le hε'0)).trans hlb'
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀def]
    exact div_pos hε0 h1ε
  have hε''0 : 0 < ε'' :=
    (add_pos_of_pos_of_nonneg hε₀pos (mul_nonneg hε'0 hCm0)).trans_le hlb'
  exact ⟨
    { eps_pos := hε''0
      eps_lt_one := hub
      smoothOn := Ψ.contMDiffOn_toFun.mono hKsrc
      pullback := P''
      pullback_apply := fun x hx v => hP''apply x (hVKG (hKV hx)) v
      c0_small := fun x hx => le_trans (hc0P'' x hx) harithc0
      cov_deriv_small := fun a h1 h2 x hx =>
        le_trans (hcovP'' a h1 h2 x hx) harithcov }⟩

end Composition

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorphForward.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorphReverse.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff

private theorem add_sub_add_sub_eq_sub_sub {A : Type*} [AddCommGroup A] (a b c d : A) :
    (a - d) + (b - c) = (b - d) - (c - a) := by
  abel

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Composition

open TopologicalSpace

omit [SigmaCompactSpace M] in
theorem PartialDiffeomorphMetricApproximation.trans_reverse
    {P : Type u} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space N] [hSigmaCompactN : SigmaCompactSpace N]
    [T2Space P] [SigmaCompactSpace P]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [IsManifold I 1 P] [IsManifold I 2 P] [IsManifold I ((∞ : WithTop ℕ∞) + 1) P]
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Φ' : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {U₁ : Opens M} (hU₁ : (U₁ : Set M) ⊆ Φ.source)
    {K₂ : Opens N} (hK₂ : (K₂ : Set N) ⊆ Φ'.source)
    (himg : (Φ : M → N) '' (U₁ : Set M) ⊆ (K₂ : Set N))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U₁ : Set M))
    {ε ε' : ℝ} {p : ℕ} (hε'2 : ε' ≤ 1 / 2)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
      [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
      [IsManifold I 1 M'] [IsManifold I 2 M']
      [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
      {u : Set M'}, IsOpen u →
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : Real), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + j)
            (iterCov (I := I) g₁ 2
              (Tensor0SBundle.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x)) ≤ eps0 + eps1 * C)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (h' : SmoothRiemannianMetric I P)
    (D₁ : PartialDiffeomorphMetricApproximation (I := I) (U₁ : Set M) ε p Φ g h)
    (D₂ : PartialDiffeomorphMetricApproximation (I := I) (K₂ : Set N) ε' p Φ' h h') :
    ∀ ε'' : ℝ,
      ε' / (1 - ε') + ε * max C 2 ≤ ε'' →
      ε'' < 1 →
      Nonempty (MapMetricApproximationOn (I := I)
        ((_root_.PartialDiffeomorph.trans (I := I) Φ Φ' : M → P) '' K) ε'' p
        ((_root_.PartialDiffeomorph.trans (I := I) Φ Φ').symm : P → M) h' g) := by
  let _ := hSigmaCompactN
  classical
  set Ψ := _root_.PartialDiffeomorph.trans (I := I) Φ Φ' with hΨdef
  have hsrcU : (U₁ : Set M) ⊆ Ψ.source := by
    intro y hy
    exact ⟨hU₁ hy, hK₂ (himg (Set.mem_image_of_mem _ hy))⟩
  have hKsrc : K ⊆ Ψ.source := fun y hy => hsrcU (hKU hy)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨KG, hKGcpt, hKKG, hKGU⟩ := exists_compact_between hK U₁.2 hKU
  set V : Opens M := ⟨interior KG, isOpen_interior⟩ with hVdef
  have hKV : K ⊆ (V : Set M) := hKKG
  have hVKG : (V : Set M) ⊆ KG := interior_subset
  have : SecondCountableTopology H := I.secondCountableTopology
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hε0 : 0 < ε := D₁.forward.eps_pos
  have hΨcont : ContinuousOn (Ψ : M → P) KG :=
    Ψ.contMDiffOn_toFun.continuousOn.mono (fun y hy => hsrcU (hKGU hy))
  have hΨKG_compact : IsCompact ((Ψ : M → P) '' KG) := hKGcpt.image_of_continuousOn hΨcont
  have hΨKG_target : (Ψ : M → P) '' KG ⊆ Ψ.symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact Ψ.map_source' (hsrcU (hKGU hy))
  obtain ⟨Pr, Gr, hPGr, hGrinner, hPrapply⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := I) Ψ.symm hΨKG_compact hΨKG_target g h'
  have hKimg : (Ψ : M → P) '' K ⊆ (Ψ : M → P) '' KG :=
    Set.image_mono (fun y hy => hVKG (hKV hy))
  have hVsrc : (V : Set M) ⊆ Ψ.source := fun y hy => hsrcU (hKGU (hVKG hy))
  set VP : Opens P := ⟨(Ψ : M → P) '' (V : Set M), image_opens_isOpen (I := I) Ψ hVsrc⟩
    with hVPdef
  have hVPKG : (VP : Set P) ⊆ (Ψ : M → P) '' KG := Set.image_mono hVKG
  have hΨKG_target' : (Ψ : M → P) '' KG ⊆ Φ'.symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    have : (Φ : M → N) y ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ (hKGU hy))
    exact Φ'.map_source' (hK₂ this)
  obtain ⟨P₂r, G₂r, hPG₂r, hG₂rinner, hP₂rapply⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := I) Φ'.symm hΨKG_compact hΨKG_target' h h'
  have hε'0' : 0 < ε' := D₂.forward.eps_pos
  set ε₀' : ℝ := ε' / (1 - ε') with hε₀'def
  obtain ⟨h1ε', hε₀'0', hε₀'1', hε'ε₀'', hε₀'2ε''⟩ :=
    ratio_div_one_sub_bounds_of_le_half hε'0' hε'2
  have hε₀'0 : 0 ≤ ε₀' := by rw [hε₀'def]; exact hε₀'0'
  have hε₀'1 : ε₀' ≤ 1 := by rw [hε₀'def]; exact hε₀'1'
  have hε'ε₀' : ε' ≤ ε₀' := by rw [hε₀'def]; exact hε'ε₀''
  have hε₀'2ε' : ε₀' ≤ 2 * ε' := by rw [hε₀'def]; exact hε₀'2ε''
  set δ₀r := D₂.reverse.pullback - Tensor0SBundle.metricTensorField (I := I) h'
    with hδ₀rdef
  set δ₁r := Pr - P₂r with hδ₁rdef
  set δN₁r := D₁.reverse.pullback - Tensor0SBundle.metricTensorField (I := I) h
    with hδN₁rdef
  have hVPmem : ∀ y ∈ (VP : Set P), ∃ m ∈ (V : Set M), (Ψ : M → P) m = y := by
    rintro y ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  have hVPimgK₂ : ∀ y ∈ (VP : Set P), (Φ'.symm : P → N) y ∈ (K₂ : Set N) ∧
      (Φ'.symm : P → N) y ∈ (Φ : M → N) '' (U₁ : Set M) ∧ y ∈ Φ'.target := by
    rintro y ⟨m, hm, rfl⟩
    have hmU : m ∈ (U₁ : Set M) := hKGU (hVKG hm)
    have hΦm : (Φ : M → N) m ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ hmU)
    have hyt : ((Ψ : M → P) m) ∈ Φ'.target := by
      have : (Ψ : M → P) m = (Φ' : N → P) ((Φ : M → N) m) := rfl
      rw [this]
      exact Φ'.map_source' (hK₂ hΦm)
    have hsymm : (Φ'.symm : P → N) ((Ψ : M → P) m) = (Φ : M → N) m := by
      have : (Ψ : M → P) m = (Φ' : N → P) ((Φ : M → N) m) := rfl
      rw [this]
      exact Φ'.left_inv' (hK₂ hΦm)
    refine ⟨?_, ?_, hyt⟩
    · rw [hsymm]; exact hΦm
    · rw [hsymm]; exact Set.mem_image_of_mem _ hmU
  have hc0Tr : ∀ y ∈ (VP : Set P),
      metricTensorErrorNorm (I := I) P₂r h' y ≤ ε' := by
    intro y hyVP
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyKG : y ∈ (Ψ : M → P) '' KG := hVPKG hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) := by
      refine ⟨(Φ'.symm : P → N) y, hyK₂, ?_⟩
      exact Φ'.right_inv' hyt
    have hval : P₂r y = D₂.reverse.pullback y := by
      apply (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 y).injective
      apply ContinuousMultilinearMap.ext
      intro w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w =
        Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w
      have hleft := hP₂rapply y hyKG w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w = _ at hleft
      have hright := D₂.reverse.pullback_apply y hyΦ'K₂ w
      change Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w = _ at hright
      rw [hleft, hright]
    unfold metricTensorErrorNorm
    rw [hval]
    exact D₂.reverse.c0_small y hyΦ'K₂
  have hG₂rc0 : ∀ y ∈ (VP : Set P), metricTensorErrorNorm (I := I)
      (Tensor0SBundle.metricTensorField (I := I) G₂r) h' y ≤ ε' := by
    intro y hy
    rw [← hPG₂r]
    exact hc0Tr y hy
  have hEqG₂r := inner_bounds_of_metricTensorErrorNorm_le (I := I) G₂r h' hG₂rc0
  have hchainr : ∀ y ∈ (VP : Set P), ∀ v : TangentSpace I y,
      mfderiv I I (Ψ.symm : P → M) y v
        = mfderiv I I (Φ.symm : N → M) ((Φ'.symm : P → N) y)
            (mfderiv I I (Φ'.symm : P → N) y v) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hΦ'sd : MDifferentiableAt I I (Φ'.symm : P → N) y :=
      (Φ'.symm.contMDiffOn_toFun.contMDiffAt
        (Φ'.symm.open_source.mem_nhds hyt)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦst : (Φ'.symm : P → N) y ∈ Φ.target := by
      obtain ⟨m, hmU, hmeq⟩ := hyU₁image
      rw [← hmeq]
      exact Φ.map_source' (hU₁ hmU)
    have hΦsd : MDifferentiableAt I I (Φ.symm : N → M) ((Φ'.symm : P → N) y) :=
      (Φ.symm.contMDiffOn_toFun.contMDiffAt
        (Φ.symm.open_source.mem_nhds hΦst)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h := mfderiv_comp y hΦsd hΦ'sd
    have happ := DFunLike.congr_fun h v
    rw [hΨdef]
    change mfderiv I I ((Φ.symm : N → M) ∘ (Φ'.symm : P → N)) y v = _
    exact happ
  have hδ₁rpt : ∀ y ∈ (VP : Set P), ∀ v : Fin 2 → TangentSpace I y,
      δ₁r y v = δN₁r ((Φ'.symm : P → N) y)
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyKG : y ∈ (Ψ : M → P) '' KG := hVPKG hyVP
    have hL : δ₁r y v = Pr y v - P₂r y v := by
      simp [hδ₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
    have hR : δN₁r ((Φ'.symm : P → N) y)
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))
        = D₁.reverse.pullback ((Φ'.symm : P → N) y)
            (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))
          - Tensor0SBundle.metricTensorField (I := I) h ((Φ'.symm : P → N) y)
              (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
      simp [hδN₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
    rw [hL, hR, hPrapply y hyKG v, hP₂rapply y hyKG v,
      D₁.reverse.pullback_apply ((Φ'.symm : P → N) y) hyU₁image
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)),
      Tensor0SBundle.metricTensorField_apply]
    rw [hchainr y hyVP (v 0), hchainr y hyVP (v 1)]
    rfl
  have hG₂rV : ∀ y ∈ (VP : Set P), ∀ v w : TangentSpace I y,
      G₂r.inner y v w = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y v) (mfderiv I I (Φ'.symm : P → N) y w) :=
    fun y hy v w => hG₂rinner y (hVPKG hy) v w
  have : LocallyCompactSpace P := Manifold.locallyCompact_of_finiteDimensional I
  have := ChartedSpace.secondCountable_of_sigmaCompact H P
  have : LocallyCompactSpace (VP : Set P) := VP.2.locallyCompactSpace
  have : SigmaCompactSpace (VP : Set P) := inferInstance
  have : LocallyCompactSpace ((Φ'.symm : P → N) '' (VP : Set P) : Set N) :=
    (image_opens_isOpen (I := I) Φ'.symm
      (fun y hy => (hVPimgK₂ y hy).2.2)).locallyCompactSpace
  have : SigmaCompactSpace ((Φ'.symm : P → N) '' (VP : Set P) : Set N) := inferInstance
  have hδ₁rtow : ∀ (hNVP : Nonempty VP) (a : ℕ) (y : P) (hy : y ∈ (VP : Set P)),
      tensor02CovDerivNormWith (I := I) a δ₁r G₂r G₂r y
        = tensor02CovDerivNormWith (I := I) a δN₁r h h ((Φ'.symm : P → N) y) := by
    intro hNVP a y hy
    exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ'.symm (V := VP)
      (fun z hz => (hVPimgK₂ z hz).2.2) h δN₁r δ₁r G₂r hδ₁rpt hG₂rV a y hy
  have hgptr : ∀ y ∈ (VP : Set P), ∀ v : Fin 2 → TangentSpace I y,
      Tensor0SBundle.metricTensorField (I := I) h' y v
        = D₂.forward.pullback ((Φ'.symm : P → N) y)
            (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hfg : (Φ' : N → P) ∘ (Φ'.symm : P → N) =ᶠ[nhds y] id := by
      filter_upwards [Φ'.open_target.mem_nhds hyt] with z hz
      exact Φ'.right_inv' hz
    have hΦ'sd : MDifferentiableAt I I (Φ'.symm : P → N) y :=
      (Φ'.symm.contMDiffOn_toFun.contMDiffAt
        (Φ'.symm.open_source.mem_nhds hyt)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦ'd : MDifferentiableAt I I (Φ' : N → P) ((Φ'.symm : P → N) y) :=
      (Φ'.contMDiffOn_toFun.contMDiffAt
        (Φ'.open_source.mem_nhds (Φ'.map_target' hyt))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : (mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)).comp
        (mfderiv I I (Φ'.symm : P → N) y) = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
      rw [← mfderiv_comp y hΦ'd hΦ'sd, hfg.mfderiv_eq]
      exact mfderiv_id
    have happ : ∀ w : TangentSpace I y,
        mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)
          (mfderiv I I (Φ'.symm : P → N) y w) = w := by
      intro w
      have hw := DFunLike.congr_fun hcomp w
      rw [ContinuousLinearMap.comp_apply] at hw
      change mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y w) = w at hw
      exact hw
    rw [D₂.forward.pullback_apply ((Φ'.symm : P → N) y) hyK₂
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))]
    rw [Tensor0SBundle.metricTensorField_apply]
    have hr : (Φ' : N → P) ((Φ'.symm : P → N) y) = y := Φ'.right_inv' hyt
    rw [happ (v 0), happ (v 1), hr]
  have hgKrtow : ∀ (hNVP : Nonempty VP) (a : ℕ) (y : P) (hy : y ∈ (VP : Set P)),
      tensor02CovDerivNormWith (I := I) a
          (Tensor0SBundle.metricTensorField (I := I) h') G₂r G₂r y
        = tensor02CovDerivNormWith (I := I) a D₂.forward.pullback h h
            ((Φ'.symm : P → N) y) := by
    intro hNVP a y hy
    exact tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ'.symm (V := VP)
      (fun z hz => (hVPimgK₂ z hz).2.2) h D₂.forward.pullback
      (Tensor0SBundle.metricTensorField (I := I) h') G₂r hgptr hG₂rV a y hy
  have hequivF5r : ∀ y ∈ (VP : Set P), ∀ v : TangentSpace I y,
      (1 + ε₀')⁻¹ * G₂r.inner y v v ≤ h'.inner y v v ∧
        h'.inner y v v ≤ (1 + ε₀') * G₂r.inner y v v := by
    intro y hy v
    have hE := hEqG₂r y hy v
    have hnn : 0 ≤ h'.inner y v v := metric_inner_self_nonneg (I := I) h' y v
    exact metric_equiv_of_one_sub_bounds hε'0' hε'2 hε₀'def hnn hE
  have hδ₀rF5 : ∀ y ∈ (VP : Set P), ∀ r : ℕ, 0 < r → r ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y (2 + r)
        (iterCov (I := I) h' 2 δ₀r r y)) ≤ ε₀' := by
    intro y hyVP r hr0 hrp
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) :=
      ⟨(Φ'.symm : P → N) y, hyK₂, Φ'.right_inv' hyt⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hsub := iterCov_sub (I := I) h' 2 D₂.reverse.pullback
      (Tensor0SBundle.metricTensorField (I := I) h') (r' + 1)
    rw [hδ₀rdef, hsub, iterCov_metric_zero, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I) D₂.reverse.pullback h' (r' + 1) basis hinv]
    calc tensor02CovDerivNormWith (I := I) (r' + 1) D₂.reverse.pullback h' h' y
        ≤ ε' := D₂.reverse.cov_deriv_small (r' + 1) (by omega) hrp y hyΦ'K₂
      _ ≤ ε₀' := hε'ε₀'
  have hgKrF5 : ∀ (hNVP : Nonempty VP), ∀ y ∈ (VP : Set P), ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y (2 + j)
        (iterCov (I := I) G₂r 2 (Tensor0SBundle.metricTensorField (I := I) h') j y))
        ≤ ε₀' := by
    intro hNVP y hyVP j hj1 hjp
    obtain ⟨hyK₂, _, _⟩ := hVPimgK₂ y hyVP
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) G₂r y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) G₂r basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I)
      (Tensor0SBundle.metricTensorField (I := I) h') G₂r j basis hinv]
    rw [hgKrtow hNVP j y hyVP]
    calc tensor02CovDerivNormWith (I := I) j D₂.forward.pullback h h
          ((Φ'.symm : P → N) y)
        ≤ ε' := D₂.forward.cov_deriv_small j hj1 hjp ((Φ'.symm : P → N) y) hyK₂
      _ ≤ ε₀' := hε'ε₀'
  have hδ₁rF5 : ∀ (hNVP : Nonempty VP), ∀ y ∈ (VP : Set P), ∀ k : ℕ, k ≤ p →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y (2 + k)
        (iterCov (I := I) G₂r 2 δ₁r k y)) ≤ ε := by
    intro hNVP y hyVP k hkp
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) G₂r y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) G₂r basis hON
    rw [← tensor02CovDerivNormWith_eq_iterCov (I := I) δ₁r G₂r k basis hinv]
    rw [hδ₁rtow hNVP k y hyVP]
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      have hc0 := D₁.reverse.c0_small ((Φ'.symm : P → N) y) hyU₁image
      calc tensor02CovDerivNormWith (I := I) 0 δN₁r h h ((Φ'.symm : P → N) y)
          = metricTensorErrorNorm (I := I) D₁.reverse.pullback h
              ((Φ'.symm : P → N) y) := by
            unfold tensor02CovDerivNormWith metricTensorErrorNorm
            congr 1
        _ ≤ ε := hc0
    · calc tensor02CovDerivNormWith (I := I) k δN₁r h h ((Φ'.symm : P → N) y)
          = tensor02CovDerivNormWith (I := I) k D₁.reverse.pullback h h
              ((Φ'.symm : P → N) y) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hfield : tensor02CovDeriv (I := I) δN₁r h (k' + 1)
                = tensor02CovDeriv (I := I) D₁.reverse.pullback h (k' + 1) := by
              rw [hδN₁rdef, tensor02_cov_deriv_eq_cov_deriv_of_field, tensor02_cov_deriv_eq_cov_deriv_of_field, covDerivOfField_sub,
                covDerivOfField_eq_iterCov (I := I) h
                  (Tensor0SBundle.metricTensorField (I := I) h) (k' + 1),
                iterCov_metric_zero]
              simp
            unfold tensor02CovDerivNormWith
            rw [hfield]
        _ ≤ ε := D₁.reverse.cov_deriv_small k hk1 hkp ((Φ'.symm : P → N) y) hyU₁image
  have hCpr := hC (M' := P) (u := (VP : Set P)) VP.2 h' G₂r
    δ₀r δ₁r ε₀' ε hε₀'0 hε₀'1 hε0.le
    hequivF5r
    (fun y hy j hj1 hjp => hgKrF5 ⟨⟨y, hy⟩⟩ y hy j hj1 hjp)
    hδ₀rF5
    (fun y hy k hkp => hδ₁rF5 ⟨⟨y, hy⟩⟩ y hy k hkp)
  have hgermzr : ∀ (a : ℕ) (y : P), y ∈ (VP : Set P) →
      ∀ slots : Fin (a + 2) → TangentSpace I y,
      covDerivOfField (I := I) h' (P₂r - D₂.reverse.pullback) a y slots = 0 := by
    intro a y hyVP slots
    have : Nonempty VP := ⟨⟨y, hyVP⟩⟩
    have hA0 : ∀ (q : VP) (w : Fin 2 → TangentSpace I q),
        (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2) q w
          = (P₂r - D₂.reverse.pullback) (q : P) w := by
      intro q w
      obtain ⟨hqK₂, _, hqt⟩ := hVPimgK₂ (q : P) q.2
      have hqΦ'K₂ : (q : P) ∈ (Φ' : N → P) '' (K₂ : Set N) :=
        ⟨(Φ'.symm : P → N) q, hqK₂, Φ'.right_inv' hqt⟩
      have hv : P₂r (q : P) w = D₂.reverse.pullback (q : P) w := by
        with_unfolding_all
          rw [hP₂rapply _ (hVPKG q.2) w, D₂.reverse.pullback_apply _ hqΦ'K₂ w]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
      with_unfolding_all
        change 0 = P₂r (q : P) w - D₂.reverse.pullback (q : P) w
      rw [hv, sub_self]
    have hres := covDerivOfField_restrictOpen (I := I) h' VP
      (0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2)
      (P₂r - D₂.reverse.pullback) hA0 a ⟨y, hyVP⟩ slots
    rw [← hres, covDerivOfField_zero_tensor]
    simp
    rfl
  have hcovPr : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ y ∈ (Ψ : M → P) '' K,
      tensor02CovDerivNormWith (I := I) a Pr h' h' y ≤ ε₀' + ε * C := by
    intro a ha1 hap y hyK
    have hyVP : y ∈ (VP : Set P) := by
      obtain ⟨m, hm, rfl⟩ := hyK
      exact ⟨m, hKV hm, rfl⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hgermzrI : ∀ slots : Fin (2 + (a' + 1)) → TangentSpace I y,
        iterCov (I := I) h' 2 (P₂r - D₂.reverse.pullback) (a' + 1) y slots = 0 := by
      intro slots
      have hfe := covDerivOfField_eq_iterCov (I := I) h'
        (P₂r - D₂.reverse.pullback) (a' + 1)
      have hx1 := DFunLike.congr_fun hfe y
      have hx2 := DFunLike.congr_fun hx1
        (fun q => slots ((acEquiv (a' + 1)).symm q))
      change _ = (ContinuousMultilinearMap.domDomCongr
        (acEquiv (a' + 1)) _) _ at hx2
      rw [ContinuousMultilinearMap.domDomCongr_apply] at hx2
      have hslots : (fun q => slots ((acEquiv (a' + 1)).symm
          ((acEquiv (a' + 1)) q))) = slots := by
        funext q
        rw [Equiv.symm_apply_apply]
      rw [hslots] at hx2
      exact hx2.symm.trans (hgermzr (a' + 1) y hyVP _)
    have hdecI : iterCov (I := I) h' 2 Pr (a' + 1) y
        = iterCov (I := I) h' 2 (δ₀r + δ₁r) (a' + 1) y := by
      have hsplit : (δ₀r + δ₁r : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E)
          (H := H) (I := I) (M := P) (n := (∞ : WithTop ℕ∞)) 2)
          = (Pr - Tensor0SBundle.metricTensorField (I := I) h')
            - (P₂r - D₂.reverse.pullback) := by
        rw [hδ₀rdef, hδ₁rdef]
        exact add_sub_add_sub_eq_sub_sub D₂.reverse.pullback Pr P₂r
          (Tensor0SBundle.metricTensorField (I := I) h')
      apply (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv
        (I := I) (2 + (a' + 1)) y).injective
      apply ContinuousMultilinearMap.ext
      intro slots
      change Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) h' 2 Pr (a' + 1) y) slots =
        Tensor0SBundle.Tensor0SSpace.eval
          (iterCov (I := I) h' 2 (δ₀r + δ₁r) (a' + 1) y) slots
      rw [hsplit, iterCov_sub, iterCov_sub, iterCov_metric_zero]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_zero,
        Pi.zero_apply]
      rw [Tensor0SBundle.Tensor0SSpace.eval_sub, Tensor0SBundle.Tensor0SSpace.eval_sub,
        Tensor0SBundle.Tensor0SSpace.eval_zero, sub_zero]
      have hz := hgermzrI slots
      change Tensor0SBundle.Tensor0SSpace.eval
        (iterCov (I := I) h' 2 (P₂r - D₂.reverse.pullback) (a' + 1) y) slots = 0 at hz
      rw [hz, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    rw [tensor02CovDerivNormWith_eq_iterCov (I := I) Pr h' (a' + 1) basis hinv, hdecI]
    exact hCpr y hyVP (a' + 1) (by omega) hap
  have hc0Pr : ∀ y ∈ (Ψ : M → P) '' K,
      metricTensorErrorNorm (I := I) Pr h' y ≤ ε' + ε * (1 + ε₀') := by
    intro y hyK
    have hyVP : y ∈ (VP : Set P) := by
      obtain ⟨m, hm, rfl⟩ := hyK
      exact ⟨m, hKV hm, rfl⟩
    obtain ⟨hyK₂, _, hyt⟩ := hVPimgK₂ y hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) :=
      ⟨(Φ'.symm : P → N) y, hyK₂, Φ'.right_inv' hyt⟩
    have h3 : P₂r y = D₂.reverse.pullback y := by
      apply (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 y).injective
      apply ContinuousMultilinearMap.ext
      intro w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w =
        Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w
      have hleft := hP₂rapply y (hVPKG hyVP) w
      change Tensor0SBundle.Tensor0SSpace.eval (P₂r y) w = _ at hleft
      have hright := D₂.reverse.pullback_apply y hyΦ'K₂ w
      change Tensor0SBundle.Tensor0SSpace.eval (D₂.reverse.pullback y) w = _ at hright
      rw [hleft, hright]
    have hval : Pr y - Tensor0SBundle.metricTensorField (I := I) h' y
        = δ₀r y + δ₁r y := by
      simp only [hδ₀rdef, hδ₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [← h3]
      abel
    unfold metricTensorErrorNorm
    rw [hval]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    have htri := sqrt_normSq0S_add_le (I := I) h' (δ₀r y) (δ₁r y) basis hinv
    have ht0 : Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₀r y)) ≤ ε' := by
      have hc := D₂.reverse.c0_small y hyΦ'K₂
      unfold metricTensorErrorNorm at hc
      have h1 : δ₀r y = D₂.reverse.pullback y
          - Tensor0SBundle.metricTensorField (I := I) h' y := by
        simp [hδ₀rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [h1]
      exact hc
    have ht1 : Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₁r y))
        ≤ (1 + ε₀') * ε := by
      have hMUE : MetricUniformEquivalentOn (I := I) (VP : Set P) G₂r h' (1 + ε₀') :=
        ⟨by linarith, fun z hz v => hequivF5r z hz v⟩
      have hcompn := MetricUniformEquivalentOn.sqrt_normSq0S_le (I := I) hMUE hyVP (δ₁r y)
      have hG₂δ : Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) ≤ ε := by
        have h := hδ₁rF5 ⟨⟨y, hyVP⟩⟩ y hyVP 0 (Nat.zero_le p)
        change Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) ≤ ε at h
        exact h
      have hsq : Real.sqrt ((1 + ε₀') ^ 2) = 1 + ε₀' := by
        rw [Real.sqrt_sq (by linarith)]
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₁r y))
          ≤ Real.sqrt ((1 + ε₀') ^ 2)
            * Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) := hcompn
        _ = (1 + ε₀') * Real.sqrt (Tensor0SBundle.normSq0S (I := I) G₂r y 2 (δ₁r y)) := by
            rw [hsq]
        _ ≤ (1 + ε₀') * ε := mul_le_mul_of_nonneg_left hG₂δ (by linarith)
    calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₀r y + δ₁r y))
        ≤ Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₀r y))
          + Real.sqrt (Tensor0SBundle.normSq0S (I := I) h' y 2 (δ₁r y)) := htri
      _ ≤ ε' + (1 + ε₀') * ε := add_le_add ht0 ht1
      _ = ε' + ε * (1 + ε₀') := by ring
  intro ε'' hlb hub
  have hCm0 : (0 : ℝ) ≤ max C 2 := le_trans hC0 (le_max_left _ _)
  have hC_le : C ≤ max C 2 := le_max_left _ _
  have h1ε₀'le : 1 + ε₀' ≤ max C 2 := by
    have htwo : 1 + ε₀' ≤ 2 := by nlinarith [hε₀'2ε', hε'2]
    exact htwo.trans (le_max_right _ _)
  have hlb' : ε₀' + ε * max C 2 ≤ ε'' := by
    rw [hε₀'def]
    exact hlb
  have harithc0r : ε' + ε * (1 + ε₀') ≤ ε'' :=
    (add_le_add hε'ε₀' (mul_le_mul_of_nonneg_left h1ε₀'le hε0.le)).trans hlb'
  have harithcovr : ε₀' + ε * C ≤ ε'' :=
    (add_le_add (le_refl ε₀') (mul_le_mul_of_nonneg_left hC_le hε0.le)).trans hlb'
  have hε₀'pos : 0 < ε₀' := by
    rw [hε₀'def]
    exact div_pos hε'0' h1ε'
  have hε''0 : 0 < ε'' :=
    (add_pos_of_pos_of_nonneg hε₀'pos (mul_nonneg hε0.le hCm0)).trans_le hlb'
  exact ⟨
    { eps_pos := hε''0
      eps_lt_one := hub
      smoothOn := Ψ.symm.contMDiffOn_toFun.mono
        (fun y hy => hΨKG_target (hKimg hy))
      pullback := Pr
      pullback_apply := fun y hy v => hPrapply y (hKimg hy) v
      c0_small := fun y hy => le_trans (hc0Pr y hy) harithc0r
      cov_deriv_small := fun a h1 h2 y hy =>
        le_trans (hcovPr a h1 h2 y hy) harithcovr }⟩

end Composition

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorphReverse.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorph.lean ======
section




set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Composition

open TopologicalSpace

theorem PartialDiffeomorphMetricApproximation.trans
    {P : Type u} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space N] [SigmaCompactSpace N] [T2Space P] [SigmaCompactSpace P]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [IsManifold I 1 N] [IsManifold I 2 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [IsManifold I 1 P] [IsManifold I 2 P] [IsManifold I ((∞ : WithTop ℕ∞) + 1) P]
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Φ' : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {U₁ : Opens M} (hU₁ : (U₁ : Set M) ⊆ Φ.source)
    {K₂ : Opens N} (hK₂ : (K₂ : Set N) ⊆ Φ'.source)
    (himg : (Φ : M → N) '' (U₁ : Set M) ⊆ (K₂ : Set N))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U₁ : Set M))
    {ε ε' : ℝ} {p : ℕ} (hε2 : ε ≤ 1 / 2) (hε'2 : ε' ≤ 1 / 2)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
      [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
      [IsManifold I 1 M'] [IsManifold I 2 M']
      [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
      {u : Set M'}, IsOpen u →
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : Real), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + j)
            (iterCov (I := I) g₁ 2
              (Tensor0SBundle.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₁ x (2 + k)
            (iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g₀ x (2 + r)
            (iterCov (I := I) g₀ 2 (δ₀ + δ₁) r x)) ≤ eps0 + eps1 * C)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (h' : SmoothRiemannianMetric I P)
    (D₁ : PartialDiffeomorphMetricApproximation (I := I) (U₁ : Set M) ε p Φ g h)
    (D₂ : PartialDiffeomorphMetricApproximation (I := I) (K₂ : Set N) ε' p Φ' h h') :
    ∀ ε'' : ℝ,
      ε / (1 - ε) + ε' * max C 2 ≤ ε'' →
      ε' / (1 - ε') + ε * max C 2 ≤ ε'' →
      ε'' < 1 →
      Nonempty (PartialDiffeomorphMetricApproximation (I := I) K ε'' p
        (_root_.PartialDiffeomorph.trans (I := I) Φ Φ') g h') := by
  intro ε'' hlb1 hlb2 hub
  obtain ⟨Dforward⟩ := PartialDiffeomorphMetricApproximation.trans_forward
    (I := I) Φ Φ' hU₁ hK₂ himg
    hK hKU hε2 C hC0 hC g h h' D₁ D₂ ε'' hlb1 hub
  obtain ⟨Dreverse⟩ := PartialDiffeomorphMetricApproximation.trans_reverse
    (I := I) Φ Φ' hU₁ hK₂ himg
    hK hKU hε'2 C hC0 hC g h h' D₁ D₂ ε'' hlb2 hub
  have hsource : K ⊆ (_root_.PartialDiffeomorph.trans (I := I) Φ Φ').source := by
    intro y hy
    exact ⟨hU₁ (hKU hy), hK₂ (himg (Set.mem_image_of_mem _ (hKU hy)))⟩
  exact ⟨⟨hsource, Dforward, Dreverse⟩⟩

end Composition

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Composition/PartialDiffeomorph.lean ======
