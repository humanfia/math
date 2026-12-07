-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/GramComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/EndpointAgreement.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/LocalFamilies.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/Existence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/LinearIndependence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Splitting.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/AlongGeodesic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/Derivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.JacobiField.FamilyChain.IndexTrace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/GramComparison.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u

private theorem ricciAt_congr_point {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := X) D) (t : ℝ) {p q : X} (h : p = q)
    (a b : TangentSpace ThreeModel p) (a' b' : TangentSpace ThreeModel q)
    (ha : (a : ThreeSpace) = a') (hb : (b : ThreeSpace) = b') :
    S.ricciAt t p (vec2 a b) = S.ricciAt t q (vec2 a' b') := by
  subst h
  rw [show a = a' from ha, show b = b' from hb]

private theorem inner_smul_left_real {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] (g : SmoothRiemannianMetric ThreeModel N) (x : N) (c : ℝ)
    (a b : TangentSpace ThreeModel x) : g.inner x (c • a) b = c * g.inner x a b := by
  rw [map_smul]
  rfl

private theorem inner_smul_right_real {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [IsManifold ThreeModel ∞ N] (g : SmoothRiemannianMetric ThreeModel N) (x : N) (c : ℝ)
    (a b : TangentSpace ThreeModel x) : g.inner x a (c • b) = c * g.inner x a b := by
  rw [map_smul]
  rfl

private theorem lGramDeriv_eq_of_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [IsManifold ThreeModel ∞ X] {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := X) D) (T : ℝ) {ι : Type*} (γ : ℝ → X)
    (Y : ι → ∀ q, TangentSpace ThreeModel (γ q)) (τ c : ℝ)
    (C : ι → TangentSpace ThreeModel (γ τ))
    (hC : ∀ i, covDerivAlong (I := ThreeModel) (S.base.metric (T - τ)) γ (Y i) τ = c • C i) :
    lGramDeriv S T γ Y τ = c • ((Matrix.of fun i j => (S.base.metric (T - τ)).inner (γ τ) (C i)
        (Y j τ)) + (Matrix.of fun i j => (S.base.metric (T - τ)).inner (γ τ) (C i)
        (Y j τ)).transpose) +
      (2 : ℝ) • Matrix.of fun i j => S.ricciAt (T - τ) (γ τ) (vec2 (Y i τ) (Y j τ)) := by
  ext i j
  simp only [lGramDeriv, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [hC i, hC j, inner_smul_left_real, (S.base.metric (T - τ)).symm (γ τ) (Y i τ) (c • C j),
    inner_smul_left_real]
  ring

variable {H : ObservedHistory.{u}} {first last fst : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {hfst : first ≤ fst} {T w v : ℝ} {p : (H.stage last).Carrier}
  {Z₀ : H.historyLExpDomain hle T w p}

namespace LFamilyChain

variable {ch : H.LFamilyChain hle hfst T w v p Z₀}
  {P : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field}

private theorem isHistoryLJacobi_jacobiField (i : Fin (Module.finrank ℝ ThreeSpace)) :
    ch.toLWindowChain.IsHistoryLJacobi (ch.jacobiField i) := by
  refine ⟨fun k hk s hs => ?_, ch.isGlued_jacobiField i, ch.isGlued_covDerivField_jacobiField i⟩
  obtain ⟨a, b, ha, hb, hJ⟩ := ch.isLRegularizedJacobi_jacobiField i hk
  rw [uIcc_of_le (ch.lt k hk).le] at hs
  exact hJ s ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩

private theorem isGlued_scaled (hP : ch.IsAdaptedFrame P) (l : Fin (Module.finrank ℝ ThreeSpace))
    (b : ℝ) : ch.toLWindowChain.IsGlued (fun k s => (s / b) • P l k s) := by
  intro k hk
  have h := hP.2.1 l k hk
  change (mfderiv ThreeModel ThreeModel ((ch.W k).f (ch.bottom (Nat.lt_of_succ_lt hk)))
      (ch.γ k (ch.c (k + 1))) ((ch.c (k + 1) / b) • P l k (ch.c (k + 1))) : ThreeSpace) =
    mfderiv ThreeModel ThreeModel ((ch.W (k + 1)).f (ch.top hk)) (ch.γ (k + 1) (ch.c (k + 1)))
      ((ch.c (k + 1) / b) • P l (k + 1) (ch.c (k + 1)))
  rw [map_smul, map_smul]
  exact congrArg _ h

private theorem contMDiff_of_mem_span {G : Set ch.toLWindowChain.Field}
    (hG : ∀ Y ∈ G, ∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
      (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t) (Y k t) :
        TangentBundle ThreeModel (ch.W k).X)))
    {Y : ch.toLWindowChain.Field} (hY : Y ∈ Submodule.span ℝ G) :
    ∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞
      (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t) (Y k t) :
        TangentBundle ThreeModel (ch.W k).X)) := by
  induction hY using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact fun k _ t => contMDiffAt_totalSpace_zero (ch.contMDiff k).contMDiffAt
  | add x y _ _ hx hy => exact fun k hk t => contMDiffAt_totalSpace_add (hx k hk t) (hy k hk t)
  | smul r x _ hx =>
    exact fun k hk t => (contMDiffAt_totalSpace_smul (ρ := fun _ => r) contMDiffAt_const
      (hx k hk t) :)

private theorem trace_inv_gram_le (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) (hv : 0 < v)
    (hli : LinearIndependent ℝ fun i => ch.jacobiField i (ch.n - 1) v)
    (hnn : ∀ V : ch.toLWindowChain.Field, (∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent 8
      (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t) (V k t) :
        TangentBundle ThreeModel (ch.W k).X))) → ch.toLWindowChain.IsGlued V → V 0 0 = 0 →
      V (ch.n - 1) v = 0 → 0 ≤ ch.toLWindowChain.historyLIndex V V) :
    trace ((Matrix.of fun i i' => ((ch.W (ch.n - 1)).S.base.metric (T - v ^ 2)).inner
        (ch.γ (ch.n - 1) v) (ch.jacobiField i (ch.n - 1) v) (ch.jacobiField i' (ch.n - 1) v))⁻¹ *
      Matrix.of fun i i' => ch.toLWindowChain.boundaryForm (ch.jacobiField i) (ch.n - 1) v
        (ch.jacobiField i' (ch.n - 1) v)) ≤
      2 * ∑ l, ch.toLWindowChain.historyLIndex (fun k s => (s / v) • P l k s)
        (fun k s => (s / v) • P l k s) := by
  have hcn : ch.c ch.n = v := ch.c_n
  have hON := hP.2.2
  rw [hcn] at hON
  let Y : Fin (Module.finrank ℝ ThreeSpace) → ch.toLWindowChain.Field :=
    fun l k s => (s / v) • P l k s
  have hsm : ∀ X ∈ range ch.jacobiField ∪ range Y, ∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ)
      ThreeModel.tangent ∞ (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t) (X k t) :
        TangentBundle ThreeModel (ch.W k).X)) := by
    rintro X (⟨i, rfl⟩ | ⟨l, rfl⟩) k hk
    · exact ch.contMDiff_jacobiField i hk
    · exact ch.contMDiff_scaled hP l hk v
  have hYv : ∀ l, Y l (ch.n - 1) v = P l (ch.n - 1) v := fun l => by
    change (v / v) • P l (ch.n - 1) v = _
    rw [div_self hv.ne', one_smul]
  have hspan : ∀ l, Y l (ch.n - 1) v ∈ Submodule.span ℝ
      (range fun i => ch.jacobiField i (ch.n - 1) v) := by
    intro l
    rw [hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; rfl)]
    exact Submodule.mem_top
  refine ch.toLWindowChain.trace_inv_gram_mul_boundaryForm_le_sum_historyLIndex ch.jacobiField Y
    isHistoryLJacobi_jacobiField (fun l k hk s _ => differentiableAt_chartRepAt_of_contMDiff_two
      (I := ThreeModel) ((ch.contMDiff_scaled hP l hk v).of_le (natCast_le_infty 2)) s)
    (fun l => isGlued_scaled hP l v) ?_ ?_ (fun i => ch.jacobiField_zero hn i) (fun l => ?_) hspan
    (fun l l' => by rw [hYv, hYv]; exact hON l l')
  · intro X hX X' hX' k hk
    exact intervalIntegrable_lRegularizedIndexIntegrand_of_contMDiff (ch.W k).S (ch.W k).solution
      T _ _ (ch.γ k) _ _ ((hsm X hX k hk).of_le (natCast_le_infty 2))
      ((hsm X' hX' k hk).of_le (natCast_le_infty 2)) fun s hs => by
        obtain ⟨a, b, ha, hb, hreg⟩ := ch.regular_of_mem_piece hk
        rw [uIcc_of_le (ch.lt k hk).le] at hs
        exact hreg s ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  · intro X hX hX0 hXv
    have hG : ∀ Y' ∈ range ch.jacobiField ∪ range Y, ch.toLWindowChain.IsGlued Y' := by
      rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact ch.isGlued_jacobiField i
      · exact isGlued_scaled hP l v
    exact hnn X (fun k hk => (contMDiff_of_mem_span hsm hX k hk).of_le (natCast_le_infty 8))
      (ch.toLWindowChain.isGlued_of_mem_span hG hX) hX0 hXv
  · change (0 / v) • P l 0 0 = 0
    rw [zero_div, zero_smul]

theorem bump_last (hn : 0 < ch.n) : ∀ᶠ s in 𝓝 v, ch.bump (ch.n - 1) s = 1 := by
  have hk : ch.n - 1 < ch.n := Nat.sub_lt hn one_pos
  obtain ⟨δ, hδ, -, hone, -, -⟩ := ch.bump_spec hk
  have hc : ch.c (ch.n - 1 + 1) = v := by rw [Nat.sub_add_cancel hn, ch.c_n]
  rw [hc] at hone
  exact Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [ch.lt (ch.n - 1) hk, hc]
    ) (by linarith)) hone

theorem mem_K_last (hn : 0 < ch.n) : v ∈ ch.K (ch.n - 1) := by
  have hk : ch.n - 1 < ch.n := Nat.sub_lt hn one_pos
  have h := ch.piece_K (ch.n - 1) hk (right_mem_Icc.2 (ch.lt (ch.n - 1) hk).le)
  rwa [Nat.sub_add_cancel hn, ch.c_n] at h

theorem lGram_last (hn : 0 < ch.n) (hv : 0 < v) :
    lGram (ch.W (ch.n - 1)).S T (fun q => ch.β (ch.n - 1) (Z₀.1, Real.sqrt q))
      (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt q))
        Z₀.1 (chartModelBasis ThreeSpace i)) (v ^ 2) =
      Matrix.of fun i i' => ((ch.W (ch.n - 1)).S.base.metric (T - v ^ 2)).inner
        (ch.γ (ch.n - 1) v) (ch.jacobiField i (ch.n - 1) v) (ch.jacobiField i' (ch.n - 1) v) := by
  have hsq : Real.sqrt (v ^ 2) = v := Real.sqrt_sq hv.le
  have hpt : ch.β (ch.n - 1) (Z₀.1, Real.sqrt (v ^ 2)) = ch.γ (ch.n - 1) v := by
    rw [hsq]; exact ch.curve _ v (ch.mem_K_last hn)
  have hone := (ch.bump_last hn).self_of_nhds
  have hFd : ∀ i, (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
      (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt (v ^ 2))) Z₀.1 (chartModelBasis ThreeSpace i) :
        ThreeSpace) = ch.jacobiField i (ch.n - 1) v := by
    intro i
    rw [hsq]
    change _ = ch.bump (ch.n - 1) v • ch.familyDeriv (ch.n - 1) (chartModelBasis ThreeSpace i) v
    rw [hone, one_smul]
    rfl
  ext i i'
  exact inner_congr_point' _ hpt _ _ _ _ (hFd i) (hFd i')

private theorem covDerivAlong_last (hn : 0 < ch.n) (hv : 0 < v)
    (i : Fin (Module.finrank ℝ ThreeSpace)) :
    (covDerivAlong (I := ThreeModel) ((ch.W (ch.n - 1)).S.base.metric (T - v ^ 2))
      (fun q => ch.β (ch.n - 1) (Z₀.1, Real.sqrt q))
      (fun q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt q))
        Z₀.1 (chartModelBasis ThreeSpace i)) (v ^ 2) : ThreeSpace) =
      (1 / (2 * v)) •
        (ch.toLWindowChain.covDerivField (ch.jacobiField i) (ch.n - 1) v : ThreeSpace) := by
  set k₀ := ch.n - 1 with hk₀
  have hsq : Real.sqrt (v ^ 2) = v := Real.sqrt_sq hv.le
  have hvK := ch.mem_K_last hn
  have hone := ch.bump_last hn
  set g := (ch.W k₀).S.base.metric (T - v ^ 2) with hg
  have hJ := isLRegularizedJacobi_mfderiv_of_contMDiffOn (ch.W k₀).S T (ch.isOpen_V k₀)
    (ch.isOpen_K k₀) (ch.smooth k₀) (ch.family k₀) (ch.mem_V k₀)
    (chartModelBasis ThreeSpace i) v hvK
  have hsqrt := Real.hasDerivAt_sqrt (pow_pos hv 2).ne'
  have hcomp := covDerivAlong_comp (I := ThreeModel) g (fun r => ch.β k₀ (Z₀.1, r))
    (fun r => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k₀ (Z, r)) Z₀.1
      (chartModelBasis ThreeSpace i)) Real.sqrt (v ^ 2) (by rw [hsq]; exact hJ.1)
    (by rw [hsq]; exact hJ.2.1) hsqrt.differentiableAt
  rw [hsqrt.deriv, hsq] at hcomp
  rw [hcomp]
  have hc := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (I := ThreeModel) g (fun r => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
      (fun Z => ch.β k₀ (Z, r)) Z₀.1 (chartModelBasis ThreeSpace i)) (ch.jacobiField i k₀)
    (t := v) (Filter.eventually_of_mem ((ch.isOpen_K k₀).mem_nhds hvK) fun r hr =>
      ch.curve _ r hr)
    (by
      filter_upwards [hone] with r hr
      change _ = ch.bump k₀ r • ch.familyDeriv k₀ (chartModelBasis ThreeSpace i) r
      rw [hr, one_smul]
      rfl)
  rw [hsq]
  change (1 / (2 * v)) • (covDerivAlong (I := ThreeModel) g _ _ v : ThreeSpace) = _
  rw [hc]
  rfl

private theorem lGramDeriv_last (hn : 0 < ch.n) (hv : 0 < v) :
    lGramDeriv (ch.W (ch.n - 1)).S T (fun q => ch.β (ch.n - 1) (Z₀.1, Real.sqrt q))
      (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt q))
        Z₀.1 (chartModelBasis ThreeSpace i)) (v ^ 2) =
      (1 / (2 * v)) • ((Matrix.of fun i i' => ch.toLWindowChain.boundaryForm (ch.jacobiField i)
          (ch.n - 1) v (ch.jacobiField i' (ch.n - 1) v)) +
        (Matrix.of fun i i' => ch.toLWindowChain.boundaryForm (ch.jacobiField i)
          (ch.n - 1) v (ch.jacobiField i' (ch.n - 1) v)).transpose) +
      (2 : ℝ) • Matrix.of fun i i' => (ch.W (ch.n - 1)).S.ricciAt (T - v ^ 2) (ch.γ (ch.n - 1) v)
        (vec2 (ch.jacobiField i (ch.n - 1) v) (ch.jacobiField i' (ch.n - 1) v)) := by
  have hsq : Real.sqrt (v ^ 2) = v := Real.sqrt_sq hv.le
  have hpt : ch.β (ch.n - 1) (Z₀.1, Real.sqrt (v ^ 2)) = ch.γ (ch.n - 1) v := by
    rw [hsq]; exact ch.curve _ v (ch.mem_K_last hn)
  have hone := (ch.bump_last hn).self_of_nhds
  have hFd : ∀ i, (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
      (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt (v ^ 2))) Z₀.1 (chartModelBasis ThreeSpace i) :
        ThreeSpace) = ch.jacobiField i (ch.n - 1) v := by
    intro i
    rw [hsq]
    change _ = ch.bump (ch.n - 1) v • ch.familyDeriv (ch.n - 1) (chartModelBasis ThreeSpace i) v
    rw [hone, one_smul]
    rfl
  rw [lGramDeriv_eq_of_eq _ T _ _ (v ^ 2) (1 / (2 * v))
    (fun i => (ch.toLWindowChain.covDerivField (ch.jacobiField i) (ch.n - 1) v : ThreeSpace))
    (fun i => ch.covDerivAlong_last hn hv i)]
  have hN : (Matrix.of fun i j => ((ch.W (ch.n - 1)).S.base.metric (T - v ^ 2)).inner
      (ch.β (ch.n - 1) (Z₀.1, Real.sqrt (v ^ 2)))
      (ch.toLWindowChain.covDerivField (ch.jacobiField i) (ch.n - 1) v : ThreeSpace)
      (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt (v ^ 2)))
        Z₀.1 (chartModelBasis ThreeSpace j))) =
      Matrix.of fun i i' => ch.toLWindowChain.boundaryForm (ch.jacobiField i)
        (ch.n - 1) v (ch.jacobiField i' (ch.n - 1) v) := by
    ext i j
    exact inner_congr_point' _ hpt _ _ _ _ rfl (hFd j)
  have hR : (Matrix.of fun i j => (ch.W (ch.n - 1)).S.ricciAt (T - v ^ 2)
      (ch.β (ch.n - 1) (Z₀.1, Real.sqrt (v ^ 2)))
      (vec2 (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
        (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt (v ^ 2))) Z₀.1 (chartModelBasis ThreeSpace i))
        (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
        (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt (v ^ 2))) Z₀.1 (chartModelBasis ThreeSpace j)))) =
      Matrix.of fun i i' => (ch.W (ch.n - 1)).S.ricciAt (T - v ^ 2) (ch.γ (ch.n - 1) v)
        (vec2 (ch.jacobiField i (ch.n - 1) v) (ch.jacobiField i' (ch.n - 1) v)) := by
    ext i j
    exact ricciAt_congr_point _ _ hpt _ _ _ _ (hFd i) (hFd j)
  rw [hN, hR]

theorem half_trace_le (hP : ch.IsAdaptedFrame P) (hn : 0 < ch.n) (hv : 0 < v)
    (hli : LinearIndependent ℝ fun i => ch.jacobiField i (ch.n - 1) v)
    (hnn : ∀ V : ch.toLWindowChain.Field, (∀ k < ch.n, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent 8
      (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t) (V k t) :
        TangentBundle ThreeModel (ch.W k).X))) → ch.toLWindowChain.IsGlued V → V 0 0 = 0 →
      V (ch.n - 1) v = 0 → 0 ≤ ch.toLWindowChain.historyLIndex V V) :
    (1 / 2) * trace ((lGram (ch.W (ch.n - 1)).S T (fun q => ch.β (ch.n - 1) (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
          (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt q)) Z₀.1 (chartModelBasis ThreeSpace i))
          (v ^ 2))⁻¹ *
      lGramDeriv (ch.W (ch.n - 1)).S T (fun q => ch.β (ch.n - 1) (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel
          (fun Z => ch.β (ch.n - 1) (Z, Real.sqrt q)) Z₀.1 (chartModelBasis ThreeSpace i))
          (v ^ 2)) ≤
      lRegularizedLagrangian (ch.W (ch.n - 1)).S T (ch.γ (ch.n - 1)) v / (4 * v ^ 2) -
        (∑ k ∈ Finset.range ch.n,
          lRegularizedAction (ch.W k).S T (ch.γ k) (ch.c k) (ch.c (k + 1))) / (4 * v ^ 3) +
        3 / (2 * v ^ 2) := by
  rw [ch.lGram_last hn hv, ch.lGramDeriv_last hn hv]
  set k₀ := ch.n - 1 with hk₀
  set g := (ch.W k₀).S.base.metric (T - v ^ 2) with hg
  set x := ch.γ k₀ v with hx
  set G : Matrix (Fin (Module.finrank ℝ ThreeSpace)) (Fin (Module.finrank ℝ ThreeSpace)) ℝ :=
    Matrix.of fun i i' => g.inner x (ch.jacobiField i k₀ v) (ch.jacobiField i' k₀ v) with hG
  set N : Matrix (Fin (Module.finrank ℝ ThreeSpace)) (Fin (Module.finrank ℝ ThreeSpace)) ℝ :=
    Matrix.of fun i i' => ch.toLWindowChain.boundaryForm (ch.jacobiField i) k₀ v
      (ch.jacobiField i' k₀ v) with hN
  set Rm : Matrix (Fin (Module.finrank ℝ ThreeSpace)) (Fin (Module.finrank ℝ ThreeSpace)) ℝ :=
    Matrix.of fun i i' => (ch.W k₀).S.ricciAt (T - v ^ 2) x
      (vec2 (ch.jacobiField i k₀ v) (ch.jacobiField i' k₀ v)) with hRm
  have hmain : trace (G⁻¹ * N) ≤ 2 * ∑ l, ch.toLWindowChain.historyLIndex
      (fun k s => (s / v) • P l k s) (fun k s => (s / v) • P l k s) :=
    trace_inv_gram_le hP hn hv hli hnn
  have hGs : G.transpose = G := by
    ext i j
    exact g.symm x _ _
  have htrT : trace (G⁻¹ * N.transpose) = trace (G⁻¹ * N) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hGs, Matrix.trace_mul_comm]
  have hON := hP.2.2
  rw [ch.c_n] at hON
  have hspan : ∀ l, P l k₀ v ∈ Submodule.span ℝ (range fun i => ch.jacobiField i k₀ v) := by
    intro l
    rw [hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; rfl)]
    exact Submodule.mem_top
  have hRtr : trace (G⁻¹ * Rm) = (ch.W k₀).S.scalar (T - v ^ 2) x := by
    have hRm' : Rm = Matrix.of fun i i' => ricciTensor (I := ThreeModel) g x
        (ch.jacobiField i k₀ v) (ch.jacobiField i' k₀ v) := by
      ext i j
      exact metricRicciAt_apply_eq_ricciTensor (I := ThreeModel) g x _ _
    have h := trace_inv_gram_mul_eq_sum_orthonormal
      (ContinuousLinearMap.toLinearMap₁₂ (g.inner x))
      (ContinuousLinearMap.toLinearMap₁₂ (ricciTensor (I := ThreeModel) g x))
      (fun i => ch.jacobiField i k₀ v) (fun l => P l k₀ v) hspan hON
    rw [hRm']
    refine h.trans ?_
    rw [← sum_ricciAt_eq_scalar (ch.W k₀).S (T - v ^ 2) x (fun l => P l k₀ v) hON]
    exact Finset.sum_congr rfl fun l _ =>
      (metricRicciAt_apply_eq_ricciTensor (I := ThreeModel) g x _ _).symm
  have hsum := sum_historyLIndex hP hn hv
  rw [ch.c_n] at hsum
  simp only [energy] at hsum
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, htrT, hRtr, smul_eq_mul, smul_eq_mul]
  rw [hsum] at hmain
  have hv2 : 0 < v ^ 2 := pow_pos hv 2
  have hc : 0 ≤ 1 / (2 * v) := by positivity
  have key := mul_le_mul_of_nonneg_left hmain hc
  have e : (1 / (2 * v)) * (2 * ((v * lRegularizedLagrangian (ch.W k₀).S T (ch.γ k₀) v / 4 -
      v ^ 3 * (ch.W k₀).S.scalar (T - v ^ 2) (ch.γ k₀ v) -
      (∑ k ∈ Finset.range ch.n, lRegularizedAction (ch.W k).S T (ch.γ k) (ch.c k)
        (ch.c (k + 1))) / 4) / v ^ 2 + 3 * v / (2 * v ^ 2))) =
      lRegularizedLagrangian (ch.W k₀).S T (ch.γ k₀) v / (4 * v ^ 2) -
        (∑ k ∈ Finset.range ch.n,
          lRegularizedAction (ch.W k).S T (ch.γ k) (ch.c k) (ch.c (k + 1))) / (4 * v ^ 3) +
        3 / (2 * v ^ 2) - (ch.W k₀).S.scalar (T - v ^ 2) (ch.γ k₀ v) := by
    field_simp
    ring
  rw [e] at key
  nlinarith [key]

end LFamilyChain

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/GramComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/EndpointAgreement.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

open private mem_regularizedStage_Icc mem_regularizedStage_Ioo LWindow.mem_range_of_mem_Icc from
Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w : ℝ} {p : (H.stage last).Carrier}

theorem historyLCurve_eq_of_family (Z₀ : H.historyLExpDomain hle T w p)
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last) (W : H.LWindow lo hi T)
    {K : Set ℝ} (hK : IsOpen K) {β : ThreeSpace × ℝ → W.X}
    (hβc : ∀ r ∈ K, ContinuousAt (fun s => β (Z₀.1, s)) r)
    (hrep : ∀ j : H.StageInterval lo hi, ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val)
      (H.regularizedStageEnd T W.b j.val),
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (β (Z₀.1, r)))
    (j : H.StageInterval lo hi) {r : ℝ} (hrK : r ∈ K) (hrW : r ∈ Ioo W.a W.b) (hrw : r < w)
    (hr : r ∈ Icc (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val)) :
    H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
      W.f j (β (Z₀.1, r)) := by
  have ht : T - r ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) := W.mem_Icc_of_mem_piece j hr
  have hr0 : 0 < r := W.nonneg.trans_lt hrW.1
  obtain ⟨lo'', hi'', hlo'', hhi'', W'', hrW'', -, γ'', hγ'', heq''⟩ :=
    (isHistoryLGeodesicOn_historyLCurve Z₀).2.2.1 r ⟨hr0, hrw⟩
  have hj'' := LWindow.mem_range_of_mem_Icc W'' hrW'' ht
  have hQ : ∀ s ∈ Ioo W''.a W''.b, T - s ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) →
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ s =
        W''.f ⟨j.val, hj''⟩ (γ'' s) := fun s hs hts =>
    (heq'' ⟨j.val, hj''⟩ (mem_regularizedStage_Icc W''.nonneg ⟨hs.1.le, hs.2.le⟩ hts)).symm
  have key : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 r →
      (∀ᶠ s in l, T - s ^ 2 ∈ Ioo (H.time j.val) (H.stageEndTime j.val)) →
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (β (Z₀.1, r)) := by
    intro l _ hl hstage
    have hc1 : Tendsto (fun s => W.f j (β (Z₀.1, s))) l (𝓝 (W.f j (β (Z₀.1, r)))) :=
      (((W.localDiffeomorph j).contMDiff.continuous.continuousAt.comp
        (hβc r hrK)).tendsto).mono_left hl
    have hc2 : Tendsto (fun s => W''.f ⟨j.val, hj''⟩ (γ'' s)) l
        (𝓝 (W''.f ⟨j.val, hj''⟩ (γ'' r))) :=
      (((W''.localDiffeomorph _).contMDiff.continuous.continuousAt.comp
        (hγ'' r hrW'').2.1.continuousAt).tendsto).mono_left hl
    have hev : (fun s => W''.f ⟨j.val, hj''⟩ (γ'' s)) =ᶠ[l] fun s => W.f j (β (Z₀.1, s)) := by
      filter_upwards [hl (isOpen_Ioo.mem_nhds hrW''), hl (isOpen_Ioo.mem_nhds hrW),
        hl (hK.mem_nhds hrK), hstage] with s h1 h2 h3 h4
      rw [← hQ s h1 ⟨h4.1.le, h4.2.le⟩]
      exact hrep j s ⟨h3, mem_regularizedStage_Ioo W.nonneg h2 h4⟩
    rw [hQ r hrW'' ht]
    exact tendsto_nhds_unique (hc2.congr' hev) hc1
  have hcont : Continuous fun s : ℝ => T - s ^ 2 := by fun_prop
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · refine key (𝓝[<] r) nhdsWithin_le_nhds ?_
    filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const hlt),
      Ioo_mem_nhdsLT hr0] with s h1 h2
    refine ⟨?_, h1⟩
    have : s ^ 2 < r ^ 2 := pow_lt_pow_left₀ h2.2 h2.1.le two_ne_zero
    linarith [ht.1]
  · have hlt : H.time j.val < T - r ^ 2 := by
      rw [heq]
      rcases j with ⟨j, h1, h2⟩
      cases j using Fin.lastCases with
      | last =>
        exfalso
        have hup := (H.le_stageEndTime_of_mem_stageDomain W.upper).trans
          (H.stageEndTime_le_horizon hi)
        have h2' : W.a ^ 2 < r ^ 2 := pow_lt_pow_left₀ hrW.1 W.nonneg two_ne_zero
        simp only [stageEndTime_last] at heq
        linarith
      | cast i =>
        simp only [stageEndTime_castSucc]
        exact H.time_strictMono i.castSucc_lt_succ
    refine key (𝓝[>] r) nhdsWithin_le_nhds ?_
    filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt hcont.continuousAt hlt),
      Ioo_mem_nhdsGT (show r < r + 1 by linarith)] with s h1 h2
    refine ⟨?_, ?_⟩
    · linarith
    · have : r ^ 2 < s ^ 2 := pow_lt_pow_left₀ h2.1 hr0.le two_ne_zero
      linarith

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/EndpointAgreement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/LocalFamilies.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

open private mem_regularizedStage_Icc exists_mem_Ioo_not_mem_range exists_stage_nhds
  LWindow.mem_range_of_mem_Icc from
Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
open private le_of_mem_stageDomain from
Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation
open private exists_stage_of_le LWindowChain.exists_contMDiff_eqOn
  LWindowChain.exists_partition_of_cover LWindowChain.le_of_mem_stageDomain'
  LWindowChain.mem_regularizedStage_Ioo' mem_Ioo_of_mem_stageDomain from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.WindowChain

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w : ℝ} {p : (H.stage last).Carrier}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_base_family (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p) {m : ℝ} (hm : 0 < m) :
    ∃ (lo₀ : Fin (H.eventCount + 1)) (_ : first ≤ lo₀) (W₀ : H.LWindow lo₀ last T) (x : W₀.X)
      (L : ThreeSpace →L[ℝ] ThreeSpace) (V : Set ThreeSpace) (K : Set ℝ)
      (β₀ : ThreeSpace × ℝ → W₀.X) (c₁ : ℝ),
      W₀.a = 0 ∧ Function.Injective L ∧ 0 < c₁ ∧ c₁ < m ∧ c₁ < W₀.b ∧ c₁ < w ∧ IsOpen V ∧
      Z₀.1 ∈ V ∧ IsOpen K ∧ Icc 0 W₀.b ⊆ K ∧
      ContMDiffOn (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ThreeModel ∞ β₀ (V ×ˢ K) ∧
      (∀ Z ∈ V, IsLRegularizedGeodesicOn W₀.S T (fun r => β₀ (Z, r)) K) ∧
      (∀ Z ∈ V, ∀ s ∈ K, s ∈ lRegularizedDomain W₀.S T x (L Z) ∧
        β₀ (Z, s) = lRegularizedCurve W₀.S T x (L Z) s) ∧
      ∃ hVdom : (∀ Z ∈ V, (Z : TangentSpace ThreeModel p) ∈ H.historyLExpDomain hle T w p),
      ∀ Z (hZ : Z ∈ V) (j : H.StageInterval first last) (hj : lo₀ ≤ j.val), ∀ r ∈ Icc 0 c₁,
        T - r ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) →
        H.historyLCurve hle T w p ⟨Z, hVdom Z hZ⟩ j r =
          W₀.f ⟨j.val, hj, j.property.2⟩ (β₀ (Z, r)) := by
  classical
  have hgeo₀ := isHistoryLGeodesicOn_historyLCurve Z₀
  obtain ⟨lo₀, hlo₀, W₀, x, Zx₀, ha₀, hx, hZx₀, hdom, heq₀⟩ :=
    hasHistoryLInitialVector_historyLCurve Z₀
  have hb₀ : 0 < W₀.b := ha₀ ▸ W₀.lt
  obtain ⟨α, J, hJo, hJc, h0J, hbJ, hcurve⟩ := hdom
  obtain ⟨V', hV', hZV', K, hK, hKc, h0K, hbK, fam, hfam, hfamc⟩ :=
    lRegularizedFamily_extend W₀.S W₀.solution T hJo hJc h0J hbJ hcurve
  have hIcc : Icc 0 W₀.b ⊆ K := hKc.Icc_subset h0K hbK
  obtain ⟨c₁, hc₁, hne⟩ := exists_mem_Ioo_not_mem_range (H := H) (T := T)
    (lt_min (lt_min hb₀ hw) hm) le_rfl
  have hc₁b : c₁ < W₀.b := hc₁.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hc₁w : c₁ < w := hc₁.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hc₁m : c₁ < m := hc₁.2.trans_le (min_le_right _ _)
  have hT0 : T ∈ H.stageDomain last := by
    have h := W₀.upper
    rw [ha₀] at h
    simpa using h
  have hc₁0 : 0 ≤ T - c₁ ^ 2 := by
    have := H.time_le_of_mem_stageDomain hgeo₀.1
    have h2 : c₁ ^ 2 < w ^ 2 := pow_lt_pow_left₀ hc₁w hc₁.1.le two_ne_zero
    linarith [H.time_nonneg first]
  have hc₁h : T - c₁ ^ 2 < H.horizon := by
    have := (H.le_stageEndTime_of_mem_stageDomain hT0).trans (H.stageEndTime_le_horizon last)
    have : 0 < c₁ ^ 2 := pow_pos hc₁.1 2
    linarith
  obtain ⟨k₀, η, hη, -, hηk⟩ := exists_stage_nhds hc₁.1 hc₁0 hc₁h hne
  have hkc := hηk c₁ ⟨by linarith, by linarith⟩
  have hk₀d : T - c₁ ^ 2 ∈ H.stageDomain k₀ := H.mem_stageDomain_of_mem_Ioo hkc
  have hlo₀k₀ : lo₀ ≤ k₀ := le_of_mem_stageDomain W₀.lower hk₀d
    (sub_le_sub_left (pow_le_pow_left₀ hc₁.1.le hc₁b.le 2) T)
  have hfk₀ : first ≤ k₀ := first_le_of_mem_stageDomain hc₁.1.le hc₁w.le hgeo₀.1 hk₀d
  have hk₀l : k₀ ≤ last := le_of_mem_stageDomain hk₀d hT0 (by nlinarith)
  let e := (W₀.localDiffeomorph ⟨last, W₀.le, le_rfl⟩).mfderivToContinuousLinearEquiv
    (by simp) x
  let L : ThreeSpace →L[ℝ] ThreeSpace :=
    (e.symm : TangentSpace ThreeModel (W₀.f ⟨last, W₀.le, le_rfl⟩ x) →L[ℝ]
      TangentSpace ThreeModel x)
  have hLe : ∀ Z : ThreeSpace, mfderiv ThreeModel ThreeModel (W₀.f ⟨last, W₀.le, le_rfl⟩) x
      (L Z) = Z := fun Z => e.apply_symm_apply Z
  have hLinj : Function.Injective L := e.symm.injective
  have hLZ₀ : L Z₀.1 = Zx₀ := by
    have h : e Zx₀ = Z₀.1 := hZx₀
    have h2 : e.symm (e Zx₀) = Zx₀ := e.symm_apply_apply Zx₀
    rw [h] at h2
    exact h2
  set V : Set ThreeSpace := L ⁻¹' V' ∩ H.historyLExpOpenDomain hle T w p with hVdef
  have hV : IsOpen V := (hV'.preimage L.continuous).inter (isOpen_historyLExpOpenDomain hw)
  have hZ₀V : Z₀.1 ∈ V := ⟨by change L Z₀.1 ∈ V'; rw [hLZ₀]; exact hZV', hZo⟩
  have hVdom : ∀ Z ∈ V, (Z : TangentSpace ThreeModel p) ∈ H.historyLExpDomain hle T w p :=
    fun Z hZ => historyLExpOpenDomain_subset_historyLExpDomain hZ.2
  let β₀ : ThreeSpace × ℝ → W₀.X := fun q => fam (L q.1, q.2)
  have hβ₀ : ContMDiffOn (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ThreeModel ∞ β₀ (V ×ˢ K) := by
    have hmap : ContMDiff (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ThreeSpace × ℝ => (L q.1, q.2)) :=
      (L.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hfam.comp hmap.contMDiffOn fun q hq => ⟨hq.1.1, hq.2⟩
  have hcurveZ : ∀ Z ∈ V, IsLRegularizedCurveOn W₀.S T (fun s => β₀ (Z, s)) K x (L Z) :=
    fun Z hZ => hfamc (L Z) hZ.1
  have hlreg : ∀ Z ∈ V, ∀ s ∈ K, s ∈ lRegularizedDomain W₀.S T x (L Z) ∧
      β₀ (Z, s) = lRegularizedCurve W₀.S T x (L Z) s := fun Z hZ s hs =>
    ⟨⟨fun r => β₀ (Z, r), K, hK, hKc, h0K, hs, hcurveZ Z hZ⟩,
      (lRegularizedCurve_eqOn W₀.S W₀.solution T hK hKc h0K (hcurveZ Z hZ) hs).symm⟩
  refine ⟨lo₀, hlo₀, W₀, x, L, V, K, β₀, c₁, ha₀, hLinj, hc₁.1, hc₁m, hc₁b, hc₁w, hV, hZ₀V, hK,
    hIcc, hβ₀, fun Z hZ => (hcurveZ Z hZ).2.2, hlreg, hVdom, fun Z hZ j hj r hr ht => ?_⟩
  have hk₀j : k₀ ≤ j.val := by
    by_contra h
    have h1 := stageEndTime_le_time_of_lt (not_le.1 h)
    have h2 : r ^ 2 ≤ c₁ ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    linarith [ht.2, hkc.1]
  let B : (j : H.StageInterval k₀ last) → ℝ → (H.stage j.val).Carrier :=
    fun j r => W₀.f ⟨j.val, hlo₀k₀.trans j.property.1, j.property.2⟩ (β₀ (Z, r))
  have hsub : ∀ s ∈ Icc (0 : ℝ) c₁, s ∈ K := fun s hs => hIcc ⟨hs.1, hs.2.trans hc₁b.le⟩
  let W' := W₀.restrict hlo₀k₀ le_rfl hk₀l (by rw [ha₀]) hc₁.1 hc₁b.le (by simpa using hT0) hk₀d
  have hW'a : W'.a = 0 := rfl
  have hB : H.IsHistoryLGeodesicOn hk₀l T c₁ B := by
    refine ⟨hk₀d, fun i hf hl => W₀.crossing i (hlo₀k₀.trans hf) hl _, fun s hs => ?_, ?_⟩
    · refine ⟨k₀, last, le_rfl, le_rfl, W', hs, le_rfl, fun r => β₀ (Z, r),
        fun r hr => (hcurveZ Z hZ).2.2 r (hsub r ⟨hr.1.le, hr.2.le⟩), fun j r hr => rfl⟩
    · exact ((W₀.localDiffeomorph _).contMDiff.continuous.continuousAt.comp
        ((hcurveZ Z hZ).2.2 c₁ (hsub c₁ ⟨hc₁.1.le, le_rfl⟩)).2.1.continuousAt).continuousWithinAt
  have hB₀ : H.HasHistoryLInitialVector T B p Z := by
    refine ⟨k₀, le_rfl, W', x, L Z, hW'a, hx, hLe Z, ?_, fun j r hr => ?_⟩
    · exact (hlreg Z hZ c₁ (hsub c₁ ⟨hc₁.1.le, le_rfl⟩)).1
    · have hr' : r ∈ Icc (0 : ℝ) c₁ := W'.piece_subset j hr
      change W₀.f _ (lRegularizedCurve W₀.S T x (L Z) r) = W₀.f _ (β₀ (Z, r))
      rw [(hlreg Z hZ r (hsub r hr')).2]
  have hA := (isHistoryLGeodesicOn_historyLCurve ⟨Z, hVdom Z hZ⟩).truncate hfk₀ hk₀l hc₁.1
    hc₁w.le hk₀d
  have hA₀ := (hasHistoryLInitialVector_historyLCurve ⟨Z, hVdom Z hZ⟩).truncate hc₁.1 hfk₀ hk₀d
  have heq := IsHistoryLGeodesicOn.eqOn_of_hasHistoryLInitialVector hc₁.1 hA hB hA₀ hB₀
    ⟨j.val, hk₀j, j.property.2⟩ (mem_regularizedStage_Icc le_rfl hr ht)
  exact heq

variable (hle) in
def FamilyPiece {fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst) (T w v : ℝ)
    (p : (H.stage last).Carrier) (Z₀ : H.historyLExpDomain hle T w p) (x y : ℝ) : Prop :=
  ∃ (lo hi : Fin (H.eventCount + 1)) (hlo : fst ≤ lo) (hhi : hi ≤ last) (W : H.LWindow lo hi T)
    (γ : ℝ → W.X) (V : Set ThreeSpace) (K : Set ℝ) (β : ThreeSpace × ℝ → W.X),
    ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ ∧
    (∃ a b, a < x ∧ y < b ∧ IsLRegularizedGeodesicOn W.S T γ (Ioo a b)) ∧
    Icc x y ⊆ Icc W.a W.b ∧ (0 < x → W.a < x) ∧ (y < v → y < W.b) ∧
    (∀ j : H.StageInterval lo hi, EqOn (W.f j ∘ γ)
      (H.historyLCurve hle T w p Z₀
        ⟨j.val, (hfst.trans hlo).trans j.property.1, j.property.2.trans hhi⟩)
      (Icc (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val))) ∧
    (∀ j, T - y ^ 2 ∈ H.stageDomain j → lo ≤ j) ∧ (∀ j, T - x ^ 2 ∈ H.stageDomain j → j ≤ hi) ∧
    IsOpen V ∧ Z₀.1 ∈ V ∧ IsOpen K ∧ Icc x y ⊆ K ∧ K ∩ Ioi 0 ⊆ Ioo W.a W.b ∧
    ContMDiffOn (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ThreeModel ∞ β (V ×ˢ K) ∧
    (∀ Z ∈ V, IsLRegularizedGeodesicOn W.S T (fun r => β (Z, r)) K) ∧
    (∀ s ∈ K, β (Z₀.1, s) = γ s) ∧
    (∃ hVdom : (∀ Z ∈ V, (Z : TangentSpace ThreeModel p) ∈ H.historyLExpDomain hle T w p),
      ∀ Z (hZ : Z ∈ V) (j : H.StageInterval lo hi),
        ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val),
          H.historyLCurve hle T w p ⟨Z, hVdom Z hZ⟩
            ⟨j.val, (hfst.trans hlo).trans j.property.1, j.property.2.trans hhi⟩ r =
            W.f j (β (Z, r))) ∧
    (x = 0 → ∃ (xb : W.X) (L : ThreeSpace →L[ℝ] ThreeSpace), Function.Injective L ∧
      ∀ Z ∈ V, ∀ s ∈ K, s ∈ lRegularizedDomain W.S T xb (L Z) ∧
        β (Z, s) = lRegularizedCurve W.S T xb (L Z) s)

theorem familyPiece_of_window {fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst)
    (Z₀ : H.historyLExpDomain hle T w p) {v : ℝ} (hv : 0 < v) (hvw : v < w)
    (hvf : H.time fst < T - v ^ 2) (hT : T ∈ H.stageDomain last)
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last) (W : H.LWindow lo hi T)
    {V : Set ThreeSpace} {K : Set ℝ} {β : ThreeSpace × ℝ → W.X} (hV : IsOpen V)
    (hZ₀V : Z₀.1 ∈ V)
    (hVdom : ∀ Z ∈ V, (Z : TangentSpace ThreeModel p) ∈ H.historyLExpDomain hle T w p)
    (hK : IsOpen K) (hKW : K ⊆ Ioo W.a W.b)
    (hβ : ContMDiffOn (𝓘(ℝ, ThreeSpace).prod 𝓘(ℝ, ℝ)) ThreeModel ∞ β (V ×ˢ K))
    (hgeo : ∀ Z ∈ V, IsLRegularizedGeodesicOn W.S T (fun r => β (Z, r)) K)
    (hrep : ∀ Z (hZ : Z ∈ V) (j : H.StageInterval lo hi),
      ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val) (H.regularizedStageEnd T W.b j.val),
        H.historyLCurve hle T w p ⟨Z, hVdom Z hZ⟩
          ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r = W.f j (β (Z, r)))
    {x y : ℝ} (hxy : x < y) (hx0 : 0 < x) (hsub : Icc x y ⊆ K) (hyv : y ≤ v) :
    FamilyPiece hle hfst T w v p Z₀ x y := by
  obtain ⟨-, δ, hδ, -, -, -, hIoo⟩ := exists_bump_eq_one hK hxy.le hsub
  set ε := min δ x with hε
  have hε0 : 0 < ε := lt_min hδ hx0
  set e := min (min δ (w - v)) (min v ((T - v ^ 2 - H.time fst) / (4 * v))) / 2 with he
  have he0 : 0 < e := by
    have : 0 < (T - v ^ 2 - H.time fst) / (4 * v) := div_pos (by linarith) (by positivity)
    have h1 : 0 < min δ (w - v) := lt_min hδ (by linarith)
    have h2 : 0 < min v ((T - v ^ 2 - H.time fst) / (4 * v)) := lt_min hv this
    positivity
  have heδ : e < δ := by
    have := min_le_left (min δ (w - v)) (min v ((T - v ^ 2 - H.time fst) / (4 * v)))
    have := min_le_left δ (w - v)
    linarith
  have he2 : e ≤ δ / 2 := by
    have := min_le_left (min δ (w - v)) (min v ((T - v ^ 2 - H.time fst) / (4 * v)))
    have := min_le_left δ (w - v)
    linarith
  have hew : e < w - v := by
    have := min_le_left (min δ (w - v)) (min v ((T - v ^ 2 - H.time fst) / (4 * v)))
    have := min_le_right δ (w - v)
    linarith
  have hest : e ≤ min v ((T - v ^ 2 - H.time fst) / (4 * v)) := by
    have := min_le_right (min δ (w - v)) (min v ((T - v ^ 2 - H.time fst) / (4 * v)))
    have : 0 ≤ min v ((T - v ^ 2 - H.time fst) / (4 * v)) := (lt_min hv (div_pos (by linarith)
      (by positivity))).le
    linarith
  set a' := x - ε / 2 with ha'
  set b' := y + e with hb'
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεx : ε ≤ x := min_le_right _ _
  have ha'K : a' ∈ K := hIoo ⟨by linarith, by linarith⟩
  have hb'K : b' ∈ K := hIoo ⟨by linarith, by linarith⟩
  have ha'0 : 0 < a' := by linarith
  have hWa : W.a < a' := (hKW ha'K).1
  have hWb : b' < W.b := (hKW hb'K).2
  have hab' : a' < b' := by linarith
  have hTh : T ≤ H.horizon := (H.le_stageEndTime_of_mem_stageDomain hT).trans
    (H.stageEndTime_le_horizon last)
  obtain ⟨lo', hlo'm, hfst'⟩ := exists_stage_of_le (b := b') hT hvf (by linarith) (by linarith) hv
  have hmem : T - a' ^ 2 ∈ Icc (0 : ℝ) H.horizon := by
    have hvT : 0 ≤ T - v ^ 2 := (H.time_nonneg fst).trans hvf.le
    have : a' ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ ha'0.le (by linarith) 2
    constructor <;> nlinarith
  have hhi'm := H.activeStage_mem ⟨_, hmem⟩
  have hW0 := W.nonneg
  have h1 : lo ≤ lo' := LWindowChain.le_of_mem_stageDomain' W.lower hlo'm (by nlinarith)
  have h2 : H.activeStage ⟨_, hmem⟩ ≤ hi :=
    LWindowChain.le_of_mem_stageDomain' hhi'm W.upper (by nlinarith)
  have h3 : lo' ≤ H.activeStage ⟨_, hmem⟩ :=
    LWindowChain.le_of_mem_stageDomain' hlo'm hhi'm (by nlinarith)
  let W' := W.restrict h1 h2 h3 hWa.le hab' hWb.le hhi'm hlo'm
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  have hsubK : Ioo (a' - r) (b' + r) ⊆ K := fun s hs => hIoo ⟨by linarith [hs.1], by
    linarith [hs.2]⟩
  have hβZ : ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel ∞ (fun s => β (Z₀.1, s)) K :=
    hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun s hs => ⟨hZ₀V, hs⟩
  obtain ⟨γ, hγ, hγeq⟩ := LWindowChain.exists_contMDiff_eqOn hab'.le hr0 (hβZ.mono hsubK)
  have hcont : ∀ s ∈ K, ContinuousAt (fun s => β (Z₀.1, s)) s := fun s hs =>
    (hβZ s hs).continuousWithinAt.continuousAt (hK.mem_nhds hs)
  refine ⟨lo', H.activeStage ⟨_, hmem⟩, hfst', h2.trans hhi, W', γ, V, K ∩ Ioo a' b', β, hγ,
    ⟨a' - r / 2, b' + r / 2, by linarith, by linarith, ?_⟩,
    Icc_subset_Icc (by change a' ≤ x; linarith) (by change y ≤ b'; linarith),
    fun _ => by change a' < x; linarith, fun _ => by change y < b'; linarith, ?_, ?_, ?_, hV,
    hZ₀V, hK.inter isOpen_Ioo, fun s hs => ⟨hsub hs, by linarith [hs.1], by linarith [hs.2]⟩,
    fun s hs => hs.1.2, hβ.mono (prod_mono subset_rfl inter_subset_left),
    fun Z hZ s hs => hgeo Z hZ s hs.1, fun s hs => (hγeq ⟨by linarith [hs.2.1],
      by linarith [hs.2.2]⟩).symm, ⟨hVdom, fun Z hZ j s hs => ?_⟩, fun h => absurd h hx0.ne'⟩
  · have hg : IsLRegularizedGeodesicOn W.S T (fun s => β (Z₀.1, s))
        (Ioo (a' - r / 2) (b' + r / 2)) := fun s hs =>
      hgeo Z₀.1 hZ₀V s (hsubK ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact hg.congr_of_eventuallyEq fun s hs =>
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => hγeq ht
  · intro j t ht
    have htab : t ∈ Icc a' b' := W'.piece_subset j ht
    have htK : t ∈ K := hIoo ⟨by linarith [htab.1], by linarith [htab.2]⟩
    have hγt : γ t = β (Z₀.1, t) := hγeq ⟨by linarith [htab.1], by linarith [htab.2]⟩
    change W.f ⟨j.val, h1.trans j.property.1, j.property.2.trans h2⟩ (γ t) = _
    rw [hγt]
    refine (historyLCurve_eq_of_family Z₀ hlo hhi W hK hcont (hrep Z₀.1 hZ₀V)
      ⟨j.val, h1.trans j.property.1, j.property.2.trans h2⟩ htK (hKW htK) (by linarith [htab.2])
      ⟨(regularizedStageStart_le_of_le W.nonneg hWa.le j.val).trans ht.1,
        ht.2.trans (regularizedStageEnd_le_of_le (by linarith) hWb.le j.val)⟩).symm
  · intro j hj
    exact LWindowChain.le_of_mem_stageDomain' hlo'm hj (by nlinarith)
  · intro j hj
    exact LWindowChain.le_of_mem_stageDomain' hj hhi'm (by nlinarith)
  · exact hrep Z hZ ⟨j.val, h1.trans j.property.1, j.property.2.trans h2⟩ s ⟨hs.1.1,
      (regularizedStageStart_le_of_le W.nonneg hWa.le j.val).trans_lt hs.2.1,
      hs.2.2.trans_le (regularizedStageEnd_le_of_le (by linarith) hWb.le j.val)⟩

theorem exists_base_cover {fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p) {v : ℝ} (hv : 0 < v)
    (hvf : H.time fst < T - v ^ 2) (hT : T ∈ H.stageDomain last) :
    ∃ O : Set ℝ, IsOpen O ∧ (0 : ℝ) ∈ O ∧ ∀ x y, x < y → Icc x y ⊆ O → Icc x y ⊆ Icc 0 v →
      FamilyPiece hle hfst T w v p Z₀ x y := by
  obtain ⟨lo₀, hlo₀, W₀, xb, L, V, K, β₀, c₁, ha₀, hL, hc₁, hc₁v, hc₁b, -, hV, hZ₀V, hK, hIccK,
    hβ₀, hgeo, hlreg, hVdom, hrep⟩ := exists_base_family hw Z₀ hZo hv
  have hb₀ : 0 < W₀.b := ha₀ ▸ W₀.lt
  refine ⟨K ∩ Iio c₁, hK.inter isOpen_Iio, ⟨hIccK ⟨le_rfl, hb₀.le⟩, hc₁⟩,
    fun x y hxy hO hI => ?_⟩
  have hx0 : 0 ≤ x := (hI (left_mem_Icc.2 hxy.le)).1
  have hyv : y ≤ v := (hI (right_mem_Icc.2 hxy.le)).2
  have hyc : y < c₁ := (hO (right_mem_Icc.2 hxy.le)).2
  set e := min (c₁ - y) (min v ((T - v ^ 2 - H.time fst) / (4 * v))) / 2 with he
  have hst0 : 0 < min v ((T - v ^ 2 - H.time fst) / (4 * v)) :=
    lt_min hv (div_pos (by linarith) (by positivity))
  have he0 : 0 < e := by
    have : 0 < min (c₁ - y) (min v ((T - v ^ 2 - H.time fst) / (4 * v))) :=
      lt_min (by linarith) hst0
    positivity
  have hec : e < c₁ - y := by
    have := min_le_left (c₁ - y) (min v ((T - v ^ 2 - H.time fst) / (4 * v)))
    linarith
  have hest : e ≤ min v ((T - v ^ 2 - H.time fst) / (4 * v)) := by
    have := min_le_right (c₁ - y) (min v ((T - v ^ 2 - H.time fst) / (4 * v)))
    linarith
  set b' := y + e with hb'
  have hb'0 : 0 < b' := by linarith
  have hb'c : b' < c₁ := by linarith
  obtain ⟨lo', hlo'm, hfst'⟩ := exists_stage_of_le (b := b') hT hvf hb'0.le (by linarith) hv
  have h1 : lo₀ ≤ lo' := LWindowChain.le_of_mem_stageDomain' W₀.lower hlo'm (by nlinarith)
  have h3 : lo' ≤ last := LWindowChain.le_of_mem_stageDomain' hlo'm hT (by nlinarith)
  let W' := W₀.restrict h1 le_rfl h3 ha₀.le hb'0 (hb'c.trans hc₁b).le (by simpa using hT) hlo'm
  obtain ⟨-, δ, hδ, -, -, -, hIoo⟩ := exists_bump_eq_one hK hb'0.le
    (fun s hs => hIccK ⟨hs.1, hs.2.trans (hb'c.trans hc₁b).le⟩)
  have hβZ : ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel ∞ (fun s => β₀ (Z₀.1, s)) K :=
    hβ₀.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun s hs => ⟨hZ₀V, hs⟩
  obtain ⟨γ, hγ, hγeq⟩ := LWindowChain.exists_contMDiff_eqOn hb'0.le hδ (hβZ.mono hIoo)
  have hsub' : Icc (0 : ℝ) b' ⊆ Icc 0 c₁ := Icc_subset_Icc le_rfl hb'c.le
  refine ⟨lo', last, hfst', le_rfl, W', γ, V, K ∩ Ioo (0 - δ / 2) b', β₀, hγ,
    ⟨0 - δ / 2, b' + δ / 2, by linarith, by linarith, ?_⟩,
    Icc_subset_Icc (by change 0 ≤ x; linarith) (by change y ≤ b'; linarith),
    fun h => by change 0 < x; exact h, fun _ => by change y < b'; linarith, ?_,
    fun j hj => LWindowChain.le_of_mem_stageDomain' hlo'm hj (by nlinarith),
    fun j hj => LWindowChain.le_of_mem_stageDomain' hj hT (by nlinarith), hV, hZ₀V,
    hK.inter isOpen_Ioo,
    fun s hs => ⟨hIccK ⟨hx0.trans hs.1, hs.2.trans (by linarith [hb'c, hc₁b])⟩,
      by linarith [hs.1], by linarith [hs.2]⟩,
    fun s hs => ⟨hs.2, hs.1.2.2⟩, hβ₀.mono (prod_mono subset_rfl inter_subset_left),
    fun Z hZ s hs => hgeo Z hZ s hs.1,
    fun s hs => (hγeq ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩).symm, ⟨hVdom, ?_⟩,
    fun _ => ⟨xb, L, hL, fun Z hZ s hs => hlreg Z hZ s hs.1⟩⟩
  · have hg : IsLRegularizedGeodesicOn W₀.S T (fun s => β₀ (Z₀.1, s))
        (Ioo (0 - δ / 2) (b' + δ / 2)) := fun s hs =>
      hgeo Z₀.1 hZ₀V s (hIoo ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact hg.congr_of_eventuallyEq fun s hs =>
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => hγeq ht
  · intro j t ht
    have htab : t ∈ Icc (0 : ℝ) b' := W'.piece_subset j ht
    have hγt : γ t = β₀ (Z₀.1, t) := hγeq ⟨by linarith [htab.1], by linarith [htab.2]⟩
    change W₀.f ⟨j.val, h1.trans j.property.1, j.property.2⟩ (γ t) = _
    rw [hγt]
    exact (hrep Z₀.1 hZ₀V ⟨j.val, hlo₀.trans (h1.trans j.property.1), j.property.2⟩
      (h1.trans j.property.1) t (hsub' htab) (W'.mem_Icc_of_mem_piece j ht)).symm
  · intro Z hZ j t ht
    have ht' := H.mapsTo_regularizedStage_Ioo T 0 b' j.val ht.2
    have htab : t ∈ Icc (0 : ℝ) b' := W'.piece_subset j (Ioo_subset_Icc_self ht.2)
    exact hrep Z hZ ⟨j.val, hlo₀.trans (h1.trans j.property.1), j.property.2⟩
      (h1.trans j.property.1) t (hsub' htab)
      ⟨H.time_le_of_mem_stageDomain ht', H.le_stageEndTime_of_mem_stageDomain ht'⟩

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/LocalFamilies.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/Existence.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

open private exists_stage_of_le LWindowChain.exists_contMDiff_eqOn
  LWindowChain.exists_partition_of_cover LWindowChain.le_of_mem_stageDomain'
  LWindowChain.mem_regularizedStage_Ioo' mem_Ioo_of_mem_stageDomain from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.WindowChain

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w : ℝ} {p : (H.stage last).Carrier}

theorem exists_lFamilyChain (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p) (hT : T ∈ H.stageDomain last) {v : ℝ}
    (hv : 0 < v) (hvw : v < w) {fst : Fin (H.eventCount + 1)} (hfst : first ≤ fst)
    (hvf : T - v ^ 2 ∈ Ioo (H.time fst) (H.stageEndTime fst)) {w' : ℝ} (hw' : 0 < w')
    (hw'v : w' < v) (hw'F : T - w' ^ 2 ∉ range H.time) :
    ∃ ch : H.LFamilyChain hle hfst T w v p Z₀, ∃ m, 0 < m ∧ m < ch.n ∧ ch.c m = w' := by
  classical
  have hcov : ∀ s ∈ Icc 0 v, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ ∀ x y, x < y → Icc x y ⊆ U →
      Icc x y ⊆ Icc 0 v → FamilyPiece hle hfst T w v p Z₀ x y := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hs0 | hs0
    · subst hs0
      exact exists_base_cover hfst hw Z₀ hZo hv hvf.1 hT
    · obtain ⟨V, hV, hZ₀V, -, hVdom, lo, hi, hlo, hhi, W, K, hK, hsK, hKW, β, hβ, hgeo, hrep⟩ :=
        exists_contMDiffOn_window_family_historyLCurve hw hZo ⟨hs0, hs.2.trans_lt hvw⟩
      refine ⟨K, hK, hsK, fun x y hxy hU hI => ?_⟩
      have hx0 : 0 < x := W.nonneg.trans_lt (hKW (hU (left_mem_Icc.2 hxy.le))).1
      exact familyPiece_of_window hfst Z₀ hv hvw hvf.1 hT hlo hhi W hV hZ₀V hVdom hK hKW hβ hgeo
        hrep hxy hx0 hU (hI (right_mem_Icc.2 hxy.le)).2
  let O : ℝ → Set ℝ := fun s => if hs : s ∈ Icc 0 v then Classical.choose (hcov s hs) else univ
  have hO : ∀ s ∈ Icc 0 v, IsOpen (O s) ∧ s ∈ O s := fun s hs => by
    simp only [O, dite_eq_left hs]
    exact ⟨(Classical.choose_spec (hcov s hs)).1, (Classical.choose_spec (hcov s hs)).2.1⟩
  have hOP : ∀ s ∈ Icc 0 v, ∀ x y, x < y → Icc x y ⊆ O s → Icc x y ⊆ Icc 0 v →
      FamilyPiece hle hfst T w v p Z₀ x y := fun s hs => by
    simp only [O, dite_eq_left hs]
    exact (Classical.choose_spec (hcov s hs)).2.2
  have hwF' : w' ∉ range (fun i => Real.sqrt (T - H.time i)) := by
    rintro ⟨i, hi⟩
    replace hi : Real.sqrt (T - H.time i) = w' := hi
    apply hw'F
    refine ⟨i, ?_⟩
    have hpos : 0 ≤ T - H.time i := by
      by_contra h
      rw [Real.sqrt_eq_zero'.2 (not_le.1 h).le] at hi
      linarith
    rw [← hi, Real.sq_sqrt hpos]
    ring
  obtain ⟨n, c, hc0, hcn, hlt, hcF, ⟨m, hm0, hmn, hcm⟩, hcI, hcO⟩ :=
    LWindowChain.exists_partition_of_cover hw' hw'v (Set.finite_range _) hwF' O hO
  have hpd : ∀ k, FamilyPiece hle hfst T w v p Z₀ (c (min k (n - 1))) (c (min k (n - 1) + 1)) := by
    intro k
    have hk : min k (n - 1) < n := (min_le_right _ _).trans_lt (by omega)
    obtain ⟨s, hs, hsub⟩ := hcO _ hk
    exact hOP s hs _ _ (hlt _ hk) hsub (Icc_subset_Icc (hcI _ hk.le).1 (hcI _ hk).2)
  choose lo hi hlo hhi W γ V K β hγ hgeo' hpiece hxa hyb heq hstlo hsthi hVo hZV hKo hpK hKW hβ
    hfam hcurve hVR hbase using hpd
  choose hVdom hrep using hVR
  have hmin : ∀ k < n, min k (n - 1) = k := fun k hk => min_eq_left (by omega)
  have hTh : T ≤ H.horizon := (H.le_stageEndTime_of_mem_stageDomain hT).trans
    (H.stageEndTime_le_horizon last)
  have hvT : 0 ≤ T - v ^ 2 := (H.time_nonneg fst).trans hvf.1.le
  have hmemI : ∀ j ≤ n, T - c j ^ 2 ∈ Icc (0 : ℝ) H.horizon := fun j hj => by
    have h := hcI j hj
    constructor <;> nlinarith [h.1, h.2]
  let stg : ℕ → Fin (H.eventCount + 1) := fun j =>
    if j = 0 then last else if j = n then fst else
      if h : T - c j ^ 2 ∈ Icc (0 : ℝ) H.horizon then H.activeStage ⟨_, h⟩ else last
  have hstg : ∀ j (hj : 0 < j) (hjn : j < n), stg j = H.activeStage ⟨_, hmemI j hjn.le⟩ := by
    intro j hj hjn
    simp only [stg, ite_eq_right hj.ne', ite_eq_right hjn.ne, dite_eq_left (hmemI j hjn.le)]
  have hstgmem : ∀ j ≤ n, T - c j ^ 2 ∈ H.stageDomain (stg j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp only [stg, ite_eq_left rfl, hc0]
      simpa using hT
    rcases eq_or_lt_of_le hj with rfl | hjn
    · simp only [stg, ite_eq_right hpos.ne', hcn]
      exact H.mem_stageDomain_of_mem_Ioo hvf
    · rw [hstg j hpos hjn]
      exact H.activeStage_mem _
  refine ⟨
    { n := n, c := c, c_zero := hc0, c_n := hcn, lt := hlt, lo := lo, hi := hi
      first_le := hlo, le_last := hhi, W := W, γ := γ, geodesic := ?_, piece := ?_
      eqOn := ?_, contMDiff := hγ, stage := stg, stage_zero := (by simp [stg])
      stage_n := ?_, mem_stageDomain := hstgmem, lo_le_stage := ?_, stage_le_hi := ?_
      node := ?_, V := V, K := K, β := β, isOpen_V := hVo, mem_V := hZV, V_sub := hVdom
      isOpen_K := hKo, piece_K := ?_, K_W := hKW, smooth := hβ, family := hfam, curve := hcurve
      rep := hrep, base := ?_ },
    m, hm0, hmn, hcm⟩
  · intro k hk
    have h := hgeo' k
    rw [hmin k hk] at h
    exact h
  · intro k hk
    have h := hpiece k
    rw [hmin k hk] at h
    exact h
  · intro k _ j
    exact heq k j
  · show stg n = fst
    simp [stg, show n ≠ 0 by omega]
  · intro k hk
    have h := hstlo k
    rw [hmin k hk] at h
    exact h _ (hstgmem (k + 1) hk)
  · intro k hk
    have h := hsthi k
    rw [hmin k hk] at h
    exact h _ (hstgmem k hk.le)
  · intro k hk
    have hk' : k < n := by omega
    have hmono : ∀ i j, i < j → j ≤ n → c i < c j := by
      intro i j hij hjn
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
        · exact (ih h (by omega)).trans (hlt j (by omega))
        · exact hlt i (by omega)
    have hpos : 0 < c (k + 1) := hc0 ▸ hmono 0 (k + 1) (by omega) hk.le
    have hcv : c (k + 1) < v := hcn ▸ hmono (k + 1) n hk le_rfl
    have hT' : T - c (k + 1) ^ 2 < H.horizon := by nlinarith
    have hne : T - c (k + 1) ^ 2 ∉ range H.time := by
      rintro ⟨i, hi⟩
      apply hcF (k + 1) (by omega) hk
      refine ⟨i, ?_⟩
      change Real.sqrt (T - H.time i) = c (k + 1)
      rw [hi, show T - (T - c (k + 1) ^ 2) = c (k + 1) ^ 2 by ring, Real.sqrt_sq hpos.le]
    have hIoo := mem_Ioo_of_mem_stageDomain (hstgmem (k + 1) hk.le) hne hT'
    have p₁ := hpiece k
    have p₂ := hpiece (k + 1)
    have y₁ := hyb k
    have x₂ := hxa (k + 1)
    rw [hmin k hk'] at p₁ y₁
    rw [hmin (k + 1) hk] at p₂ x₂
    refine ⟨LWindowChain.mem_regularizedStage_Ioo' (W k).nonneg ⟨?_, y₁ hcv⟩ hIoo,
      LWindowChain.mem_regularizedStage_Ioo' (W (k + 1)).nonneg ⟨x₂ hpos, ?_⟩ hIoo⟩
    · exact (p₁ (left_mem_Icc.2 (hlt k hk').le)).1.trans_lt (hlt k hk')
    · exact (hlt (k + 1) hk).trans_le (p₂ (right_mem_Icc.2 (hlt (k + 1) hk).le)).2
  · intro k hk
    have h := hpK k
    rw [hmin k hk] at h
    exact h
  · have h0 : min 0 (n - 1) = 0 := Nat.zero_min _
    have h := hbase 0
    rw [h0] at h
    exact h hc0


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/LinearIndependence.lean ======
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

theorem mfderiv_sum_smul {X N : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
    [TopologicalSpace N] [ChartedSpace ThreeSpace N] (f : X → N) (x : X) {ι : Type*}
    (t : Finset ι) (a : ι → ℝ) (v : ι → ThreeSpace) :
    (mfderiv ThreeModel ThreeModel f x (∑ i ∈ t, a i • v i) : ThreeSpace) =
      ∑ i ∈ t, a i • (mfderiv ThreeModel ThreeModel f x (v i) : ThreeSpace) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (mfderiv ThreeModel ThreeModel f x).map_zero
  | insert i t hi ih =>
    have hs : (∑ j ∈ insert i t, a j • v j : ThreeSpace) = a i • v i + ∑ j ∈ t, a j • v j :=
      Finset.sum_insert hi
    rw [Finset.sum_insert hi, ← ih]
    exact (congrArg (fun y : ThreeSpace => (mfderiv ThreeModel ThreeModel f x y : ThreeSpace))
      hs).trans (((mfderiv ThreeModel ThreeModel f x).map_add _ _).trans
      (congrArg (· + _) ((mfderiv ThreeModel ThreeModel f x).map_smul _ _)))

variable {H : ObservedHistory.{u}} {first last fst : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {hfst : first ≤ fst} {T w v : ℝ} {p : (H.stage last).Carrier}
  {Z₀ : H.historyLExpDomain hle T w p}

namespace LFamilyChain

variable (ch : H.LFamilyChain hle hfst T w v p Z₀)

private def jacobiFieldOf (B : ThreeSpace) : ch.toLWindowChain.Field :=
  fun k s => ch.bump k s • ch.familyDeriv k B s

private theorem isLRegularizedJacobi_jacobiFieldOf (B : ThreeSpace) {k : ℕ} (hk : k < ch.n) :
    ∃ a b, a < ch.c k ∧ ch.c (k + 1) < b ∧
      IsLRegularizedJacobi (ch.W k).S T (ch.γ k) (ch.jacobiFieldOf B k) (Ioo a b) := by
  obtain ⟨δ, hδ, -, hone, -, hsub⟩ := ch.bump_spec hk
  refine ⟨ch.c k - δ, ch.c (k + 1) + δ, by linarith, by linarith, fun s hs => ?_⟩
  have hJ := isLRegularizedJacobi_mfderiv_of_contMDiffOn (ch.W k).S T (ch.isOpen_V k)
    (ch.isOpen_K k) (ch.smooth k) (ch.family k) (ch.mem_V k) B s (hsub hs)
  refine HasLRegularizedJacobiAt.congr_of_eqOn _ _ _ _ s _ isOpen_Ioo hs
    (fun r hr => ch.curve k r (hsub hr)) (fun r hr => ?_) hJ
  change _ = ch.bump k r • ch.familyDeriv k B r
  rw [hone r hr, one_smul]
  rfl

private theorem familyDeriv_add (k : ℕ) (B₁ B₂ : ThreeSpace) (s : ℝ) :
    ch.familyDeriv k (B₁ + B₂) s = ch.familyDeriv k B₁ s + ch.familyDeriv k B₂ s :=
  (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, s))
    (show ThreeSpace from Z₀.1)).map_add B₁ B₂

private theorem familyDeriv_smul (k : ℕ) (c : ℝ) (B : ThreeSpace) (s : ℝ) :
    ch.familyDeriv k (c • B) s = c • ch.familyDeriv k B s :=
  (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, s))
    (show ThreeSpace from Z₀.1)).map_smul c B

private theorem familyDeriv_zero (k : ℕ) (s : ℝ) : ch.familyDeriv k 0 s = 0 :=
  (mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, s))
    (show ThreeSpace from Z₀.1)).map_zero

private theorem familyDeriv_sum {ι : Type*} (t : Finset ι) (k : ℕ) (B : ι → ThreeSpace) (s : ℝ) :
    ch.familyDeriv k (∑ i ∈ t, B i) s = ∑ i ∈ t, ch.familyDeriv k (B i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ch.familyDeriv_zero k s
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, familyDeriv_add, ih]

private theorem jacobiFieldOf_sum (a : Fin (Module.finrank ℝ ThreeSpace) → ℝ) :
    ch.jacobiFieldOf (∑ i, a i • chartModelBasis ThreeSpace i) =
      ∑ i, a i • ch.jacobiField i := by
  funext k s
  rw [Finset.sum_apply, Finset.sum_apply]
  change ch.bump k s • ch.familyDeriv k (∑ i, a i • chartModelBasis ThreeSpace i) s =
    ∑ i, a i • (ch.bump k s • ch.familyDeriv k (chartModelBasis ThreeSpace i) s)
  rw [familyDeriv_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [familyDeriv_smul, smul_comm]

private theorem contMDiff_jacobiFieldOf (B : ThreeSpace) {k : ℕ} (hk : k < ch.n) :
    ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞ (fun t => (TotalSpace.mk' ThreeSpace (ch.γ k t)
      (ch.jacobiFieldOf B k t) : TangentBundle ThreeModel (ch.W k).X)) := by
  obtain ⟨δ, -, hρ, -, hzero, -⟩ := ch.bump_spec hk
  intro t
  by_cases ht : t ∈ ch.K k
  · exact contMDiffAt_totalSpace_smul (V := fun t => (ch.familyDeriv k B t :
      TangentSpace ThreeModel (ch.γ k t))) hρ.contMDiff.contMDiffAt
      (ch.contMDiffAt_familyDeriv _ ht)
  · refine (contMDiffAt_totalSpace_zero (ch.contMDiff k).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hzero t ht] with r hr
    simp only [jacobiFieldOf, hr, zero_smul]
    rfl

private theorem jacobiFieldOf_zero_piece_false (hn : 0 < ch.n) {B : ThreeSpace} (hB : B ≠ 0)
    (hzero : ∀ s ∈ Icc (ch.c 0) (ch.c 1), ch.jacobiFieldOf B 0 s = 0) : False := by
  have : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨xb, L, hL, hbase⟩ := ch.base
  obtain ⟨δ, hδ, -, hone, -, hsubK⟩ := ch.bump_spec hn
  have hc1 : 0 < ch.c 1 := by
    have := ch.lt 0 hn
    rwa [ch.c_zero] at this
  set z₀ : ThreeSpace := Z₀.1 with hz₀
  have hU : ∀ s ∈ Ioo (0 : ℝ) (ch.c 1), s ∈ ch.K 0 ∧ ch.bump 0 s = 1 := fun s hs =>
    ⟨hsubK ⟨by rw [ch.c_zero]; linarith [hs.1], by linarith [hs.2]⟩,
      hone s ⟨by rw [ch.c_zero]; linarith [hs.1], by linarith [hs.2]⟩⟩
  have hJF : ∀ s ∈ ch.K 0, (ch.familyDeriv 0 B s : ThreeSpace) =
      lRegularizedJacobiField (ch.W 0).S T xb (L z₀) (L B) s := by
    intro s hs
    have hev : (fun Z : ThreeSpace => ch.β 0 (Z, s)) =ᶠ[𝓝 z₀]
        (fun Z : ThreeSpace => lRegularizedCurve (ch.W 0).S T xb (L Z) s) := by
      filter_upwards [(ch.isOpen_V 0).mem_nhds (ch.mem_V 0)] with Z hZ
      exact (hbase Z hZ s hs).2
    have hdom := (hbase z₀ (ch.mem_V 0) s hs).1
    have hg : MDifferentiableAt 𝓘(ℝ, ThreeSpace) ThreeModel
        (fun W : ThreeSpace => lRegularizedCurve (ch.W 0).S T xb W s) (L z₀) :=
      ((lRegularizedCurve_smooth (ch.W 0).S (ch.W 0).solution T xb hdom).comp (L z₀)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    unfold familyDeriv
    rw [hev.mfderiv_eq]
    have hcomp := mfderiv_comp_apply z₀ hg L.mdifferentiableAt B
    exact (hcomp.trans (by rw [L.mfderiv_eq]; rfl))
  have hzU : ∀ s ∈ Ioo (0 : ℝ) (ch.c 1),
      (lRegularizedJacobiField (ch.W 0).S T xb (L z₀) (L B) s : ThreeSpace) = 0 := by
    intro s hs
    have h := hzero s ⟨by rw [ch.c_zero]; exact hs.1.le, hs.2.le⟩
    change ch.bump 0 s • ch.familyDeriv 0 B s = 0 at h
    rw [(hU s hs).2, one_smul] at h
    rw [← hJF s (hU s hs).1]
    exact h
  set s₀ := ch.c 1 / 2 with hs₀
  have hs₀U : s₀ ∈ Ioo (0 : ℝ) (ch.c 1) := ⟨by linarith, by linarith⟩
  have hdom := (hbase z₀ (ch.mem_V 0) s₀ (hU s₀ hs₀U).1).1
  have hLB : L B ≠ 0 := fun h => hB (hL (h.trans L.map_zero.symm))
  have hcov := DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
    (I := ThreeModel) ((ch.W 0).S.base.metric (T - s₀ ^ 2))
    (lRegularizedJacobiField (ch.W 0).S T xb (L z₀) (L B))
    (fun s => (0 : TangentSpace ThreeModel (lRegularizedCurve (ch.W 0).S T xb (L z₀) s)))
    (t := s₀) (Filter.EventuallyEq.refl _ _)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀U) fun s hs => hzU s hs)
  rw [covDerivAlong_zero] at hcov
  exact covDerivAlong_lRegularizedJacobiField_ne_zero (ch.W 0).S (ch.W 0).solution T xb (L z₀)
    (L B) hs₀U.1 hdom hLB (hzU s₀ hs₀U) hcov

private theorem jacobiFieldOf_apply_sum (a : Fin (Module.finrank ℝ ThreeSpace) → ℝ) (k : ℕ)
    (s : ℝ) :
    ch.jacobiFieldOf (∑ i, a i • chartModelBasis ThreeSpace i) k s =
      ∑ i, a i • ch.jacobiField i k s := by
  rw [ch.jacobiFieldOf_sum a, Finset.sum_apply, Finset.sum_apply]
  rfl

private theorem covDerivField_jacobiFieldOf_sum (a : Fin (Module.finrank ℝ ThreeSpace) → ℝ) {k : ℕ}
    (hk : k < ch.n) (s : ℝ) :
    (ch.toLWindowChain.covDerivField (ch.jacobiFieldOf (∑ i, a i • chartModelBasis ThreeSpace i))
        k s : ThreeSpace) =
      ∑ i, a i • (ch.toLWindowChain.covDerivField (ch.jacobiField i) k s : ThreeSpace) := by
  have hfun : ch.jacobiFieldOf (∑ i, a i • chartModelBasis ThreeSpace i) k =
      fun u => ∑ i, a i • ch.jacobiField i k u := funext fun u => ch.jacobiFieldOf_apply_sum a k u
  change (covDerivAlong (I := ThreeModel) ((ch.W k).S.base.metric (T - s ^ 2)) (ch.γ k)
    (ch.jacobiFieldOf (∑ i, a i • chartModelBasis ThreeSpace i) k) s : ThreeSpace) = _
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) ThreeModel.tangent ∞ fun t => (TotalSpace.mk' ThreeSpace
      (ch.γ k t) (a i • ch.jacobiField i k t) : TangentBundle ThreeModel (ch.W k).X) :=
    fun i t => contMDiffAt_totalSpace_smul (ρ := fun _ => a i) contMDiffAt_const
      (ch.contMDiff_jacobiField i hk t)
  rw [hfun, covDerivAlong_sum (I := ThreeModel) _ _ Finset.univ
    (fun i u => a i • ch.jacobiField i k u) s (fun i _ =>
      differentiableAt_chartRepAt_of_contMDiff_two (I := ThreeModel)
        ((hsm i).of_le (natCast_le_infty 2)) s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact covDerivAlong_smul (I := ThreeModel) _ _ (a i) _ s

theorem linearIndependent_historyLJacobiField {B₀ : ℝ}
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hgeo : H.IsHistoryLGeodesicOn hle T w (H.historyLCurve hle T w p Z₀))
    (hac : ∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (H.historyLCurve hle T w p Z₀ j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val))
    (hmin : H.regularizedExtendedAction first last T B₀ 0 w (H.historyLCurve hle T w p Z₀) =
      H.regularizedCost first last hle T B₀ 0 w (H.historyLCurve hle T w p Z₀ ⟨last, hle, le_rfl⟩ 0)
        (H.historyLCurve hle T w p Z₀ ⟨first, le_rfl, hle⟩ w))
    (hfin : H.regularizedExtendedAction first last T B₀ 0 w (H.historyLCurve hle T w p Z₀) ≠ ⊤)
    (hv : 0 < v) (hvw : v ≤ w) (hfl : fst ≤ last) (hvk : T - v ^ 2 ∈ H.stageDomain fst)
    {k₀ : ℕ} (hk₀ : k₀ + 1 < ch.n) :
    LinearIndependent ℝ (fun i => (H.historyLJacobiField hle T w p Z₀
      ⟨ch.stage (k₀ + 1), (hfst.trans (ch.first_le k₀)).trans
        (ch.bottom (Nat.lt_of_succ_lt hk₀)).property.1,
        (ch.bottom (Nat.lt_of_succ_lt hk₀)).property.2.trans (ch.le_last k₀)⟩ i
      (ch.c (k₀ + 1)) : ThreeSpace)) := by
  classical
  have hk' : k₀ < ch.n := Nat.lt_of_succ_lt hk₀
  obtain ⟨hK, -, h0, hone, -⟩ := ch.node_facts hk₀
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne
  push Not at hne
  set B := ∑ i, a i • chartModelBasis ThreeSpace i with hBdef
  have hB : B ≠ 0 := by
    intro hB0
    obtain ⟨i, hi⟩ := hne
    exact hi (Fintype.linearIndependent_iff.1 (chartModelBasis ThreeSpace).linearIndependent a
      hB0 i)
  have hFd : (mfderiv ThreeModel ThreeModel ((ch.W k₀).f (ch.bottom hk'))
      (ch.γ k₀ (ch.c (k₀ + 1))) (ch.jacobiFieldOf B k₀ (ch.c (k₀ + 1))) : ThreeSpace) = 0 := by
    have h1 := ch.jacobiFieldOf_apply_sum a k₀ (ch.c (k₀ + 1))
    refine (congrArg (fun y : ThreeSpace => (mfderiv ThreeModel ThreeModel
      ((ch.W k₀).f (ch.bottom hk')) (ch.γ k₀ (ch.c (k₀ + 1))) y : ThreeSpace)) h1).trans ?_
    refine (mfderiv_sum_smul _ _ Finset.univ a _).trans ?_
    refine (Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (ch.mfderiv_jacobiField_eq
      (ch.bottom hk') i hK h0 (ch.node k₀ hk₀).1 hone.self_of_nhds)).trans ?_
    exact ha
  have hX1 : ch.jacobiFieldOf B k₀ (ch.c (k₀ + 1)) = 0 := by
    have hF := (ch.W k₀).localDiffeomorph (ch.bottom hk')
    have h2 : (mfderiv ThreeModel ThreeModel ((ch.W k₀).f (ch.bottom hk'))
        (ch.γ k₀ (ch.c (k₀ + 1))) (ch.jacobiFieldOf B k₀ (ch.c (k₀ + 1)))) =
        mfderiv ThreeModel ThreeModel ((ch.W k₀).f (ch.bottom hk'))
          (ch.γ k₀ (ch.c (k₀ + 1))) 0 := hFd.trans (map_zero _).symm
    rw [← hF.mfderivToContinuousLinearEquiv_coe infty_ne_zero] at h2
    exact (hF.mfderivToContinuousLinearEquiv infty_ne_zero _).injective h2
  have hG : ∀ Y ∈ range ch.jacobiField, ch.toLWindowChain.IsGlued Y := by
    rintro _ ⟨i, rfl⟩
    exact ch.isGlued_jacobiField i
  have hXmem : ch.jacobiFieldOf B ∈ Submodule.span ℝ (range ch.jacobiField) := by
    rw [ch.jacobiFieldOf_sum a]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hXg := ch.toLWindowChain.isGlued_of_mem_span hG hXmem
  have hXcg : ∀ k (hk : k + 1 < ch.n),
      ch.toLWindowChain.GluedAt (ch.toLWindowChain.covDerivField (ch.jacobiFieldOf B)) hk := by
    intro k hk
    have hk1 : k < ch.n := Nat.lt_of_succ_lt hk
    change (mfderiv ThreeModel ThreeModel ((ch.W k).f (ch.bottom hk1)) (ch.γ k (ch.c (k + 1)))
      (ch.toLWindowChain.covDerivField (ch.jacobiFieldOf B) k (ch.c (k + 1))) : ThreeSpace) =
      mfderiv ThreeModel ThreeModel ((ch.W (k + 1)).f (ch.top hk)) (ch.γ (k + 1) (ch.c (k + 1)))
        (ch.toLWindowChain.covDerivField (ch.jacobiFieldOf B) (k + 1) (ch.c (k + 1)))
    refine (congrArg (fun y : ThreeSpace => (mfderiv ThreeModel ThreeModel
      ((ch.W k).f (ch.bottom hk1)) (ch.γ k (ch.c (k + 1))) y : ThreeSpace))
      (ch.covDerivField_jacobiFieldOf_sum a hk1 _)).trans ?_
    refine (mfderiv_sum_smul _ _ Finset.univ a _).trans ?_
    refine (Finset.sum_congr rfl fun i _ =>
      congrArg (a i • ·) (ch.isGlued_covDerivField_jacobiField i k hk)).trans ?_
    refine (mfderiv_sum_smul _ _ Finset.univ a _).symm.trans ?_
    exact (congrArg (fun y : ThreeSpace => (mfderiv ThreeModel ThreeModel
      ((ch.W (k + 1)).f (ch.top hk)) (ch.γ (k + 1) (ch.c (k + 1))) y : ThreeSpace))
      (ch.covDerivField_jacobiFieldOf_sum a hk _)).symm
  have hX0 : ch.jacobiFieldOf B 0 0 = 0 := by
    rw [ch.jacobiFieldOf_apply_sum a]
    exact Finset.sum_eq_zero fun i _ => by rw [ch.jacobiField_zero (by omega) i, smul_zero]
  have hzero := LWindowChain.eqOn_zero_of_conjugate_of_minimizer hfloor hgeo hac hmin hfin hv hvw
    hfst hfl hvk ch.toLWindowChain hk₀ (ch.jacobiFieldOf B)
    (fun k hk => ch.contMDiff_jacobiFieldOf B (by omega))
    (fun k hk => ch.isLRegularizedJacobi_jacobiFieldOf B (by omega))
    (fun k hk _ => ⟨hXg k hk, hXcg k hk⟩) hX0 hX1
  exact ch.jacobiFieldOf_zero_piece_false (by omega) hB
    (fun s hs => hzero 0 (Nat.zero_le _) s hs)

end LFamilyChain

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/JacobiField/FamilyChain/LinearIndependence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Splitting.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

open private mem_regularizedStage_Icc LWindow.mem_range_of_mem_Icc from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
open private le_of_mem_stageDomain bounds_of_action_eq_cost absolutelyContinuous_truncate from
Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w B₀ : ℝ} {p : (H.stage last).Carrier}

theorem historyLAction_split_of_eqOn
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last)
    (W : H.LWindow lo hi T) (γ : ℝ → W.X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ)
    {v v' : ℝ} (hv : 0 < v) (hvv' : v < v') (hvW : v ∈ Ioo W.a W.b) (hv'W : v' ∈ Ioo W.a W.b)
    (hv'w : v' ≤ w)
    (hrepcl : ∀ j : H.StageInterval lo hi, ∀ r ∈ Icc v v',
      T - r ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) →
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (γ r))
    {κ κ' : Fin (H.eventCount + 1)} (hκl : κ ≤ last) (hκ'l : κ' ≤ last)
    (hκ : T - v ^ 2 ∈ H.stageDomain κ) (hκ' : T - v' ^ 2 ∈ H.stageDomain κ')
    (Zv : H.historyLExpDomain hκl T v p) (Zv' : H.historyLExpDomain hκ'l T v' p)
    (hZv : Zv.1 = Z₀.1) (hZv' : Zv'.1 = Z₀.1) :
    H.historyLAction hκ'l T v' p Zv' =
      H.historyLAction hκl T v p Zv + lRegularizedAction W.S T γ v v' := by
  obtain ⟨α, hgeo, hinit, hac, hp, hmin₀, hfin⟩ := hZmin
  have hmin : H.regularizedExtendedAction first last T B₀ 0 w α =
      H.regularizedCost first last hle T B₀ 0 w (α ⟨last, hle, le_rfl⟩ 0)
        (α ⟨first, le_rfl, hle⟩ w) := by rw [hp]; exact hmin₀
  obtain ⟨hupper, hlower⟩ := bounds_of_action_eq_cost hmin hfin
  have hv' : 0 < v' := hv.trans hvv'
  have hfκ' : first ≤ κ' := first_le_of_mem_stageDomain hv'.le hv'w hlower hκ'
  have hfκ : first ≤ κ := first_le_of_mem_stageDomain hv.le (hvv'.le.trans hv'w) hlower hκ
  have hκ'κ : κ' ≤ κ := le_of_mem_stageDomain hκ' hκ (by nlinarith)
  have hZmin' : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p := ⟨α, hgeo, hinit, hac, hp, hmin₀, hfin⟩
  have hminv' : Zv'.1 ∈ H.historyMinDomain hκ'l T B₀ v' p := by
    rw [hZv']; exact mem_historyMinDomain_of_le hfloor hκ'l hv' hv'w hκ' hZmin'
  have hminv : Zv.1 ∈ H.historyMinDomain hκl T B₀ v p := by
    rw [hZv]; exact mem_historyMinDomain_of_le hfloor hκl hv (hvv'.le.trans hv'w) hκ hZmin'
  have e1' := regularizedExtendedAction_historyLCurve_eq_historyLAction hfloor hv' Zv' hminv'
  have e1 := regularizedExtendedAction_historyLCurve_eq_historyLAction hfloor hv Zv hminv
  have hgeo' := isHistoryLGeodesicOn_truncate hfloor hfκ' hκ'l hv' hv'w hκ' hgeo hac hmin hfin
  have hgeoκ := isHistoryLGeodesicOn_truncate hfloor hfκ hκl hv (hvv'.le.trans hv'w) hκ hgeo hac
    hmin hfin
  have hinit' := hinit.truncate hv' hfκ' hκ'
  have hinitκ := hinit.truncate hv hfκ hκ
  rw [← hZv'] at hinit'
  rw [← hZv] at hinitκ
  have e2' := regularizedExtendedAction_historyLCurve_eq (B := B₀) hv' Zv' hgeo' hinit'
  have e2 := regularizedExtendedAction_historyLCurve_eq (B := B₀) hv Zv hgeoκ hinitκ
  have hac' := absolutelyContinuous_truncate hfκ' hv'.le hv'w hupper hlower hκ' hac
  have hsplit := H.regularizedExtendedAction_eq_add_at_parameter κ hκ'κ hκl le_rfl hv.le hvv'.le hκ
    (fun t ht x => hfloor κ _ (H.mapsTo_regularizedStage_Ioo T 0 v' κ ht) x)
    (fun j : H.StageInterval κ' last => α ⟨j.val, hfκ'.trans j.property.1, j.property.2⟩)
    (B := B₀) hac'
  have hrκ := LWindow.mem_range_of_mem_Icc W hvW
    ⟨H.time_le_of_mem_stageDomain hκ, H.le_stageEndTime_of_mem_stageDomain hκ⟩
  have hrκ' := LWindow.mem_range_of_mem_Icc W hv'W
    ⟨H.time_le_of_mem_stageDomain hκ', H.le_stageEndTime_of_mem_stageDomain hκ'⟩
  let W' := W.restrict hrκ'.1 hrκ.2 hκ'κ hvW.1.le hvv' hv'W.2.le hκ hκ'
  have hγ1 : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ := hγ.of_le (by decide)
  have hint : IntervalIntegrable (lRegularizedLagrangian W.S T γ) MeasureTheory.volume v v' := by
    have hc := lRegularizedLagrangian_continuousOn_carrier W.S W.solution γ hγ1
    have hh := hc.comp (s := Icc v v') (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => W'.mem_carrier ht)
    exact hh.intervalIntegrable_of_Icc hvv'.le
  have hW' := W'.regularizedExtendedAction_eq_coe (B := B₀)
    (fun j t ht x => hfloor j.val _ (H.mapsTo_regularizedStage_Ioo T v v' j.val ht) x)
    (fun j : H.StageInterval κ' κ => α ⟨j.val, hfκ'.trans j.property.1,
      j.property.2.trans hκl⟩) γ
    (Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hγ1.contMDiffOn) ?_ hint
  · have hA : (H.historyLAction hκ'l T v' p Zv' : WithTop ℝ) =
        (H.historyLAction hκl T v p Zv : WithTop ℝ) +
          (lRegularizedAction W.S T γ v v' : WithTop ℝ) := by
      rw [← e1', e2', hsplit, ← e1, e2]
      exact congrArg _ hW'
    rw [← WithTop.coe_add] at hA
    exact WithTop.coe_inj.1 hA
  · intro j r hr
    have hrI : r ∈ Icc v v' := W'.piece_subset j hr
    change W.f ⟨j.val, hrκ'.1.trans j.property.1, j.property.2.trans hrκ.2⟩ (γ r) = _
    have hJ : r ∈ Icc (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val) :=
      ⟨(regularizedStageStart_le_of_le le_rfl hv.le j.val).trans hr.1,
        hr.2.trans (regularizedStageEnd_le_of_le hv'.le hv'w j.val)⟩
    refine (hrepcl ⟨j.val, hrκ'.1.trans j.property.1, j.property.2.trans hrκ.2⟩ r hrI
      (W'.mem_Icc_of_mem_piece j hr)).symm.trans ?_
    exact eqOn_historyLCurve hw Z₀ hgeo hinit _ hJ

theorem historyLAction_split
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last)
    (W : H.LWindow lo hi T) {K : Set ℝ} (hK : IsOpen K) (hKW : K ⊆ Ioo W.a W.b)
    {β : ThreeSpace × ℝ → W.X} (hβc : ∀ r ∈ K, ContinuousAt (fun s => β (Z₀.1, s)) r)
    (hrep : ∀ j : H.StageInterval lo hi, ∀ r ∈ K ∩ Ioo (H.regularizedStageStart T W.a j.val)
      (H.regularizedStageEnd T W.b j.val),
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (β (Z₀.1, r)))
    (γ : ℝ → W.X) (hγ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ γ) (hγβ : ∀ r ∈ K, γ r = β (Z₀.1, r))
    {v v' : ℝ} (hv : 0 < v) (hvv' : v < v') (hsub : Icc v v' ⊆ K) (hv'w : v' < w)
    {κ κ' : Fin (H.eventCount + 1)} (hκl : κ ≤ last) (hκ'l : κ' ≤ last)
    (hκ : T - v ^ 2 ∈ H.stageDomain κ) (hκ' : T - v' ^ 2 ∈ H.stageDomain κ')
    (Zv : H.historyLExpDomain hκl T v p) (Zv' : H.historyLExpDomain hκ'l T v' p)
    (hZv : Zv.1 = Z₀.1) (hZv' : Zv'.1 = Z₀.1) :
    H.historyLAction hκ'l T v' p Zv' =
      H.historyLAction hκl T v p Zv + lRegularizedAction W.S T γ v v' := by
  have hvW := hKW (hsub (left_mem_Icc.2 hvv'.le))
  have hv'W := hKW (hsub (right_mem_Icc.2 hvv'.le))
  refine historyLAction_split_of_eqOn hfloor hw Z₀ hZmin hlo hhi W γ hγ hv hvv' hvW hv'W hv'w.le
    (fun j r hr ht => ?_) hκl hκ'l hκ hκ' Zv Zv' hZv hZv'
  rw [hγβ r (hsub hr)]
  have hrW := hKW (hsub hr)
  exact historyLCurve_eq_of_family Z₀ hlo hhi W hK hβc hrep j (hsub hr) hrW
    (hr.2.trans_lt hv'w) (mem_regularizedStage_Icc W.nonneg ⟨hrW.1.le, hrW.2.le⟩ ht)

theorem historyLJacobianDensity_domain (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p) {κ : Fin (H.eventCount + 1)}
    (hfκ : first ≤ κ) (hκl : κ ≤ last) {v : ℝ} (hv : 0 < v) (hvw : v ≤ w)
    (hκ : T - v ^ 2 ∈ H.stageDomain κ) (Zv : H.historyLExpDomain hκl T v p) (hZv : Zv.1 = Z₀.1) :
    H.historyLJacobianDensity hκl T v p Zv ⟨κ, le_rfl, hκl⟩ v =
      H.historyLJacobianDensity hle T w p Z₀ ⟨κ, hfκ, hκl⟩ v := by
  have hf : H.historyLCurveMap hκl T v p Zv ⟨κ, le_rfl, hκl⟩ v =ᶠ[𝓝 Z₀.1]
      H.historyLCurveMap hle T w p Z₀ ⟨κ, hfκ, hκl⟩ v := by
    filter_upwards [(isOpen_historyLExpOpenDomain hw).mem_nhds hZo] with Z hZ
    have hZd := historyLExpOpenDomain_subset_historyLExpDomain hZ
    have hZv' := mem_historyLExpDomain_of_le hfκ hκl hv hvw hκ hZd
    rw [historyLCurveMap_of_mem _ _ hZv', historyLCurveMap_of_mem _ _ hZd]
    exact historyLExp_eq_historyLCurve_of_mem_historyLExpDomain hfκ hκl hv hvw hκ ⟨Z, hZd⟩
  have h := paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (Z₀ := Z₀)
    ⟨κ, hfκ, hκl⟩ v hf
  obtain ⟨zv, hzv⟩ := Zv
  change zv = Z₀.1 at hZv
  subst hZv
  exact h

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Action/Splitting.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/AlongGeodesic.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)

open private bounds_of_action_eq_cost le_of_mem_stageDomain from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation
open private exists_mem_Ioo_not_mem_range eq_of_mem_Ioo_of_mem_Icc mem_regularizedStage_Ioo
  not_mem_range_of_mem_Ioo from
Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
open private mem_Ioo_of_mem_stageDomain from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.WindowChain

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w B₀ : ℝ} {p : (H.stage last).Carrier}

theorem historyLCurve_minimizer (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p) :
    (∀ j, Manifold.absolutelyContinuousOnInterval ThreeModel (H.historyLCurve hle T w p Z₀ j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T w j.val)) ∧
    H.regularizedExtendedAction first last T B₀ 0 w (H.historyLCurve hle T w p Z₀) =
      H.regularizedCost first last hle T B₀ 0 w (H.historyLCurve hle T w p Z₀ ⟨last, hle, le_rfl⟩ 0)
        (H.historyLCurve hle T w p Z₀ ⟨first, le_rfl, hle⟩ w) ∧
    H.regularizedExtendedAction first last T B₀ 0 w (H.historyLCurve hle T w p Z₀) ≠ ⊤ := by
  obtain ⟨α, hgeo, hinit, hac, hp, hmin₀, hfin⟩ := hZmin
  have hmin : H.regularizedExtendedAction first last T B₀ 0 w α =
      H.regularizedCost first last hle T B₀ 0 w (α ⟨last, hle, le_rfl⟩ 0)
        (α ⟨first, le_rfl, hle⟩ w) := by rw [hp]; exact hmin₀
  obtain ⟨hupper, hlower⟩ := bounds_of_action_eq_cost hmin hfin
  have heq := eqOn_historyLCurve hw Z₀ hgeo hinit
  have hb := fun j : H.StageInterval first last =>
    H.regularizedStage_bounds le_rfl hw.le hupper hlower j
  have hext := regularizedExtendedAction_historyLCurve_eq (B := B₀) hw Z₀ hgeo hinit
  have h0 : H.historyLCurve hle T w p Z₀ ⟨last, hle, le_rfl⟩ 0 = α ⟨last, hle, le_rfl⟩ 0 := by
    refine heq _ ⟨?_, ?_⟩
    · rw [H.regularizedStageStart_eq_of_mem_Icc le_rfl hupper]
    · exact (Real.sqrt_nonneg _)
  have hwv : H.historyLCurve hle T w p Z₀ ⟨first, le_rfl, hle⟩ w = α ⟨first, le_rfl, hle⟩ w := by
    refine heq _ ⟨(hb _).2.1.trans_eq ?_, ?_⟩
    · exact H.regularizedStageEnd_eq_of_mem_stageDomain hw.le hlower
    · exact (H.regularizedStageEnd_eq_of_mem_stageDomain hw.le hlower).symm.le
  refine ⟨fun j => Manifold.absolutelyContinuousOnInterval_congr (hac j) ?_, ?_, ?_⟩
  · rw [uIcc_of_le (hb j).2.1]
    exact fun r hr => (heq j hr).symm
  · rw [hext, h0, hwv]
    exact hmin
  · rw [hext]
    exact hfin

variable (H) in
def historyStage (T v : ℝ) : Fin (H.eventCount + 1) :=
  H.activeStage (projIcc 0 H.horizon H.horizon_nonneg (T - v ^ 2))

theorem mem_stageDomain_historyStage {v : ℝ} (h : T - v ^ 2 ∈ Icc 0 H.horizon) :
    T - v ^ 2 ∈ H.stageDomain (H.historyStage T v) := by
  unfold historyStage
  rw [projIcc_of_mem _ h]
  exact H.activeStage_mem _

theorem historyStage_eq {v : ℝ} {k : Fin (H.eventCount + 1)} (hk : T - v ^ 2 ∈ H.stageDomain k) :
    H.historyStage T v = k := by
  have hI : T - v ^ 2 ∈ Icc 0 H.horizon :=
    ⟨(H.time_nonneg k).trans (H.time_le_of_mem_stageDomain hk),
      (H.le_stageEndTime_of_mem_stageDomain hk).trans (H.stageEndTime_le_horizon k)⟩
  have h := mem_stageDomain_historyStage hI
  exact le_antisymm (le_of_mem_stageDomain h hk le_rfl) (le_of_mem_stageDomain hk h le_rfl)

theorem mem_Icc_of_historyLExpDomain (Z₀ : H.historyLExpDomain hle T w p) {v : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) : T - v ^ 2 ∈ Icc 0 H.horizon := by
  have hgeo := isHistoryLGeodesicOn_historyLCurve Z₀
  obtain ⟨lo₀, -, W₀, -, -, ha₀, -⟩ := hasHistoryLInitialVector_historyLCurve Z₀
  have hT : T ∈ H.stageDomain last := by simpa [ha₀] using W₀.upper
  have h1 := H.time_le_of_mem_stageDomain hgeo.1
  have h2 := (H.le_stageEndTime_of_mem_stageDomain hT).trans (H.stageEndTime_le_horizon last)
  have h3 : v ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hv.le hvw 2
  constructor <;> nlinarith [H.time_nonneg first, sq_nonneg v]

theorem stageDomain_last_of_historyLExpDomain (Z₀ : H.historyLExpDomain hle T w p) :
    T ∈ H.stageDomain last := by
  obtain ⟨lo₀, -, W₀, -, -, ha₀, -⟩ := hasHistoryLInitialVector_historyLCurve Z₀
  simpa [ha₀] using W₀.upper

theorem historyStage_le_last (Z₀ : H.historyLExpDomain hle T w p) {v : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) : H.historyStage T v ≤ last :=
  le_of_mem_stageDomain (mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv hvw))
    (stageDomain_last_of_historyLExpDomain Z₀) (by nlinarith)

theorem le_historyStage (Z₀ : H.historyLExpDomain hle T w p) {v : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) : first ≤ H.historyStage T v :=
  first_le_of_mem_stageDomain hv.le hvw (isHistoryLGeodesicOn_historyLCurve Z₀).1
    (mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv hvw))

theorem mem_historyLExpDomain_historyStage (Z₀ : H.historyLExpDomain hle T w p) {v : ℝ}
    (hv : 0 < v) (hvw : v ≤ w) :
    (Z₀.1 : TangentSpace ThreeModel p) ∈
      H.historyLExpDomain (historyStage_le_last Z₀ hv hvw) T v p :=
  mem_historyLExpDomain_of_le (le_historyStage Z₀ hv hvw) (historyStage_le_last Z₀ hv hvw) hv hvw
    (mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv hvw)) Z₀.2

variable (H) in
def historyReducedJacobianAlong (Z₀ : H.historyLExpDomain hle T w p) (v : ℝ) : ℝ :=
  if h : 0 < v ∧ v ≤ w then
    H.historyReducedJacobian (historyStage_le_last Z₀ h.1 h.2) T v p
      ⟨Z₀.1, mem_historyLExpDomain_historyStage Z₀ h.1 h.2⟩
  else 0

theorem historyReducedJacobian_congr {v : ℝ} {k k' : Fin (H.eventCount + 1)} (h : k = k')
    (hkl : k ≤ last) (hk'l : k' ≤ last) (Z : H.historyLExpDomain hkl T v p)
    (Z' : H.historyLExpDomain hk'l T v p) (hZ : Z.1 = Z'.1) :
    H.historyReducedJacobian hkl T v p Z = H.historyReducedJacobian hk'l T v p Z' := by
  subst h
  obtain ⟨z, hz⟩ := Z
  obtain ⟨z', hz'⟩ := Z'
  change z = z' at hZ
  subst hZ
  rfl

theorem historyReducedJacobianAlong_eq (Z₀ : H.historyLExpDomain hle T w p) {v : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) {k : Fin (H.eventCount + 1)} (hkl : k ≤ last) (hk : T - v ^ 2 ∈ H.stageDomain k)
    (Zv : H.historyLExpDomain hkl T v p) (hZ : Zv.1 = Z₀.1) :
    H.historyReducedJacobianAlong Z₀ v = H.historyReducedJacobian hkl T v p Zv := by
  unfold historyReducedJacobianAlong
  rw [dite_eq_left ⟨hv, hvw⟩]
  exact historyReducedJacobian_congr (historyStage_eq hk) _ _ _ _ hZ.symm

theorem linearIndependent_historyLJacobiField_congr {Z₀ : H.historyLExpDomain hle T w p}
    (J J' : H.StageInterval first last) (hJ : J.val = J'.val) {r r' : ℝ} (hr : r = r')
    (h : LinearIndependent ℝ fun i => (H.historyLJacobiField hle T w p Z₀ J i r : ThreeSpace)) :
    LinearIndependent ℝ fun i => (H.historyLJacobiField hle T w p Z₀ J' i r' : ThreeSpace) := by
  obtain rfl : J = J' := Subtype.ext hJ
  subst hr
  exact h

theorem exists_family_chain_linearIndependent {B₀ : ℝ}
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p) {v : ℝ} (hv : 0 < v) (hvw : v < w)
    {κ : Fin (H.eventCount + 1)} (hfκ : first ≤ κ) (hκl : κ ≤ last)
    (hvk : T - v ^ 2 ∈ Ioo (H.time κ) (H.stageEndTime κ)) :
    ∃ ch : H.LFamilyChain hle hfκ T w v p Z₀, 0 < ch.n ∧
      LinearIndependent ℝ fun i => ch.jacobiField i (ch.n - 1) v := by
  classical
  have hT := stageDomain_last_of_historyLExpDomain Z₀
  obtain ⟨hac, hmin, hfin⟩ := historyLCurve_minimizer hw Z₀ hZmin
  have hgeo := isHistoryLGeodesicOn_historyLCurve Z₀
  obtain ⟨w', hw'I, hw'F⟩ := exists_mem_Ioo_not_mem_range (H := H) (T := T) hv le_rfl
  obtain ⟨ch, -⟩ := exists_lFamilyChain hw Z₀ hZo hT hv hvw hfκ hvk hw'I.1 hw'I.2 hw'F
  have hn : 0 < ch.n := Nat.pos_of_ne_zero fun h => by
    have := ch.c_n
    rw [h, ch.c_zero] at this
    linarith
  obtain ⟨v', hv'I, hv'F⟩ := exists_mem_Ioo_not_mem_range (H := H) (T := T) hvw hv.le
  have hv'0 : 0 < v' := hv.trans hv'I.1
  have hv'd := mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv'0 hv'I.2.le)
  have hTh : T - v' ^ 2 < H.horizon := by
    have := (H.le_stageEndTime_of_mem_stageDomain hT).trans (H.stageEndTime_le_horizon last)
    nlinarith
  have hv'k := mem_Ioo_of_mem_stageDomain hv'd hv'F hTh
  obtain ⟨ch', m, hm0, hmn, hcm⟩ := exists_lFamilyChain hw Z₀ hZo hT hv'0 hv'I.2
    (le_historyStage Z₀ hv'0 hv'I.2.le) hv'k hv hv'I.1 (not_mem_range_of_mem_Ioo hvk)
  obtain ⟨k₀, rfl⟩ : ∃ k₀, m = k₀ + 1 := ⟨m - 1, by omega⟩
  have hli' := ch'.linearIndependent_historyLJacobiField hfloor hgeo hac hmin hfin hv'0 hv'I.2.le
    (historyStage_le_last Z₀ hv'0 hv'I.2.le) hv'd hmn
  have hst : ch'.stage (k₀ + 1) = κ := by
    have h := ch'.mem_stageDomain (k₀ + 1) hmn.le
    rw [hcm] at h
    exact eq_of_mem_Ioo_of_mem_Icc hvk
      ⟨H.time_le_of_mem_stageDomain h, H.le_stageEndTime_of_mem_stageDomain h⟩
  have hu := linearIndependent_historyLJacobiField_congr (J' := ⟨κ, hfκ, hκl⟩) _ hst hcm hli'
  refine ⟨ch, hn, ?_⟩
  have hk : ch.n - 1 < ch.n := Nat.sub_lt hn one_pos
  have hvK := ch.mem_K_last hn
  have hone := (ch.bump_last hn).self_of_nhds
  have hvW : v ∈ Ioo (ch.W (ch.n - 1)).a (ch.W (ch.n - 1)).b := ch.K_W _ ⟨hvK, hv⟩
  have hstage : ch.stage (ch.n - 1 + 1) = κ := by rw [Nat.sub_add_cancel hn, ch.stage_n]
  have hvpiece : v ∈ Ioo (H.regularizedStageStart T (ch.W (ch.n - 1)).a (ch.bottom hk).val)
      (H.regularizedStageEnd T (ch.W (ch.n - 1)).b (ch.bottom hk).val) := by
    refine mem_regularizedStage_Ioo (ch.W _).nonneg hvW ?_
    change T - v ^ 2 ∈ Ioo (H.time (ch.stage (ch.n - 1 + 1)))
      (H.stageEndTime (ch.stage (ch.n - 1 + 1)))
    rw [hstage]
    exact hvk
  have hpush := fun i => ch.mfderiv_jacobiField_eq (ch.bottom hk) i hvK hv hvpiece hone
  have hu'' := linearIndependent_historyLJacobiField_congr _
    ⟨(ch.bottom hk).val, (hfκ.trans (ch.first_le (ch.n - 1))).trans (ch.bottom hk).property.1,
      (ch.bottom hk).property.2.trans (ch.le_last _)⟩ hstage.symm rfl hu
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∑ i, g i • (mfderiv ThreeModel ThreeModel ((ch.W (ch.n - 1)).f (ch.bottom hk))
      (ch.γ (ch.n - 1) v) (ch.jacobiField i (ch.n - 1) v) : ThreeSpace) = 0 := by
    refine (mfderiv_sum_smul ((ch.W (ch.n - 1)).f (ch.bottom hk)) (ch.γ (ch.n - 1) v)
      Finset.univ g (fun i => (ch.jacobiField i (ch.n - 1) v : ThreeSpace))).symm.trans ?_
    exact (congrArg (fun y : ThreeSpace => (mfderiv ThreeModel ThreeModel
      ((ch.W (ch.n - 1)).f (ch.bottom hk)) (ch.γ (ch.n - 1) v) y : ThreeSpace)) hg).trans
      (map_zero _)
  simp only [hpush] at h0
  exact Fintype.linearIndependent_iff.1 hu'' g h0

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/AlongGeodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/Derivative.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)

open private bounds_of_action_eq_cost absolutelyContinuous_truncate from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation
open private mem_regularizedStage_Ioo from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
open private mem_Ioo_of_mem_stageDomain from
  Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.WindowChain

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w B₀ : ℝ} {p : (H.stage last).Carrier}

private theorem historyLAction_eq_sum_chain
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p) {v : ℝ} (hv : 0 < v) (hvw : v ≤ w)
    {κ : Fin (H.eventCount + 1)} (hfκ : first ≤ κ) (hκl : κ ≤ last)
    (hvd : T - v ^ 2 ∈ H.stageDomain κ) (ch : H.LFamilyChain hle hfκ T w v p Z₀)
    (hn : 0 < ch.n) (Zv : H.historyLExpDomain hκl T v p) (hZv : Zv.1 = Z₀.1) :
    H.historyLAction hκl T v p Zv = ∑ k ∈ Finset.range ch.n,
      lRegularizedAction (ch.W k).S T (ch.γ k) (ch.c k) (ch.c (k + 1)) := by
  obtain ⟨hac, hmin, hfin⟩ := historyLCurve_minimizer hw Z₀ hZmin
  obtain ⟨hupper, hlower⟩ := bounds_of_action_eq_cost hmin hfin
  have hminv : Zv.1 ∈ H.historyMinDomain hκl T B₀ v p := by
    rw [hZv]; exact mem_historyMinDomain_of_le hfloor hκl hv hvw hvd hZmin
  have e1 := regularizedExtendedAction_historyLCurve_eq_historyLAction hfloor hv Zv hminv
  have hgeo' := (isHistoryLGeodesicOn_historyLCurve Z₀).truncate hfκ hκl hv hvw hvd
  have hinit' := (hasHistoryLInitialVector_historyLCurve Z₀).truncate hv hfκ hvd
  rw [← hZv] at hinit'
  have e2 := regularizedExtendedAction_historyLCurve_eq (B := B₀) hv Zv hgeo' hinit'
  have hac' := absolutelyContinuous_truncate hfκ hv.le hvw hupper hlower hvd hac
  have e3 := ch.toLWindowChain.regularizedExtendedAction_eq_sum hn hfloor hac'
  have h := e1.symm.trans (e2.trans e3)
  exact WithTop.coe_inj.1 h

private theorem hasDerivAt_log_bracket_nonpos {Hd E D src L A v tr : ℝ} (hv : 0 < v)
    (hsrc : 0 < src)
    (hHd : 0 ≤ Hd) (hE : 0 < E) (hD : D = tr * Hd)
    (htr : tr ≤ L / (4 * v ^ 2) - A / (4 * v ^ 3) + 3 / (2 * v ^ 2)) :
    D * (2 * v) / src * E + Hd / src * (E * (-(L * (2 * v) - A * 2) / (2 * v) ^ 2 -
      3 / 2 * (2 * v / v ^ 2))) ≤ 0 := by
  have key : D * (2 * v) / src * E + Hd / src * (E * (-(L * (2 * v) - A * 2) / (2 * v) ^ 2 -
      3 / 2 * (2 * v / v ^ 2))) = (Hd * E / src) * (2 * v * (tr - (L / (4 * v ^ 2) -
        A / (4 * v ^ 3) + 3 / (2 * v ^ 2)))) := by
    rw [hD]
    field_simp
    ring
  rw [key]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have : 0 < 2 * v := by positivity
  nlinarith

theorem exists_hasDerivAt_historyReducedJacobianAlong
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    (hwk : T - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first)) {v : ℝ} (hv : 0 < v)
    (hvw : v < w) (hvF : T - v ^ 2 ∉ range H.time) :
    ∃ d ≤ 0, HasDerivAt (H.historyReducedJacobianAlong Z₀) d v := by
  classical
  have hZo := historyMinDomain_subset_historyLExpOpenDomain hw hwk hfloor hZmin
  have hT := stageDomain_last_of_historyLExpDomain Z₀
  set κ := H.historyStage T v with hκdef
  have hvd := mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv hvw.le)
  have hTh : T - v ^ 2 < H.horizon := by
    have := (H.le_stageEndTime_of_mem_stageDomain hT).trans (H.stageEndTime_le_horizon last)
    nlinarith
  have hvk := mem_Ioo_of_mem_stageDomain hvd hvF hTh
  have hfκ : first ≤ κ := le_historyStage Z₀ hv hvw.le
  have hκl : κ ≤ last := historyStage_le_last Z₀ hv hvw.le
  obtain ⟨hac, hmin, hfin⟩ := historyLCurve_minimizer hw Z₀ hZmin
  have hgeo := isHistoryLGeodesicOn_historyLCurve Z₀
  obtain ⟨ch, hn, hli⟩ :=
    exists_family_chain_linearIndependent hfloor hw Z₀ hZmin hZo hv hvw hfκ hκl hvk
  obtain ⟨P, hP⟩ := ch.exists_isAdaptedFrame hn
  have hbound := LFamilyChain.half_trace_le hP hn hv hli (fun V hV hVg hV0 hVv =>
    LWindowChain.historyLIndex_nonneg_of_minimizer hfloor hgeo hac hmin hfin hv hvw.le hfκ hκl hvd
      ch.toLWindowChain V hV hVg hV0 hVv)
  set k := ch.n - 1 with hkdef
  have hk : k < ch.n := Nat.sub_lt hn one_pos
  have hvK : v ∈ ch.K k := ch.mem_K_last hn
  have hvW : v ∈ Ioo (ch.W k).a (ch.W k).b := ch.K_W k ⟨hvK, hv⟩
  have hstage : ch.stage (k + 1) = κ := by rw [hkdef, Nat.sub_add_cancel hn, ch.stage_n]
  have hvpiece : v ∈ Ioo (H.regularizedStageStart T (ch.W k).a (ch.bottom hk).val)
      (H.regularizedStageEnd T (ch.W k).b (ch.bottom hk).val) := by
    refine mem_regularizedStage_Ioo (ch.W _).nonneg hvW ?_
    change T - v ^ 2 ∈ Ioo (H.time (ch.stage (k + 1))) (H.stageEndTime (ch.stage (k + 1)))
    rw [hstage]
    exact hvk
  have hKo : IsOpen (ch.K k ∩ Ioi 0) := (ch.isOpen_K k).inter isOpen_Ioi
  have hβ' := (ch.smooth k).mono (prod_mono subset_rfl (inter_subset_left (t := Ioi (0 : ℝ))))
  have hgeo' : ∀ Z ∈ ch.V k, IsLRegularizedGeodesicOn (ch.W k).S T (fun r => ch.β k (Z, r))
      (ch.K k ∩ Ioi 0) := fun Z hZ s hs => ch.family k Z hZ s hs.1
  have hrep' := fun Z (hZ : Z ∈ ch.V k) (j : H.StageInterval (ch.lo k) (ch.hi k)) r
    (hr : r ∈ (ch.K k ∩ Ioi 0) ∩ Ioo (H.regularizedStageStart T (ch.W k).a j.val)
      (H.regularizedStageEnd T (ch.W k).b j.val)) => ch.rep k Z hZ j r ⟨hr.1.1, hr.2⟩
  have hpos : 0 < (lGram (ch.W k).S T (fun q => ch.β k (Z₀.1, Real.sqrt q))
      (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, Real.sqrt q)) Z₀.1
        (chartModelBasis ThreeSpace i)) (v ^ 2)).det := by
    rw [ch.lGram_last hn hv]
    exact DifferentialGeometry.Geometry.Riemannian.Variation.curveGram_det_pos
      ((ch.W k).S.base.metric (T - v ^ 2)) (fun _ => ch.γ k v) (fun i _ => ch.jacobiField i k v)
      0 hli
  have hτ : Real.sqrt (v ^ 2) ∈ (ch.K k ∩ Ioi 0) ∩ Ioo
      (H.regularizedStageStart T (ch.W k).a (ch.bottom hk).val)
      (H.regularizedStageEnd T (ch.W k).b (ch.bottom hk).val) := by
    rw [Real.sqrt_sq hv.le]
    exact ⟨⟨hvK, hv⟩, hvpiece⟩
  have hder := hasDerivAt_historyLJacobianDensity (hlo := hfκ.trans (ch.first_le k))
    (hhi := ch.le_last k) (Z₀ := Z₀) (ch.isOpen_V k) (ch.mem_V k) (ch.V_sub k) hKo (ch.K_W k)
    hβ' hgeo' hrep' (ch.bottom hk) hτ hpos
  have hLJD := historyLJacobianDensity_eq_lJacobianDensity_sq (hlo := hfκ.trans (ch.first_le k))
    (hhi := ch.le_last k) (Z₀ := Z₀) (ch.isOpen_V k) (ch.mem_V k) (ch.V_sub k) hKo (ch.K_W k)
    hβ' hrep' (ch.bottom hk) (r := v) ⟨⟨hvK, hv⟩, hvpiece⟩
  have hJ : (⟨(ch.bottom hk).val, (hfκ.trans (ch.first_le k)).trans (ch.bottom hk).property.1,
      (ch.bottom hk).property.2.trans (ch.le_last k)⟩ : H.StageInterval first last) =
      ⟨κ, hfκ, hκl⟩ := Subtype.ext hstage
  rw [hJ] at hder hLJD
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hHdd := (HasDerivAt.comp_of_eq v hder hsq rfl).congr_of_eventuallyEq
    (f₁ := fun s => H.historyLJacobianDensity hle T w p Z₀ ⟨κ, hfκ, hκl⟩ s) (by
    filter_upwards [lt_mem_nhds hv] with x hx
    simp only [Function.comp, Real.sqrt_sq hx.le])
  have hmemv := mem_historyLExpDomain_of_le hfκ hκl hv hvw.le hvd Z₀.2
  have hAsum := historyLAction_eq_sum_chain hfloor hw Z₀ hZmin hv hvw.le hfκ hκl hvd ch hn
    ⟨Z₀.1, hmemv⟩ rfl
  have hU : IsOpen {s : ℝ | T - s ^ 2 ∈ (ch.W k).D.regular} :=
    (ch.W k).D.regular_isOpen.preimage (by fun_prop)
  have hvU : v ∈ {s : ℝ | T - s ^ 2 ∈ (ch.W k).D.regular} :=
    (ch.W k).regular v ⟨hvW.1.le, hvW.2.le⟩
  have hLcont : ContinuousOn (lRegularizedLagrangian (ch.W k).S T (ch.γ k))
      {s : ℝ | T - s ^ 2 ∈ (ch.W k).D.regular} := by
    have hc := lRegularizedLagrangian_continuousOn_carrier (ch.W k).S (ch.W k).solution (ch.γ k)
      ((ch.contMDiff k).of_le (by decide))
    have hh := hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s (hs : s ∈ {s : ℝ | T - s ^ 2 ∈ (ch.W k).D.regular}) =>
        ((ch.W k).D.regular_subset hs : (T, s).1 - (T, s).2 ^ 2 ∈ (ch.W k).D.carrier))
    exact hh
  have hI : HasDerivAt (fun v' => lRegularizedAction (ch.W k).S T (ch.γ k) v v')
      (lRegularizedLagrangian (ch.W k).S T (ch.γ k) v) v :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hLcont.stronglyMeasurableAtFilter hU v hvU) (hLcont.continuousAt (hU.mem_nhds hvU))
  have hβc : ∀ r ∈ ch.K k ∩ Ioi 0, ContinuousAt (fun s => ch.β k (Z₀.1, s)) r := fun r hr =>
    ((hβ' (Z₀.1, r) ⟨ch.mem_V k, hr⟩).continuousWithinAt.comp
      (continuous_const.prodMk continuous_id).continuousWithinAt
      (fun s hs => ⟨ch.mem_V k, hs⟩)).continuousAt (hKo.mem_nhds hr)
  have hrepZ := fun (j : H.StageInterval (ch.lo k) (ch.hi k)) r
    (hr : r ∈ (ch.K k ∩ Ioi 0) ∩ Ioo (H.regularizedStageStart T (ch.W k).a j.val)
      (H.regularizedStageEnd T (ch.W k).b j.val)) => ch.rep k Z₀.1 (ch.mem_V k) j r ⟨hr.1.1, hr.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKo v ⟨hvK, hv⟩
  have hcont : Continuous fun s : ℝ => T - s ^ 2 := by fun_prop
  have hrepr : ∀ᶠ v' in 𝓝 v, H.historyReducedJacobianAlong Z₀ v' =
      H.historyLJacobianDensity hle T w p Z₀ ⟨κ, hfκ, hκl⟩ v' / H.historyLSourceDensity T p *
        Real.exp (-(H.historyLAction hκl T v p ⟨Z₀.1, hmemv⟩ +
          lRegularizedAction (ch.W k).S T (ch.γ k) v v') / (2 * v') -
          (3 / 2 : ℝ) * Real.log (v' ^ 2) - (3 / 2 : ℝ) * Real.log (4 * Real.pi)) := by
    filter_upwards [Metric.ball_mem_nhds v hε, gt_mem_nhds hvw,
      hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hvk)] with v' h1 h2 h3
    have hv'K := hball h1
    have hv' : 0 < v' := hv'K.2
    have hv'd : T - v' ^ 2 ∈ H.stageDomain κ := H.mem_stageDomain_of_mem_Ioo h3
    have hmem' := mem_historyLExpDomain_of_le hfκ hκl hv' h2.le hv'd Z₀.2
    rw [historyReducedJacobianAlong_eq Z₀ hv' h2.le hκl hv'd ⟨Z₀.1, hmem'⟩ rfl]
    unfold historyReducedJacobian
    rw [historyLJacobianDensity_domain hw Z₀ hZo hfκ hκl hv' h2.le hv'd ⟨Z₀.1, hmem'⟩ rfl]
    have hsubI : ∀ {a b : ℝ}, a ∈ Metric.ball v ε → b ∈ Metric.ball v ε → Icc a b ⊆
        ch.K k ∩ Ioi 0 := fun ha hb r hr => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb ⊢
      constructor <;> linarith [hr.1, hr.2, ha.1, ha.2, hb.1, hb.2])
    have hA : H.historyLAction hκl T v' p ⟨Z₀.1, hmem'⟩ =
        H.historyLAction hκl T v p ⟨Z₀.1, hmemv⟩ +
          lRegularizedAction (ch.W k).S T (ch.γ k) v v' := by
      rcases lt_trichotomy v v' with hlt | heq | hgt
      · exact historyLAction_split hfloor hw Z₀ hZmin (hfκ.trans (ch.first_le k)) (ch.le_last k)
          (ch.W k) hKo (ch.K_W k) hβc hrepZ (ch.γ k) (ch.contMDiff k)
          (fun r hr => (ch.curve k r hr.1).symm) hv hlt (hsubI (Metric.mem_ball_self hε) h1) h2
          hκl hκl hvd hv'd ⟨Z₀.1, hmemv⟩ ⟨Z₀.1, hmem'⟩ rfl rfl
      · subst heq
        simp [lRegularizedAction]
      · have h := historyLAction_split hfloor hw Z₀ hZmin (hfκ.trans (ch.first_le k))
          (ch.le_last k) (ch.W k) hKo (ch.K_W k) hβc hrepZ (ch.γ k) (ch.contMDiff k)
          (fun r hr => (ch.curve k r hr.1).symm) hv' hgt (hsubI h1 (Metric.mem_ball_self hε))
          hvw hκl hκl hv'd hvd ⟨Z₀.1, hmem'⟩ ⟨Z₀.1, hmemv⟩ rfl rfl
        rw [h, lRegularizedAction, lRegularizedAction, intervalIntegral.integral_symm]
        ring
    rw [hA]
  have hI0 : lRegularizedAction (ch.W k).S T (ch.γ k) v v = 0 := by
    simp [lRegularizedAction]
  have hq : HasDerivAt (fun v' => -(H.historyLAction hκl T v p ⟨Z₀.1, hmemv⟩ +
      lRegularizedAction (ch.W k).S T (ch.γ k) v v') / (2 * v'))
      (-(lRegularizedLagrangian (ch.W k).S T (ch.γ k) v * (2 * v) -
        (H.historyLAction hκl T v p ⟨Z₀.1, hmemv⟩ + 0) * 2) / (2 * v) ^ 2) v := by
    have h := ((hI.const_add (H.historyLAction hκl T v p ⟨Z₀.1, hmemv⟩)).div
      ((hasDerivAt_id v).const_mul 2) (mul_ne_zero two_ne_zero hv.ne')).neg
    rw [hI0] at h
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [id]
      ring
    · simp only [id, Pi.div_apply, Pi.neg_apply]
      ring
  have hlog : HasDerivAt (fun v' : ℝ => Real.log (v' ^ 2)) (2 * v / v ^ 2) v :=
    hsq.log (by positivity)
  have hexp := ((hq.sub (hlog.const_mul (3 / 2 : ℝ))).sub_const
    ((3 / 2 : ℝ) * Real.log (4 * Real.pi))).exp
  have hg := (hHdd.div_const (H.historyLSourceDensity T p)).mul hexp
  refine ⟨_, ?_, hg.congr_of_eventuallyEq hrepr⟩
  have hsum' := hAsum
  simp only [add_zero] at hg ⊢
  refine hasDerivAt_log_bracket_nonpos hv historyLSourceDensity_pos
    (historyLJacobianDensity_nonneg _ _) (Real.exp_pos _) (tr := (1 / 2) * trace
      ((lGram (ch.W k).S T (fun q => ch.β k (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis ThreeSpace i)) (v ^ 2))⁻¹ *
        lGramDeriv (ch.W k).S T (fun q => ch.β k (Z₀.1, Real.sqrt q))
          (fun i q => mfderiv 𝓘(ℝ, ThreeSpace) ThreeModel (fun Z => ch.β k (Z, Real.sqrt q))
            Z₀.1 (chartModelBasis ThreeSpace i)) (v ^ 2))) ?_ ?_
  · rw [hLJD]
  · rw [hsum']
    exact hbound

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/LGeometry/Jacobian/Derivative.lean ======
