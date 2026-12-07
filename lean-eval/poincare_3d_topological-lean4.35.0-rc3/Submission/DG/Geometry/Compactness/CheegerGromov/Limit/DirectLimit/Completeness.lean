-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/DirectLimit/Distance.lean, DifferentialGeometry/Geometry/Metric/DirectLimit/Properness.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/DirectLimit/Completeness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.DirectLimit.Defs
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.DirectLimit.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/DirectLimit/Distance.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace SmoothSeqSystem

open Bundle
open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)] [∀ k, ChartedSpace H (A k)]
  [∀ k, IsManifold I ∞ (A k)] [∀ k, Nonempty (A k)]
  [∀ k, SigmaCompactSpace (A k)] [∀ k, T2Space (A k)]


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ k, SigmaCompactSpace (A k)] in
theorem enorm_mfderiv_incl (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (k : ℕ) (a : A k) (v : TangentSpace I a) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    letI : RiemannianBundle (fun x : A k => TangentSpace I x) :=
      ⟨(g k).toRiemannianMetric⟩
    ‖mfderiv I I (S.toSeqSystem.incl k) a v‖ₑ = ‖v‖ₑ := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : RiemannianBundle (fun x : A k => TangentSpace I x) :=
    ⟨(g k).toRiemannianMetric⟩
  rw [← ofReal_norm, ← ofReal_norm,
    norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  have h1 : (inner ℝ (mfderiv I I (S.toSeqSystem.incl k) a v)
        (mfderiv I I (S.toSeqSystem.incl k) a v) : ℝ)
      = (S.limitMetric g hg).inner (S.toSeqSystem.incl k a)
          (mfderiv I I (S.toSeqSystem.incl k) a v)
          (mfderiv I I (S.toSeqSystem.incl k) a v) := rfl
  have h2 : (inner ℝ v v : ℝ) = (g k).inner a v v := rfl
  rw [h1, h2, S.limitMetric_pullback g hg k a v v]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ k, SigmaCompactSpace (A k)] in
theorem pathELength_incl (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (k : ℕ) {γ : ℝ → A k} {t₀ t₁ : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc t₀ t₁)) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    letI : RiemannianBundle (fun x : A k => TangentSpace I x) :=
      ⟨(g k).toRiemannianMetric⟩
    Manifold.pathELength I (S.toSeqSystem.incl k ∘ γ) t₀ t₁
      = Manifold.pathELength I γ t₀ t₁ := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : RiemannianBundle (fun x : A k => TangentSpace I x) :=
    ⟨(g k).toRiemannianMetric⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((hγ.mdifferentiableOn one_ne_zero) t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hincl : MDifferentiableAt I I (S.toSeqSystem.incl k) (γ t) :=
    (S.contMDiff_incl k).mdifferentiableAt (by decide)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (S.toSeqSystem.incl k ∘ γ) t
      = (mfderiv I I (S.toSeqSystem.incl k) (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) :=
    mfderiv_comp t hincl hγt
  rw [hcomp]
  exact S.enorm_mfderiv_incl g hg k (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ k, SigmaCompactSpace (A k)] in
theorem riemannianEDist_incl_le (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (k : ℕ) (a b : A k) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    letI : RiemannianBundle (fun x : A k => TangentSpace I x) :=
      ⟨(g k).toRiemannianMetric⟩
    Manifold.riemannianEDist I (S.toSeqSystem.incl k a) (S.toSeqSystem.incl k b)
      ≤ Manifold.riemannianEDist I a b := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : RiemannianBundle (fun x : A k => TangentSpace I x) :=
    ⟨(g k).toRiemannianMetric⟩
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, hγ0, hγ1, hγC, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  have hle : Manifold.riemannianEDist I (S.toSeqSystem.incl k a) (S.toSeqSystem.incl k b)
      ≤ Manifold.pathELength I (S.toSeqSystem.incl k ∘ γ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength
      (((S.contMDiff_incl k).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).comp_contMDiffOn hγC)
      (by rw [Function.comp_apply, hγ0]) (by rw [Function.comp_apply, hγ1]) zero_le_one
  refine hle.trans ?_
  rw [S.pathELength_incl g hg k hγC]
  exact hlen.le

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ k, SigmaCompactSpace (A k)] in
theorem pathELength_invIncl (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (k : ℕ) {δ : ℝ → S.toSeqSystem.Lim} {t₀ t₁ : ℝ}
    (hδ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 δ (Set.Icc t₀ t₁))
    (hδr : ∀ t ∈ Set.Icc t₀ t₁, δ t ∈ Set.range (S.toSeqSystem.incl k)) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    letI : RiemannianBundle (fun x : A k => TangentSpace I x) :=
      ⟨(g k).toRiemannianMetric⟩
    Manifold.pathELength I (Function.invFun (S.toSeqSystem.incl k) ∘ δ) t₀ t₁
      = Manifold.pathELength I δ t₀ t₁ := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : RiemannianBundle (fun x : A k => TangentSpace I x) :=
    ⟨(g k).toRiemannianMetric⟩
  have hpull : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (Function.invFun (S.toSeqSystem.incl k) ∘ δ)
      (Set.Icc t₀ t₁) := by
    intro t ht
    exact ContMDiffAt.comp_contMDiffWithinAt t
      ((S.contMDiffAt_invIncl k (hδr t ht)).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞))
      (hδ t ht)
  have h1 := S.pathELength_incl g hg k hpull
  have h2 : Manifold.pathELength I
      (S.toSeqSystem.incl k ∘ (Function.invFun (S.toSeqSystem.incl k) ∘ δ)) t₀ t₁
      = Manifold.pathELength I δ t₀ t₁ :=
    Manifold.pathELength_congr fun t ht => Function.invFun_eq (hδr t ht)
  rw [← h2, h1]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ k, SigmaCompactSpace (A k)] in
theorem riemannianEDist_invIncl_le (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (k : ℕ) {x y : S.toSeqSystem.Lim} {r : ENNReal}
    (hxy :
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric g hg).toRiemannianMetric⟩
      Manifold.riemannianEDist I x y < r)
    (hsub : ∀ z : S.toSeqSystem.Lim,
      (letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric g hg).toRiemannianMetric⟩
      Manifold.riemannianEDist I x z ≤ r) → z ∈ Set.range (S.toSeqSystem.incl k)) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    letI : RiemannianBundle (fun a : A k => TangentSpace I a) :=
      ⟨(g k).toRiemannianMetric⟩
    Manifold.riemannianEDist I
        (Function.invFun (S.toSeqSystem.incl k) x) (Function.invFun (S.toSeqSystem.incl k) y)
      ≤ r := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : RiemannianBundle (fun a : A k => TangentSpace I a) :=
    ⟨(g k).toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hxy
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Set.range (S.toSeqSystem.incl k) := by
    intro t ht
    refine hsub (γ t) ?_
    have hseg : Manifold.riemannianEDist I x (γ t)
        ≤ Manifold.pathELength I γ 0 t :=
      Manifold.riemannianEDist_le_pathELength
        (hγC.mono (Set.Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1
    refine hseg.trans (le_trans ?_ hlen.le)
    exact Manifold.pathELength_mono le_rfl ht.2
  have hpull1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1
      (Function.invFun (S.toSeqSystem.incl k) ∘ γ) (Set.Icc 0 1) := by
    intro t ht
    exact ContMDiffAt.comp_contMDiffWithinAt t
      ((S.contMDiffAt_invIncl k (hmem t ht)).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞))
      (hγC t ht)
  have hle : Manifold.riemannianEDist I
      (Function.invFun (S.toSeqSystem.incl k) x) (Function.invFun (S.toSeqSystem.incl k) y)
      ≤ Manifold.pathELength I (Function.invFun (S.toSeqSystem.incl k) ∘ γ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength hpull1
      (by rw [Function.comp_apply, hγ0]) (by rw [Function.comp_apply, hγ1]) zero_le_one
  refine hle.trans ?_
  rw [S.pathELength_invIncl g hg k hγC hmem]
  exact hlen.le

end SmoothSeqSystem
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DirectLimit/Distance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DirectLimit/Properness.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace SmoothSeqSystem

open Bundle
open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)] [∀ k, ChartedSpace H (A k)]
  [∀ k, IsManifold I ∞ (A k)] [∀ k, Nonempty (A k)]
  [∀ k, SigmaCompactSpace (A k)] [∀ k, T2Space (A k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem isCompact_limit_closedBall (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (hexh : ∀ (z : S.toSeqSystem.Lim) (r : ENNReal),
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric g hg).toRiemannianMetric⟩
      ∃ k, ∀ w : S.toSeqSystem.Lim,
        Manifold.riemannianEDist I z w ≤ r → w ∈ Set.range (S.toSeqSystem.incl k))
    (hcpt : ∀ (k : ℕ) (a : A k) (r : ENNReal),
      letI : RiemannianBundle (fun x : A k => TangentSpace I x) :=
        ⟨(g k).toRiemannianMetric⟩
      IsCompact {b : A k | Manifold.riemannianEDist I a b ≤ r})
    (z : S.toSeqSystem.Lim) (r : ENNReal) (hr : r ≠ ⊤) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    IsCompact {w : S.toSeqSystem.Lim | Manifold.riemannianEDist I z w ≤ r} := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  obtain ⟨k, hk⟩ := hexh z (r + 1)
  let : RiemannianBundle (fun x : A k => TangentSpace I x) :=
    ⟨(g k).toRiemannianMetric⟩
  have hz : z ∈ Set.range (S.toSeqSystem.incl k) :=
    hk z (by rw [Manifold.riemannianEDist_self]; exact zero_le)
  have himg : IsCompact (S.toSeqSystem.incl k ''
      {b : A k | Manifold.riemannianEDist I (Function.invFun (S.toSeqSystem.incl k) z) b
        ≤ r + 1}) :=
    (hcpt k _ (r + 1)).image (S.toSeqSystem.continuous_incl k)
  refine IsCompact.of_isClosed_subset himg ?_ ?_
  · let : IsManifold I 1 S.toSeqSystem.Lim :=
      IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : TopologicalSpace.MetrizableSpace S.toSeqSystem.Lim :=
      Manifold.metrizableSpace I S.toSeqSystem.Lim
    let : T3Space S.toSeqSystem.Lim := inferInstance
    let : IsContinuousRiemannianBundle E (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨⟨(S.limitMetric g hg).inner, (S.limitMetric g hg).contMDiff.continuous,
        by intro x v w; rfl⟩⟩
    let : EMetricSpace S.toSeqSystem.Lim :=
      EMetricSpace.ofRiemannianMetric I S.toSeqSystem.Lim
    have hcont : Continuous fun w : S.toSeqSystem.Lim => edist z w :=
      continuous_const.edist continuous_id
    have hset : {w : S.toSeqSystem.Lim | Manifold.riemannianEDist I z w ≤ r}
        = (fun w : S.toSeqSystem.Lim => edist z w) ⁻¹' (Set.Iic r) := rfl
    rw [hset]
    exact IsClosed.preimage hcont isClosed_Iic
  · intro w hw
    have hw' : Manifold.riemannianEDist I z w ≤ r := hw
    have hwr : w ∈ Set.range (S.toSeqSystem.incl k) :=
      hk w (hw'.trans le_self_add)
    have hlt : Manifold.riemannianEDist I z w < r + 1 :=
      hw'.trans_lt (ENNReal.lt_add_right hr one_ne_zero)
    have hstage := S.riemannianEDist_invIncl_le g hg k hlt hk
    refine ⟨Function.invFun (S.toSeqSystem.incl k) w, hstage, Function.invFun_eq hwr⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def hasCompactBallCover (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g) : Prop :=
  ∀ (z : S.toSeqSystem.Lim) (r : ENNReal), r ≠ ⊤ →
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    ∃ k, ∃ K : Set (A k), IsCompact K ∧
      ∀ w : S.toSeqSystem.Lim,
        Manifold.riemannianEDist I z w ≤ r → w ∈ S.toSeqSystem.incl k '' K

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [∀ k, SigmaCompactSpace (A k)] in
theorem hasCompactBallCover_of_step (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (hexh : ∀ (z : S.toSeqSystem.Lim) (r : ENNReal),
      r ≠ ⊤ →
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric g hg).toRiemannianMetric⟩
      ∃ k, ∀ w : S.toSeqSystem.Lim,
        Manifold.riemannianEDist I z w ≤ r → w ∈ Set.range (S.toSeqSystem.incl k))
    (hstep : ∀ k, ∃ K : Set (A (k + 1)), IsCompact K ∧
      Set.range (S.toSeqSystem.map (Nat.le_succ k)) ⊆ K) :
    S.hasCompactBallCover g hg := by
  intro z r hr
  obtain ⟨k, hk⟩ := hexh z r hr
  obtain ⟨K, hK, hFK⟩ := hstep k
  refine ⟨k + 1, K, hK, fun w hw => ?_⟩
  obtain ⟨a, rfl⟩ := hk w hw
  refine ⟨S.toSeqSystem.map (Nat.le_succ k) a, hFK ⟨a, rfl⟩, ?_⟩
  exact S.toSeqSystem.incl_comp (Nat.le_succ k) a

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem isCompact_limit_closedBall_of_cover (S : SmoothSeqSystem I A)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    (hcover : S.hasCompactBallCover g hg)
    (z : S.toSeqSystem.Lim) (r : ENNReal) (hr : r ≠ ⊤) :
    letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨(S.limitMetric g hg).toRiemannianMetric⟩
    IsCompact {w : S.toSeqSystem.Lim | Manifold.riemannianEDist I z w ≤ r} := by
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  obtain ⟨k, K, hK, hsub⟩ := hcover z r hr
  have himg : IsCompact (S.toSeqSystem.incl k '' K) :=
    hK.image (S.toSeqSystem.continuous_incl k)
  refine IsCompact.of_isClosed_subset himg ?_ ?_
  · let : IsManifold I 1 S.toSeqSystem.Lim :=
      IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : TopologicalSpace.MetrizableSpace S.toSeqSystem.Lim :=
      Manifold.metrizableSpace I S.toSeqSystem.Lim
    let : T3Space S.toSeqSystem.Lim := inferInstance
    let : IsContinuousRiemannianBundle E
        (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
      ⟨⟨(S.limitMetric g hg).inner, (S.limitMetric g hg).contMDiff.continuous,
        by intro x v w; rfl⟩⟩
    let : EMetricSpace S.toSeqSystem.Lim :=
      EMetricSpace.ofRiemannianMetric I S.toSeqSystem.Lim
    have hcont : Continuous fun w : S.toSeqSystem.Lim => edist z w :=
      continuous_const.edist continuous_id
    have hset : {w : S.toSeqSystem.Lim | Manifold.riemannianEDist I z w ≤ r} =
        (fun w : S.toSeqSystem.Lim => edist z w) ⁻¹' Set.Iic r := rfl
    rw [hset]
    exact IsClosed.preimage hcont isClosed_Iic
  · intro w hw
    change Manifold.riemannianEDist I z w ≤ r at hw
    exact hsub w hw


end SmoothSeqSystem
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DirectLimit/Properness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/DirectLimit/Completeness.lean ======
section


open DifferentialGeometry.Geometry.Curvature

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
variable {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)] [∀ k, ChartedSpace H (A k)]
  [∀ k, IsManifold I ∞ (A k)] [∀ k, Nonempty (A k)]
  [∀ k, SigmaCompactSpace (A k)] [∀ k, T2Space (A k)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem limit_complete_of_compact_ball_cover
    (S : SmoothSeqSystem I A) (O₀ : A 0)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    [∀ k, PreconnectedSpace (A k)]
    (hcover : S.hasCompactBallCover g hg) :
    MetricComplete (I := I) (pointedDirectLimitOfMetricCocycle S O₀ g hg) := by
  unfold MetricComplete
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : IsManifold I 1 S.toSeqSystem.Lim :=
    IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace S.toSeqSystem.Lim :=
    Manifold.metrizableSpace I S.toSeqSystem.Lim
  let : T3Space S.toSeqSystem.Lim := inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨⟨(S.limitMetric g hg).inner, (S.limitMetric g hg).contMDiff.continuous,
      by intro x v w; rfl⟩⟩
  let : EMetricSpace S.toSeqSystem.Lim :=
    EMetricSpace.ofRiemannianMetric I S.toSeqSystem.Lim
  let : MetricSpace S.toSeqSystem.Lim :=
    EMetricSpace.toMetricSpace
      (fun x y => Geometry.Riemannian.Exponential.riemannianEDist_ne_top (I := I) x y)
  have : ProperSpace S.toSeqSystem.Lim := by
    refine ProperSpace.of_isCompact_closedBall_of_le 0 (fun z r hr => ?_)
    have h := S.isCompact_limit_closedBall_of_cover g hg hcover z (ENNReal.ofReal r) ENNReal.ofReal_ne_top
    have hset : Metric.closedBall z r =
        {w : S.toSeqSystem.Lim |
          Manifold.riemannianEDist I z w ≤ ENNReal.ofReal r} := by
      rw [← Metric.closedEBall_ofReal hr]
      ext w
      exact Metric.mem_closedEBall'
    rw [hset]
    exact h
  exact (complete_of_proper : CompleteSpace S.toSeqSystem.Lim)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem limit_complete_of_compact_stage_balls
    (S : SmoothSeqSystem I A) (O₀ : A 0)
    (g : ∀ k, SmoothRiemannianMetric I (A k)) (hg : S.MetricCocycle g)
    [∀ k, PreconnectedSpace (A k)]
    (hexh : ∀ (z : S.toSeqSystem.Lim) (r : ENNReal),
      letI : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
        ⟨(S.limitMetric g hg).toRiemannianMetric⟩
      ∃ k, ∀ w : S.toSeqSystem.Lim,
        Manifold.riemannianEDist I z w ≤ r → w ∈ Set.range (S.toSeqSystem.incl k))
    (hcpt : ∀ (k : ℕ) (a : A k) (r : ENNReal),
      letI : RiemannianBundle (fun x : A k => TangentSpace I x) :=
        ⟨(g k).toRiemannianMetric⟩
      IsCompact {b : A k | Manifold.riemannianEDist I a b ≤ r}) :
    MetricComplete (I := I) (pointedDirectLimitOfMetricCocycle S O₀ g hg) := by
  unfold MetricComplete
  let : RiemannianBundle (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨(S.limitMetric g hg).toRiemannianMetric⟩
  let : IsManifold I 1 S.toSeqSystem.Lim :=
    IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace S.toSeqSystem.Lim :=
    Manifold.metrizableSpace I S.toSeqSystem.Lim
  let : T3Space S.toSeqSystem.Lim := inferInstance
  let : IsContinuousRiemannianBundle E (fun z : S.toSeqSystem.Lim => TangentSpace I z) :=
    ⟨⟨(S.limitMetric g hg).inner, (S.limitMetric g hg).contMDiff.continuous,
      by intro x v w; rfl⟩⟩
  let : EMetricSpace S.toSeqSystem.Lim :=
    EMetricSpace.ofRiemannianMetric I S.toSeqSystem.Lim
  let : MetricSpace S.toSeqSystem.Lim :=
    EMetricSpace.toMetricSpace
      (fun x y => Geometry.Riemannian.Exponential.riemannianEDist_ne_top (I := I) x y)
  have : ProperSpace S.toSeqSystem.Lim := by
    refine ProperSpace.of_isCompact_closedBall_of_le 0 (fun z r hr => ?_)
    have h := S.isCompact_limit_closedBall g hg hexh hcpt z (ENNReal.ofReal r) ENNReal.ofReal_ne_top
    have hset : Metric.closedBall z r
        = {w : S.toSeqSystem.Lim |
            Manifold.riemannianEDist I z w ≤ ENNReal.ofReal r} := by
      rw [← Metric.closedEBall_ofReal hr]
      ext w
      exact Metric.mem_closedEBall'
    rw [hset]
    exact h
  exact (complete_of_proper : CompleteSpace S.toSeqSystem.Lim)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Limit/DirectLimit/Completeness.lean ======
