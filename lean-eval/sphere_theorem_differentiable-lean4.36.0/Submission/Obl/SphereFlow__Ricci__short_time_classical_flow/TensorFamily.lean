import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorPositivity
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.AtlasRegularity

/-! Reconstruction of a genuine smooth metric family from scalar coefficients. -/

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry.SmoothSpanningFrame

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ] (F : SmoothSpanningFrame (I := I) (M := M) κ)

lemma metric_congr {U V : M → κ → κ → ℝ}
    (hU : ∀ x, F.Positive x (U x)) (hV : ∀ x, F.Positive x (V x)) (heq : U = V) :
    F.metric U hU = F.metric V hV := by
  subst V
  rfl

/-- Reconstruction only requires positivity on the time set; outside it one
can use the initial metric. -/
theorem exists_metricFamily {D : Set ℝ} (h0 : (0 : ℝ) ∈ D)
    (U : ℝ → M → κ → κ → ℝ)
    (hU : ∀ a b, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => U p.1 p.2 a b) (D ×ˢ univ))
    (hpos : ∀ t ∈ D, ∀ x, F.Positive x (U t x))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hinit : ∀ x, U 0 x = F.encode x (g₀.inner x).toLinearMap₁₂) :
    ∃ g : ℝ → RiemannianMetric (TangentSpace I : M → Type _),
      g 0 = g₀ ∧ JointlySmooth g D ∧
      ∀ t ∈ D, ∀ x (v w : TangentSpace I x),
        (g t).inner x v w = F.decode x (symmetrize (U t x)) v w := by
  classical
  let g : ℝ → RiemannianMetric (TangentSpace I : M → Type _) :=
    fun t => if ht : t ∈ D then F.metric (U t) (hpos t ht) else g₀
  have hg (t : ℝ) (ht : t ∈ D) : g t = F.metric (U t) (hpos t ht) := dite_eq_left ht
  have hinner (t : ℝ) (ht : t ∈ D) (x : M) (v w : TangentSpace I x) :
      (g t).inner x v w = F.decode x (symmetrize (U t x)) v w := by
    rw [hg t ht]
    rfl
  refine ⟨g, ?_, ?_, hinner⟩
  · rw [hg 0 h0]
    exact (F.metric_congr (hpos 0 h0) (F.positive_encode g₀) (funext hinit)).trans (F.metric_encode g₀)
  · apply jointlySmooth_of_pair_fields
    intro X Y
    have hh := F.decode_pair_jointlySmooth (U := fun t x => symmetrize (U t x))
      (fun a b => ((hU a b).add (hU b a)).div_const 2) X Y
    exact hh.congr (fun p hp => hinner p.1 hp.1 p.2 (X p.2) (Y p.2))

/-- Continuous scalar data initially encoding a metric reconstructs a jointly
smooth family on a common positive closed interval. -/
theorem exists_shortTime_metricFamily [CompactSpace M] {T : ℝ} (hT : 0 < T)
    (U : ℝ → M → κ → κ → ℝ)
    (hU : ∀ a b, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => U p.1 p.2 a b) (Ico 0 T ×ˢ univ))
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hinit : ∀ x, U 0 x = F.encode x (g₀.inner x).toLinearMap₁₂) :
    ∃ (S : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)),
      0 < S ∧ S < T ∧ g 0 = g₀ ∧ JointlySmooth g (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, ∀ x (v w : TangentSpace I x),
        (g t).inner x v w = F.decode x (symmetrize (U t x)) v w := by
  obtain ⟨S, hS, hST, hpos⟩ := F.shortTime_positive hT U (fun a b => (hU a b).continuousOn) (by
    intro x
    rw [hinit x]
    exact F.positive_encode g₀ x)
  have hsub : Icc (0 : ℝ) S ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hST⟩
  obtain ⟨g, hg0, hgsm, hgin⟩ := F.exists_metricFamily (D := Icc 0 S) ⟨le_rfl, hS.le⟩ U
    (fun a b => (hU a b).mono (prod_mono hsub subset_rfl)) hpos g₀ hinit
  exact ⟨S, g, hS, hST, hg0, hgsm, hgin⟩

/-- Scalar evolution passes to the reconstructed metric without any assertion
about the off-domain extension. -/
lemma metricFamily_hasDerivWithinAt {D : Set ℝ}
    {U : ℝ → M → κ → κ → ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    (heq : ∀ t ∈ D, ∀ x (v w : TangentSpace I x),
      (g t).inner x v w = F.decode x (symmetrize (U t x)) v w)
    {t : ℝ} (ht : t ∈ D) (x : M) (v w : TangentSpace I x) {V : κ → κ → ℝ}
    (hU : ∀ a b, HasDerivWithinAt (fun s => U s x a b) (V a b) D t) :
    HasDerivWithinAt (fun s => (g s).inner x v w) (F.decode x (symmetrize V) v w) D t :=
  (F.decode_symmetrize_hasDerivWithinAt hU x v w).congr_of_mem (fun s hs => heq s hs x v w) ht

end SystemGeometry.SmoothSpanningFrame
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
