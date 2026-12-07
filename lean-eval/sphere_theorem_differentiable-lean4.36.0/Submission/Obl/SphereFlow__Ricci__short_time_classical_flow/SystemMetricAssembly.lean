import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorFamily
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorRetraction

/-! The metric reconstruction step in the scalar-system existence argument. -/

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {κ : Type} [Fintype κ] {d N : ℕ}

/-- Native metric reconstruction directly from the chart regularity provided by
the system existence theorem, with any chosen indexing of the tensor entries. -/
theorem metricFamily_of_system (e : E ≃L[ℝ] Sys.Rn d)
    (A : Sys.Atlas d M) (pt : A.ι → M)
    (hch : ∀ i, A.ch i = euclideanChart (I := I) e (pt i))
    (F : SmoothSpanningFrame (I := I) (M := M) κ) (idx : κ → κ → Fin N)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    {T : ℝ} (hT : 0 < T) (w : ℝ → Fin N → M → ℝ)
    (hinit : ∀ a b x, w 0 (idx a b) x = F.encode x (g₀.inner x).toLinearMap₁₂ a b)
    (hsm : ∀ i α, ContDiffOn ℝ ∞ (fun p : ℝ × Sys.Rn d => w p.1 α ((A.ch i).symm p.2))
      (Ico 0 T ×ˢ (A.ch i).target)) :
    ∃ (S : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)),
      0 < S ∧ S < T ∧ g 0 = g₀ ∧ JointlySmooth g (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, ∀ x (v v' : TangentSpace I x),
        (g t).inner x v v' = F.decode x
          (SmoothSpanningFrame.symmetrize (fun a b => w t (idx a b) x)) v v' := by
  apply F.exists_shortTime_metricFamily hT (fun t x a b => w t (idx a b) x)
  · intro a b
    exact jointlySmooth_of_systemAtlas e A pt hch (D := Ico 0 T)
      (a := fun t x => w t (idx a b) x) (fun i => hsm i (idx a b))
  · intro x
    ext a b
    exact hinit a b x

end SystemGeometry
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
