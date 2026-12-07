import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.TimeScale
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Geometry
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Smooth

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Shi Shi.Intr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- A sectional bound at a single time bounds the intrinsic curvature norm at that time. -/
theorem curvature_norm_of_sectional
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hF : Shi.Flow T g c R)
    {t K : ℝ} (ht : t ∈ Ioo 0 T) (hK : 0 ≤ K)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
      (g t).inner x (X x) (Y x) = 0 →
      |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ K)
    (q : M) : uI b hF 0 t q ≤ ((8 * (Module.finrank ℝ E : ℝ) ^ 2) * K) ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner,
      Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
        g (Ico 0 T) hF.sm ⟨ht.1.le, ht.2⟩, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞ := hF.cs t ⟨ht.1.le, ht.2⟩
  have hfull := Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.tensor_curvature_bound
    (c t) (hF.tor t ⟨ht.1.le, ht.2⟩) (hF.met t ⟨ht.1.le, ht.2⟩)
    (R t) (hF.curv t ⟨ht.1.le, ht.2⟩) K hsec q
  have hh := inner_le_of_bound (bil (E := E) ((g t).inner q))
    (fun v w => (g t).symm q v w) (fun v hv => (g t).pos q v hv)
    (Sml b hF 0 t q) (frameBasis (I := I) b q q (mem_chart_source H q)) (8 * K) (by
      intro v
      rw [Sml_apply, Tc_zero b hF q ht (mem_chart_source H q)]
      change |(g t).inner q (R t q (v 0) (v 1) (v 2)) (v 3)| ≤
        (8 * K) * ∏ l : Fin 4, Real.sqrt ((g t).inner q (v l) (v l))
      have hv := hfull (v 0) (v 1) (v 2) (v 3)
      change |(g t).inner q (R t q (v 0) (v 1) (v 2)) (v 3)| ≤
        (8 * |K|) * Real.sqrt ((g t).inner q (v 0) (v 0)) *
        Real.sqrt ((g t).inner q (v 1) (v 1)) * Real.sqrt ((g t).inner q (v 2) (v 2)) *
        Real.sqrt ((g t).inner q (v 3) (v 3)) at hv
      rw [abs_of_nonneg hK] at hv
      simpa only [Fin.prod_univ_four, mul_assoc] using hv)
  rw [uI, dite_eq_left ht, chart_inner_eq b hF q (mem_chart_source H q) ht 0]
  calc _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 * (8 * K) ^ 2 := hh
    _ = _ := by ring

/-- A uniform second derivative estimate at the end of any reciprocal curvature interval. -/
theorem sectional_short_interval_bound [CompactSpace M]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (hF : Shi.Flow T g c R) :
    ∃ L : ℝ, 0 < L ∧ ∀ (a Q : ℝ), 0 < a → 0 < Q → a + 1 / Q < T →
      (∀ t ∈ Icc a (a + 1 / Q), ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x, (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x)| ≤ Q) →
      ∀ x, uI b hF 2 (a + 1 / Q) x ≤ L * Q ^ 4 := by
  obtain ⟨C, hC, he⟩ := curvature_norm_evolution b hF
  obtain ⟨L, hL, hb⟩ := short_interval_second_bound C
    (8 * (Module.finrank ℝ E : ℝ) ^ 2) hC (by positivity)
  refine ⟨L, hL, ?_⟩
  intro a Q ha hQ haT hs x
  have hsub : Icc a (a + 1 / Q) ⊆ Ioo 0 T := fun t ht =>
    ⟨ha.trans_le ht.1, ht.2.trans_lt haT⟩
  apply hb (uI b hF) a Q hQ
  · intro j
    exact (sb_continuousOn_uI b hF j).mono (Set.prod_mono hsub Subset.rfl)
  · intro j t ht y
    exact sb_uI_nonneg b hF y (hsub ht) j
  · intro t ht y
    exact curvature_norm_of_sectional b hF (hsub ht) hQ.le (hs t ht) y
  · intro t ht y
    exact he t (hsub ⟨ht.1.le, ht.2.le⟩) y

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
