import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Realization

open Set Bundle Filter
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

/-- Assemble the compact initial frame bundle and its Uhlenbeck transport. -/
theorem realization : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ), (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) → (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : M, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) → ∀ b : ℝ, 0 < b → b < T → ∃ K : Set (M × (Fin (Module.finrank ℝ E) → Bundle.TotalSpace E (TangentSpace I : M → Type _))), IsCompact K ∧ ∃ u P : ℝ → K → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ, ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Set.Icc (0 : ℝ) b ×ˢ Set.univ) ∧ (∀ s ∈ Set.Ioc (0 : ℝ) b, ∀ z : K, HasDerivWithinAt (fun r : ℝ => u r z) (P s z + (fun i j k l => ∑ p, ∑ q, (u s z i j p q * u s z k l p q + 2 * u s z i p k q * u s z j p l q - 2 * u s z i p l q * u s z j p k q))) (Set.Icc (0 : ℝ) b) s) ∧ (∀ s ∈ Set.Ioc (0 : ℝ) b, ∀ z : K, ∀ L : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ, (∀ w : K, L (u s w) ≤ L (u s z)) → L (P s z) ≤ 0) ∧ (∀ s ∈ Set.Icc (0 : ℝ) b, Set.range (u s) = {R : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ | ∃ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) ∧ ∃ x : M, (∀ i j, (g s).inner x (X i x) (X j x) = if i = j then 1 else 0) ∧ (fun i j k l => (g s).inner x (LeanEval.Geometry.SphereTheorem.curv (D s) (X i) (X j) (X l) x) (X k x)) = R}) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g D T hD hg hflow b hb hbT
  classical
  let S : Set ℝ := Ico 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Ico 0 T
  have hsubset : Icc 0 b ⊆ S := fun t ht => ⟨ht.1, ht.2.trans_lt hbT⟩
  have hzero : (0 : ℝ) ∈ S := ⟨le_rfl, hb.trans hbT⟩
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g 0⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g 0).inner, metric_slice_of_tests g S hg hzero, fun _ _ _ => rfl⟩
  have h₀ : ∀ x (v w : TangentSpace I x), inner ℝ v w = (g 0).inner x v w :=
    fun _ _ _ => rfl
  obtain ⟨R, hR⟩ := exists_flow_curvature g D S hg hD
  let K := frameSet (I := I) (M := M) (ι := Fin (Module.finrank ℝ E))
  let u := realizedCurvature g S hS hg b hb.le hsubset R
  have hpoint : ∀ (s : ℝ) (z : K), ∃ A : Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      s ∈ Ioc 0 b → HasDerivWithinAt (fun r => u r z) (A + reaction (u s z)) (Icc 0 b) s ∧
      ∀ L : (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ,
        (∀ w : K, L (u s w) ≤ L (u s z)) → L A ≤ 0 := by
    intro s z
    by_cases hs : s ∈ Ioc 0 b
    · have hsn : S ∈ 𝓝 s := mem_of_superset
        (Ioo_mem_nhds hs.1 (hs.2.trans_lt hbT)) Ioo_subset_Ico_self
      obtain ⟨A, hd, hA⟩ := realizedCurvature_pointwise g D S hS hg hD hflow
        b hb.le hsubset R hR h₀ s ⟨hs.1.le, hs.2⟩ hsn z
      exact ⟨A, fun _ => ⟨hd, hA⟩⟩
    · exact ⟨0, fun hs' => (hs hs').elim⟩
  choose P hP using hpoint
  refine ⟨K, isCompact_frameSet, u, P, ?_, ?_, ?_, ?_⟩
  · exact realizedCurvature_continuous g D S hS hg hD b hb.le hsubset R hR
  · intro s hs z
    exact (hP s z hs).1
  · intro s hs z L hL
    exact (hP s z hs).2 L hL
  · intro s hs
    exact (realizedCurvature_range_intrinsic g S hS hg b hb.le hsubset h₀ R hs).trans
      (intrinsic_range_eq_test_fields g S D R hR (hsubset hs))

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
