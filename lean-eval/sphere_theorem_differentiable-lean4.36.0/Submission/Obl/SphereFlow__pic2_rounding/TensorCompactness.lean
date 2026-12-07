import Submission.Obl.SphereFlow__PIC2__curvature_compact.LocalCompact

/-! Compactness of scalar evaluations of smooth covariant tensors on unit vectors. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth tensor presented by its multilinear evaluations on global smooth
fields, together with pointwise independence of the chosen extensions. -/
structure SmoothTensor (k : ℕ) where
  eval : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Fields I M) (Scalars I M)
  tensorial : ∀ (x : M) (X Y : Fin k → Fields I M),
    (∀ i, X i x = Y i x) → eval X x = eval Y x

namespace SmoothTensor

variable {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)

theorem eval_combination {ι : Type*} [Fintype ι]
    (X : ι → Fields I M) (A : Fin k → ι → ℝ) (x : M) :
    T.eval (fun i => combination X (A i)) x =
      ∑ J : Fin k → ι, (∏ i, A i (J i)) * T.eval (fun i => X (J i)) x := by
  classical
  simp only [combination, T.eval.map_sum, T.eval.map_smul_univ, RingHom.id_apply]
  change (ContMDiffMap.evalRingHom x)
    (∑ J : Fin k → ι, (∏ i, A i (J i)) • T.eval (fun i => X (J i))) = _
  rw [map_sum]
  rfl

theorem continuous_parameters {ι : Type*} [Fintype ι]
    (X : ι → Fields I M) :
    Continuous (fun p : M × (Fin k → ι → ℝ) =>
      T.eval (fun i => combination X (p.2 i)) p.1) := by
  classical
  simp only [T.eval_combination]
  apply continuous_finsetSum
  intro J _
  have hT : Continuous (fun p : M × (Fin k → ι → ℝ) =>
      T.eval (fun i => X (J i)) p.1) :=
    (T.eval (fun i => X (J i))).contMDiff.continuous.comp continuous_fst
  exact (continuous_finsetProd _ (fun i _ => by fun_prop)).mul hT

end SmoothTensor

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- All vectors in a finite family are unit at the indicated point. -/
def UnitFields {ι : Type*} (X : ι → Fields I M) (x : M) : Prop :=
  ∀ i, ‖X i x‖ = 1

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem continuous_combination_norm {ι ι' : Type*} [Fintype ι]
    (X : ι → Fields I M) (i : ι') :
    Continuous (fun p : M × (ι' → ι → ℝ) => ‖combination X (p.2 i) p.1‖) := by
  classical
  have hm : Continuous (fun p : M × (ι' → ι → ℝ) =>
      metricForm p.1 (combination X (p.2 i)) (combination X (p.2 i))) := by
    simp only [bilinear_combination]
    apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro b _
    have h : Continuous (fun p : M × (ι' → ι → ℝ) => metricForm p.1 (X a) (X b)) :=
      (pairing (X a) (X b)).contMDiff.continuous.comp continuous_fst
    exact (show Continuous (fun p : M × (ι' → ι → ℝ) => p.2 i a * p.2 i b) by
      fun_prop).mul h
  have hs := Real.continuous_sqrt.comp hm
  convert hs using 1
  funext p
  change ‖combination X (p.2 i) p.1‖ =
    Real.sqrt (inner ℝ (combination X (p.2 i) p.1) (combination X (p.2 i) p.1))
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

def unitParameterDomain {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (X : ι → Fields I M) (S : Set M) (C : ℝ) : Set (M × (ι' → ι → ℝ)) :=
  (S ×ˢ Metric.closedBall 0 C) ∩ {p | UnitFields (fun i => combination X (p.2 i)) p.1}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem isCompact_unitParameterDomain {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (X : ι → Fields I M) {S : Set M} (hS : IsCompact S) (C : ℝ) :
    IsCompact (unitParameterDomain (ι' := ι') X S C) := by
  apply (hS.prod (isCompact_closedBall _ _)).inter_right
  simp only [UnitFields, ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_eq (continuous_combination_norm X i) continuous_const)

variable {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
  (D : SmoothTensor (I := I) (M := M) (k + 1))

/-- The value and the directional first derivative of a tensor on unit vectors. -/
def unitJetValues : Set (ℝ × ℝ) :=
  {p | ∃ x : M, ∃ X : Fin (k + 1) → Fields I M,
    UnitFields X x ∧ (T.eval (Fin.tail X) x, D.eval X x) = p}

omit [FiniteDimensional ℝ E] [CompleteSpace E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem continuous_parameterJet {ι : Type*} [Fintype ι]
    (X : ι → Fields I M) :
    Continuous (fun p : M × (Fin (k + 1) → ι → ℝ) =>
      (T.eval (fun i => combination X (p.2 i.succ)) p.1,
        D.eval (fun i => combination X (p.2 i)) p.1)) := by
  have hT := (T.continuous_parameters X).comp
    (show Continuous (fun p : M × (Fin (k + 1) → ι → ℝ) =>
      (p.1, fun i : Fin k => p.2 i.succ)) by fun_prop)
  exact hT.prodMk (D.continuous_parameters X)

variable [T2Space M] [CompactSpace M]

theorem exists_local_compact_unitJets (x : M) :
    ∃ S ∈ 𝓝 x, ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ unitJetValues T D ∧
      ∀ y ∈ S, ∀ X : Fin (k + 1) → Fields I M, UnitFields X y →
        (T.eval (Fin.tail X) y, D.eval X y) ∈ K := by
  classical
  obtain ⟨Y, S, hS, hSc, C, hC, hrep⟩ := exists_local_parameters (I := I) x
  let J : M × (Fin (k + 1) → Fin (Module.finrank ℝ E) → ℝ) → ℝ × ℝ :=
    fun p => (T.eval (fun i => combination Y (p.2 i.succ)) p.1,
      D.eval (fun i => combination Y (p.2 i)) p.1)
  refine ⟨S, hS, J '' unitParameterDomain Y S C,
    (isCompact_unitParameterDomain Y hSc C).image (continuous_parameterJet T D Y), ?_, ?_⟩
  · rintro p ⟨⟨y, A⟩, h, rfl⟩
    exact ⟨y, fun i => combination Y (A i), h.2, rfl⟩
  · intro y hy X hX
    choose A hA hAX using fun i => hrep y hy (X i y) (hX i)
    have hA' : ‖A‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr hA
    have hu : UnitFields (fun i => combination Y (A i)) y := by
      intro i
      rw [hAX i]
      exact hX i
    refine ⟨(y, A), ⟨⟨hy, ?_⟩, hu⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hA'
    · exact Prod.ext (T.tensorial y _ _ (fun i => hAX i.succ))
        (D.tensorial y _ _ hAX)

/-- Joint tensor and derivative evaluations on unit vectors form a compact set.
This uses a finite cover of the base and bounded coefficient descriptions, so
no manifold structure on a sphere bundle is needed. -/
theorem isCompact_unitJetValues : IsCompact (unitJetValues T D) := by
  classical
  choose S hS K hK hsub hcontains using exists_local_compact_unitJets T D
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover S hS
  have heq : unitJetValues T D = ⋃ x ∈ s, K x := by
    apply Set.Subset.antisymm
    · rintro p ⟨x, X, hX, rfl⟩
      have hx : x ∈ ⋃ y ∈ s, S y := by rw [hs]; trivial
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hcontains y x hxy X hX⟩
    · intro p hp
      obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.mp hp
      exact hsub x hp
  rw [heq]
  exact s.isCompact_biUnion (fun x _ => hK x)

end Submission.Obl.SphereFlow__pic2_rounding
