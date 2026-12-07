import Mathlib

/-! # Projection of an immersion along a direction outside its tangent planes -/

open Set Function Module
open scoped Manifold ContDiff ENNReal

namespace Submission.Obl.Weinstein__surfaceTangentMonomorphismThree

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A countable atlas bounds the Hausdorff dimension of the image of a smooth map. -/
theorem dimH_range_of_chart_cover [IsManifold I ∞ M] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {ι : Type*} [Countable ι]
    (p : ι → M) (hp : ∀ x, ∃ i, x ∈ (chartAt H (p i)).source) :
    dimH (range f) ≤ finrank ℝ E := by
  let φ (i : ι) := extChartAt I (p i)
  have hsub : range f ⊆ ⋃ i, (f ∘ (φ i).symm) '' (φ i).target := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hp x
    have hx : x ∈ (φ i).source := by simpa [φ] using hi
    exact mem_iUnion.mpr ⟨i, φ i x, (φ i).map_source hx,
      congrArg f ((φ i).left_inv hx)⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  have h : ContDiffOn ℝ ∞ (f ∘ (φ i).symm) (φ i).target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (p i))).contDiffOn
  exact (h.differentiableOn (by simp)).dimH_image_le.trans
    ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E))

variable [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Smoothness of the velocity vector of a Euclidean-valued smooth map. -/
theorem contMDiff_velocity {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    ContMDiff I.tangent 𝓘(ℝ, F) ∞
      (fun p : TangentBundle I M => mfderiv I 𝓘(ℝ, F) f p.1 p.2) :=
  (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp
    (hf.contMDiff_tangentMap (by simp))

/-- The union of all tangent images has Hausdorff dimension at most twice the base dimension. -/
theorem dimH_range_velocity [CompactSpace M] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    dimH (range (fun p : TangentBundle I M => mfderiv I 𝓘(ℝ, F) f p.1 p.2))
      ≤ ↑(finrank ℝ E + finrank ℝ E) := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt H x).source) (fun x => (chartAt H x).open_source)
    ((iUnion_source_chartAt H M).ge)
  let p (x : s) : TangentBundle I M := ⟨x.1, 0⟩
  have hp (q : TangentBundle I M) : ∃ i, q ∈ (chartAt (ModelProd H E) (p i)).source := by
    obtain ⟨i, hi, hq⟩ := mem_iUnion₂.mp (hs (mem_univ q.1))
    exact ⟨⟨i, hi⟩, (TangentBundle.mem_chart_source_iff q (p ⟨i, hi⟩)).mpr hq⟩
  simpa only [finrank_prod] using dimH_range_of_chart_cover (contMDiff_velocity hf) p hp

omit [FiniteDimensional ℝ E] in
/-- Differentiating a smooth immersion gives a continuous fiberwise linear injection. -/
theorem monomorphism_of_immersion {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    ∃ a : (x : M) → TangentSpace I x →ₗ[ℝ] F,
      Continuous (fun p : TangentBundle I M => a p.1 p.2) ∧ ∀ x, Injective (a x) :=
  ⟨fun x => (mfderiv I 𝓘(ℝ, F) f x).toLinearMap, (contMDiff_velocity hf).continuous, hi⟩


variable [FiniteDimensional ℝ F]

/-- A linear projection with prescribed one-dimensional kernel. -/
theorem exists_projection_along {n : ℕ} (hn : finrank ℝ F = n + 1) {v : F} (hv : v ≠ 0) :
    ∃ L : F →L[ℝ] (Fin n → ℝ), Surjective L ∧ ∀ w, L w = 0 ↔ w ∈ Submodule.span ℝ {v} := by
  let V := Submodule.span ℝ {v}
  have hd := V.finrank_quotient_add_finrank
  rw [show finrank ℝ V = 1 from finrank_span_singleton hv, hn, Nat.add_right_cancel_iff] at hd
  let A := LinearEquiv.ofFinrankEq (F ⧸ V) (Fin n → ℝ) (hd.trans (finrank_fin_fun ℝ).symm)
  exact ⟨LinearMap.toContinuousLinearMap (A.toLinearMap.comp V.mkQ),
    A.surjective.comp V.mkQ_surjective, fun w =>
    A.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero V)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
/-- Projecting along a line missed by the tangent planes preserves the immersion condition. -/
theorem injective_mfderiv_projection {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {v : F} (hL : ∀ w, L w = 0 ↔ w ∈ Submodule.span ℝ {v}) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x))
    (hmiss : v ∉ range (fun p : TangentBundle I M => mfderiv I 𝓘(ℝ, F) f p.1 p.2)) :
    ∀ x, Injective (mfderiv I 𝓘(ℝ, G) (L ∘ f) x) := by
  intro x
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
    ((hf x).mdifferentiableAt (by simp)), L.mfderiv_eq]
  let D : TangentSpace I x →L[ℝ] F := mfderiv I 𝓘(ℝ, F) f x
  have hD : Injective D := hi x
  change Injective (L.comp D)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((hL _).mp hw)
  by_cases hr0 : r = 0
  · apply hD
    simpa [hr0] using hr.symm
  · exfalso
    apply hmiss
    refine ⟨⟨x, r⁻¹ • w⟩, ?_⟩
    change D (r⁻¹ • w) = v
    change r • v = D w at hr
    rw [map_smul, ← hr, inv_smul_smul₀ hr0]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A line which contains no nonzero tangent vector may be projected out of the target. -/
theorem project_immersion {n : ℕ} (hn : finrank ℝ F = n + 1) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, F) f x))
    {v : F} (hv : v ≠ 0)
    (hmiss : v ∉ range (fun p : TangentBundle I M => mfderiv I 𝓘(ℝ, F) f p.1 p.2)) :
    ∃ g : M → (Fin n → ℝ), ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ g ∧
      ∀ x, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x) := by
  obtain ⟨L, _, hL⟩ := exists_projection_along hn hv
  exact ⟨L ∘ f, L.contMDiff.comp hf, injective_mfderiv_projection L hL hf hi hmiss⟩

/-- The weak immersion dimension bound for compact smooth manifolds. -/
theorem exists_immersion_double_dimension [CompactSpace M] [T2Space M] :
    let d := finrank ℝ E + finrank ℝ E
    ∃ f : M → (Fin d → ℝ), ContMDiff I 𝓘(ℝ, Fin d → ℝ) ∞ f ∧
      ∀ x, Injective (mfderiv I 𝓘(ℝ, Fin d → ℝ) f x) := by
  classical
  let d := finrank ℝ E + finrank ℝ E
  let P (n : ℕ) := ∃ f : M → (Fin n → ℝ), ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ f ∧
    ∀ x, Injective (mfderiv I 𝓘(ℝ, Fin n → ℝ) f x)
  obtain ⟨N, e, he, _, hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let A := (EuclideanSpace.equiv (Fin N) ℝ)
  have hN : P N := by
    refine ⟨A ∘ e, A.toDiffeomorph.contMDiff.comp he, fun x => ?_⟩
    rw [mfderiv_comp x A.differentiableAt.mdifferentiableAt ((he x).mdifferentiableAt (by simp)),
      A.mfderiv_eq]
    exact A.injective.comp (hi x)
  have reduce (n : ℕ) : P n → P d := by
    induction n with
    | zero =>
      rintro ⟨f, hf, hi⟩
      let L : (Fin 0 → ℝ) →L[ℝ] (Fin d → ℝ) := 0
      refine ⟨L ∘ f, L.contMDiff.comp hf, fun x => ?_⟩
      rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt ((hf x).mdifferentiableAt (by simp)),
        L.mfderiv_eq]
      exact (Function.injective_of_subsingleton L).comp (hi x)
    | succ n ih =>
      rintro ⟨f, hf, hi⟩
      by_cases hle : n + 1 ≤ d
      · obtain ⟨B, hB⟩ := (finrank_le_iff_exists_linearMap (R := ℝ)
          (M := Fin (n+1) → ℝ) (M' := Fin d → ℝ)).mp (by simpa using hle)
        let L := LinearMap.toContinuousLinearMap B
        refine ⟨L ∘ f, L.contMDiff.comp hf, fun x => ?_⟩
        rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt ((hf x).mdifferentiableAt (by simp)),
          L.mfderiv_eq]
        exact hB.comp (hi x)
      · let V := range (fun p : TangentBundle I M =>
          mfderiv I 𝓘(ℝ, Fin (n+1) → ℝ) f p.1 p.2)
        have hdim : dimH V < finrank ℝ (Fin (n+1) → ℝ) := by
          rw [finrank_fin_fun]
          exact (dimH_range_velocity hf).trans_lt (Nat.cast_lt.mpr (lt_of_not_ge hle))
        have ho : IsOpen (({0} : Set (Fin (n+1) → ℝ))ᶜ) := isClosed_singleton.isOpen_compl
        obtain ⟨v, hv, hmiss⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_open_nonempty _ ho
          ⟨1, one_ne_zero⟩
        exact ih (project_immersion (finrank_fin_fun ℝ) hf hi hv hmiss)
  exact reduce N hN

end Submission.Obl.Weinstein__surfaceTangentMonomorphismThree
