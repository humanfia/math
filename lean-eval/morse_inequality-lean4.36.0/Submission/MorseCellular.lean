import Submission.ChainRank
import Submission.SingularExcision

open LeanEval.Geometry.MorseInequalities
open scoped Manifold ContDiff Topology

namespace Submission

noncomputable section

namespace MorseCellular

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Function Set
open MorseFiniteModel MorseFiltration RelativeSingular SingularExcision

noncomputable def exactMiddleCover
    {B C D : Type*}
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D]
    (g : B →ₗ[ℝ] C) (h : C →ₗ[ℝ] D) : B × h.range →ₗ[ℝ] C := by
  let lift : h.range →ₗ[ℝ] C := Classical.choose
    (h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict)
  exact (g.comp (LinearMap.fst ℝ B h.range)) +
    (lift.comp (LinearMap.snd ℝ B h.range))

theorem exactMiddleCover_surjective
    {B C D : Type*}
    [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D]
    (g : B →ₗ[ℝ] C) (h : C →ₗ[ℝ] D)
    (hexact : Function.Exact g h) :
    Function.Surjective (exactMiddleCover g h) := by
  let lift : h.range →ₗ[ℝ] C := Classical.choose
    (h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict)
  have hlift : h.rangeRestrict.comp lift = LinearMap.id := Classical.choose_spec
    (h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict)
  intro c
  let y : h.range := ⟨h c, ⟨c, rfl⟩⟩
  have hker : c - lift y ∈ h.ker := by
    rw [LinearMap.mem_ker]
    have hy : h (lift y) = y := by
      have := LinearMap.congr_fun hlift y
      exact congrArg Subtype.val this
    rw [map_sub, hy]
    change h c - h c = 0
    exact sub_self _
  have hrange : c - lift y ∈ g.range := by
    rw [← (LinearMap.exact_iff.mp hexact)]
    exact hker
  obtain ⟨b, hb⟩ := hrange
  refine ⟨(b, y), ?_⟩
  change g b + lift y = c
  rw [hb]
  abel

theorem finite_middle_of_exact
    {B C D : Type*}
    [AddCommGroup B] [Module ℝ B] [Module.Finite ℝ B]
    [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] [Module.Finite ℝ D]
    (g : B →ₗ[ℝ] C) (h : C →ₗ[ℝ] D)
    (hexact : Function.Exact g h) : Module.Finite ℝ C :=
  FiniteDimensional.of_surjective (exactMiddleCover g h)
    (exactMiddleCover_surjective g h hexact)

theorem finrank_middle_of_exact_five
    {A B C D E : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [Module.Finite ℝ B]
    [AddCommGroup C] [Module ℝ C] [Module.Finite ℝ C]
    [AddCommGroup D] [Module ℝ D] [Module.Finite ℝ D]
    [AddCommGroup E] [Module ℝ E]
    (f : A →ₗ[ℝ] B) (g : B →ₗ[ℝ] C) (h : C →ₗ[ℝ] D) (i : D →ₗ[ℝ] E)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hhi : Function.Exact h i) :
    Module.finrank ℝ C + Module.finrank ℝ f.range + Module.finrank ℝ i.range =
      Module.finrank ℝ B + Module.finrank ℝ D := by
  have hg := g.finrank_range_add_finrank_ker
  have hh := h.finrank_range_add_finrank_ker
  have hi := i.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hfg] at hg
  rw [LinearMap.exact_iff.mp hgh] at hh
  rw [LinearMap.exact_iff.mp hhi] at hi
  omega

theorem finrank_middle_of_exact_four
    {A B C D : Type*}
    [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [Module.Finite ℝ B]
    [AddCommGroup C] [Module ℝ C] [Module.Finite ℝ C]
    [AddCommGroup D] [Module ℝ D] [Module.Finite ℝ D]
    (f : A →ₗ[ℝ] B) (g : B →ₗ[ℝ] C) (h : C →ₗ[ℝ] D)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hsurj : Function.Surjective h) :
    Module.finrank ℝ C + Module.finrank ℝ f.range =
      Module.finrank ℝ B + Module.finrank ℝ D := by
  have hg := g.finrank_range_add_finrank_ker
  have hh := h.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hfg] at hg
  rw [LinearMap.exact_iff.mp hgh] at hh
  have hrange : Module.finrank ℝ h.range = Module.finrank ℝ D := by
    rw [LinearMap.range_eq_top_of_surjective h hsurj, finrank_top]
  rw [hrange] at hh
  omega

theorem exact_relative_subspace (P : TopPair) (n : ℕ) :
    Function.Exact (relativeConnecting P n)
      (HomologicalComplex.homologyMap (pairChainMap P) n) := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (relativeHomology_exact_relative_subspace P n)

theorem exact_subspace_total (P : TopPair) (n : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap (pairChainMap P) n)
      (HomologicalComplex.homologyMap (relativeProjection P) n) := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (relativeHomology_exact_subspace_total P n)

theorem exact_total_relative (P : TopPair) (n : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap (relativeProjection P) (n + 1))
      (relativeConnecting P n) := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (relativeHomology_exact_total_relative P n)

theorem relativeProjection_zero_surjective (P : TopPair) :
    Function.Surjective
      (HomologicalComplex.homologyMap (relativeProjection P) 0) := by
  haveI : Epi ((relativeProjection P).f 0) := relativeProjection_f_epi P 0
  haveI : Epi (HomologicalComplex.homologyMap (relativeProjection P) 0) := by
    apply HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
    simp
  exact (ModuleCat.epi_iff_surjective _).mp inferInstance

noncomputable def stageCellCount
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {i : data.FiltrationIndex}
    (stage : MorseModelStage I f data i) (k : ℕ) : ℕ := by
  classical
  exact (stage.labels.filter fun x => stage.cellDimension x = k).card

theorem card_subtype_finset_eq_add_difference
    {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) (h : s ⊆ t) (p : α → Prop) [DecidablePred p] :
    Fintype.card {x // x ∈ t ∧ p x} =
      Fintype.card {x // x ∈ s ∧ p x} +
        Fintype.card {x // (x ∈ t ∧ x ∉ s) ∧ p x} := by
  calc
    Fintype.card {x // x ∈ t ∧ p x} =
        Fintype.card {x // (x ∈ s ∧ p x) ∨
          ((x ∈ t ∧ x ∉ s) ∧ p x)} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquivProp
      funext x
      apply propext
      constructor
      · intro hx
        by_cases hs : x ∈ s
        · exact Or.inl ⟨hs, hx.2⟩
        · exact Or.inr ⟨⟨hx.1, hs⟩, hx.2⟩
      · rintro (hx | hx)
        · exact ⟨h hx.1, hx.2⟩
        · exact ⟨hx.1.1, hx.2⟩
    _ = Fintype.card {x // x ∈ s ∧ p x} +
        Fintype.card {x // (x ∈ t ∧ x ∉ s) ∧ p x} := by
      apply Fintype.card_subtype_or_disjoint
      rw [disjoint_iff_inf_le]
      intro x hxy
      exact hxy.2.1.2 hxy.1.1

theorem card_filter_eq_add_difference
    {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) (h : s ⊆ t) (p : α → Prop) [DecidablePred p] :
    (t.filter p).card = (s.filter p).card +
        Fintype.card {x // (x ∈ t ∧ x ∉ s) ∧ p x} := by
  have ht : Fintype.card {x // x ∈ t ∧ p x} = (t.filter p).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  have hs : Fintype.card {x // x ∈ s ∧ p x} = (s.filter p).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [← ht, ← hs]
  exact card_subtype_finset_eq_add_difference s t h p

theorem step_cellCount
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) :
    stageCellCount step.target k = stageCellCount step.source k +
      morseModelStepRelativeCellCount step k := by
  classical
  letI := criticalPointFintype hf
  rcases step with ⟨source, transition, target, target_eq, map, map_eq,
    comparison, isEmbedding, kind⟩
  subst target
  cases hkind : kind with
  | criticalFree order interval transition_eq =>
      subst transition
      have hlabels : (source.advance hf data
          (.criticalFree order interval)).labels = source.labels := rfl
      have hdim : (source.advance hf data
          (.criticalFree order interval)).cellDimension = source.cellDimension := rfl
      simp only [stageCellCount]
      rw [hlabels, hdim]
      rfl
  | crossing c lower_eq upper_eq exactCriticalValue transition_eq attachment
      attachment_eq newLabelEquiv labels_disjoint target_labels
      attachment_dimension new_label_dimension =>
      subst transition
      have hlabels : (source.advance hf data
          (.crossing c lower_eq upper_eq exactCriticalValue)).labels =
            addCriticalFiberLabels hf data c source.labels := rfl
      have hdim : (source.advance hf data
          (.crossing c lower_eq upper_eq exactCriticalValue)).cellDimension =
            source.cellDimension := rfl
      simp only [stageCellCount, morseModelStepRelativeCellCount]
      rw [hlabels, hdim]
      have hcard := card_filter_eq_add_difference source.labels
          (addCriticalFiberLabels hf data c source.labels)
          (by intro x hx; exact
            (mem_addCriticalFiberLabels hf data c source.labels x).mpr (Or.inl hx))
          (fun x => source.cellDimension x = k)
      exact hcard.trans (congrArg ((source.labels.filter fun x =>
        source.cellDimension x = k).card + ·)
        (Fintype.card_congr (Equiv.refl _)))

noncomputable instance stepRelativeHomologyFinite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (k : ℕ) :
    Module.Finite ℝ (RelativeSingularHomology step.pair k) := by
  cases hkind : step.kind with
  | criticalFree order interval transition_eq =>
      let hzero := morseModelCriticalFreeRelativeHomology_isZero
        step order interval transition_eq k
      letI : Subsingleton (RelativeSingularHomology step.pair k) :=
        ModuleCat.subsingleton_of_isZero hzero
      exact FiniteDimensional.of_surjective
        (0 : ℝ →ₗ[ℝ] RelativeSingularHomology step.pair k)
        (fun y => ⟨0, Subsingleton.elim _ _⟩)
  | crossing c lower_eq upper_eq exactCriticalValue transition_eq attachment
      attachment_eq newLabelEquiv labels_disjoint target_labels
      attachment_dimension new_label_dimension =>
      let equivalence := morseModelCrossingRelativeHomologyIso step c lower_eq upper_eq
        exactCriticalValue transition_eq attachment attachment_eq newLabelEquiv
        target_labels new_label_dimension k
      exact FiniteDimensional.of_injective equivalence.toLinearMap equivalence.injective

universe u

abbrev CellularChain (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (j : ℕ) :=
  homology j × ((Fin (boundaryRank (j + 1)) → ℝ) ×
    (Fin (boundaryRank j) → ℝ))

noncomputable def cellularDifferential (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) :
    ∀ j, CellularChain homology boundaryRank j →ₗ[ℝ]
      CellularChain homology boundaryRank (j - 1)
  | 0 => 0
  | n + 1 =>
      (LinearMap.inr ℝ (homology n)
        ((Fin (boundaryRank (n + 1)) → ℝ) × (Fin (boundaryRank n) → ℝ))).comp
        ((LinearMap.inl ℝ (Fin (boundaryRank (n + 1)) → ℝ)
          (Fin (boundaryRank n) → ℝ)).comp
          ((LinearMap.snd ℝ (Fin (boundaryRank (n + 2)) → ℝ)
            (Fin (boundaryRank (n + 1)) → ℝ)).comp
            (LinearMap.snd ℝ (homology (n + 1))
              ((Fin (boundaryRank (n + 2)) → ℝ) ×
                (Fin (boundaryRank (n + 1)) → ℝ)))))

theorem cellularDifferential_zero (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) :
    cellularDifferential homology boundaryRank 0 = 0 := rfl

theorem cellularDifferential_sq (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (j : ℕ) :
    (cellularDifferential homology boundaryRank j).comp
      (cellularDifferential homology boundaryRank (j + 1)) = 0 := by
  cases j <;> rfl

noncomputable def cellularBoundaryToCycles (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (j : ℕ) :
    CellularChain homology boundaryRank (j + 1) →ₗ[ℝ]
      (cellularDifferential homology boundaryRank j).ker :=
  LinearMap.codRestrict _ (cellularDifferential homology boundaryRank (j + 1))
    (fun x => by
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (cellularDifferential_sq homology boundaryRank j) x)

theorem cellularBoundaryToCycles_spec (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (j : ℕ) :
    (cellularDifferential homology boundaryRank j).ker.subtype.comp
        (cellularBoundaryToCycles homology boundaryRank j) =
      cellularDifferential homology boundaryRank (j + 1) := rfl

noncomputable def cellularRangeParam (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (n : ℕ) :
    (Fin (boundaryRank (n + 1)) → ℝ) →ₗ[ℝ]
      (cellularDifferential homology boundaryRank (n + 1)).range :=
  (cellularDifferential homology boundaryRank (n + 1)).rangeRestrict.comp
    ((LinearMap.inr ℝ (homology (n + 1))
      ((Fin (boundaryRank (n + 2)) → ℝ) ×
        (Fin (boundaryRank (n + 1)) → ℝ))).comp
      (LinearMap.inr ℝ (Fin (boundaryRank (n + 2)) → ℝ)
        (Fin (boundaryRank (n + 1)) → ℝ)))

theorem cellularRangeParam_bijective (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (n : ℕ) :
    Function.Bijective (cellularRangeParam homology boundaryRank n) := by
  constructor
  · intro v w hvw
    have h := congrArg (fun x => x.1.2.1) hvw
    change v = w at h
    exact h
  · rintro ⟨y, ⟨x, hx⟩⟩
    refine ⟨x.2.2, ?_⟩
    apply Subtype.ext
    change (0, (x.2.2, 0)) = y
    change (0, (x.2.2, 0)) = y at hx
    exact hx

noncomputable def cellularRangeEquiv (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (n : ℕ) :
    (Fin (boundaryRank (n + 1)) → ℝ) ≃ₗ[ℝ]
      (cellularDifferential homology boundaryRank (n + 1)).range :=
  LinearEquiv.ofBijective (cellularRangeParam homology boundaryRank n)
    (cellularRangeParam_bijective homology boundaryRank n)

theorem cellularDifferential_range_finrank (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (boundaryRank_zero : boundaryRank 0 = 0) (j : ℕ) :
    Module.finrank ℝ (cellularDifferential homology boundaryRank j).range =
      boundaryRank j := by
  cases j with
  | zero =>
      rw [cellularDifferential_zero, LinearMap.range_zero, finrank_bot,
        boundaryRank_zero]
  | succ n =>
      rw [← (cellularRangeEquiv homology boundaryRank n).finrank_eq]
      exact Module.finrank_fin_fun ℝ

theorem cellularBoundaryToCycles_range_finrank (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    (boundaryRank : ℕ → ℕ) (boundaryRank_zero : boundaryRank 0 = 0) (j : ℕ) :
    Module.finrank ℝ (cellularBoundaryToCycles homology boundaryRank j).range =
      boundaryRank (j + 1) := by
  calc
    Module.finrank ℝ (cellularBoundaryToCycles homology boundaryRank j).range =
        Module.finrank ℝ
          ((cellularBoundaryToCycles homology boundaryRank j).range.map
            (cellularDifferential homology boundaryRank j).ker.subtype) := by
      rw [Submodule.finrank_map_subtype_eq]
    _ = Module.finrank ℝ
        (LinearMap.range ((cellularDifferential homology boundaryRank j).ker.subtype.comp
          (cellularBoundaryToCycles homology boundaryRank j))) := by
      rw [LinearMap.range_comp]
    _ = Module.finrank ℝ
        (cellularDifferential homology boundaryRank (j + 1)).range := by
      exact congrArg (fun differential => Module.finrank ℝ (LinearMap.range differential))
        (cellularBoundaryToCycles_spec homology boundaryRank j)
    _ = boundaryRank (j + 1) :=
      cellularDifferential_range_finrank homology boundaryRank boundaryRank_zero (j + 1)

noncomputable def cellularChainRankData
    (homology : ℕ → Type u)
    [∀ j, AddCommGroup (homology j)] [∀ j, Module ℝ (homology j)]
    [∀ j, Module.Finite ℝ (homology j)]
    (boundaryRank chainDimension : ℕ → ℕ)
    (boundaryRank_zero : boundaryRank 0 = 0)
    (rank_relation : ∀ j,
      Module.finrank ℝ (homology j) + boundaryRank j + boundaryRank (j + 1) =
        chainDimension j) : ChainRankData homology := by
  let differential := cellularDifferential homology boundaryRank
  let boundaryToCycles := cellularBoundaryToCycles homology boundaryRank
  have chain_finrank (j : ℕ) :
      Module.finrank ℝ (CellularChain homology boundaryRank j) = chainDimension j := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    have := rank_relation j
    omega
  have homology_finrank (j : ℕ) :
      Module.finrank ℝ
          ((differential j).ker ⧸ (boundaryToCycles j).range) =
        Module.finrank ℝ (homology j) := by
    have hquotient := (boundaryToCycles j).range.finrank_quotient_add_finrank
    have hdifferential := (differential j).finrank_range_add_finrank_ker
    have hdifferential_range := cellularDifferential_range_finrank homology boundaryRank
      boundaryRank_zero j
    have hboundary_range := cellularBoundaryToCycles_range_finrank homology boundaryRank
      boundaryRank_zero j
    dsimp only [differential, boundaryToCycles] at hquotient hdifferential ⊢
    rw [hboundary_range] at hquotient
    rw [hdifferential_range, chain_finrank] at hdifferential
    have := rank_relation j
    omega
  exact {
    chain := CellularChain homology boundaryRank
    differential := differential
    differential_zero := cellularDifferential_zero homology boundaryRank
    differential_sq := cellularDifferential_sq homology boundaryRank
    boundaryToCycles := boundaryToCycles
    boundaryToCycles_spec := cellularBoundaryToCycles_spec homology boundaryRank
    chainDimension := chainDimension
    chain_finrank := chain_finrank
    homologyEquiv := fun j => LinearEquiv.ofFinrankEq _ _ (homology_finrank j)
  }

structure MorseCellularStage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) {i : data.FiltrationIndex}
    (stage : MorseModelStage I f data i) where
  boundaryRank : ℕ → ℕ
  boundaryRank_zero : boundaryRank 0 = 0
  homologyFinite : ∀ k, Module.Finite ℝ (AbsoluteSingularHomology stage.space k)
  rank_relation : ∀ k,
    Module.finrank ℝ (AbsoluteSingularHomology stage.space k) +
        boundaryRank k + boundaryRank (k + 1) = stageCellCount stage k

noncomputable def MorseCellularStage.chainRankData
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {i : data.FiltrationIndex}
    {stage : MorseModelStage I f data i}
    (cellular : MorseCellularStage I f hf data stage) :
    ChainRankData (fun k => AbsoluteSingularHomology stage.space k) := by
  letI : ∀ k, Module.Finite ℝ (AbsoluteSingularHomology stage.space k) :=
    cellular.homologyFinite
  exact cellularChainRankData
    (fun k => AbsoluteSingularHomology stage.space k)
    cellular.boundaryRank (stageCellCount stage)
    cellular.boundaryRank_zero cellular.rank_relation

abbrev StageDegreeLabels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {data : CriticalValueFiltration I f} {i : data.FiltrationIndex}
    (stage : MorseModelStage I f data i) (k : ℕ) :=
  {x : CriticalPointLabel I f // x ∈ stage.labels ∧ stage.cellDimension x = k}

@[reducible] noncomputable def stageDegreeLabelsFintype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f)
    {data : CriticalValueFiltration I f} {i : data.FiltrationIndex}
    (stage : MorseModelStage I f data i) (k : ℕ) :
    Fintype (StageDegreeLabels stage k) := by
  letI := criticalPointFintype hf
  exact Fintype.ofFinite _

noncomputable def MorseCellularStage.cellBasisEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {i : data.FiltrationIndex}
    {stage : MorseModelStage I f data i}
    (cellular : MorseCellularStage I f hf data stage) (k : ℕ) :
    CellularChain (fun j => AbsoluteSingularHomology stage.space j)
        cellular.boundaryRank k ≃ₗ[ℝ]
      StageDegreeLabels stage k →₀ ℝ := by
  classical
  letI : ∀ j, Module.Finite ℝ (AbsoluteSingularHomology stage.space j) :=
    cellular.homologyFinite
  letI := criticalPointFintype hf
  letI : Fintype (StageDegreeLabels stage k) :=
    stageDegreeLabelsFintype hf stage k
  have hcard : Fintype.card (StageDegreeLabels stage k) = stageCellCount stage k := by
    rw [Fintype.card_subtype]
    unfold stageCellCount
    congr 1
    ext x
    simp
  apply LinearEquiv.ofFinrankEq
  calc
    Module.finrank ℝ
        (CellularChain (fun j => AbsoluteSingularHomology stage.space j)
          cellular.boundaryRank k) = stageCellCount stage k := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      change Module.finrank ℝ (AbsoluteSingularHomology stage.space k) +
          (cellular.boundaryRank (k + 1) + cellular.boundaryRank k) =
        stageCellCount stage k
      have hrank := cellular.rank_relation k
      omega
    _ = Module.finrank ℝ (StageDegreeLabels stage k →₀ ℝ) := by
      rw [Module.finrank_finsupp_self]
      exact hcard.symm

noncomputable instance emptyHomologyFinite (n : ℕ) :
    Module.Finite ℝ (AbsoluteSingularHomology (TopCat.of PEmpty) n) := by
  by_cases hn : n = 0
  · subst n
    let equivalence : AbsoluteSingularHomology (TopCat.of PEmpty) 0 ≅
        ∐ fun _ : PEmpty => ModuleCat.of ℝ ℝ := by
      change (((singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of PEmpty)) ≅ _
      exact singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) (TopCat.of PEmpty)
    exact FiniteDimensional.of_injective equivalence.toLinearEquiv.toLinearMap
      equivalence.toLinearEquiv.injective
  · letI : Subsingleton (AbsoluteSingularHomology (TopCat.of PEmpty) n) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat.{0} ℝ) n (ModuleCat.of ℝ ℝ) (TopCat.of PEmpty) hn)
    exact FiniteDimensional.of_surjective
      (0 : ℝ →ₗ[ℝ] AbsoluteSingularHomology (TopCat.of PEmpty) n)
      (fun y => ⟨0, Subsingleton.elim _ _⟩)

theorem emptyHomology_finrank (n : ℕ) :
    Module.finrank ℝ (AbsoluteSingularHomology (TopCat.of PEmpty) n) = 0 := by
  by_cases hn : n = 0
  · subst n
    let equivalence : AbsoluteSingularHomology (TopCat.of PEmpty) 0 ≅
        ∐ fun _ : PEmpty => ModuleCat.of ℝ ℝ := by
      change (((singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of PEmpty)) ≅ _
      exact singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) (TopCat.of PEmpty)
    rw [equivalence.toLinearEquiv.finrank_eq]
    rw [(ModuleCat.coprodIsoDirectSum
      (fun _ : PEmpty => ModuleCat.of ℝ ℝ)).toLinearEquiv.finrank_eq]
    rw [Module.finrank_directSum]
    simp
  · let hzero := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℝ) n (ModuleCat.of ℝ ℝ) (TopCat.of PEmpty) hn
    letI : Subsingleton (AbsoluteSingularHomology (TopCat.of PEmpty) n) :=
      ModuleCat.subsingleton_of_isZero hzero
    rw [Module.finrank_eq_zero_iff]
    intro x
    exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩

noncomputable def initialStage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    MorseCellularStage I f hf data (lowerTerminalStage data) where
  boundaryRank := 0
  boundaryRank_zero := rfl
  homologyFinite := emptyHomologyFinite
  rank_relation := by
    intro k
    change Module.finrank ℝ
        (AbsoluteSingularHomology (TopCat.of PEmpty) k) + 0 + 0 = 0
    rw [emptyHomology_finrank]

noncomputable def extendBoundaryRank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) (boundaryRank : ℕ → ℕ) : ℕ → ℕ
  | 0 => boundaryRank 0
  | n + 1 => boundaryRank (n + 1) +
      Module.finrank ℝ (LinearMap.range (relativeConnecting step.pair n).hom)

set_option backward.isDefEq.respectTransparency false in
noncomputable def extendStage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge)
    (source : MorseCellularStage I f hf data step.source) :
    MorseCellularStage I f hf data step.target := by
  let nextBoundaryRank := extendBoundaryRank step source.boundaryRank
  have targetFinite (k : ℕ) :
      Module.Finite ℝ (AbsoluteSingularHomology step.target.space k) := by
    letI : Module.Finite ℝ (AbsoluteSingularHomology step.pair.snd k) := by
      change Module.Finite ℝ (AbsoluteSingularHomology step.source.space k)
      exact source.homologyFinite k
    letI : Module.Finite ℝ (RelativeSingularHomology step.pair k) :=
      stepRelativeHomologyFinite step k
    change Module.Finite ℝ (AbsoluteSingularHomology step.pair.fst k)
    exact finite_middle_of_exact
      (HomologicalComplex.homologyMap (pairChainMap step.pair) k).hom
      (HomologicalComplex.homologyMap (relativeProjection step.pair) k).hom
      (exact_subspace_total step.pair k)
  refine {
    boundaryRank := nextBoundaryRank
    boundaryRank_zero := by
      simpa [nextBoundaryRank, extendBoundaryRank] using source.boundaryRank_zero
    homologyFinite := targetFinite
    rank_relation := ?_
  }
  intro k
  letI : Module.Finite ℝ (AbsoluteSingularHomology step.pair.snd k) := by
    change Module.Finite ℝ (AbsoluteSingularHomology step.source.space k)
    exact source.homologyFinite k
  letI : Module.Finite ℝ (AbsoluteSingularHomology step.pair.fst k) := by
    change Module.Finite ℝ (AbsoluteSingularHomology step.target.space k)
    exact targetFinite k
  letI : Module.Finite ℝ (RelativeSingularHomology step.pair k) :=
    stepRelativeHomologyFinite step k
  have hsource := source.rank_relation k
  have hrelative := morseModelStepRelativeHomology_finrank step k
  have hcells := step_cellCount step k
  cases k with
  | zero =>
      have hles := finrank_middle_of_exact_four
        (relativeConnecting step.pair 0).hom
        (HomologicalComplex.homologyMap (pairChainMap step.pair) 0).hom
        (HomologicalComplex.homologyMap (relativeProjection step.pair) 0).hom
        (exact_relative_subspace step.pair 0)
        (exact_subspace_total step.pair 0)
        (relativeProjection_zero_surjective step.pair)
      have htarget :
          Module.finrank ℝ (AbsoluteSingularHomology step.pair.fst 0) =
            Module.finrank ℝ (AbsoluteSingularHomology step.target.space 0) := rfl
      have hsourceSpace :
          Module.finrank ℝ (AbsoluteSingularHomology step.pair.snd 0) =
            Module.finrank ℝ (AbsoluteSingularHomology step.source.space 0) := rfl
      rw [htarget, hsourceSpace] at hles
      rw [hrelative] at hles
      simp only [nextBoundaryRank, extendBoundaryRank]
      omega
  | succ n =>
      letI : Module.Finite ℝ (RelativeSingularHomology step.pair (n + 1)) :=
        stepRelativeHomologyFinite step (n + 1)
      have hles := finrank_middle_of_exact_five
        (relativeConnecting step.pair (n + 1)).hom
        (HomologicalComplex.homologyMap (pairChainMap step.pair) (n + 1)).hom
        (HomologicalComplex.homologyMap (relativeProjection step.pair) (n + 1)).hom
        (relativeConnecting step.pair n).hom
        (exact_relative_subspace step.pair (n + 1))
        (exact_subspace_total step.pair (n + 1))
        (exact_total_relative step.pair n)
      have htarget :
          Module.finrank ℝ (AbsoluteSingularHomology step.pair.fst (n + 1)) =
            Module.finrank ℝ
              (AbsoluteSingularHomology step.target.space (n + 1)) := rfl
      have hsourceSpace :
          Module.finrank ℝ (AbsoluteSingularHomology step.pair.snd (n + 1)) =
            Module.finrank ℝ
              (AbsoluteSingularHomology step.source.space (n + 1)) := rfl
      rw [htarget, hsourceSpace] at hles
      rw [hrelative] at hles
      simp only [nextBoundaryRank, extendBoundaryRank]
      omega

noncomputable def cellularStageNat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    ∀ (n : ℕ) (hn : n < 2 * data.values.card + 2),
      MorseCellularStage I f hf data (morseModelStageNat hf data n hn)
  | 0, _ => initialStage hf data
  | n + 1, hn =>
      extendStage
        (MorseModelStep.ofSource hf data ⟨n, by omega⟩
          (morseModelStageNat hf data n (by omega))
          (data.semanticTransitionOfSuccLt n hn))
        (cellularStageNat hf data n (by omega))

noncomputable def cellularStageAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (i : data.FiltrationIndex) :
    MorseCellularStage I f hf data (morseModelStageAt hf data i) :=
  cellularStageNat hf data i.1 i.2

noncomputable def criticalDegreeEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (k : ℕ) :
    {x : CriticalPointLabel I f // morseIndex I f x.1 = k} ≃
      {x : M // IsCriticalPoint I f x ∧ morseIndex I f x = k} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem terminal_cellCount
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (k : ℕ) :
    stageCellCount (morseModelStageAt hf data data.upperTerminalIndex) k =
      morseCount I f k := by
  classical
  letI := criticalPointFintype hf
  let criticalDegree : Set M :=
    {x | IsCriticalPoint I f x ∧ morseIndex I f x = k}
  have criticalDegree_finite : criticalDegree.Finite :=
    hf.critical_finite.subset (fun _ hx => hx.1)
  letI : Fintype criticalDegree := criticalDegree_finite.fintype
  have hlabels :
      (morseModelStageAt hf data data.upperTerminalIndex).labels =
        criticalPointLabels hf :=
    (morseModelFiltration hf data).terminal_labels
  have hdimension :
      (morseModelStageAt hf data data.upperTerminalIndex).cellDimension =
        fun x => morseIndex I f x.1 := by
    funext x
    exact morseModelStageAt_cellDimension hf data data.upperTerminalIndex x
  rw [stageCellCount, hlabels, hdimension]
  calc
    ((criticalPointLabels hf).filter fun x => morseIndex I f x.1 = k).card =
        Fintype.card {x : CriticalPointLabel I f // morseIndex I f x.1 = k} := by
      rw [Fintype.card_subtype]
      simp [criticalPointLabels]
    _ = Fintype.card criticalDegree :=
      Fintype.card_congr (criticalDegreeEquiv I f k)
    _ = criticalDegree.ncard := Set.fintypeCard_eq_ncard criticalDegree
    _ = morseCount I f k := rfl

noncomputable def terminalHomologyEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (k : ℕ) :
    AbsoluteSingularHomology
        (morseModelStageAt hf data data.upperTerminalIndex).space k ≃ₗ[ℝ]
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) :=
  (homotopyEquivAbsoluteHomologyIso
    (morseModelFiltration hf data).terminal_equivalence k).toLinearEquiv

noncomputable def terminalChainRankData
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) :
    ChainRankData (fun k => AbsoluteSingularHomology
      (morseModelStageAt hf data data.upperTerminalIndex).space k) :=
  (cellularStageAt hf data data.upperTerminalIndex).chainRankData

theorem terminal_chain_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (k : ℕ) :
    Module.finrank ℝ ((terminalChainRankData hf data).chain k) =
      morseCount I f k := by
  rw [(terminalChainRankData hf data).chain_finrank]
  exact terminal_cellCount hf data k

noncomputable def terminalCellularHomologyEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (k : ℕ) :
    (((terminalChainRankData hf data).differential k).ker ⧸
        ((terminalChainRankData hf data).boundaryToCycles k).range) ≃ₗ[ℝ]
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) :=
  ((terminalChainRankData hf data).homologyEquiv k).trans
    (terminalHomologyEquiv hf data k)

theorem terminal_rank_relation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f)
    (data : CriticalValueFiltration I f) (k : ℕ) :
    bettiNumber M k +
        (cellularStageAt hf data data.upperTerminalIndex).boundaryRank k +
        (cellularStageAt hf data data.upperTerminalIndex).boundaryRank (k + 1) =
      morseCount I f k := by
  have hrank :=
    (cellularStageAt hf data data.upperTerminalIndex).rank_relation k
  rw [(terminalHomologyEquiv hf data k).finrank_eq,
    terminal_cellCount hf data k] at hrank
  exact hrank

end MorseCellular

end

end Submission
