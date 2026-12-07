import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CompactSheetAgreement
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceLifting

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- Finitely many local sheets glue in every open set that contains a single
compact collection of paths and comparison homotopies. -/
theorem finite_chart_lifting_support {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [SimplyConnectedSpace X]
    {ι : Type*} [Fintype ι] (D : ι → BufferedCoverDomain X)
    (a : X) (p : ∀ i, Path a (D i).center)
    (V : TopologicalSpace.Opens X) (hV : (V : Set X) ⊆ ⋃ i, (D i).inner) :
    ∃ L : Set X, IsCompact L ∧ (V : Set X) ⊆ L ∧ a ∈ L ∧
      ∀ U : TopologicalSpace.Opens X, L ⊆ U →
        ∃ (ha : a ∈ U) (σ : V → PathCover (⟨a, ha⟩ : U)),
          Continuous σ ∧ ∀ x, (σ x).proj.val = x.val := by
  classical
  choose K hK hAgree using fun i j => exists_compact_sheet_agreement (D i) (D j) (p i) (p j)
  let M : ι → Set X := fun i => closure (D i).outer.carrier ∪ range (p i)
  let L : Set X := {a} ∪ ((⋃ i, M i) ∪ ⋃ i, ⋃ j, K i j)
  have hLc : IsCompact L := isCompact_singleton.union
    ((isCompact_iUnion fun i => (D i).outerCompact.union (isCompact_range (p i).continuous)).union
      (isCompact_iUnion fun i => isCompact_iUnion fun j => hK i j))
  have hML (i : ι) : M i ⊆ L := fun _ hx => Or.inr (Or.inl (mem_iUnion.mpr ⟨i, hx⟩))
  have hKL (i j : ι) : K i j ⊆ L :=
    fun _ hx => Or.inr (Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hx⟩⟩))
  have hVL : (V : Set X) ⊆ L := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hV hx)
    exact hML i (Or.inl (subset_closure ((D i).inner_subset hxi)))
  refine ⟨L, hLc, hVL, Or.inl rfl, ?_⟩
  intro U hLU
  have ha : a ∈ U := hLU (Or.inl rfl)
  have hDU (i : ι) : (D i).outer.carrier ⊆ U :=
    fun x hx => hLU (hML i (Or.inl (subset_closure hx)))
  have hpU (i : ι) (t : unitInterval) : p i t ∈ U :=
    hLU (hML i (Or.inr (mem_range_self t)))
  let C (i : ι) := (D i).restrictedChart (p i) U ha (hDU i) (hpU i)
  have hIndex (x : V) : ∃ i, x.val ∈ (D i).inner := mem_iUnion.mp (hV x.property)
  let index (x : V) : ι := (hIndex x).choose
  have hindex (x : V) : x.val ∈ (D (index x)).inner := (hIndex x).choose_spec
  let σ : V → PathCover (⟨a, ha⟩ : U) := fun x =>
    (C (index x)).insert
      ⟨⟨x.val, hDU _ ((D _).inner_subset (hindex x))⟩, (D _).inner_subset (hindex x)⟩
  have hs (i : ι) (x : V) (hx : x.val ∈ (D i).inner) :
      σ x = (C i).insert ⟨⟨x.val, hDU i ((D i).inner_subset hx)⟩, (D i).inner_subset hx⟩ :=
    hAgree (index x) i U ha (hDU _) (hDU _) (hpU _) (hpU _)
      ((hKL (index x) i).trans hLU) x.val (hindex x) hx
  refine ⟨ha, σ, ?_, fun _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := index x
  let W : Set V := Subtype.val ⁻¹' (D i).inner
  have hWo : IsOpen W := (D i).innerOpen.preimage continuous_subtype_val
  have hxW : x ∈ W := hindex x
  let g : W → (C i).domain.carrier := fun y =>
    ⟨⟨y.val.val, hDU i ((D i).inner_subset y.property)⟩, (D i).inner_subset y.property⟩
  have hg : Continuous g := by
    exact ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hσW : Continuous (W.domRestrict σ) := by
    have he : W.domRestrict σ = (C i).insert ∘ g := by
      funext y
      exact hs i y.val y.property
    rw [he]
    exact (C i).continuous_insert.comp hg
  exact (continuousOn_iff_continuous_restrict.mpr hσW).continuousAt (hWo.mem_nhds hxW)

/-- In a simply connected complex surface, a neighborhood of any compact set
lifts to the universal cover of every sufficiently large relatively compact
open domain. No simply connected exhaustion is assumed. -/
theorem exists_compact_neighborhood_lifting_support
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [SimplyConnectedSpace X] (a : X) {K : Set X} (hK : IsCompact K) :
    ∃ (V : TopologicalSpace.Opens X) (L : Set X), K ⊆ V ∧
      IsCompact (closure (V : Set X)) ∧ IsCompact L ∧ (V : Set X) ⊆ L ∧ a ∈ L ∧
      ∀ U : TopologicalSpace.Opens X, L ⊆ U →
        ∃ (ha : a ∈ U) (σ : V → PathCover (⟨a, ha⟩ : U)),
          Continuous σ ∧ ∀ x, (σ x).proj.val = x.val := by
  classical
  obtain ⟨ι, hι, D, hD⟩ := exists_finite_bufferedCoverDomain hK
  letI : Fintype ι := hι
  let V : TopologicalSpace.Opens X := ⟨⋃ i, (D i).inner, isOpen_iUnion fun i => (D i).innerOpen⟩
  let p (i : ι) := PathConnectedSpace.somePath a (D i).center
  obtain ⟨L, hLc, hVL, haL, hLift⟩ := finite_chart_lifting_support D a p V subset_rfl
  refine ⟨V, L, hD, ?_, hLc, hVL, haL, hLift⟩
  have hc : IsCompact (⋃ i, closure (D i).inner) := isCompact_iUnion fun i => (D i).innerCompact
  exact hc.of_isClosed_subset isClosed_closure
    (closure_minimal (iUnion_mono fun _ => subset_closure) hc.isClosed)


/-- A section of the holomorphic universal projection over an open subset
is automatically holomorphic. -/
theorem PathCover.section_holomorphic
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U V : TopologicalSpace.Opens X} [ConnectedSpace U] (hVU : V ≤ U)
    (a : U) {σ : V → PathCover a} (hσ : Continuous σ)
    (hs : ∀ x, (σ x).proj.val = x.val) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω σ := by
  apply holomorphic_of_continuous_lift (contMDiff_proj a) (mfderiv_proj_ne_zero a)
    (contMDiff_inclusion hVU) hσ
  funext x
  exact Subtype.ext (hs x)

/-- A section over an open subset is an embedding. -/
theorem PathCover.section_isEmbedding
    {X : Type*} [TopologicalSpace X] {U V : TopologicalSpace.Opens X}
    (a : U) {σ : V → PathCover a} (hσ : Continuous σ)
    (hs : ∀ x, (σ x).proj.val = x.val) : Topology.IsEmbedding σ := by
  apply Topology.IsEmbedding.of_comp hσ
    (continuous_subtype_val.comp (continuous_proj a))
  have he : (Subtype.val ∘ PathCover.proj) ∘ σ = (Subtype.val : V → X) := funext hs
  rw [he]
  exact Topology.IsEmbedding.subtypeVal

/-- Every compact set in a simply connected complex surface is contained
in a connected precompact domain that lifts into the universal cover of
another connected precompact domain. -/
theorem exists_lift_to_precompact_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [SimplyConnectedSpace X] (a : X) {K : Set X} (hK : IsCompact K) :
    ∃ (V U : TopologicalSpace.Opens X), K ⊆ V ∧ a ∈ V ∧ V ≤ U ∧
      IsConnected (V : Set X) ∧ IsConnected (U : Set X) ∧
      IsCompact (closure (V : Set X)) ∧ IsCompact (closure (U : Set X)) ∧
      ∃ (ha : a ∈ U) (σ : V → PathCover (⟨a, ha⟩ : U)),
        Continuous σ ∧ ∀ x, (σ x).proj.val = x.val := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨V₀, hV₀o, hV₀c, hV₀k, haV₀, hKV₀⟩ :=
    exists_precompact_connected_open_superset a hK
  let V : TopologicalSpace.Opens X := ⟨V₀, hV₀o⟩
  obtain ⟨W, L, hclVW, -, hLc, hWL, haL, hLift⟩ :=
    exists_compact_neighborhood_lifting_support a hV₀k
  have hVW : V ≤ W := subset_closure.trans hclVW
  obtain ⟨U₀, hU₀o, hU₀c, hU₀k, haU₀, hLU₀⟩ :=
    exists_precompact_connected_open_superset a hLc
  let U : TopologicalSpace.Opens X := ⟨U₀, hU₀o⟩
  obtain ⟨ha, σ, hσ, hs⟩ := hLift U hLU₀
  refine ⟨V, U, hKV₀, haV₀, hVW.trans (hWL.trans hLU₀),
    hV₀c, hU₀c, hV₀k, hU₀k, ha, σ ∘ TopologicalSpace.Opens.inclusion hVW,
    hσ.comp (continuous_inclusion hVW), ?_⟩
  intro x
  exact hs (TopologicalSpace.Opens.inclusion hVW x)

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
