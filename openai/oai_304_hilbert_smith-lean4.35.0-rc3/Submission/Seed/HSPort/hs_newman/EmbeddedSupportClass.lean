-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/EmbeddedSupportClass.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.OpenDegreeBridge
public import Submission.Seed.HSPort.hs_newman.RelativeLocalization

/-!
# Compact relative classes on openly embedded source domains

This adapter allows the source to be a nested subtype, while the degree
construction uses its image in ambient Euclidean space.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Topology Mathoverflow1973 SingularMayerVietoris

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Relative

variable {X E : Type} [TopologicalSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The homeomorphism onto an open embedding's range is a homeomorphism of
pairs for every support set. -/
theorem embedding_support_pair (i : C(X, E)) (hi : IsOpenEmbedding i) (K : Set X) (x : X) :
    x ∈ Kᶜ ↔ hi.isEmbedding.toHomeomorph x ∈
      ((Subtype.val : range i → E) ⁻¹' (i '' K)ᶜ) := by
  change x ∉ K ↔ i x ∉ i '' K
  rw [hi.injective.mem_set_image]

/-- Relative transport to the embedding's open range. -/
@[expose] def embeddedSupportEquiv (i : C(X, E)) (hi : IsOpenEmbedding i) (K : Set X) (n : ℕ) :
    homology Kᶜ n ≃ₗ[ℤ] homology ((Subtype.val : range i → E) ⁻¹' (i '' K)ᶜ) n :=
  homeomorphEquiv hi.isEmbedding.toHomeomorph Kᶜ _ (embedding_support_pair i hi K) n

/-- The absolute class restricted to a compact set in an openly embedded source. -/
@[expose] def embeddedSupportClass (i : C(X, E)) (hi : IsOpenEmbedding i)
    (K : Set X) (hK : IsCompact K) (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homology Kᶜ n :=
  (embeddedSupportEquiv i hi K n).symm
    (openSupportClass (i '' K) (range i) (hK.image i.continuous) hi.isOpen_range
      (image_subset_range i K) n a)

theorem embedding_complement_mapsTo (i : C(X, E)) (hi : IsOpenEmbedding i) (K : Set X) :
    MapsTo i Kᶜ (i '' K)ᶜ := by
  intro x hx
  simpa only [mem_compl_iff, hi.injective.mem_set_image] using hx

/-- Pushing the embedded class into Euclidean space recovers the ambient class. -/
theorem embeddedSupportClass_push (i : C(X, E)) (hi : IsOpenEmbedding i)
    (K : Set X) (hK : IsCompact K) (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homologyMap i Kᶜ (i '' K)ᶜ (embedding_complement_mapsTo i hi K) n
      (embeddedSupportClass i hi K hK n a) = compactSupportClass (i '' K) (hK.image i.continuous) n a := by
  have hclass := (embeddedSupportEquiv i hi K n).apply_symm_apply
    (openSupportClass (i '' K) (range i) (hK.image i.continuous) hi.isOpen_range
      (image_subset_range i K) n a)
  have hpush := congrArg
    (homologyMap (subtypeMap (range i)) ((Subtype.val : range i → E) ⁻¹' (i '' K)ᶜ)
      (i '' K)ᶜ (excisionMapsTo (i '' K)ᶜ (range i)) n) hclass
  rw [openSupportClass_push] at hpush
  change homologyMap (subtypeMap (range i)) _ _ _ n
    (homologyMap (hi.isEmbedding.toHomeomorph : C(X, range i)) Kᶜ _ _ n
      (embeddedSupportClass i hi K hK n a)) = _ at hpush
  rw [← LinearMap.comp_apply, homologyMap_comp] at hpush
  exact hpush

/-- Its pushforward to the compactification is the absolute-to-relative class. -/
theorem embeddedSupportClass_push_compactification (i : C(X, E)) (hi : IsOpenEmbedding i)
    (K : Set X) (hK : IsCompact K) (n : ℕ) (a : SingularHomology (OnePoint E) n) :
    homologyMap ((finiteInclusion : C(E, OnePoint E)).comp i) Kᶜ (OnePoint.some '' (i '' K))ᶜ
      ((finiteInclusion_mapsTo (i '' K)).comp (embedding_complement_mapsTo i hi K)) n
      (embeddedSupportClass i hi K hK n a) = toRelative (OnePoint.some '' (i '' K))ᶜ n a := by
  rw [← homologyMap_comp i finiteInclusion Kᶜ (i '' K)ᶜ _
    (embedding_complement_mapsTo i hi K) (finiteInclusion_mapsTo (i '' K)) n,
    LinearMap.comp_apply, embeddedSupportClass_push, compactSupportClass_push]

/-- Localizing and then pushing the embedded class recovers its ambient local class. -/
theorem embeddedSupportClass_localize (i : C(X, E)) (hi : IsOpenEmbedding i)
    (K : Set X) (hK : IsCompact K) (x : X) (hx : x ∈ K) (k : ℕ)
    (a : SingularHomology (OnePoint E) (k + 2)) :
    homologyMap i ({x}ᶜ) ({i x}ᶜ) (fun y hy hiy => hy (hi.injective hiy)) (k + 2)
      (localizePoint x hx (k + 2) (embeddedSupportClass i hi K hK (k + 2) a)) =
        euclideanAbsoluteEquiv (i x) k a := by
  rw [← compactSupportClass_localize (i '' K) (hK.image i.continuous) (i x)
    (mem_image_of_mem i hx) k a, ← embeddedSupportClass_push i hi K hK (k + 2) a]
  change homologyMap i ({x}ᶜ) ({i x}ᶜ) _ (k + 2)
    (homologyMap (ContinuousMap.id X) Kᶜ ({x}ᶜ) _ (k + 2) _) = _
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- The embedded oriented class has the standard Euclidean point generators. -/
theorem embeddedSupportClass_oriented (n : ℕ)
    (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i)
    (K : Set X) (hK : IsCompact K) (x : X) (hx : x ∈ K) :
    homologyMap i ({x}ᶜ) ({i x}ᶜ) (fun y hy hiy => hy (hi.injective hiy)) (n + 2)
      (localizePoint x hx (n + 2)
        (embeddedSupportClass i hi K hK (n + 2) ((orientedEuclideanCoordinate n).symm 1))) =
        pointClass n (i x) := by
  rw [embeddedSupportClass_localize i hi K hK x hx, euclideanAbsoluteEquiv_generator]

/-- The relative degree pushforward may be computed on an openly embedded
source, including nested subtype domains. -/
theorem embedded_relative_degree_factor {Y : Type} [TopologicalSpace Y]
    (i : C(X, E)) (hi : IsOpenEmbedding i) (K : Set X) (hK : IsCompact K)
    (D : C(OnePoint E, OnePoint E)) (t : OnePoint E)
    (hD : MapsTo D (OnePoint.some '' (i '' K))ᶜ ({t}ᶜ))
    (g : C(X, Y)) (R : Set Y) (hg : MapsTo g Kᶜ R)
    (q : C(Y, OnePoint E)) (hq : MapsTo q R ({t}ᶜ))
    (heq : D.comp (finiteInclusion.comp i) = q.comp g) (n : ℕ)
    (a : SingularHomology (OnePoint E) n) :
    homologyMap D (OnePoint.some '' (i '' K))ᶜ ({t}ᶜ) hD n
      (toRelative (OnePoint.some '' (i '' K))ᶜ n a) =
    homologyMap q R ({t}ᶜ) hq n
      (homologyMap g Kᶜ R hg n (embeddedSupportClass i hi K hK n a)) := by
  rw [← embeddedSupportClass_push_compactification i hi K hK n a]
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  simp only [heq]

/-- Divisibility of the embedded source pushforward implies degree divisibility. -/
theorem dvd_localDegree_of_embeddedSupport_pushforward {Y : Type} [TopologicalSpace Y]
    {W : Set E} {f : C(closure W, E)} {y : E} (D : CompactifiedLocalMap W f y)
    (i : C(X, E)) (hi : IsOpenEmbedding i) (K : Set X) (hK : IsCompact K)
    (hD : MapsTo D.map (OnePoint.some '' (i '' K))ᶜ ({((0 : E) : OnePoint E)}ᶜ))
    (g : C(X, Y)) (R : Set Y) (hg : MapsTo g Kᶜ R)
    (q : C(Y, OnePoint E)) (hq : MapsTo q R ({((0 : E) : OnePoint E)}ᶜ))
    (heq : D.map.comp (finiteInclusion.comp i) = q.comp g)
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2)) (p : ℤ)
    (hdiv : ∃ c : homology R (k + 2), homologyMap g Kᶜ R hg (k + 2)
      (embeddedSupportClass i hi K hK (k + 2) (e.symm 1)) = p • c) : p ∣ D.degree e := by
  obtain ⟨c, hc⟩ := hdiv
  apply dvd_localDegree_of_relative_pushforward D _ hD k e p
  refine ⟨homologyMap q R _ hq (k + 2) c, ?_⟩
  rw [embedded_relative_degree_factor i hi K hK D.map _ hD g R hg q hq heq, hc]
  exact map_zsmul _ p c

/-- Excision identifies the local group along any open embedding. -/
def openEmbeddingPointEquiv {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (i : C(X, Y)) (hi : IsOpenEmbedding i) (x : X) (n : ℕ) :
    homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] homology ({i x}ᶜ : Set Y) n := by
  have hpair : ∀ y : X, y ∈ ({x}ᶜ : Set X) ↔ hi.isEmbedding.toHomeomorph y ∈
      ((Subtype.val : range i → Y) ⁻¹' ({i x}ᶜ)) := by
    intro y
    change y ≠ x ↔ i y ≠ i x
    exact hi.injective.ne_iff.symm
  have hcover : ({i x}ᶜ : Set Y) ∪ range i = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y = i x
    · exact Or.inr ⟨x, hy.symm⟩
    · exact Or.inl hy
  exact (homeomorphEquiv hi.isEmbedding.toHomeomorph ({x}ᶜ)
    ((Subtype.val : range i → Y) ⁻¹' ({i x}ᶜ)) hpair n).trans
      (excisionEquiv ({i x}ᶜ) (range i) isClosed_singleton.isOpen_compl hi.isOpen_range hcover n)

lemma openEmbeddingPointEquiv_apply {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (i : C(X, Y)) (hi : IsOpenEmbedding i) (x : X) (n : ℕ)
    (a : homology ({x}ᶜ : Set X) n) :
    openEmbeddingPointEquiv i hi x n a =
      homologyMap i ({x}ᶜ) ({i x}ᶜ) (fun y hy hiy => hy (hi.injective hiy)) n a := by
  unfold openEmbeddingPointEquiv
  change homologyMap (subtypeMap (range i)) ((Subtype.val : range i → Y) ⁻¹' ({i x}ᶜ))
    ({i x}ᶜ) _ n (homologyMap (hi.isEmbedding.toHomeomorph : C(X, range i)) ({x}ᶜ)
      ((Subtype.val : range i → Y) ⁻¹' ({i x}ᶜ)) _ n a) = _
  rw [← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- Standard local coordinates on an arbitrary openly embedded Euclidean source. -/
@[expose] def embeddedEuclideanCoordinate (n : ℕ)
    (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i) (x : X) :
    homology ({x}ᶜ : Set X) (n + 2) ≃ₗ[ℤ] ℤ :=
  (openEmbeddingPointEquiv i hi x (n + 2)).trans (pointEquiv n (i x))

theorem embeddedSupportClass_generator (n : ℕ)
    (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i)
    (K : Set X) (hK : IsCompact K) (x : X) (hx : x ∈ K) :
    localizePoint x hx (n + 2)
      (embeddedSupportClass i hi K hK (n + 2) ((orientedEuclideanCoordinate n).symm 1)) =
        (embeddedEuclideanCoordinate n i hi x).symm 1 := by
  apply (embeddedEuclideanCoordinate n i hi x).injective
  rw [LinearEquiv.apply_symm_apply]
  change pointEquiv n (i x) (openEmbeddingPointEquiv i hi x (n + 2) _) = 1
  rw [openEmbeddingPointEquiv_apply, embeddedSupportClass_oriented n i hi K hK x hx,
    pointEquiv_pointClass]

/-- The embedded coordinate family has compact local representatives. -/
theorem embeddedEuclideanCoordinate_compactlyRepresented [LocallyCompactSpace X] (n : ℕ)
    (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i) :
    ∀ x : X, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x ∧ ∃ a : homology Kᶜ (n + 2),
      ∀ y (hy : y ∈ K), localizePoint y hy (n + 2) a =
        (embeddedEuclideanCoordinate n i hi y).symm 1 := by
  intro x
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds x
  exact ⟨K, hK, hKn,
    embeddedSupportClass i hi K hK (n + 2) ((orientedEuclideanCoordinate n).symm 1),
    fun y hy => embeddedSupportClass_generator n i hi K hK y hy⟩

/-- Local excision along open embeddings respects composition. -/
theorem openEmbeddingPointEquiv_comp {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space Y] [T1Space Z] (j : C(X, Y)) (hj : IsOpenEmbedding j)
    (i : C(Y, Z)) (hi : IsOpenEmbedding i) (x : X) (n : ℕ)
    (a : homology ({x}ᶜ : Set X) n) :
    openEmbeddingPointEquiv (i.comp j) (hi.comp hj) x n a =
      openEmbeddingPointEquiv i hi (j x) n (openEmbeddingPointEquiv j hj x n a) := by
  rw [openEmbeddingPointEquiv_apply, openEmbeddingPointEquiv_apply, openEmbeddingPointEquiv_apply]
  rw [← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- The standard local coordinate is compatible with restriction along an open embedding. -/
theorem embeddedEuclideanCoordinate_comp {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (n : ℕ) (j : C(X, Y)) (hj : IsOpenEmbedding j)
    (i : C(Y, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i)
    (x : X) (a : homology ({x}ᶜ : Set X) (n + 2)) :
    embeddedEuclideanCoordinate n (i.comp j) (hi.comp hj) x a =
      embeddedEuclideanCoordinate n i hi (j x) (openEmbeddingPointEquiv j hj x (n + 2) a) := by
  change pointEquiv n (i (j x)) (openEmbeddingPointEquiv (i.comp j) (hi.comp hj) x (n + 2) a) = _
  rw [openEmbeddingPointEquiv_comp]
  rfl

/-- Consequently the chosen point generators are compatible with open restriction. -/
theorem embeddedEuclideanGenerator_comp {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (n : ℕ) (j : C(X, Y)) (hj : IsOpenEmbedding j)
    (i : C(Y, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i) (x : X) :
    openEmbeddingPointEquiv j hj x (n + 2)
      ((embeddedEuclideanCoordinate n (i.comp j) (hi.comp hj) x).symm 1) =
        (embeddedEuclideanCoordinate n i hi (j x)).symm 1 := by
  apply (embeddedEuclideanCoordinate n i hi (j x)).injective
  rw [LinearEquiv.apply_symm_apply, ← embeddedEuclideanCoordinate_comp,
    LinearEquiv.apply_symm_apply]

end Submission.Seed.HSPort.hs_newman.Relative
