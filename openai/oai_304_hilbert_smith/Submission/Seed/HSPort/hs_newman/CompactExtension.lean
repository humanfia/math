-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/CompactExtension.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Mathlib
import all LeanPool.HopfProblem.Recognition.Smale8

/-!
# Compactly supported maps on one-point compactifications

Gluing over a relatively compact open set gives the continuous compactified maps
used to define local degree. The closed-cover gluing theorem is imported from
`LeanPool.HopfProblem.Recognition.Smale8`.
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set
open Mathoverflow1973

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Y]

/-- Extend a map on the compact closure of an open set by its constant boundary
value, including the point at infinity. -/
theorem exists_compactified_extension (W : Set X) (hWo : IsOpen W)
    (hK : IsCompact (closure W)) (F : C(closure W, Y)) (b : Y)
    (hb : ∀ x : closure W, (x : X) ∉ W → F x = b) :
    ∃ G : C(OnePoint X, Y),
      (∀ x : closure W, G ((x : X) : OnePoint X) = F x) ∧
      (∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G x = b) := by
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.mp hK
  let i : closure W → OnePoint X := fun x => (x.val : OnePoint X)
  have hi : Topology.IsClosedEmbedding i :=
    (OnePoint.continuous_coe.comp continuous_subtype_val).isClosedEmbedding
      (OnePoint.coe_injective.comp Subtype.val_injective)
  let B : Set (OnePoint X) := (((↑) : X → OnePoint X) '' W)ᶜ
  have hB : IsClosed B := (OnePoint.isOpen_image_coe.mpr hWo).isClosed_compl
  have hcover : range i ∪ range (Subtype.val : B → OnePoint X) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ ((↑) : X → OnePoint X) '' W
    · obtain ⟨x, hx, rfl⟩ := hz
      exact Or.inl ⟨⟨x, subset_closure hx⟩, rfl⟩
    · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
  have hagree : ∀ a : closure W, ∀ c : B, i a = c.val → F a = (ContinuousMap.const B b) c := by
    intro a c hac
    apply hb
    intro ha
    exact c.property ⟨a.val, ha, hac⟩
  let G := Smale.ClosedCover.mapOfClosedPieces i (Subtype.val : B → OnePoint X)
    hi hB.isClosedEmbedding_subtypeVal hcover F (ContinuousMap.const B b) hagree
  refine ⟨G, ?_, ?_⟩
  · intro x
    exact Smale.ClosedCover.mapOfClosedPieces_left i (Subtype.val : B → OnePoint X)
      hi hB.isClosedEmbedding_subtypeVal hcover F (ContinuousMap.const B b) hagree x
  · intro x hx
    exact Smale.ClosedCover.mapOfClosedPieces_right i (Subtype.val : B → OnePoint X)
      hi hB.isClosedEmbedding_subtypeVal hcover F (ContinuousMap.const B b) hagree ⟨x, hx⟩

omit [T2Space X] [LocallyCompactSpace X] in
/-- A fiber in the original open set is unchanged by extension with a
constant different from the target value. -/
theorem compactified_extension_fiber (W : Set X) (F : C(closure W, Y))
    (G : C(OnePoint X, Y)) (b y : Y) (hby : b ≠ y)
    (hG : ∀ x : closure W, G ((x : X) : OnePoint X) = F x)
    (hout : ∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G x = b) :
    G ⁻¹' {y} = ((↑) : X → OnePoint X) ''
      {x | ∃ hx : x ∈ closure W, x ∈ W ∧ F ⟨x, hx⟩ = y} := by
  ext z
  constructor
  · intro hz
    have hz' : G z = y := hz
    have hin : z ∈ ((↑) : X → OnePoint X) '' W := by
      by_contra ho
      exact hby ((hout z ho).symm.trans hz')
    obtain ⟨x, hx, rfl⟩ := hin
    exact ⟨x, ⟨subset_closure hx, hx, (hG ⟨x, subset_closure hx⟩).symm.trans hz'⟩, rfl⟩
  · rintro ⟨x, ⟨hx, _, hFx⟩, rfl⟩
    exact (hG ⟨x, hx⟩).trans hFx

/-- A continuous family can be compactified with the same support, jointly in
its parameter and in the compactified source. -/
theorem exists_parametric_compactified_extension {P : Type*} [TopologicalSpace P]
    (W : Set X) (hWo : IsOpen W) (hK : IsCompact (closure W))
    (F : C(P × closure W, Y)) (b : Y)
    (hb : ∀ p (x : closure W), (x : X) ∉ W → F (p, x) = b) :
    ∃ G : C(P × OnePoint X, Y),
      (∀ p (x : closure W), G (p, ((x : X) : OnePoint X)) = F (p, x)) ∧
      (∀ p (x : OnePoint X), x ∉ ((↑) : X → OnePoint X) '' W → G (p, x) = b) := by
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.mp hK
  let i₀ : closure W → OnePoint X := fun x => (x.val : OnePoint X)
  have hi₀ : Topology.IsClosedEmbedding i₀ :=
    (OnePoint.continuous_coe.comp continuous_subtype_val).isClosedEmbedding
      (OnePoint.coe_injective.comp Subtype.val_injective)
  let B : Set (OnePoint X) := (((↑) : X → OnePoint X) '' W)ᶜ
  have hB : IsClosed B := (OnePoint.isOpen_image_coe.mpr hWo).isClosed_compl
  let i : P × closure W → P × OnePoint X := Prod.map id i₀
  let j : P × B → P × OnePoint X := Prod.map id Subtype.val
  have hi : Topology.IsClosedEmbedding i := (Homeomorph.refl P).isClosedEmbedding.prodMap hi₀
  have hj : Topology.IsClosedEmbedding j :=
    (Homeomorph.refl P).isClosedEmbedding.prodMap hB.isClosedEmbedding_subtypeVal
  have hcover : range i ∪ range j = univ := by
    apply eq_univ_of_forall
    rintro ⟨p, z⟩
    by_cases hz : z ∈ ((↑) : X → OnePoint X) '' W
    · obtain ⟨x, hx, rfl⟩ := hz
      exact Or.inl ⟨(p, ⟨x, subset_closure hx⟩), rfl⟩
    · exact Or.inr ⟨(p, ⟨z, hz⟩), rfl⟩
  have hagree : ∀ a : P × closure W, ∀ c : P × B,
      i a = j c → F a = (ContinuousMap.const (P × B) b) c := by
    intro a c hac
    apply hb
    intro ha
    exact c.2.property ⟨a.2.val, ha, congrArg Prod.snd hac⟩
  let G := Smale.ClosedCover.mapOfClosedPieces i j hi hj hcover F
    (ContinuousMap.const (P × B) b) hagree
  refine ⟨G, ?_, ?_⟩
  · intro p x
    exact Smale.ClosedCover.mapOfClosedPieces_left i j hi hj hcover F
      (ContinuousMap.const (P × B) b) hagree (p, x)
  · intro p x hx
    exact Smale.ClosedCover.mapOfClosedPieces_right i j hi hj hcover F
      (ContinuousMap.const (P × B) b) hagree (p, ⟨x, hx⟩)

/-- A homotopy fixed on the boundary extends to the compactifications. -/
theorem compactified_extensions_homotopic (W : Set X) (hWo : IsOpen W)
    (hK : IsCompact (closure W)) (F₀ F₁ : C(closure W, Y)) (b : Y)
    (H : F₀.Homotopy F₁)
    (hb : ∀ t (x : closure W), (x : X) ∉ W → H (t, x) = b)
    (G₀ G₁ : C(OnePoint X, Y))
    (hG₀ : ∀ x : closure W, G₀ ((x : X) : OnePoint X) = F₀ x)
    (hG₁ : ∀ x : closure W, G₁ ((x : X) : OnePoint X) = F₁ x)
    (hout₀ : ∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G₀ x = b)
    (hout₁ : ∀ x : OnePoint X, x ∉ ((↑) : X → OnePoint X) '' W → G₁ x = b) :
    G₀.Homotopic G₁ := by
  obtain ⟨G, hG, hout⟩ := exists_parametric_compactified_extension W hWo hK H.toContinuousMap b hb
  refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    change G (0, z) = G₀ z
    by_cases hz : z ∈ ((↑) : X → OnePoint X) '' W
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [hG 0 ⟨x, subset_closure hx⟩, hG₀ ⟨x, subset_closure hx⟩]
      exact H.map_zero_left _
    · rw [hout 0 z hz, hout₀ z hz]
  · intro z
    change G (1, z) = G₁ z
    by_cases hz : z ∈ ((↑) : X → OnePoint X) '' W
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [hG 1 ⟨x, subset_closure hx⟩, hG₁ ⟨x, subset_closure hx⟩]
      exact H.map_one_left _
    · rw [hout 1 z hz, hout₁ z hz]


end Submission.Seed.HSPort.hs_newman
