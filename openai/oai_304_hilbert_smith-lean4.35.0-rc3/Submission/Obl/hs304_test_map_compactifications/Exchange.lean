import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.TestTopology
import Submission.Obl.hs304_test_map_compactifications.Models
import Submission.Obl.hs304_test_map_compactifications.Pullback

/-!
Proper/open exchange. If `i ∘ p = q ∘ a` with `p` proper, `i` an open embedding and `a` an
open embedding with dense range into a Hausdorff space, then the square `(a, p, q, i)` is a
pullback. Any open/proper factorization becomes one with dense range after shrinking its
middle space to the closure of the image.
-/

namespace Submission.Obl.hs304_test_map_compactifications

open CategoryTheory CategoryTheory.Limits Topology Set Filter Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

theorem comap_nhds_neBot_of_mem_closure_range {α β : Type*} [TopologicalSpace β] {f : α → β}
    {b : β} (hb : b ∈ closure (range f)) : (comap f (𝓝 b)).NeBot :=
  comap_neBot fun s hs => by
    rcases mem_closure_iff_nhds.1 hb s hs with ⟨_, ⟨ha, a, rfl⟩⟩
    exact ⟨a, ha⟩

/-- If `q ∘ a = i ∘ p` with `a` continuous with dense range in a Hausdorff space, `p` proper
and `i` inducing, then every point of `W` lying over the range of `i` is in the range of `a`. -/
theorem preimage_range_subset_range_of_denseRange {X Y W Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z] [T2Space W]
    {a : X → W} {p : X → Y} {q : W → Z} {i : Y → Z}
    (ha : Continuous a) (hd : DenseRange a) (hp : IsProperMap p) (hq : Continuous q)
    (hi : IsInducing i) (comm : ∀ x, q (a x) = i (p x)) : q ⁻¹' range i ⊆ range a := by
  rintro w ⟨y, hy⟩
  have : (comap a (𝓝 w)).NeBot := comap_nhds_neBot_of_mem_closure_range (hd w)
  have h1 : Tendsto a (comap a (𝓝 w)) (𝓝 w) := tendsto_comap
  have h2 : Tendsto (i ∘ p) (comap a (𝓝 w)) (𝓝 (i y)) := by
    have h := (hq.tendsto w).comp h1
    rw [← hy] at h
    refine h.congr fun x => ?_
    exact comm x
  have h3 : Tendsto p (comap a (𝓝 w)) (𝓝 y) := hi.tendsto_nhds_iff.2 h2
  obtain ⟨x, rfl, hx⟩ := hp.clusterPt_of_mapClusterPt h3.mapClusterPt
  refine ⟨x, ?_⟩
  have : (𝓝 x ⊓ comap a (𝓝 w)).NeBot := hx
  exact tendsto_nhds_unique ((ha.tendsto x).mono_left inf_le_left) (h1.mono_left inf_le_right)

/-- The open/proper factorization statement (the first part of the obligation). -/
def Factorizations : Prop :=
  ∀ (X Y : TestSpace) (f : C(X.top, Y.top)), ∃ (W : TestSpace) (a : C(X.top, W.top))
    (p : C(W.top, Y.top)), IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a = f

/-- Open/proper factorizations whose open embedding has dense range. -/
def DenseFactorizations : Prop :=
  ∀ (X Y : TestSpace) (f : C(X.top, Y.top)), ∃ (W : TestSpace) (a : C(X.top, W.top))
    (p : C(W.top, Y.top)), IsOpenEmbedding a ∧ IsProperMap p ∧ p.comp a = f ∧ DenseRange a

/-- A map corestricted to the closure of its range. -/
def closureCorestrict {X W : Type*} [TopologicalSpace W] (a : X → W) (x : X) :
    closure (range a) :=
  ⟨a x, subset_closure (mem_range_self x)⟩

theorem closureCorestrict_isOpenEmbedding {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {a : X → W} (ha : IsOpenEmbedding a) :
    IsOpenEmbedding (closureCorestrict a) := by
  have hc : Continuous (closureCorestrict a) := ha.continuous.subtype_mk _
  have hemb : IsEmbedding (closureCorestrict a) :=
    ⟨IsInducing.of_comp hc continuous_subtype_val ha.isInducing, fun x y hxy =>
      ha.injective (congrArg Subtype.val hxy)⟩
  have hrange : range (closureCorestrict a) = Subtype.val ⁻¹' range a := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  refine ⟨hemb, ?_⟩
  rw [hrange]
  exact ha.isOpen_range.preimage continuous_subtype_val

theorem closureCorestrict_denseRange {X W : Type*} [TopologicalSpace W] (a : X → W) :
    DenseRange (closureCorestrict a) := by
  intro w
  rw [closure_subtype]
  have : Subtype.val '' range (closureCorestrict a) = range a := by
    rw [← range_comp]
    rfl
  rw [this]
  exact w.2

/-- Shrinking the middle space of a factorization to the closure of the open image. -/
theorem denseFactorizations_of_factorizations (h : Factorizations) : DenseFactorizations := by
  intro X Y f
  obtain ⟨W, a, p, ha, hp, hpa⟩ := h X Y f
  let W' := testSubspace W (closure (range a)) isClosed_closure.isLocallyClosed
  let a' : C(X.top, W'.top) := ⟨closureCorestrict a, a.continuous.subtype_mk _⟩
  let p' : C(W'.top, Y.top) := ⟨fun w => p w.1, p.continuous.comp continuous_subtype_val⟩
  refine ⟨W', a', p', ?_, ?_, ?_, ?_⟩
  · exact closureCorestrict_isOpenEmbedding ha
  · exact hp.comp isClosed_closure.isProperMap_subtypeVal
  · ext x
    exact DFunLike.congr_fun hpa x
  · exact closureCorestrict_denseRange a

/-- Proper/open exchange from dense open/proper factorizations. -/
theorem exchange_of_denseFactorizations (h : DenseFactorizations) (X Y Z : TestSpace)
    (p : C(X.top, Y.top)) (i : C(Y.top, Z.top)) (hp : IsProperMap p)
    (hi : IsOpenEmbedding i) :
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (q : C(W.top, Z.top)),
      IsOpenEmbedding a ∧ IsProperMap q ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom i) := by
  obtain ⟨W, a, q, ha, hq, hcomp, hd⟩ := h X Z (i.comp p)
  have := testSpace_t2 W
  refine ⟨W, a, q, ha, hq, ?_⟩
  refine isPullback_of_isEmbedding a p q i hcomp ha.isEmbedding hi.injective ?_
  exact preimage_range_subset_range_of_denseRange a.continuous hd hp q.continuous
    hi.isInducing fun x => DFunLike.congr_fun hcomp x

/-- Proper/open exchange from open/proper factorizations. -/
theorem exchange_of_factorizations (h : Factorizations) (X Y Z : TestSpace)
    (p : C(X.top, Y.top)) (i : C(Y.top, Z.top)) (hp : IsProperMap p)
    (hi : IsOpenEmbedding i) :
    ∃ (W : TestSpace) (a : C(X.top, W.top)) (q : C(W.top, Z.top)),
      IsOpenEmbedding a ∧ IsProperMap q ∧
      IsPullback (TopCat.ofHom a) (TopCat.ofHom p) (TopCat.ofHom q) (TopCat.ofHom i) :=
  exchange_of_denseFactorizations (denseFactorizations_of_factorizations h) X Y Z p i hp hi

end Submission.Obl.hs304_test_map_compactifications
