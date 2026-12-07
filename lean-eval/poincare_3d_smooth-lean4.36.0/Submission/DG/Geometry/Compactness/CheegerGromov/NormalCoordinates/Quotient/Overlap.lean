-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Embedding/SubtypePreimage.lean, DifferentialGeometry/Topology/Attachment/TransitionGluing/Overlap.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Quotient/Overlap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Topology.Attachment.TransitionGluing
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Quotient.Topology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Embedding/SubtypePreimage.lean ======
section


section

noncomputable section
open Set Topology
universe u
namespace Topology.IsInducing

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

theorem isCompact_image_subtype_preimage {U : Set E} {e : U → X}
    (he : IsInducing e) {L : Set X} (hL : IsCompact L) (hLe : L ⊆ range e) :
    IsCompact (Subtype.val '' (e ⁻¹' L)) :=
  (he.isCompact_preimage' hL hLe).image continuous_subtype_val

end Topology.IsInducing

namespace Function.Injective

variable {E X : Type*}

theorem image_subtype_preimage_subset {U W : Set E} {e : U → X}
    (he : Injective e) {L : Set X}
    (hLe : L ⊆ e '' {z : U | (z : E) ∈ W}) :
    Subtype.val '' (e ⁻¹' L) ⊆ W := by
  rintro z ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := hLe hu
  exact (he huv) ▸ hv

end Function.Injective

end

end
end
-- ====== end DifferentialGeometry/Topology/Embedding/SubtypePreimage.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/TransitionGluing/Overlap.lean ======
section


section

noncomputable section
open Set Topology
universe u
namespace TopCat.GlueData
variable {ι E : Type u} [TopologicalSpace E]
    (U : Set E) (hU : IsOpen U) (near : ι → ι → Bool)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hJ : ∀ a, ContinuousOn (J a) U)
    (hrefl : ∀ i, near i i = true)
    (hsymm : ∀ i j, near i j = true → near j i = true)
    (hself : ∀ i x, x ∈ U → J ⟨(i, i), hrefl i⟩ x = x)
    (hinv : ∀ i j (h : near i j = true) x, x ∈ U → J ⟨(i, j), h⟩ x ∈ U →
      J ⟨(j, i), hsymm i j h⟩ (J ⟨(i, j), h⟩ x) = x)
    (htrans : ∀ i j k (hij : near i j = true) (hjk : near j k = true) x,
      x ∈ U → J ⟨(i, j), hij⟩ x ∈ U → J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x) ∈ U →
      ∃ hik : near i k = true,
        J ⟨(i, k), hik⟩ x = J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x))


theorem ofTransitionMaps_ι_eq_iff_graph (i j : ι) (z w : U) :
    (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i z =
      (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j w ↔
      ∃ h : near i j = true, J ⟨(i, j), h⟩ z = w :=
  ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).ι_eq_iff_rel i j z w).trans
    (rel_iff_graph U hU near J hJ hrefl hsymm hself hinv htrans i j z w)


theorem ofTransitionMaps_near_of_nonempty_inter_range (i j : ι)
    (h : (range ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i) ∩
      range ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j)).Nonempty) :
    near i j = true := by
  obtain ⟨p, ⟨z, rfl⟩, w, hw⟩ := h
  exact ((ofTransitionMaps_ι_eq_iff_graph U hU near J hJ hrefl hsymm hself hinv htrans
    i j z w).mp hw.symm).choose

theorem ofTransitionMaps_mapsTo_of_subset_image (i j : ι) (h : near i j = true)
    {L : Set (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.glued}
    {W : Set E}
    (hL : L ⊆ (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j ''
      {z : U | (z : E) ∈ W}) :
    MapsTo (J ⟨(i, j), h⟩)
      (Subtype.val '' ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i ⁻¹' L)) W := by
  rintro z ⟨u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := hL hu
  obtain ⟨h', heq⟩ := (ofTransitionMaps_ι_eq_iff_graph U hU near J hJ hrefl hsymm hself hinv htrans
    i j u v).mp huv.symm
  exact heq ▸ hv

end TopCat.GlueData

end

end

section

noncomputable section
open Set Topology
universe u
namespace TopCat.GlueData
variable {ι E : Type u} [TopologicalSpace E]
    (U : Set E) (hU : IsOpen U) (near : ι → ι → Bool)
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hJ : ∀ a, ContinuousOn (J a) U)
    (hrefl : ∀ i, near i i = true)
    (hsymm : ∀ i j, near i j = true → near j i = true)
    (hself : ∀ i x, x ∈ U → J ⟨(i, i), hrefl i⟩ x = x)
    (hinv : ∀ i j (h : near i j = true) x, x ∈ U → J ⟨(i, j), h⟩ x ∈ U →
      J ⟨(j, i), hsymm i j h⟩ (J ⟨(i, j), h⟩ x) = x)
    (htrans : ∀ i j k (hij : near i j = true) (hjk : near j k = true) x,
      x ∈ U → J ⟨(i, j), hij⟩ x ∈ U → J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x) ∈ U →
      ∃ hik : near i k = true,
        J ⟨(i, k), hik⟩ x = J ⟨(j, k), hjk⟩ (J ⟨(i, j), hij⟩ x))


theorem ofTransitionMaps_compact_overlap (i j : ι)
    {L : Set (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.glued}
    {Wi Wj : Set E} (hL : IsCompact L) (hLn : L.Nonempty)
    (hLi : L ⊆ (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i ''
      {z : U | (z : E) ∈ Wi})
    (hLj : L ⊆ (ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι j ''
      {z : U | (z : E) ∈ Wj}) :
    let K := Subtype.val '' ((ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans).toGlueData.ι i ⁻¹' L)
    IsCompact K ∧ K ⊆ Wi ∧
      ∃ h : near i j = true, MapsTo (J ⟨(i, j), h⟩) K Wj := by
  dsimp only
  let D := ofTransitionMaps U hU near J hJ hrefl hsymm hself hinv htrans
  have hLi' : L ⊆ range (D.toGlueData.ι i) := hLi.trans (image_subset_range _ _)
  have hLj' : L ⊆ range (D.toGlueData.ι j) := hLj.trans (image_subset_range _ _)
  have hij : near i j = true :=
    ofTransitionMaps_near_of_nonempty_inter_range U hU near J hJ hrefl hsymm hself hinv htrans
      i j (hLn.mono (subset_inter hLi' hLj'))
  exact ⟨(D.ι_isOpenEmbedding i).isInducing.isCompact_image_subtype_preimage hL hLi',
    (D.ι_isOpenEmbedding i).injective.image_subtype_preimage_subset hLi,
    hij, ofTransitionMaps_mapsTo_of_subset_image U hU near J hJ hrefl hsymm hself hinv htrans i j hij hLj⟩

end TopCat.GlueData

end

end
end
-- ====== end DifferentialGeometry/Topology/Attachment/TransitionGluing/Overlap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Quotient/Overlap.lean ======
section


section

section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]
variable
    {ι : Type uE} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))


theorem IntrinsicBallChart.bufferedTransitionGlueData_ι_eq_iff_graph
    (i j : ι) (z w : Metric.ball (0 : E) (ρ / 8)) :
    (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i z =
      (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι j w ↔
      ∃ h : near i j = true, J ⟨(i, j), h⟩ z = w := by
  unfold IntrinsicBallChart.bufferedTransitionGlueData
  exact TopCat.GlueData.ofTransitionMaps_ι_eq_iff_graph _ _ _ _ _ _ _ _ _ _ i j z w


theorem IntrinsicBallChart.bufferedTransitionGlueData_near_of_nonempty_inter_range (i j : ι)
    (h : (range ((IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i) ∩
      range ((IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι j)).Nonempty) :
    near i j = true := by
  unfold IntrinsicBallChart.bufferedTransitionGlueData at h
  exact TopCat.GlueData.ofTransitionMaps_near_of_nonempty_inter_range _ _ _ _ _ _ _ _ _ _ i j h

theorem IntrinsicBallChart.bufferedTransitionGlueData_mapsTo_of_subset_image (i j : ι)
    (h : near i j = true)
    {L : Set (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued}
    {W : Set E}
    (hL : L ⊆ (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι j ''
      {z : Metric.ball (0 : E) (ρ / 8) | (z : E) ∈ W}) :
    MapsTo (J ⟨(i, j), h⟩)
      (Subtype.val '' ((IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i ⁻¹' L)) W := by
  unfold IntrinsicBallChart.bufferedTransitionGlueData at L hL ⊢
  exact TopCat.GlueData.ofTransitionMaps_mapsTo_of_subset_image _ _ _ _ _ _ _ _ _ _ i j h hL


theorem IntrinsicBallChart.bufferedTransitionGlueData_compact_overlap (i j : ι)
    {L : Set (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.glued}
    {Wi Wj : Set E} (hL : IsCompact L) (hLn : L.Nonempty)
    (hLi : L ⊆ (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i ''
      {z : Metric.ball (0 : E) (ρ / 8) | (z : E) ∈ Wi})
    (hLj : L ⊆ (IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι j ''
      {z : Metric.ball (0 : E) (ρ / 8) | (z : E) ∈ Wj}) :
    let K := Subtype.val '' ((IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv).toGlueData.ι i ⁻¹' L)
    IsCompact K ∧ K ⊆ Wi ∧
      ∃ h : near i j = true, MapsTo (J ⟨(i, j), h⟩) K Wj := by
  unfold IntrinsicBallChart.bufferedTransitionGlueData at L hLi hLj ⊢
  exact TopCat.GlueData.ofTransitionMaps_compact_overlap _ _ _ _ _ _ _ _ _ _ i j hL hLn hLi hLj

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

end

section

section

set_option autoImplicit false
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Nat → Type u}
  [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)] [∀ k, IsManifold I ∞ (M k)]
  [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
variable [∀ k, PseudoEMetricSpace (M k)] [∀ k, RiemannianBundle (fun x : M k => TangentSpace I x)]
  [∀ k, IsRiemannianManifold I (M k)] [∀ k, CompleteSpace (M k)]
  [∀ k, IsContinuousRiemannianBundle E (fun x : M k => TangentSpace I x)]
variable
    {ι : Type uE} (g : ∀ k, SmoothRiemannianMetric I (M k))
    (hEnorm : ∀ k (x : M k) (v : TangentSpace I x), ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g k).inner x v v)))
    (x : ι → ∀ k, M k) {ρ : Real} (hρ : 0 < ρ)
    (c : ∀ i k, IntrinsicBallChart (I := I) (g k) (hEnorm k) (x i k) ρ)
    (near : ι → ι → Bool)
    (hclass : ∀ i j, ∀ᶠ k in atTop,
      (near i j = true → edist (x i k) (x j k) < ENNReal.ofReal (ρ / 4)) ∧
      (near i j = false → ENNReal.ofReal (ρ / 4) ≤ edist (x i k) (x j k)))
    (J : {a : ι × ι // near a.1 a.2 = true} → E → E)
    (hcont : ∀ a, ContinuousOn (J a) (Metric.ball (0 : E) (ρ / 2)))
    (hconv : ∀ a, CheegerGromovCompactness.MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (ρ / 2))
      (fun k => ((c a.1.1 k).toNormalBallChart (g k) (hEnorm k) (x a.1.1 k) hρ).transition
        ((c a.1.2 k).toNormalBallChart (g k) (hEnorm k) (x a.1.2 k) hρ)) (J a))


theorem IntrinsicBallChart.eventually_eqOn_extend_of_transition_eqOn_compact
    {S : Type*} {Y : S → Type*} (l : Filter S) :
    let D := IntrinsicBallChart.bufferedTransitionGlueData g hEnorm x hρ c near hclass J hcont hconv
    let U : TopologicalSpace.Opens E := ⟨Metric.ball (0 : E) (ρ / 8), Metric.isOpen_ball⟩
    ∀ (W : ι × U → Set E) (f : (ι × U) → ∀ k, E → Y k) (b : ∀ k, Y k),
      (∀ (a a' : ι × U) (h : near a'.1 a.1 = true) (K : Set E), IsCompact K →
        K ⊆ W a' → MapsTo (J ⟨(a'.1, a.1), h⟩) K (W a) →
        ∀ᶠ k in l, EqOn (f a k ∘ J ⟨(a'.1, a.1), h⟩) (f a' k) K) →
      ∀ (a a' : ι × U) (L : Set D.toGlueData.glued), IsCompact L →
        L ⊆ (D.toGlueData.ι a.1 '' (Subtype.val ⁻¹' W a)) ∩
          (D.toGlueData.ι a'.1 '' (Subtype.val ⁻¹' W a')) →
        ∀ᶠ k in l, EqOn
          (Function.extend (D.toGlueData.ι a.1) (fun z : U => f a k z) (fun _ => b k))
          (Function.extend (D.toGlueData.ι a'.1) (fun z : U => f a' k z) (fun _ => b k)) L := by
  intro D U W f b hcompat a a' L hL hLsub
  by_cases hLn : L.Nonempty
  · have hLa : L ⊆ D.toGlueData.ι a.1 '' (Subtype.val ⁻¹' W a) :=
      hLsub.trans inter_subset_left
    have hLa' : L ⊆ D.toGlueData.ι a'.1 '' (Subtype.val ⁻¹' W a') :=
      hLsub.trans inter_subset_right
    obtain ⟨hK, hKW, hnear, hKJ⟩ :=
      IntrinsicBallChart.bufferedTransitionGlueData_compact_overlap
        g hEnorm x hρ c near hclass J hcont hconv a'.1 a.1 hL hLn hLa' hLa
    filter_upwards [hcompat a a' hnear _ hK hKW hKJ] with k hk p hp
    obtain ⟨z, hz, hzp⟩ := hLa hp
    obtain ⟨w, hw, hwp⟩ := hLa' hp
    change U at z w
    have hrep : D.toGlueData.ι a'.1 w = D.toGlueData.ι a.1 z := hwp.trans hzp.symm
    obtain ⟨hnear', hJ⟩ :=
      (IntrinsicBallChart.bufferedTransitionGlueData_ι_eq_iff_graph
        g hEnorm x hρ c near hclass J hcont hconv a'.1 a.1 w z).mp hrep
    have hcoord := hk (show (w : E) ∈ Subtype.val '' (D.toGlueData.ι a'.1 ⁻¹' L) from
      ⟨w, by change D.toGlueData.ι a'.1 w ∈ L; rwa [hwp], rfl⟩)
    change f a k (J ⟨(a'.1, a.1), hnear⟩ w) = f a' k w at hcoord
    rw [hJ] at hcoord
    calc
      Function.extend (D.toGlueData.ι a.1) (fun z : U => f a k z) (fun _ => b k) p =
          f a k z := by
        rw [← hzp]
        have hinj : Function.Injective (fun z : U => D.toGlueData.ι a.1 z) :=
          (D.ι_isOpenEmbedding a.1).injective
        exact hinj.extend_apply (fun z : U => f a k z) (fun _ => b k) z
      _ = f a' k w := hcoord
      _ = Function.extend (D.toGlueData.ι a'.1) (fun z : U => f a' k z) (fun _ => b k) p := by
        rw [← hwp]
        have hinj : Function.Injective (fun z : U => D.toGlueData.ι a'.1 z) :=
          (D.ι_isOpenEmbedding a'.1).injective
        exact (hinj.extend_apply (fun z : U => f a' k z) (fun _ => b k) w).symm
  · exact Filter.Eventually.of_forall fun _ _ hp => (hLn ⟨_, hp⟩).elim

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

end

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/Quotient/Overlap.lean ======
