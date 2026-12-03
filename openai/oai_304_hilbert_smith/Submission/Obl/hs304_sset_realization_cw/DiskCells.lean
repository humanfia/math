import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section

open Set Metric Topology

namespace Submission.Obl.hs304_sset_realization_cw

universe u

/-- Characteristic disks with precisely the geometric properties used by the classical CW
constructor. The topology is tested on inverse images in the disks. -/
structure DiskCellPresentation (Y : Type u) [TopologicalSpace Y] (cell : ℕ → Type u) where
  characteristic (n : ℕ) (i : cell n) : C(closedBall (0 : Fin n → ℝ) 1, Y)
  embedding (n : ℕ) (i : cell n) :
    IsEmbedding (fun x : ball (0 : Fin n → ℝ) 1 ↦
      characteristic n i ⟨x.1, ball_subset_closedBall x.2⟩)
  disjoint : (univ : Set (Σ n, cell n)).PairwiseDisjoint
    (fun ni ↦ Set.range (fun x : ball (0 : Fin ni.1 → ℝ) 1 ↦
      characteristic ni.1 ni.2 ⟨x.1, ball_subset_closedBall x.2⟩))
  boundary (n : ℕ) (i : cell n) : ∃ I : Π m, Finset (cell m),
    ∀ x : closedBall (0 : Fin n → ℝ) 1, x.1 ∈ sphere 0 1 →
      characteristic n i x ∈ ⋃ (m < n) (j ∈ I m), Set.range (characteristic m j)
  closed (A : Set Y) :
    (∀ n i, IsClosed (characteristic n i ⁻¹' A)) → IsClosed A
  cover : (⋃ (n : ℕ) (i : cell n), Set.range (characteristic n i)) = univ

namespace DiskCellPresentation

variable {Y : Type u} [TopologicalSpace Y] {cell : ℕ → Type u}
variable (P : DiskCellPresentation Y cell)

/-- Extend the disk map to a total function, as required by `PartialEquiv`. -/
def extended (n : ℕ) (i : cell n) (x : Fin n → ℝ) : Y := by
  classical
  exact if hx : x ∈ closedBall 0 1 then P.characteristic n i ⟨x, hx⟩
    else P.characteristic n i ⟨0, by simp⟩

lemma extended_mem (n : ℕ) (i : cell n) (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
    P.extended n i x = P.characteristic n i ⟨x, hx⟩ := by
  simp only [extended, dite_eq_left hx]

def openMap (n : ℕ) (i : cell n) (x : ball (0 : Fin n → ℝ) 1) : Y :=
  P.characteristic n i ⟨x.1, ball_subset_closedBall x.2⟩

lemma openMap_eq_extended (n : ℕ) (i : cell n) (x : ball (0 : Fin n → ℝ) 1) :
    P.openMap n i x = P.extended n i x :=
  (P.extended_mem n i x (ball_subset_closedBall x.2)).symm

lemma extended_continuousOn (n : ℕ) (i : cell n) :
    ContinuousOn (P.extended n i) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (closedBall (0 : Fin n → ℝ) 1).domRestrict (P.extended n i) =
      P.characteristic n i := by
    funext x
    exact P.extended_mem n i x x.2
  rw [heq]
  exact (P.characteristic n i).continuous

lemma extended_injOn (n : ℕ) (i : cell n) : InjOn (P.extended n i) (ball 0 1) := by
  intro x hx y hy hxy
  have h : P.openMap n i ⟨x, hx⟩ = P.openMap n i ⟨y, hy⟩ := by
    simpa only [P.openMap_eq_extended] using hxy
  exact congrArg Subtype.val ((P.embedding n i).injective h)

/-- The partial equivalence of a characteristic disk on its open ball. -/
def partialEquiv (n : ℕ) (i : cell n) : PartialEquiv (Fin n → ℝ) Y :=
  (P.extended_injOn n i).toPartialEquiv (P.extended n i) (ball 0 1)

lemma partialEquiv_apply (n : ℕ) (i : cell n) :
    (P.partialEquiv n i : (Fin n → ℝ) → Y) = P.extended n i := rfl

lemma partialEquiv_source (n : ℕ) (i : cell n) :
    (P.partialEquiv n i).source = ball 0 1 := rfl

lemma partialEquiv_continuousOn_symm (n : ℕ) (i : cell n) :
    ContinuousOn (P.partialEquiv n i).symm (P.partialEquiv n i).target := by
  let E := P.partialEquiv n i
  let inv : E.target → ball (0 : Fin n → ℝ) 1 :=
    fun y ↦ ⟨E.symm y, E.map_target y.2⟩
  have hInv : Continuous inv := by
    apply (P.embedding n i).continuous_iff.mpr
    have heq : P.openMap n i ∘ inv = Subtype.val := by
      funext y
      rw [Function.comp_apply, P.openMap_eq_extended]
      exact E.right_inv y.2
    change Continuous (P.openMap n i ∘ inv)
    rw [heq]
    exact continuous_subtype_val
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp hInv

lemma extended_image_closedBall (n : ℕ) (i : cell n) :
    P.extended n i '' closedBall 0 1 = Set.range (P.characteristic n i) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (P.extended_mem n i x hx).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, P.extended_mem n i x x.2⟩

lemma extended_image_ball (n : ℕ) (i : cell n) :
    P.extended n i '' ball 0 1 = Set.range (P.openMap n i) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, P.openMap_eq_extended n i ⟨x, hx⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, (P.openMap_eq_extended n i x).symm⟩

/-- Convert a disk presentation into Mathlib's classical CW structure. -/
def cwComplex : Topology.CWComplex (univ : Set Y) where
  cell := cell
  map := P.partialEquiv
  source_eq := P.partialEquiv_source
  continuousOn n i := by
    rw [P.partialEquiv_apply]
    exact P.extended_continuousOn n i
  continuousOn_symm := P.partialEquiv_continuousOn_symm
  pairwiseDisjoint' := by
    simp_rw [P.partialEquiv_apply, P.extended_image_ball]
    exact P.disjoint
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := P.boundary n i
    refine ⟨I, ?_⟩
    simp_rw [P.partialEquiv_apply, P.extended_image_closedBall]
    intro x hx
    rw [P.extended_mem n i x (sphere_subset_closedBall hx)]
    exact hI ⟨x, sphere_subset_closedBall hx⟩ hx
  closed' A _ hA := by
    apply P.closed A
    intro n i
    have h := hA n i
    rw [P.partialEquiv_apply, P.extended_image_closedBall] at h
    have heq : P.characteristic n i ⁻¹' (A ∩ Set.range (P.characteristic n i)) =
        P.characteristic n i ⁻¹' A := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_range_self, and_true]
    rw [← heq]
    exact h.preimage (P.characteristic n i).continuous
  union' := by
    simp_rw [P.partialEquiv_apply, P.extended_image_closedBall]
    exact P.cover

end DiskCellPresentation

end Submission.Obl.hs304_sset_realization_cw
