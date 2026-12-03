import Submission.Obl.DeploymentCompression.Forest

set_option autoImplicit false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
variable {S Q : Setoid Z} {E : FixedPrice.Graphing ν} {Y : Set Z}

namespace EdgeForest

variable (G : EdgeForest S Q E Y)

def piece (k : Bool × ℕ) : Set Z := G.origins ∩ G.label ⁻¹' {k}

theorem measurable_piece (k : Bool × ℕ) : MeasurableSet (G.piece k) :=
  G.measurable_origins.inter (G.measurable_label (measurableSet_singleton k))

theorem piece_dom (k : Bool × ℕ) : G.piece k ⊆ (oriented E k).dom := by
  intro x hx
  have h := G.label_dom x hx.1
  have hk : G.label x = k := hx.2
  simpa only [hk] using h

theorem origin_rank {x : Z} (hx : x ∈ G.origins) :
    G.descent.rank ((oriented E (G.label x)).toFun x) + 1 = G.descent.rank x := by
  rw [← G.parent_edge x hx]
  exact G.descent.rank_parent x (G.origins_outside hx)

theorem tsum_measure_piece : ∑' k : Bool × ℕ, ν (G.piece k) = ν G.origins := by
  have hdisj : Pairwise (fun i j => Disjoint (G.piece i) (G.piece j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun x hi hj => hij (hi.2.symm.trans hj.2))
  have hu : (⋃ k : Bool × ℕ, G.piece k) = G.origins := by
    ext x
    simp only [piece, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨G.label x, hx, rfl⟩⟩
  rw [← hu]
  exact (measure_iUnion hdisj G.measurable_piece).symm

/-- Domain instances deleted in a fixed original map. -/
def deleted (i : ℕ) : Set Z :=
  G.piece (false, i) ∪ (E i).invFun '' G.piece (true, i)

theorem measurable_deleted (i : ℕ) : MeasurableSet (G.deleted i) :=
  (G.measurable_piece (false, i)).union
    (Partial.measurableSet_image (Partial.symm (E i))
      (G.measurable_piece (true, i)) (G.piece_dom (true, i)))

theorem deleted_subset (i : ℕ) : G.deleted i ⊆ (E i).dom := by
  intro x hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact G.piece_dom (false, i) hx
  · exact (E i).mapsTo_invFun (G.piece_dom (true, i) hy)

theorem deleted_disjoint (i : ℕ) :
    Disjoint (G.piece (false, i)) ((E i).invFun '' G.piece (true, i)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hy, he⟩ := hy
  have hycod : y ∈ (E i).cod := G.piece_dom (true, i) hy
  have h1 := G.origin_rank hx.1
  have h2 := G.origin_rank hy.1
  have hlabelx : G.label x = (false, i) := hx.2
  have hlabely : G.label y = (true, i) := hy.2
  simp only [hlabelx, oriented_false] at h1
  simp only [hlabely, oriented_true, Partial.symm_toFun] at h2
  have hxy : (E i).toFun x = y := by
    rw [← he]
    exact Partial.toFun_inv _ hycod
  rw [hxy] at h1
  rw [he] at h2
  omega

theorem measure_deleted (i : ℕ) :
    ν (G.deleted i) = ν (G.piece (false, i)) + ν (G.piece (true, i)) := by
  rw [deleted, measure_union (G.deleted_disjoint i)
    (Partial.measurableSet_image (Partial.symm (E i))
      (G.measurable_piece (true, i)) (G.piece_dom (true, i)))]
  congr 1
  exact Partial.measure_image (Partial.symm (E i))
    (G.measurable_piece (true, i)) (G.piece_dom (true, i))

theorem tsum_measure_deleted : ∑' i, ν (G.deleted i) = ν G.origins := by
  calc
    (∑' i, ν (G.deleted i)) = ∑' i,
        (ν (G.piece (false, i)) + ν (G.piece (true, i))) :=
      tsum_congr G.measure_deleted
    _ = ∑' b : Bool, ∑' i, ν (G.piece (b, i)) := by
      rw [ENNReal.tsum_add, tsum_bool]
    _ = ∑' k : Bool × ℕ, ν (G.piece k) :=
      (ENNReal.tsum_prod' (f := fun k : Bool × ℕ => ν (G.piece k))).symm
    _ = ν G.origins := G.tsum_measure_piece

def residual : FixedPrice.Graphing ν := fun i =>
  Partial.restrict (E i) (G.deleted i)ᶜ (G.measurable_deleted i).compl

theorem residual_dom (i : ℕ) : (G.residual i).dom = (E i).dom \ G.deleted i := rfl

theorem cost_residual_add :
    FixedPrice.Graphing.cost G.residual + ν G.origins = FixedPrice.Graphing.cost E := by
  rw [← G.tsum_measure_deleted]
  unfold FixedPrice.Graphing.cost
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  rw [G.residual_dom]
  simpa only [inter_eq_self_of_subset_right (G.deleted_subset i)] using
    measure_diff_add_inter (μ := ν) (E i).dom (G.measurable_deleted i)

theorem root_deleted (i : ℕ) {x : Z} (hx : x ∈ G.deleted i) :
    G.descent.root x = G.descent.root ((E i).toFun x) := by
  rcases hx with hx | ⟨y, hy, rfl⟩
  · have he := G.parent_edge x hx.1
    have hk : G.label x = (false, i) := hx.2
    simp only [hk, oriented_false] at he
    rw [← he]
    exact (G.descent.root_parent x).symm
  · have hycod : y ∈ (E i).cod := G.piece_dom (true, i) hy
    rw [Partial.toFun_inv _ hycod]
    have he := G.parent_edge y hy.1
    have hk : G.label y = (true, i) := hy.2
    simp only [hk, oriented_true, Partial.symm_toFun] at he
    rw [← he]
    exact G.descent.root_parent y

end EdgeForest

end Submission.Obl.DeploymentCompression
