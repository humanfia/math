import Submission.Obl.hs304_sset_realization_cw.FinalTopology

noncomputable section

open CategoryTheory Limits Opposite Convexity Set
open scoped Simplicial

namespace Submission.Obl.hs304_sset_realization_cw

/-- Surjective vertex maps preserve strict positivity of all barycentric coordinates. -/
lemma positive_weights_map {ι κ : Type*} (f : ι → κ) (hf : Function.Surjective f)
    (p : StdSimplex ℝ ι) (hp : ∀ i, 0 < p.weights i) :
    ∀ j, 0 < (StdSimplex.map f p).weights j := by
  classical
  intro j
  obtain ⟨i, rfl⟩ := hf j
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_eq_sum]
  refine Finset.sum_pos' (fun k _ ↦ p.weights_nonneg k) ⟨i, ?_, hp i⟩
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, (hp i).ne', not_false_eq_true,
    and_self]

lemma topologySimplexMap_nondegenerate_of_positive_le (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌)
    (p : StdSimplex ℝ (Fin (n + 1))) (hp : ∀ i, 0 < p.weights i) :
    ∃ (m : ℕ) (y : X.nonDegenerate m) (q : StdSimplex ℝ (Fin (m + 1))),
      m ≤ n ∧ (∀ i, 0 < q.weights i) ∧
        topologySimplexMap X n x p = topologySimplexMap X m y.1 q := by
  obtain ⟨m, f, hf, y, hy⟩ := X.exists_nonDegenerate x
  letI := hf
  refine ⟨m, y, StdSimplex.map f p, SimplexCategory.len_le_of_epi f,
    positive_weights_map f (SimplexCategory.epi_iff_surjective.mp hf) p hp, ?_⟩
  rw [hy, topologySimplexMap_map]

/-- Deleting a zero barycentric coordinate lowers the dimension, so repeated deletion followed
by a nondegenerate ancestor produces an interior representative. -/
lemma topologySimplexMap_nondegenerate_interior_le (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌)
    (p : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (y : X.nonDegenerate m) (q : StdSimplex ℝ (Fin (m + 1))),
      m ≤ n ∧ (∀ i, 0 < q.weights i) ∧
        topologySimplexMap X n x p = topologySimplexMap X m y.1 q := by
  classical
  induction n with
  | zero =>
    letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    apply topologySimplexMap_nondegenerate_of_positive_le
    intro i
    rw [p.weights_apply_eq_one i]
    exact zero_lt_one
  | succ n ih =>
    by_cases hp : ∀ i, 0 < p.weights i
    · exact topologySimplexMap_nondegenerate_of_positive_le X (n + 1) x p hp
    · obtain ⟨i, hi⟩ : ∃ i, p.weights i = 0 := by
        obtain ⟨i, hi⟩ := not_forall.mp hp
        exact ⟨i, le_antisymm (not_lt.mp hi) (p.weights_nonneg i)⟩
      have hp_range : p ∈ Set.range (StdSimplex.map i.succAbove) := by
        apply (StdSimplex.mem_range_map_iff i.succAbove p).mpr
        intro j hj
        have hji : j = i := by simpa only [Fin.range_succAbove, mem_compl_iff,
          mem_singleton_iff, not_not] using hj
        simpa only [hji] using hi
      obtain ⟨q, rfl⟩ := hp_range
      obtain ⟨m, y, r, hm, hr, heq⟩ := ih (X.δ i x) q
      refine ⟨m, y, r, hm.trans (Nat.le_succ n), hr, ?_⟩
      change topologySimplexMap X (n + 1) x (StdSimplex.map (SimplexCategory.δ i) q) = _
      rw [← topologySimplexMap_map]
      exact heq

lemma topologySimplexMap_nondegenerate_of_positive (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌)
    (p : StdSimplex ℝ (Fin (n + 1))) (hp : ∀ i, 0 < p.weights i) :
    ∃ (m : ℕ) (y : X.nonDegenerate m) (q : StdSimplex ℝ (Fin (m + 1))),
      (∀ i, 0 < q.weights i) ∧ topologySimplexMap X n x p = topologySimplexMap X m y.1 q := by
  obtain ⟨m, y, q, _, hq, heq⟩ := topologySimplexMap_nondegenerate_of_positive_le X n x p hp
  exact ⟨m, y, q, hq, heq⟩

lemma topologySimplexMap_nondegenerate_interior (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌)
    (p : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (y : X.nonDegenerate m) (q : StdSimplex ℝ (Fin (m + 1))),
      (∀ i, 0 < q.weights i) ∧ topologySimplexMap X n x p = topologySimplexMap X m y.1 q := by
  obtain ⟨m, y, q, _, hq, heq⟩ := topologySimplexMap_nondegenerate_interior_le X n x p
  exact ⟨m, y, q, hq, heq⟩

/-- Each point of Mathlib's actual realization belongs to an open nondegenerate simplex. -/
lemma exists_nondegenerate_interior_rep (X : SSet.{0}) (z : |X|) :
    ∃ (n : ℕ) (x : X.nonDegenerate n) (p : StdSimplex ℝ (Fin (n + 1))),
      (∀ i, 0 < p.weights i) ∧ topologySimplexMap X n x.1 p = z := by
  let c := SSet.toTop.mapCocone (Presheaf.coconeOfRepresentable X)
  have hc : IsColimit c := isColimitOfPreserves SSet.toTop (Presheaf.colimitOfRepresentable X)
  have hc' := isColimitOfPreserves (forget TopCat) hc
  obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit hc' z
  let n := j.unop.obj.unop.len
  have ht' : topologySimplexMap X n j.unop.val (SimplexCategory.toTopHomeo ⦋n⦌ t) = z := by
    rw [topologySimplexMap_eq]
    change SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.val)
      ((SimplexCategory.toTopHomeo ⦋n⦌).symm (SimplexCategory.toTopHomeo ⦋n⦌ t)) = z
    exact (congrArg (fun w : |Δ[n]| ↦ SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.val) w)
      ((SimplexCategory.toTopHomeo ⦋n⦌).symm_apply_apply (show |Δ[n]| from t))).trans ht
  obtain ⟨m, y, q, hq, heq⟩ := topologySimplexMap_nondegenerate_interior X n j.unop.val
    (SimplexCategory.toTopHomeo ⦋n⦌ t)
  exact ⟨m, y, q, hq, heq.symm.trans ht'⟩

lemma iUnion_nondegenerate_interior_eq_univ (X : SSet.{0}) :
    (⋃ n, ⋃ x : X.nonDegenerate n,
      topologySimplexMap X n x.1 '' {p | ∀ i, 0 < p.weights i}) = univ := by
  apply subset_antisymm (subset_univ _)
  intro z _
  obtain ⟨n, x, p, hp, rfl⟩ := exists_nondegenerate_interior_rep X z
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨x, ⟨p, hp, rfl⟩⟩⟩

end Submission.Obl.hs304_sset_realization_cw
