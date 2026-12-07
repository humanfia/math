-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.Cells

namespace Submission.Lib.KirbyMovieChecks

open Set Submission.Lib.KirbyBands

namespace Cell

private theorem subset_hull {d n : ℕ} (a : Cell d n) :
    a.points ⊆ convexHull ℚ (range a.vertex) := by
  rintro _ ⟨w, hw, hs, rfl⟩
  apply mem_convexHull_of_exists_fintype w a.vertex _ hs (mem_range_self ·) rfl
  intro i
  have h := hw i
  cases e : a.test i <;> simp [e, SignTest.holds] at h <;> linarith

private def below {d n m : ℕ} (a : Cell d n) (b : Cell d m) : Prop :=
  ∃ k, ∀ i j, a.vertex i k < b.vertex j k

local instance {d n m : ℕ} (a : Cell d n) (b : Cell d m) : Decidable (below a b) := by
  unfold below
  infer_instance

private theorem disjoint_of_below {d n m : ℕ} {a : Cell d n} {b : Cell d m} (h : below a b) :
    Disjoint a.points b.points := by
  obtain ⟨k, hk⟩ := h
  let f : (Fin d → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj k
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hl (i : Fin n) : a.vertex i k < x k :=
    convexHull_min (t := {p | a.vertex i k < f p}) (by rintro _ ⟨j, rfl⟩; exact hk i j)
      (convex_halfSpace_gt f.isLinear _) (b.subset_hull hxb)
  exact lt_irrefl (x k)
    (convexHull_min (t := {p | f p < x k}) (by rintro _ ⟨i, rfl⟩; exact hl i)
      (convex_halfSpace_lt f.isLinear _) (a.subset_hull hxa))

/-- Test coordinate boxes before eliminating the barycentric variables. -/
def separated {d n m : ℕ} (a : Cell d n) (b : Cell d m) : Bool :=
  decide (below a b) || decide (below b a) || a.misses b

theorem disjoint_of_separated {d n m : ℕ} {a : Cell d n} {b : Cell d m}
    (h : a.separated b = true) : Disjoint a.points b.points := by
  simp only [separated, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact disjoint_of_below h
  · exact (disjoint_of_below h).symm
  · exact disjoint_of_misses h

end Cell

def simpleTest (p : Loop) : Prop :=
  3 ≤ p.length ∧ (∀ e ∈ edges p, e.1 ≠ e.2) ∧
    (edges p).Pairwise (fun e f => (Cell.halfEdge e).separated (Cell.halfEdge f) = true)

scoped instance (p : Loop) : Decidable (simpleTest p) := by unfold simpleTest; infer_instance

theorem simple_from_pairs {p : Loop} (hl : 3 ≤ p.length)
    (hr : ∀ e ∈ edges p, e.1 ≠ e.2) (hp : (edges p).Pairwise (fun e f => Disjoint (Cell.halfEdge e).points (Cell.halfEdge f).points)) : Simple p := by
  refine ⟨hl, fun i j u v hu hv he => ?_⟩
  have hn (k l : Fin (edges p).length) (hlt : k < l) :
      Disjoint (Cell.halfEdge (edges p)[k]).points (Cell.halfEdge (edges p)[l]).points :=
    List.pairwise_iff_getElem.mp hp k l k.isLt l.isLt hlt
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (Set.disjoint_left.mp (hn i j hij) (Cell.halfEdge_mem _ hu)
      (he ▸ Cell.halfEdge_mem _ hv))
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp (hr _ (List.getElem_mem i.isLt))
    refine ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp (show (u-v) *
      ((edges p)[i].1 k - (edges p)[i].2 k) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hk))⟩
    have hh := congrFun he k
    change (1-u) * _ + u * _ = (1-v) * _ + v * _ at hh
    linarith only [hh]
  · exact False.elim (Set.disjoint_left.mp (hn j i hji) (Cell.halfEdge_mem _ hv)
      (he.symm ▸ Cell.halfEdge_mem _ hu))

theorem simple_of_test {p : Loop} (h : simpleTest p) : Simple p :=
  simple_from_pairs h.1 h.2.1 (h.2.2.imp (fun h => Cell.disjoint_of_separated h))

def loopsSeparated (p q : Loop) : Bool :=
  (edges p).all fun e => (edges q).all fun f => (Cell.edge e).separated (Cell.edge f)

theorem loci_disjoint {p q : Loop} (h : loopsSeparated p q = true) :
    Disjoint (locus p) (locus q) := by
  rw [Set.disjoint_left]
  rintro x ⟨e, he, hx⟩ ⟨f, hf, hy⟩
  have hd := Cell.disjoint_of_separated (List.all_eq_true.mp (List.all_eq_true.mp h e he) f hf)
  rw [Cell.edge_points, Cell.edge_points] at hd
  exact Set.disjoint_left.mp hd hx hy

def diskMisses (a b c : Point) (p : Loop) : Bool :=
  (edges p).all fun e => (Cell.triangle a b c).separated (Cell.edge e)

theorem disk_disjoint {a b c : Point} {p : Loop} (h : diskMisses a b c p = true) :
    Disjoint (convexHull ℚ ({a,b,c} : Set Point)) (locus p) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨e, he, hy⟩
  have hd := Cell.disjoint_of_separated (List.all_eq_true.mp h e he)
  rw [Cell.edge_points, Cell.triangle_points] at hd
  exact Set.disjoint_left.mp hd hx hy

theorem triangle_independent {a b c : Point} (i j : Fin 3)
    (hd : (b i - a i) * (c j - a j) - (b j - a j) * (c i - a i) ≠ 0) :
    AffineIndependent ℚ ![a,b,c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hwt k
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ hw a] at hwt
  simp [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_succ] at hwt
  have h (l : Fin 3) : w 1 * (b l - a l) + w 2 * (c l - a l) = 0 := congrFun hwt l
  have hw₁ : w 1 = 0 := (mul_eq_zero.mp (show w 1 *
      ((b i-a i)*(c j-a j) - (b j-a j)*(c i-a i)) = 0 by
    linear_combination (c j-a j) * h i - (c i-a i) * h j)).resolve_right hd
  have hw₂ : w 2 = 0 := (mul_eq_zero.mp (show w 2 *
      ((b i-a i)*(c j-a j) - (b j-a j)*(c i-a i)) = 0 by
    linear_combination (b i-a i) * h j - (b j-a j) * h i)).resolve_right hd
  simp [Fin.sum_univ_succ, hw₁, hw₂] at hw
  fin_cases k <;> assumption

end Submission.Lib.KirbyMovieChecks
