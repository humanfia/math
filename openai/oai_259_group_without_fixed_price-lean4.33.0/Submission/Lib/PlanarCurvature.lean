import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
The numerical part of the corner count in Section 6. We use the paper's
weights (rather than a topological encoding of the diagram). Inner vertices
with an edge to the outer vertex are described by their cyclic gaps: bigons
have weight zero, and every other gap contains a specified number of inner
edges. These data are exactly what the diagram construction must provide.
-/

namespace Submission.Lib.PlanarCurvature

open scoped BigOperators

noncomputable section

/-- Euler's formula and the face inequalities imply the curvature bound.
`V` indexes inner vertices; the outer vertex is omitted from `V`. -/
theorem curvature_from_faces {V F : Type*} [Fintype V] [Fintype F]
    (edges : ℕ) (length : F → ℕ) (vertexCost : V → ℝ) (faceCost : F → ℝ)
    (balance : ∑ v, vertexCost v = ∑ f, faceCost f)
    (perimeter : ∑ f, length f = 2 * edges)
    (euler : Fintype.card V + Fintype.card F = edges + 1)
    (face_bound : ∀ f, faceCost f ≤ (length f : ℝ) - 2) :
    2 ≤ ∑ v, (2 - vertexCost v) := by
  have hp : ∑ f, (length f : ℝ) = 2 * (edges : ℝ) := by
    exact_mod_cast perimeter
  have he : (Fintype.card V : ℝ) + (Fintype.card F : ℝ) = (edges : ℝ) + 1 := by
    exact_mod_cast euler
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun f _ => face_bound f)
  have hf : ∑ f, ((length f : ℝ) - 2) =
      2 * (edges : ℝ) - 2 * (Fintype.card F : ℝ) := by
    rw [Finset.sum_sub_distrib, hp]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hv : ∑ v, (2 - vertexCost v) =
      2 * (Fintype.card V : ℝ) - ∑ v, vertexCost v := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hf] at hb
  rw [hv]
  linarith

/-- If every positive contribution is at most one and the total is at least
 two, two distinct vertices have positive contribution. Negative contributions
 are allowed. -/
theorem two_positive_vertices {V : Type*} [Fintype V] (cost : V → ℝ)
    (curvature : 2 ≤ ∑ v, (2 - cost v))
    (positive_bound : ∀ v, cost v < 2 → 1 ≤ cost v) :
    ∃ v w, v ≠ w ∧ cost v < 2 ∧ cost w < 2 := by
  classical
  have hex : ∃ v, cost v < 2 := by
    by_contra h
    push Not at h
    have hs : ∑ v, (2 - cost v) ≤ 0 := by
      exact Finset.sum_nonpos (fun v _ => by linarith [h v])
    linarith
  obtain ⟨v, hv⟩ := hex
  have hex' : ∃ w, w ≠ v ∧ cost w < 2 := by
    by_contra h
    push Not at h
    have hs : ∑ w, (2 - cost w) ≤ ∑ w, if w = v then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : w = v
      · subst w
        simp only [ite_true]
        linarith [positive_bound v hv]
      · simp only [if_neg hw]
        linarith [h w hw]
    have ht : ∑ w, (if w = v then (1 : ℝ) else 0) = 1 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ht] at hs
    linarith
  obtain ⟨w, hw, hwc⟩ := hex'
  exact ⟨v, w, hw.symm, hv, hwc⟩

/-- A nonbigon gap with `h` inner edges has this cost. When `h = 0` its
 single corner costs one; otherwise the end corners cost one half each and
 its `h - 1` middle corners cost one third each. -/
def nonbigonGapCost (h : ℕ) : ℝ := 1 + ((h - 1 : ℕ) : ℝ) / 3

theorem one_le_nonbigonGapCost (h : ℕ) : 1 ≤ nonbigonGapCost h := by
  unfold nonbigonGapCost
  have hn : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) / 3 := by positivity
  linarith

/-- Cost less than two permits only one nonbigon gap, containing at most
 three inner edges. -/
theorem one_nonbigon_gap {I : Type*} (s : Finset I) (h : I → ℕ)
    (nonempty : s.Nonempty) (positive : ∑ i ∈ s, nonbigonGapCost (h i) < 2) :
    ∃ i, s = {i} ∧ h i ≤ 3 := by
  classical
  have hc : (s.card : ℝ) ≤ ∑ i ∈ s, nonbigonGapCost (h i) := by
    calc
      (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ s, nonbigonGapCost (h i) :=
        Finset.sum_le_sum (fun i _ => one_le_nonbigonGapCost (h i))
  have hc' : s.card < 2 := by exact_mod_cast (lt_of_le_of_lt hc positive)
  have hc'' : s.card = 1 := by
    have := Finset.one_le_card.mpr nonempty
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc''
  refine ⟨i, hi, ?_⟩
  have hi' : nonbigonGapCost (h i) < 2 := by simpa [hi] using positive
  by_contra hn
  have hh : 3 ≤ h i - 1 := by omega
  have hh' : (3 : ℝ) ≤ ((h i - 1 : ℕ) : ℝ) := by exact_mod_cast hh
  unfold nonbigonGapCost at hi'
  linarith

/-- The combinatorial information at an inner vertex. If it has outer
 edges, its cyclic gaps partition its inner edges. `nonbigon` records the
 gaps that fail to bound a bigon. -/
structure InnerVertexData where
  degree : ℕ
  outerEdges : ℕ
  nonbigon : Finset (Fin outerEdges)
  innerEdges : Fin outerEdges → ℕ
  degree_eq : 0 < outerEdges →
    degree = outerEdges + ∑ i ∈ nonbigon, innerEdges i

namespace InnerVertexData

/-- The total corner weight at an inner vertex. -/
def cost (v : InnerVertexData) : ℝ :=
  if v.outerEdges = 0 then (v.degree : ℝ) / 3
  else ∑ i ∈ v.nonbigon, nonbigonGapCost (v.innerEdges i)

/-- Every gap is a bigon, so the vertex gives a full cyclic match. -/
def Full (v : InnerVertexData) : Prop :=
  v.nonbigon = ∅ ∧ v.degree = v.outerEdges

/-- There is exactly one nonbigon gap. Its complement is a single bigon
 string on at least `degree - 3` outer edges. -/
def Long (v : InnerVertexData) : Prop :=
  ∃ i : Fin v.outerEdges, v.nonbigon = {i} ∧ v.innerEdges i ≤ 3 ∧
    v.degree ≤ v.outerEdges + 3

theorem outerEdges_pos (v : InnerVertexData) (large : 7 ≤ v.degree)
    (positive : v.cost < 2) : 0 < v.outerEdges := by
  by_contra hn
  have hz : v.outerEdges = 0 := by omega
  have hd : (7 : ℝ) ≤ (v.degree : ℝ) := by exact_mod_cast large
  simp [cost, hz] at positive
  linarith

/-- The local conclusion of the corner count at a positive vertex. -/
theorem full_or_long (v : InnerVertexData) (large : 7 ≤ v.degree)
    (positive : v.cost < 2) : v.Full ∨ v.Long := by
  classical
  have ho := v.outerEdges_pos large positive
  have hd := v.degree_eq ho
  have hc : v.cost = ∑ i ∈ v.nonbigon, nonbigonGapCost (v.innerEdges i) := by
    simp only [cost, Nat.ne_of_gt ho, if_false]
  by_cases hn : v.nonbigon = ∅
  · left
    exact ⟨hn, by simpa [hn] using hd⟩
  · right
    have hs : v.nonbigon.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨i, hi, hb⟩ := one_nonbigon_gap v.nonbigon v.innerEdges hs (by
      rwa [← hc])
    refine ⟨i, hi, hb, ?_⟩
    simp only [hi, Finset.sum_singleton] at hd
    omega

theorem one_le_cost_of_long (v : InnerVertexData) (long : v.Long) : 1 ≤ v.cost := by
  obtain ⟨i, hi, _, _⟩ := long
  have ho : v.outerEdges ≠ 0 := Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt)
  simpa [cost, ho, hi] using one_le_nonbigonGapCost (v.innerEdges i)

end InnerVertexData

/-- The global alternative in the planar corner count: either a full match
 occurs, or two distinct inner vertices each supply a long bigon string. -/
theorem full_or_two_long_vertices {V : Type*} [Fintype V] (data : V → InnerVertexData)
    (large : ∀ v, 7 ≤ (data v).degree)
    (curvature : 2 ≤ ∑ v, (2 - (data v).cost)) :
    (∃ v, (data v).Full) ∨
      ∃ v w, v ≠ w ∧ (data v).Long ∧ (data w).Long := by
  classical
  by_cases hf : ∃ v, (data v).Full
  · exact Or.inl hf
  · have hlong : ∀ v, (data v).cost < 2 → (data v).Long := by
      intro v hv
      exact ((data v).full_or_long (large v) hv).resolve_left (fun h => hf ⟨v, h⟩)
    obtain ⟨v, w, hvw, hv, hw⟩ := two_positive_vertices (fun v => (data v).cost)
      curvature (fun v hv => (data v).one_le_cost_of_long (hlong v hv))
    exact Or.inr ⟨v, w, hvw, hlong v hv, hlong w hw⟩

/-- The weight of a corner in a face of length at least three. `outer`
records the occurrences of the outer vertex in this face walk; repeated
vertices are represented by distinct corner positions. -/
def faceCornerCost {C : Type*} [DecidableEq C] (outer : Finset C)
    (previous next : C → C) (c : C) : ℝ :=
  if c ∈ outer then 0
  else if previous c ∈ outer then
    if next c ∈ outer then 1 else 1 / 2
  else if next c ∈ outer then 1 / 2 else 1 / 3

theorem faceCornerCost_le_one {C : Type*} [DecidableEq C] (outer : Finset C)
    (previous next : C → C) (c : C) :
    faceCornerCost outer previous next c ≤
      1 - (if c ∈ outer then (1 : ℝ) else 0) := by
  unfold faceCornerCost
  split_ifs <;> norm_num

/-- With at most one outer corner, the two neighbors of any corner cannot
both be outer. This gives an additive estimate whose neighbor terms telescope
when summed around the face. -/
theorem faceCornerCost_le_thirds {C : Type*} [DecidableEq C] (outer : Finset C)
    (previous next : C → C) (distinct : ∀ c, previous c ≠ next c)
    (small : outer.card ≤ 1) (c : C) :
    faceCornerCost outer previous next c ≤
      (1 - (if c ∈ outer then (1 : ℝ) else 0)) / 3 +
      (if previous c ∈ outer then (1 : ℝ) else 0) / 6 +
      (if next c ∈ outer then (1 : ℝ) else 0) / 6 := by
  have hboth : ¬ (previous c ∈ outer ∧ next c ∈ outer) := by
    rintro ⟨hp, hn⟩
    exact distinct c (Finset.card_le_one.mp small _ hp _ hn)
  by_cases hc : c ∈ outer <;> by_cases hp : previous c ∈ outer <;>
    by_cases hn : next c ∈ outer <;> simp_all [faceCornerCost] <;> norm_num

/-- The face inequality in Section 6, including face walks with repeated
vertices. `C` consists of positions, and `previous` and `next` are the cyclic
neighbor permutations of those positions. The hypotheses on these permutations
hold for a cyclic face walk of length at least three. -/
theorem face_cost_bound {C : Type*} [Fintype C] [DecidableEq C] (outer : Finset C)
    (previous next : Equiv.Perm C) (distinct : ∀ c, previous c ≠ next c)
    (large : 3 ≤ Fintype.card C) :
    ∑ c, faceCornerCost outer previous next c ≤ (Fintype.card C : ℝ) - 2 := by
  have hi : ∑ c, (if c ∈ outer then (1 : ℝ) else 0) = (outer.card : ℝ) := by
    simp
  have hp : ∑ c, (if previous c ∈ outer then (1 : ℝ) else 0) =
      (outer.card : ℝ) := by
    rw [Equiv.sum_comp previous (fun c => if c ∈ outer then (1 : ℝ) else 0), hi]
  have hn : ∑ c, (if next c ∈ outer then (1 : ℝ) else 0) =
      (outer.card : ℝ) := by
    rw [Equiv.sum_comp next (fun c => if c ∈ outer then (1 : ℝ) else 0), hi]
  by_cases hs : outer.card ≤ 1
  · have hb := Finset.sum_le_sum (s := Finset.univ)
      (fun c _ => faceCornerCost_le_thirds outer previous next distinct hs c)
    have he : (∑ c,
        ((1 - (if c ∈ outer then (1 : ℝ) else 0)) / 3 +
        (if previous c ∈ outer then (1 : ℝ) else 0) / 6 +
        (if next c ∈ outer then (1 : ℝ) else 0) / 6)) =
        (Fintype.card C : ℝ) / 3 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hi, hp, hn]
      ring
    rw [he] at hb
    have hl : (3 : ℝ) ≤ (Fintype.card C : ℝ) := by exact_mod_cast large
    linarith
  · have hb := Finset.sum_le_sum (s := Finset.univ)
      (fun c _ => faceCornerCost_le_one outer previous next c)
    have he : (∑ c, (1 - (if c ∈ outer then (1 : ℝ) else 0))) =
        (Fintype.card C : ℝ) - (outer.card : ℝ) := by
      rw [Finset.sum_sub_distrib, hi]
      simp
    rw [he] at hb
    have hl : 2 ≤ outer.card := by omega
    have hl' : (2 : ℝ) ≤ (outer.card : ℝ) := by exact_mod_cast hl
    linarith

/-- Bigons have zero corner weight. Together with `face_cost_bound`, this
handles every face once monogons have been excluded. -/
theorem face_cost_bound_with_bigons {C : Type*} [Fintype C] [DecidableEq C]
    (outer : Finset C) (previous next : Equiv.Perm C)
    (no_monogon : 2 ≤ Fintype.card C)
    (distinct : 3 ≤ Fintype.card C → ∀ c, previous c ≠ next c) :
    (if Fintype.card C = 2 then (0 : ℝ)
      else ∑ c, faceCornerCost outer previous next c) ≤ (Fintype.card C : ℝ) - 2 := by
  by_cases hb : Fintype.card C = 2
  · simp [hb]
  · have hl : 3 ≤ Fintype.card C := by omega
    simpa only [if_neg hb] using face_cost_bound outer previous next (distinct hl) hl

/-- The complete numerical conclusion for a diagram with face and vertex
weights. Constructing the diagram and turning its bigons into word matches
are independent of this arithmetic statement. -/
theorem planar_curvature_alternative {V F : Type*} [Fintype V] [Fintype F]
    (edges : ℕ) (length : F → ℕ) (data : V → InnerVertexData) (faceCost : F → ℝ)
    (large : ∀ v, 7 ≤ (data v).degree)
    (balance : ∑ v, (data v).cost = ∑ f, faceCost f)
    (perimeter : ∑ f, length f = 2 * edges)
    (euler : Fintype.card V + Fintype.card F = edges + 1)
    (face_bound : ∀ f, faceCost f ≤ (length f : ℝ) - 2) :
    (∃ v, (data v).Full) ∨
      ∃ v w, v ≠ w ∧ (data v).Long ∧ (data w).Long := by
  apply full_or_two_long_vertices data large
  exact curvature_from_faces edges length (fun v => (data v).cost) faceCost
    balance perimeter euler face_bound

end

end Submission.Lib.PlanarCurvature
