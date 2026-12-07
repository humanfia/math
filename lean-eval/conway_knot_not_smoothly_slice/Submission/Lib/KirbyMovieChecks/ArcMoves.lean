-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.PolygonChecks

namespace Submission.Lib.KirbyMovieChecks

open Set Submission.Lib.KirbyBands

private def clear (e f : Edge) : Prop := Disjoint (Cell.halfEdge e).points (Cell.halfEdge f).points

private theorem halfEdge_params {e : Edge} {z : Point} (h : z ∈ (Cell.halfEdge e).points) :
    ∃ u ∈ Ico (0 : ℚ) 1, (1-u) • e.1 + u • e.2 = z := by
  obtain ⟨w, hw, hs, he⟩ := h
  have h₀ : 0 < w 0 := hw 0
  have h₁ : 0 ≤ w 1 := hw 1
  rw [Fin.sum_univ_two] at hs
  refine ⟨w 1, ⟨h₁, by linarith⟩, ?_⟩
  simpa [Cell.halfEdge, Fin.sum_univ_two, show 1-w 1 = w 0 by linarith] using he

private theorem simple_pairs {p : Loop} (hp : Simple p) : (edges p).Pairwise clear := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [clear, Set.disjoint_left]
  intro z hz hz'
  obtain ⟨u,hu,he⟩ := halfEdge_params hz
  obtain ⟨v,hv,he'⟩ := halfEdge_params hz'
  have hh := hp.2 ⟨i,hi⟩ ⟨j,hj⟩ u v hu hv (he.trans he'.symm)
  exact hij.ne (congrArg Fin.val hh.1)

/-- The complementary edges retain their simplicity. Only pairs involving a
new edge need testing when a small arc of a large polygon is replaced. -/
def newEdgesTest (dest : Loop) (newEdges rest : List Edge) : Prop :=
  3 ≤ dest.length ∧ (∀ e ∈ edges dest, e.1 ≠ e.2) ∧
    newEdges.Pairwise (fun e f => (Cell.halfEdge e).separated (Cell.halfEdge f) = true) ∧
    ∀ e ∈ newEdges, ∀ f ∈ rest, (Cell.halfEdge e).separated (Cell.halfEdge f) = true

scoped instance (dest : Loop) (newEdges rest : List Edge) : Decidable (newEdgesTest dest newEdges rest) := by
  unfold newEdgesTest
  infer_instance

theorem simple_after_replacement {src dest : Loop} {oldEdges newEdges rest : List Edge}
    (hs : Simple src) (ho : (edges src).Perm (oldEdges ++ rest))
    (hn : (edges dest).Perm (newEdges ++ rest)) (ht : newEdgesTest dest newEdges rest) : Simple dest := by
  obtain ⟨hl, hr, hp, hd⟩ := ht
  apply simple_from_pairs hl hr
  apply hn.symm.pairwise _ (fun h => Disjoint.symm h)
  refine List.pairwise_append.mpr ⟨hp.imp (fun h => Cell.disjoint_of_separated h), ?_,
    fun e he f hf => Cell.disjoint_of_separated (hd _ he _ hf)⟩
  exact (List.pairwise_append.mp (ho.pairwise (simple_pairs hs) (fun h => Disjoint.symm h))).2.1

private theorem carrier_perm {es fs : List Edge} (h : es.Perm fs) : carrier es = carrier fs := by
  delta carrier
  ext
  simp [h.mem_iff]

private theorem carrier_cons (e : Edge) (es : List Edge) :
    carrier (e :: es) = segment ℚ e.1 e.2 ∪ carrier es := by
  delta carrier
  ext
  simp [or_and_right, exists_or]

/-- Drop the endpoints of e equal to a or b. -/
private def exceptEnds (e : Edge) (a b : Point) : Cell 3 2 :=
  ⟨![e.1,e.2], ![if e.2 = a ∨ e.2 = b then .positive else .nonnegative,
                  if e.1 = a ∨ e.1 = b then .positive else .nonnegative]⟩

private theorem exceptEnds_mem {e : Edge} {a b x : Point} (hx : x ∈ segment ℚ e.1 e.2)
    (ha : x ≠ a) (hb : x ≠ b) : x ∈ (exceptEnds e a b).points := by
  rw [segment_eq_image] at hx
  obtain ⟨u, hu, he⟩ := hx
  refine ⟨![1-u,u], ?_, by simp [Fin.sum_univ_two], by simpa [exceptEnds, Fin.sum_univ_two] using he⟩
  intro i
  fin_cases i
  · change (if _ then SignTest.positive else .nonnegative).holds (1-u)
    split
    next h =>
      apply sub_pos.mpr
      apply lt_of_le_of_ne hu.2
      rintro rfl
      simp at he
      grind
    next => exact sub_nonneg.mpr hu.2
  · change (if _ then SignTest.positive else .nonnegative).holds u
    split
    next h =>
      apply lt_of_le_of_ne hu.1
      rintro rfl
      simp at he
      grind
    next => exact hu.1

private def minor (a b c : Point) (i j : Fin 3) : ℚ :=
  (b i - a i) * (c j - a j) - (b j - a j) * (c i - a i)

/-- A subdivision or its inverse. -/
def subdivisionTest (a b c : Point) : Prop :=
  ∃ i, b i ≠ a i ∧
    let u := (c i-a i)/(b i-a i)
    u ∈ Icc (0 : ℚ) 1 ∧ (1-u) • a + u • b = c

local instance (a b c : Point) : Decidable (subdivisionTest a b c) := by
  unfold subdivisionTest
  infer_instance

private theorem subdivision_segments {a b c : Point} (h : subdivisionTest a b c) :
    segment ℚ a c ∪ segment ℚ c b = segment ℚ a b := by
  obtain ⟨i, _, hu, hv⟩ := h
  let t := (c i-a i)/(b i-a i)
  let f := AffineMap.lineMap (k := ℚ) a b
  have hf : f t = c := by simpa [f, AffineMap.lineMap_apply_module] using hv
  have eq := congrArg (fun s : Set ℚ => f '' s) (Set.Icc_union_Icc_eq_Icc hu.1 hu.2)
  rw [← segment_eq_Icc hu.1, ← segment_eq_Icc hu.2, ← segment_eq_Icc (zero_le_one' ℚ),
    Set.image_union, image_segment, image_segment, image_segment] at eq
  change segment ℚ (f 0) (f t) ∪ segment ℚ (f t) (f 1) = segment ℚ (f 0) (f 1) at eq
  rw [hf] at eq
  simpa only [f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using eq

/-- Certify the common complementary arc and the empty triangle relative
to a list of edges of the stationary components. -/
def arcTest (a b c : Point) (rest avoid : List Edge) : Prop :=
  subdivisionTest a b c ∨
    ((∃ i j, minor a b c i j ≠ 0) ∧
    (∀ e ∈ rest, (Cell.triangle a b c).separated (exceptEnds e a b) = true) ∧
    (∀ e ∈ avoid, (Cell.triangle a b c).separated (Cell.edge e) = true))

scoped instance (a b c : Point) (rest avoid : List Edge) : Decidable (arcTest a b c rest avoid) := by
  unfold arcTest
  infer_instance

theorem arc_isotopy {p q : Loop} {a b c : Point} {rest avoid : List Edge}
    (hp : (edges p).Perm ((a,b)::rest))
    (hq : (edges q).Perm ((a,c)::(c,b)::rest))
    (h : arcTest a b c rest avoid) : IsotopyStep p q (carrier avoid) := by
  have he := carrier_perm hp
  have he' := carrier_perm hq
  simp only [carrier_cons] at he he'
  rcases h with h | ⟨⟨i,j,hm⟩, hrest, havoid⟩
  · apply Or.inl
    delta locus
    rw [he, he', ← Set.union_assoc, subdivision_segments h]
  · refine Or.inr (Or.inl ⟨a,b,c,rest,triangle_independent i j hm, ?_, ?_, ?_, ?_⟩)
    · rw [Set.disjoint_left]
      rintro x hx ⟨e, he, hy⟩
      have hd := Cell.disjoint_of_separated (havoid e he)
      rw [Cell.edge_points, Cell.triangle_points] at hd
      exact Set.disjoint_left.mp hd hx hy
    · rintro x ⟨⟨e,he,hy⟩, hx⟩
      by_contra hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      have hd := Cell.disjoint_of_separated (hrest e he)
      rw [Cell.triangle_points] at hd
      exact Set.disjoint_left.mp hd hx (exceptEnds_mem hy hn.1 hn.2)
    · exact he.trans (Set.union_comm ..)
    · delta locus
      rw [he']
      ac_rfl

end Submission.Lib.KirbyMovieChecks
