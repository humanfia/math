import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.Reciprocity
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

/-! A triangle chain bounding one cuff in the complement certifies a zero cone on the other. -/

namespace Submission.Obl.Piccirillo__pantsOfLongitudeSplice

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open TrianglePair
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (disk)

/-- Intersect the boundary of a filling triangle with a cone face. Only its two
radial sides contribute when the base edge misses the filling. -/
theorem Generic.triangle_count {V : Finset Point} {o : Point} (ho : Generic V o)
    (T : Triangle) (hT : ∀ i, T i ∈ V) (e : Edge) (ha : e.1 ∈ V) (hb : e.2 ∈ V)
    (hclear : Disjoint (convexHull ℚ (range T)) (segment ℚ e.1 e.2)) :
    piercing o e (T 0,T 1) + piercing o e (T 1,T 2) + piercing o e (T 2,T 0) =
      piercing (T 0) (T 1,T 2) (o,e.1) - piercing (T 0) (T 1,T 2) (o,e.2) := by
  let B : Triangle := ![o,e.1,e.2]
  have h₁ : Regular T B := by
    intro i
    apply ho.piercing_or_disjoint ha hb (hT _) (hT _)
    apply hclear.symm.mono_right
    apply (convex_convexHull ℚ _).segment_subset <;> exact subset_convexHull _ _ ⟨_,rfl⟩
  have heq : range T = {T 0,T 1,T 2} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro (rfl|rfl|rfl) <;> exact ⟨_,rfl⟩
  change Disjoint (convexHull ℚ (range T)) (segment ℚ e.1 e.2) at hclear
  rw [heq] at hclear
  change Disjoint (disk (T 0) (T 1) (T 2)) (segment ℚ e.1 e.2) at hclear
  have ha' := ho.radial_piercing (hT 0) (hT 1) (hT 2) ha
    (fun h => disjoint_left.mp hclear h (left_mem_segment ..))
  have hb' := ho.radial_piercing (hT 0) (hT 1) (hT 2) hb
    (fun h => disjoint_left.mp hclear h (right_mem_segment ..))
  have h₂ : Regular B T := by
    intro i
    fin_cases i
    · exact Or.inr hclear
    · change piercing _ _ (e.2,o) ≠ 0 ∨ Disjoint _ (segment ℚ e.2 o)
      rw [piercing_reverse _ _ _ o e.2, segment_symm ℚ e.2 o]
      simpa only [neg_ne_zero] using hb'
    · exact ha'
  have hh := boundary_reciprocity T B h₁ h₂
  simp only [Fin.sum_univ_three] at hh
  change piercing o e (T 1,T 2) + piercing o e (T 2,T 0) + piercing o e (T 0,T 1) =
    piercing (T 0) (T 1,T 2) e + piercing (T 0) (T 1,T 2) (e.2,o) +
      piercing (T 0) (T 1,T 2) (o,e.1) at hh
  rw [piercing_reverse _ _ _ o e.2,piercing_zero_of_clear hclear] at hh
  linarith

private theorem map_sum_neg {α : Type*} (l : List α) (F : α → ℤ) :
    (l.map fun a => -F a).sum = -(l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_comm]

theorem sum_differences (q : Loop) (F : Point → ℤ) :
    ((edges q).map fun e => F e.1 - F e.2).sum = 0 := by
  have h : (q.rotate 1).length = q.length := List.length_rotate ..
  simp only [sub_eq_add_neg,List.sum_map_add,map_sum_neg]
  change (((q.zip (q.rotate 1)).map (F ∘ Prod.fst)).sum) +
    -(((q.zip (q.rotate 1)).map (F ∘ Prod.snd)).sum) = 0
  rw [← List.map_map,← List.map_map,List.map_fst_zip h.ge,List.map_snd_zip h.le,
    ((List.rotate_perm q 1).map F).sum_eq,add_neg_cancel]

private theorem list_sum_swap {α β : Type*} (l : List α) (m : List β) (f : α → β → ℤ) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,List.sum_map_add,ih]

/-- Use any apex generic for the vertices of the chain and both polygons. -/
theorem Generic.coneCount_of_filling {V : Finset Point} {o : Point} (ho : Generic V o)
    {p q : Loop} (hq : ∀ x ∈ q, x ∈ V) (ts : List Triangle)
    (hT : ∀ T ∈ ts, ∀ i, T i ∈ V)
    (bd : (ts.map triangleBoundary).sum = ((edges p).map fun e => orientedEdge e.1 e.2).sum)
    (avoid : ∀ T ∈ ts, Disjoint (convexHull ℚ (range T)) (locus q)) :
    coneCount o q p = 0 := by
  classical
  let P (e : Edge) := ((edges q).map fun f => piercing o f e).sum
  let L := Finsupp.linearCombination ℤ P
  have hL (a b : Point) : L (orientedEdge a b) = P (a,b) + P (a,b) := by
    have h (f : Edge) := piercing_reverse o f.1 f.2 a b
    simp only [L,orientedEdge,map_sub,Finsupp.linearCombination_single,one_smul]
    simp only [P,h,map_sum_neg,sub_neg_eq_add]
  have zero (T : Triangle) (hmem : T ∈ ts) : L (triangleBoundary T) = 0 := by
    have eqn (e : Edge) (he : e ∈ edges q) :=
      ho.triangle_count T (hT T hmem) e (hq _ (edge_endpoints he).1) (hq _ (edge_endpoints he).2)
        ((avoid T hmem).mono_right (show segment ℚ e.1 e.2 ⊆ locus q from fun x hx => ⟨e,he,hx⟩))
    have H := congrArg List.sum (List.map_congr_left eqn)
    rw [sum_differences q (fun x => piercing (T 0) (T 1,T 2) (o,x))] at H
    simp only [List.sum_map_add] at H
    change P (T 0,T 1) + P (T 1,T 2) + P (T 2,T 0) = 0 at H
    simp only [triangleBoundary,map_add,hL]
    linarith
  have H := congrArg L bd
  simp only [map_list_sum,List.map_map,Function.comp_def,hL,List.sum_map_add] at H
  have H' : (ts.map fun T => L (triangleBoundary T)).sum = 0 :=
    List.sum_eq_zero (fun z hz => by obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hz; exact zero T hT)
  rw [H'] at H
  unfold coneCount
  rw [list_sum_swap]
  change ((edges p).map P).sum = 0
  linarith

/-- Exchange the two cuffs when converting a complementary integral filling
to a rational zero-sum cone. -/
theorem balancedCone_of_reverse_zeroLink {p q : Loop} (hp : Simple p) (hq : Simple q)
    (hd : Disjoint (locus p) (locus q)) (h : ZeroLink p q) : BalancedCone q p := by
  classical
  obtain ⟨ts,bd,avoid⟩ := h
  let V := (p ++ q).toFinset ∪ ts.toFinset.biUnion (fun T => Finset.univ.image T)
  have hpV (x) (hx : x ∈ p) : x ∈ V := by simp [V,hx]
  have hqV (x) (hx : x ∈ q) : x ∈ V := by simp [V,hx]
  obtain ⟨o,ho⟩ := exists_generic V
  apply ho.balancedCone hqV hpV hq hp hd.symm
  apply ho.coneCount_of_filling hqV ts _ bd avoid
  exact fun T hT i => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨T,List.mem_toFinset.mpr hT,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

theorem balancedCone_swap {p q : Loop} (h : BalancedCone p q) : BalancedCone q p :=
  balancedCone_of_reverse_zeroLink h.1 h.2.1 h.2.2.1 (Submission.Piccirillo.zeroLinkOfBalancedCone p q h)

theorem balancedCone_of_zeroLink {p q : Loop} (hp : Simple p) (hq : Simple q)
    (hd : Disjoint (locus p) (locus q)) (h : ZeroLink p q) : BalancedCone p q :=
  balancedCone_swap (balancedCone_of_reverse_zeroLink hp hq hd h)

end Submission.Obl.Piccirillo__pantsOfLongitudeSplice
