import Submission.Lib.KirbyPictures

/-! The quotient of oriented edge chains by boundaries of triangle lists in the complement. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

open Set Submission.Lib.KirbyBands
noncomputable section

abbrev Chain := Edge →₀ ℤ

def disk (a b c : Point) := convexHull ℚ ({a,b,c} : Set Point)

theorem range_triangle (a b c : Point) : range ![a,b,c] = ({a,b,c} : Set Point) := by
  ext
  simp [or_comm,or_left_comm]

private theorem reverse_edge (a b : Point) : orientedEdge b a = -orientedEdge a b := by
  simp [orientedEdge]

def fills (Q : Set Point) : AddSubgroup Chain where
  carrier := {z | ∃ ts : List Triangle, (ts.map triangleBoundary).sum = z ∧
    ∀ t ∈ ts, Disjoint (convexHull ℚ (range t)) Q}
  zero_mem' := ⟨[],rfl,by simp⟩
  add_mem' := by
    rintro _ _ ⟨ts,rfl,ht⟩ ⟨us,rfl,hu⟩
    exact ⟨ts ++ us, by simp, by intro t h; exact (List.mem_append.mp h).elim (ht t) (hu t)⟩
  neg_mem' := by
    rintro _ ⟨ts,rfl,ht⟩
    let rev (t : Triangle) : Triangle := ![t 2,t 1,t 0]
    have hb (t : Triangle) : triangleBoundary (rev t) = -triangleBoundary t := by
      change orientedEdge (t 2) (t 1) + orientedEdge (t 1) (t 0) + orientedEdge (t 0) (t 2) = _
      rw [reverse_edge (t 1) (t 2), reverse_edge (t 0) (t 1), reverse_edge (t 2) (t 0)]
      unfold triangleBoundary
      abel
    refine ⟨ts.map rev, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def,hb] using (List.sum_neg (ts.map triangleBoundary)).symm
    · intro t ht'
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht'
      apply (ht s hs).mono_left (convexHull_mono ?_)
      rw [show range (rev s) = {s 2,s 1,s 0} from range_triangle ..]
      exact insert_subset ⟨2,rfl⟩ (insert_subset ⟨1,rfl⟩ (singleton_subset_iff.mpr ⟨0,rfl⟩))

abbrev Classes (Q : Set Point) := Chain ⧸ fills Q

def edgeClass (Q : Set Point) (a b : Point) : Classes Q :=
  QuotientAddGroup.mk' (fills Q) (orientedEdge a b)

theorem edge_swap (Q : Set Point) (a b : Point) : edgeClass Q b a = -edgeClass Q a b := by
  simp only [edgeClass,reverse_edge a b,map_neg]

def face (Q : Set Point) (a b c : Point) : Classes Q :=
  edgeClass Q a b + edgeClass Q b c + edgeClass Q c a

theorem face_clear {Q : Set Point} {a b c : Point} (h : Disjoint (disk a b c) Q) :
    face Q a b c = 0 := by
  change QuotientAddGroup.mk' (fills Q) _ + QuotientAddGroup.mk' _ _ + QuotientAddGroup.mk' _ _ = 0
  rw [← map_add, ← map_add]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨[![a,b,c]],by simp [triangleBoundary],by intro t ht; obtain rfl := List.mem_singleton.mp ht; rwa [range_triangle]⟩

theorem face_cyclic (Q : Set Point) (a b c : Point) : face Q b c a = face Q a b c := by
  unfold face
  abel

theorem face_swap (Q : Set Point) (a b c : Point) : face Q a c b = -face Q a b c := by
  unfold face
  rw [edge_swap Q c a,edge_swap Q b c,edge_swap Q a b]
  abel

theorem face_star (Q : Set Point) (a b c x : Point) :
    face Q a b c = face Q x a b + face Q x b c + face Q x c a := by
  unfold face
  rw [edge_swap Q x a,edge_swap Q x b,edge_swap Q x c]
  abel

/-- The side faces of a triangular prism compare its two oriented ends. -/
theorem face_prism {Q : Set Point} (a b c u v w : Point)
    (h : ∀ (i j k l : Point), ((i,j,k,l) = (a,b,u,v) ∨
        (i,j,k,l) = (b,c,v,w) ∨ (i,j,k,l) = (c,a,w,u)) →
      Disjoint (convexHull ℚ ({i,j,k,l} : Set Point)) Q) :
    face Q a b c = face Q u v w := by
  have side (i j k l : Point) (hs : Disjoint (convexHull ℚ ({i,j,k,l} : Set Point)) Q) :
      edgeClass Q i j + edgeClass Q j l = edgeClass Q i k + edgeClass Q k l := by
    have t := face_clear (a := i) (b := j) (c := l) (hs.mono_left (convexHull_mono (by simp [Set.subset_def])))
    have s := face_clear (a := i) (b := k) (c := l) (hs.mono_left (convexHull_mono (by simp [Set.subset_def])))
    unfold face at t s
    linear_combination (norm := abel) t - s
  have h₁ := side _ _ _ _ (h a b u v (Or.inl rfl))
  have h₂ := side _ _ _ _ (h b c v w (Or.inr (Or.inl rfl)))
  have h₃ := side _ _ _ _ (h c a w u (Or.inr (Or.inr rfl)))
  unfold face
  linear_combination (norm := abel) h₁ + h₂ + h₃

theorem zeroLink_of_face_sum {p q : Loop} (o : Point)
    (h : ((edges p).map (fun e => face (locus q) o e.1 e.2)).sum = 0) : ZeroLink p q := by
  let Q := locus q
  let F := edgeClass Q o
  have endpts : ((edges p).map (fun e => F e.2)).sum = ((edges p).map (fun e => F e.1)).sum := by
    have L : p.length = (p.rotate 1).length := by simp
    have h₁ := List.map_fst_zip (l₁ := p) (l₂ := p.rotate 1) L.le
    have h₂ := List.map_snd_zip (l₁ := p) (l₂ := p.rotate 1) L.ge
    change ((p.zip (p.rotate 1)).map (F ∘ Prod.snd)).sum = ((p.zip (p.rotate 1)).map (F ∘ Prod.fst)).sum
    rw [← List.map_map,← List.map_map,h₁,h₂]
    exact ((List.rotate_perm p 1).map F).sum_eq
  change (((edges p).map (fun e => F e.1 + edgeClass Q e.1 e.2 + edgeClass Q e.2 o)).sum) = 0 at h
  simp_rw [edge_swap Q o _] at h
  have negSum := List.sum_neg ((edges p).map fun e => F e.2)
  simp only [List.map_map, Function.comp_def] at negSum
  simp only [List.sum_map_add] at h
  change _ + _ + ((edges p).map fun e => -(F e.2)).sum = 0 at h
  rw [← negSum] at h
  change _ + _ + -(((edges p).map fun e => F e.2).sum) = 0 at h
  rw [endpts] at h
  have hh : ((edges p).map fun e => edgeClass Q e.1 e.2).sum = 0 := by
    linear_combination (norm := abel) h
  change ((edges p).map fun e => orientedEdge e.1 e.2).sum ∈ fills Q
  rw [← QuotientAddGroup.eq_zero_iff]
  change QuotientAddGroup.mk' (fills Q) _ = 0
  simpa only [map_list_sum,List.map_map,Function.comp_def,edgeClass] using hh

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
