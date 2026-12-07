import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Pieces

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands Submission.Lib.SpliceCollar

noncomputable section

def knotVertex (p : Loop) (i : ℕ) : Point := p.getD (i % p.length) 0

def clock (p : Loop) (t : ℚ) : Point :=
  lineMap (knotVertex p ⌊t⌋₊) (knotVertex p (⌊t⌋₊+1)) (t-⌊t⌋₊)

theorem clock_nat (p : Loop) (i : ℕ) : clock p i = knotVertex p i := by simp [clock]

theorem clock_wrap (p : Loop) : clock p p.length = clock p 0 := by
  simpa only [← Nat.cast_zero (R := ℚ),clock_nat] using
    (show knotVertex p p.length = knotVertex p 0 by simp [knotVertex])

theorem clock_cell (p : Loop) (i : ℕ) {t : ℚ} (ht : t ∈ Icc (i:ℚ) (i+1)) :
    clock p t = lineMap (knotVertex p i) (knotVertex p (i+1)) (t-i) := by
  rcases ht.2.lt_or_eq with h|e
  · have hi := Nat.floor_eq_iff (n := i) (show 0 ≤ t from (Nat.cast_nonneg i).trans ht.1)
    rw [clock,hi.mpr ⟨ht.1,h⟩]
  · rw [e,← Nat.cast_add_one,clock_nat]
    simp

private theorem edge_index (p : Loop) (i : ℕ) (hi : i < p.length) :
    (edges p)[i]'(by simpa [edges] using hi) = (knotVertex p i,knotVertex p (i+1)) := by
  have hn : p.length ≠ 0 := by omega
  simp [edges,knotVertex,List.getElem_zip,List.getElem_rotate,Nat.mod_eq_of_lt hi,
    hi,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)]

private theorem interval_index {n : ℕ} (hn : 0 < n) {t : ℚ} (ht : t ∈ Icc 0 (n:ℚ)) :
    ∃ i < n, t ∈ Icc (i:ℚ) (i+1) := by
  let i := min ⌊t⌋₊ (n-1)
  refine ⟨i,(min_le_right ..).trans_lt (by omega),?_,?_⟩
  · exact le_trans (by exact_mod_cast min_le_left ⌊t⌋₊ (n-1)) (Nat.floor_le ht.1)
  · dsimp only [i]
    rcases le_total ⌊t⌋₊ (n-1) with h|h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h,← Nat.cast_add_one,Nat.sub_add_cancel hn]; exact ht.2

theorem clock_mem {p : Loop} (hp : 0 < p.length) {t : ℚ} (ht : t ∈ Icc 0 (p.length : ℚ)) :
    clock p t ∈ locus p := by
  obtain ⟨i,hi,hi'⟩ := interval_index hp ht
  refine ⟨_,List.getElem_mem (l := edges p) (n := i) (by simpa [edges] using hi),?_⟩
  rw [edge_index p i hi,clock_cell p i hi']
  exact lineMap_mem_segment ℚ _ _ ⟨sub_nonneg.mpr hi'.1,by linarith [hi'.2]⟩

theorem clock_locus {p : Loop} (hp : 0 < p.length) :
    clock p '' Icc 0 (p.length : ℚ) = locus p := by
  apply Set.Subset.antisymm (image_subset_iff.mpr fun _ => clock_mem hp)
  rintro x ⟨e,he,hx⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
  have h : i < p.length := by simpa [edges] using hi
  rw [edge_index p i h,segment_eq_image_lineMap] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  have h' : (i:ℚ)+1 ≤ p.length := by exact_mod_cast h
  have hcell : (i:ℚ)+t ∈ Icc (i:ℚ) (i+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨i+t,⟨(Nat.cast_nonneg i).trans hcell.1,hcell.2.trans h'⟩,by
    rw [clock_cell p i hcell,add_sub_cancel_left]⟩

theorem clock_inj {p : Loop} (hp : Simple p) :
    InjOn (clock p) (Ico 0 (p.length : ℚ)) := by
  intro t ht u hu he
  have idx {s : ℚ} (hs : s ∈ Ico 0 (p.length : ℚ)) : ⌊s⌋₊ < (edges p).length := by
    simpa [edges] using (Nat.floor_lt hs.1).mpr hs.2
  have rem (s : ℚ) (hs : 0 ≤ s) : s-⌊s⌋₊ ∈ Ico (0:ℚ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hs),by linarith [Nat.lt_floor_add_one s]⟩
  obtain ⟨e,v⟩ := hp.2 ⟨_,idx ht⟩ ⟨_,idx hu⟩ _ _ (rem t ht.1) (rem u hu.1) (by
    simp only [Fin.getElem_fin,edge_index p _ ((Nat.floor_lt ht.1).mpr ht.2),
      edge_index p _ ((Nat.floor_lt hu.1).mpr hu.2)]
    exact (by simpa only [clock,lineMap_apply_module] using he))
  have et := congrArg Fin.val e
  change ⌊t⌋₊ = ⌊u⌋₊ at et
  rwa [et,sub_left_inj] at v

theorem clock_coincide {p : Loop} (hp : Simple p) {t u : ℚ}
    (ht : t ∈ Icc 0 (p.length : ℚ)) (hu : u ∈ Icc 0 (p.length : ℚ))
    (he : clock p t = clock p u) :
    t = u ∨ (t = 0 ∧ u = p.length) ∨ (t = p.length ∧ u = 0) := by
  have pos : (0:ℚ) < p.length := by exact_mod_cast (show 0 < p.length by have := hp.1; omega)
  have zero : (0:ℚ) ∈ Ico 0 (p.length : ℚ) := ⟨le_rfl,pos⟩
  rcases ht.2.lt_or_eq with h|h <;> rcases hu.2.lt_or_eq with k|k
  · exact Or.inl (clock_inj hp ⟨ht.1,h⟩ ⟨hu.1,k⟩ he)
  · subst u; rw [clock_wrap] at he
    exact Or.inr (Or.inl ⟨clock_inj hp ⟨ht.1,h⟩ zero he,rfl⟩)
  · subst t; rw [clock_wrap] at he
    exact Or.inr (Or.inr ⟨rfl,clock_inj hp ⟨hu.1,k⟩ zero he.symm⟩)
  · exact Or.inl (h.trans k.symm)

abbrev axis : Plane →ᵃ[ℚ] ℚ := AffineMap.fst
abbrev height : Plane →ᵃ[ℚ] ℚ := AffineMap.snd

def band (p : Loop) : Set Plane := Icc 0 (p.length : ℚ) ×ˢ Icc 0 1

def wrap (p : Loop) (z : Plane) : Point × ℚ := (clock p z.1,z.2)

theorem wrap_piecewise {p : Loop} (hn : 0 < p.length) : PiecewiseOn (wrap p) (band p) := by
  classical
  let lo (i : ℕ) : Plane →ᵃ[ℚ] ℚ := axis - const ℚ Plane (i:ℚ)
  let hi (i : ℕ) : Plane →ᵃ[ℚ] ℚ := const ℚ Plane ((i:ℚ)+1) - axis
  let W (i : ℕ) : Walls Plane := {lo i,hi i}
  let A (i : ℕ) := ((lineMap (knotVertex p i) (knotVertex p (i+1))).comp (lo i)).prod height
  have iff (i : ℕ) (z : Plane) : z ∈ cell (W i) ↔ z.1 ∈ Icc (i:ℚ) (i+1) := by
    simp only [cell,W,mem_ofPred_eq,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    change (0 ≤ z.1-i ∧ 0 ≤ (i+1:ℚ)-z.1) ↔ (i:ℚ) ≤ z.1 ∧ z.1 ≤ i+1
    simp only [sub_nonneg]
  refine ⟨(Finset.range p.length).image (fun i => (W i,A i)),fun z hz => ?_⟩
  obtain ⟨i,mem,inside⟩ := interval_index hn hz.1
  refine ⟨(W i,A i),Finset.mem_image_of_mem _ (Finset.mem_range.mpr mem),(iff i z).mpr inside,?_⟩
  exact fun z hh => Prod.ext (clock_cell p i ((iff i z).mp hh.2)) rfl

end
end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
