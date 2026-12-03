import Mathlib

/-!
Written by x0235 for o069; supplied here for the resulting compact-support child o090.

Compact subsets of a classical CW complex meet finitely many open cells.
-/

namespace Submission.Obl.hs304_cw_compact_finite_subcomplex

open Set Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C]

/-- A set selecting at most one point in each open cell is closed. -/
theorem isClosed_of_subsingleton_inter_openCell {A : Set X} (hAC : A ⊆ C)
    (hA : ∀ n (i : RelCWComplex.cell C n), (A ∩ CWComplex.openCell n i).Subsingleton) :
    IsClosed A := by
  apply CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell hAC
  intro n _ i
  exact Or.inl (hA n i).finite.isClosed

/-- A compact subset of a Hausdorff classical CW complex meets only finitely many open
cells. -/
theorem finite_cells_meeting_compact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    {s : Σ n, RelCWComplex.cell C n | (K ∩ CWComplex.openCell s.1 s.2).Nonempty}.Finite := by
  classical
  let J : Set (Σ n, RelCWComplex.cell C n) :=
    {s | (K ∩ CWComplex.openCell s.1 s.2).Nonempty}
  choose p hp using fun s : J ↦ s.property
  have hinj : Function.Injective p := by
    intro s t heq
    apply Subtype.ext
    by_contra hst
    exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hst)
      (hp s).2 (heq.symm ▸ (hp t).2)
  have hclosed (B : Set X) (hB : B ⊆ Set.range p) : IsClosed B := by
    apply isClosed_of_subsingleton_inter_openCell C
      (hB.trans (by rintro _ ⟨s, rfl⟩; exact hKC (hp s).1))
    intro n i x hx y hy
    obtain ⟨s, rfl⟩ := hB hx.1
    obtain ⟨t, rfl⟩ := hB hy.1
    have hs : s.val = ⟨n, i⟩ := by
      by_contra hsi
      exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hsi) (hp s).2 hx.2
    have ht : t.val = ⟨n, i⟩ := by
      by_contra hti
      exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hti) (hp t).2 hy.2
    exact congrArg p (Subtype.ext (hs.trans ht.symm))
  have hdiscrete : IsDiscrete (Set.range p) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro B hB
    exact ⟨B, hclosed B hB, inter_eq_left.mpr hB⟩
  have hcompact : IsCompact (Set.range p) :=
    hK.of_isClosed_subset (hclosed _ subset_rfl) (by
      rintro _ ⟨s, rfl⟩
      exact (hp s).1)
  have hfinite : (Set.range p).Finite := hcompact.finite hdiscrete
  have : Finite (Set.range p) := hfinite.to_subtype
  have : Finite J := Finite.of_injective (Set.rangeFactorization p)
    (fun s t h ↦ hinj (congrArg Subtype.val h))
  exact Set.toFinite J

omit [T2Space X] in
/-- Closing a single cell under its attaching faces needs only finitely many cells. -/
theorem exists_finite_cell_family (n : ℕ) (i : RelCWComplex.cell C n) :
    ∃ F : Finset (Σ n, RelCWComplex.cell C n), ⟨n, i⟩ ∈ F ∧
      ∀ s ∈ F, CWComplex.closedCell s.1 s.2 ⊆
        ⋃ t ∈ F, CWComplex.openCell t.1 t.2 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := C) n i
    choose F hFmem hFclosed using fun (m : Fin n) (j : RelCWComplex.cell C m) ↦ ih m m.isLt j
    let A : Finset (Σ m : Fin n, RelCWComplex.cell C m) :=
      Finset.univ.sigma (fun m ↦ J m)
    let B : Finset (Σ m, RelCWComplex.cell C m) :=
      insert ⟨n, i⟩ (A.biUnion (fun t ↦ F t.1 t.2))
    have hsub (m : Fin n) (j : RelCWComplex.cell C m) (hj : j ∈ J m) : F m j ⊆ B := by
      intro s hs
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨m, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ m, hj⟩, hs⟩)
    refine ⟨B, Finset.mem_insert_self _ _, ?_⟩
    intro s hs
    obtain rfl | hs := Finset.mem_insert.mp hs
    · rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell]
      apply union_subset
      · intro x hx
        have hxJ := hJ hx
        simp only [mem_iUnion, exists_prop] at hxJ
        obtain ⟨m, hm, j, hj, hxj⟩ := hxJ
        exact mem_iUnion₂.mpr ⟨⟨m, j⟩,
          hsub ⟨m, hm⟩ j hj (hFmem ⟨m, hm⟩ j), hxj⟩
      · exact subset_iUnion₂_of_subset ⟨n, i⟩ (Finset.mem_insert_self _ _) subset_rfl
    · obtain ⟨⟨m, j⟩, hmj, hs⟩ := Finset.mem_biUnion.mp hs
      have hj : j ∈ J m := (Finset.mem_sigma.mp hmj).2
      apply (hFclosed m j s hs).trans
      exact iUnion₂_subset (fun t ht ↦
        subset_iUnion₂_of_subset t (hsub m j hj ht) subset_rfl)

/-- Every compact subset of a Hausdorff classical CW complex is contained in a finite
subcomplex. -/
theorem exists_finite_subcomplex_of_isCompact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : CWComplex.Subcomplex C, K ⊆ E ∧ CWComplex.Finite (E : Set X) := by
  classical
  let A := (finite_cells_meeting_compact C hK hKC).toFinset
  choose F hFmem hFclosed using fun s : Σ n, RelCWComplex.cell C n ↦
    exists_finite_cell_family C s.1 s.2
  let B : Finset (Σ n, RelCWComplex.cell C n) := A.biUnion F
  have hsub (s : Σ n, RelCWComplex.cell C n) (hs : s ∈ A) : F s ⊆ B := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨s, hs, ht⟩
  have hB (s : Σ n, RelCWComplex.cell C n) (hs : s ∈ B) :
      CWComplex.closedCell s.1 s.2 ⊆ ⋃ t ∈ B, CWComplex.openCell t.1 t.2 := by
    obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.mp hs
    exact (hFclosed t s hs).trans (iUnion₂_subset (fun u hu ↦
      subset_iUnion₂_of_subset u (hsub t ht hu) subset_rfl))
  let E : CWComplex.Subcomplex C := CWComplex.Subcomplex.mk' C
    (⋃ s ∈ B, CWComplex.openCell s.1 s.2)
    (fun n ↦ {i | (⟨n, i⟩ : Σ n, RelCWComplex.cell C n) ∈ B})
    (fun n i ↦ hB ⟨n, i.val⟩ i.property)
    (by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨n, i, hi, hx⟩
        exact ⟨⟨n, i⟩, hi, hx⟩
      · rintro ⟨⟨n, i⟩, hi, hx⟩
        exact ⟨n, i, hi, hx⟩)
  refine ⟨E, ?_, ?_⟩
  · intro x hx
    have hxC := hKC hx
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hxC
    obtain ⟨n, i, hxi⟩ := mem_iUnion₂.mp hxC
    have hi : (⟨n, i⟩ : Σ n, RelCWComplex.cell C n) ∈ A := by
      change _ ∈ (finite_cells_meeting_compact C hK hKC).toFinset
      rw [Set.Finite.mem_toFinset]
      exact ⟨x, hx, hxi⟩
    exact mem_iUnion₂.mpr ⟨⟨n, i⟩, hsub ⟨n, i⟩ hi (hFmem ⟨n, i⟩), hxi⟩
  · have hfin : Finite (Σ n, RelCWComplex.cell (E : Set X) n) := by
      let f : (Σ n, RelCWComplex.cell (E : Set X) n) →
          {s : Σ n, RelCWComplex.cell C n // s ∈ B} :=
        fun s ↦ ⟨⟨s.1, s.2.val⟩, s.2.property⟩
      apply Finite.of_injective f
      intro s t hst
      obtain ⟨n, i⟩ := s
      obtain ⟨m, j⟩ := t
      have hnm : n = m := congrArg (fun z ↦ z.val.1) hst
      subst m
      have hij : i.val = j.val := by
        exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hst)).2
      exact congrArg (Sigma.mk n) (Subtype.ext hij)
    exact CWComplex.finite_of_finite_cells hfin

end Submission.Obl.hs304_cw_compact_finite_subcomplex
