import Mathlib
import ChallengeDeps
/-!
# Compact subsets of Hausdorff CW complexes

A cellwise finite subset is closed and discrete. Selecting one point in each
cell that meets a compact set shows that only finitely many cells meet it.
Closure-finiteness then gives a finite subcomplex containing the compact set.
-/

open Topology Set
noncomputable section
namespace Submission.Lib.CWCompactness
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- A subset meeting each open cell in finitely many points is closed. -/
lemma isClosed_of_finite_inter_openCell {A : Set X} (hAC : A ⊆ C)
    (hA : ∀ n (i : RelCWComplex.cell C n), (A ∩ CWComplex.openCell n i).Finite) :
    IsClosed A := by
  apply CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell hAC
  intro n hn i
  exact Or.inl (hA n i).isClosed

/-- A subset meeting each open cell in finitely many points is discrete. -/
lemma isDiscrete_of_finite_inter_openCell {A : Set X} (hAC : A ⊆ C)
    (hA : ∀ n (i : RelCWComplex.cell C n), (A ∩ CWComplex.openCell n i).Finite) :
    IsDiscrete A := by
  rw [isDiscrete_iff_forall_mem_exists_isClosed]
  intro s hs
  refine ⟨s, isClosed_of_finite_inter_openCell (hs.trans hAC) ?_, inter_eq_left.mpr hs⟩
  intro n i
  exact (hA n i).subset (inter_subset_inter_left _ hs)


/-- A compact subset of a Hausdorff CW complex meets only finitely many open cells. -/
lemma finite_cells_inter_compact {K : Set X} (hK : IsCompact K) (hKC : K ⊆ C) :
    {a : Σ n, RelCWComplex.cell C n | (K ∩ CWComplex.openCell a.1 a.2).Nonempty}.Finite := by
  classical
  let S := {a : Σ n, RelCWComplex.cell C n | (K ∩ CWComplex.openCell a.1 a.2).Nonempty}
  choose p hp using fun a : S => a.property
  have pinj : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    exact CWComplex.eq_of_not_disjoint_openCell
      (Set.not_disjoint_iff.mpr ⟨p a, (hp a).2, hab ▸ (hp b).2⟩)
  have hrC : Set.range p ⊆ C := by
    rintro x ⟨a, rfl⟩
    exact hKC (hp a).1
  have hrfinite : ∀ n (i : RelCWComplex.cell C n),
      (Set.range p ∩ CWComplex.openCell n i).Finite := by
    intro n i
    apply Set.Subsingleton.finite
    rintro x ⟨⟨a, rfl⟩, hxa⟩ y ⟨⟨b, rfl⟩, hyb⟩
    have ha : a.val = ⟨n, i⟩ := CWComplex.eq_of_not_disjoint_openCell
      (Set.not_disjoint_iff.mpr ⟨p a, (hp a).2, hxa⟩)
    have hb : b.val = ⟨n, i⟩ := CWComplex.eq_of_not_disjoint_openCell
      (Set.not_disjoint_iff.mpr ⟨p b, (hp b).2, hyb⟩)
    exact congrArg p (Subtype.ext (ha.trans hb.symm))
  have hrclosed := isClosed_of_finite_inter_openCell hrC hrfinite
  have hrcompact : IsCompact (Set.range p) :=
    hK.of_isClosed_subset hrclosed (by rintro x ⟨a, rfl⟩; exact (hp a).1)
  have hr := hrcompact.finite (isDiscrete_of_finite_inter_openCell hrC hrfinite)
  have : _root_.Finite S := (Set.finite_range_iff pinj).1 hr
  exact Set.toFinite S

/-- The union of a finite family of open cells. -/
def unionOpenCells (J : Finset (Σ n, RelCWComplex.cell C n)) : Set X :=
  ⋃ a ∈ J, CWComplex.openCell a.1 a.2

omit [T2Space X] in
lemma unionOpenCells_biUnion {ι : Type*} (T : Finset ι)
    (J : ι → Finset (Σ n, RelCWComplex.cell C n)) :
    unionOpenCells (T.biUnion J) = ⋃ t ∈ T, unionOpenCells (J t) := by
  classical
  ext x
  simp only [unionOpenCells, mem_iUnion, Finset.mem_biUnion]
  aesop

omit [T2Space X] in
lemma unionOpenCells_insert (a : Σ n, RelCWComplex.cell C n)
    (J : Finset (Σ n, RelCWComplex.cell C n)) :
    unionOpenCells (insert a J) = CWComplex.openCell a.1 a.2 ∪ unionOpenCells J := by
  classical
  ext x
  simp [unionOpenCells]

/-- Closure-finiteness gives a finite closed union of cells containing any given closed cell. -/
lemma exists_closed_finite_cells_containing_closedCell (n : ℕ) (i : RelCWComplex.cell C n) :
    ∃ J : Finset (Σ m, RelCWComplex.cell C m),
      CWComplex.closedCell n i ⊆ unionOpenCells J ∧ IsClosed (unionOpenCells J) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
    choose J hJsub hJclosed using fun m : Fin n => ih m m.isLt
    let L : Finset (Σ m, RelCWComplex.cell C m) :=
      Finset.univ.biUnion fun m : Fin n => (I m).biUnion (J m)
    have hLU : unionOpenCells L = ⋃ m : Fin n, ⋃ j ∈ I m, unionOpenCells (J m j) := by
      simp only [L, unionOpenCells_biUnion, Finset.mem_univ, iUnion_true]
    have hLclosed : IsClosed (unionOpenCells L) := by
      rw [hLU]
      apply isClosed_iUnion_of_finite
      intro m
      exact isClosed_biUnion_finset fun j hj => hJclosed m j
    have hb : CWComplex.cellFrontier n i ⊆ unionOpenCells L := by
      intro x hx
      obtain ⟨m, hx⟩ := mem_iUnion.mp (hI hx)
      obtain ⟨hm, hx⟩ := mem_iUnion.mp hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hj, hx⟩ := mem_iUnion.mp hx
      rw [hLU]
      exact mem_iUnion.mpr ⟨⟨m, hm⟩, mem_iUnion.mpr ⟨j, mem_iUnion.mpr
        ⟨hj, hJsub ⟨m, hm⟩ j (CWComplex.openCell_subset_closedCell m j hx)⟩⟩⟩
    have hUL : unionOpenCells (insert ⟨n, i⟩ L) =
        CWComplex.closedCell n i ∪ unionOpenCells L := by
      rw [unionOpenCells_insert, ← CWComplex.cellFrontier_union_openCell_eq_closedCell]
      dsimp only
      exact Set.ext fun x => by
        simp only [mem_union]
        constructor
        · tauto
        · rintro ((hx | hx) | hx)
          · exact Or.inr (hb hx)
          · exact Or.inl hx
          · exact Or.inr hx
    refine ⟨insert ⟨n, i⟩ L, ?_, ?_⟩
    · rw [hUL]
      exact subset_union_left
    · rw [hUL]
      exact CWComplex.isClosed_closedCell.union hLclosed

/-- A compact subset lies in a finite closed union of open cells. -/
lemma exists_closed_finite_cells_containing_compact {K : Set X}
    (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ J : Finset (Σ n, RelCWComplex.cell C n),
      K ⊆ unionOpenCells J ∧ IsClosed (unionOpenCells J) := by
  let S := {a : Σ n, RelCWComplex.cell C n | (K ∩ CWComplex.openCell a.1 a.2).Nonempty}
  have hS : S.Finite := finite_cells_inter_compact hK hKC
  let : Fintype S := hS.fintype
  choose J hJsub hJclosed using fun a : S =>
    exists_closed_finite_cells_containing_closedCell a.val.1 a.val.2
  refine ⟨Finset.univ.biUnion J, ?_, ?_⟩
  · intro x hx
    have hxC := hKC hx
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hxC
    obtain ⟨n, hxC⟩ := mem_iUnion.mp hxC
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxC
    let a : S := ⟨⟨n, i⟩, ⟨x, hx, hxi⟩⟩
    rw [unionOpenCells_biUnion]
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr
      ⟨Finset.mem_univ a, hJsub a (CWComplex.openCell_subset_closedCell n i hxi)⟩⟩
  · simp only [unionOpenCells_biUnion, Finset.mem_univ, iUnion_true]
    exact isClosed_iUnion_of_finite hJclosed

/-- A closed finite union of open cells defines a subcomplex. -/
def subcomplexOfClosedFiniteCells (J : Finset (Σ n, RelCWComplex.cell C n))
    (hJ : IsClosed (unionOpenCells J)) : CWComplex.Subcomplex C where
  carrier := unionOpenCells J
  I n := {i | ⟨n, i⟩ ∈ J}
  closed' := hJ
  union' := by
    ext x
    simp only [empty_union, unionOpenCells, mem_iUnion, Subtype.exists,
      mem_ofPred_eq, exists_prop, Sigma.exists]

lemma subcomplexOfClosedFiniteCells_finite (J : Finset (Σ n, RelCWComplex.cell C n))
    (hJ : IsClosed (unionOpenCells J)) :
    CWComplex.Finite (subcomplexOfClosedFiniteCells J hJ : Set X) := by
  apply CWComplex.finite_of_finite_cells
  apply Finite.of_injective
    (fun a : Σ n, RelCWComplex.cell (subcomplexOfClosedFiniteCells J hJ : Set X) n =>
      (⟨⟨a.1, a.2.val⟩, a.2.property⟩ : J))
  intro a b hab
  exact (Function.injective_id.sigma_map (fun _ => Subtype.val_injective))
    (congrArg Subtype.val hab)

/-- Every compact subset of a Hausdorff CW complex lies in a finite subcomplex. -/
theorem exists_finite_subcomplex_containing_compact {K : Set X}
    (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : CWComplex.Subcomplex C, CWComplex.Finite (E : Set X) ∧ K ⊆ E := by
  obtain ⟨J, hKJ, hJ⟩ := exists_closed_finite_cells_containing_compact hK hKC
  exact ⟨subcomplexOfClosedFiniteCells J hJ,
    subcomplexOfClosedFiniteCells_finite J hJ, hKJ⟩

end Submission.Lib.CWCompactness
