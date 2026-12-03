import Submission.Obl.hs304_simply_connected_cw_comparison.M1Interface
import Submission.Obl.hs304_simply_connected_cw_comparison.CompactPresentation

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison.M1

def StageBoundaryFinite (Y : TopCat.{0}) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (p : StageCell Y k n), ∃ I : Π m, Finset (StageCell Y k m),
    ∀ a : Boundary n,
      stageCharacteristic Y k n p (boundaryInclusion n a) ∈
        ⋃ (m < n) (j ∈ I m), range (stageCharacteristic Y k m j)

def stagePresentation (Y : TopCat.{0}) (k : ℕ) (h : StageBoundaryFinite Y k) :
    CellPresentation.Data (stage Y k).space where
  cell := StageCell Y k
  characteristic n p := (stageCharacteristic Y k n p).hom
  embedding n p := stageCharacteristic_isEmbedding Y p
  disjoint := stageCharacteristic_pairwiseDisjoint Y k
  finiteBoundary := h
  closed_iff := stageCharacteristic_isClosed_iff Y k
  cover := by
    ext x
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    exact stageCharacteristic_cover Y k x

def stageCellMap (Y : TopCat.{0}) {k l : ℕ} (h : k ≤ l) (n : ℕ) :
    StageCell Y k n → StageCell Y l n := fun p ↦ ⟨p.val, p.property.trans_le h⟩

theorem stageBoundaryFinite_transport (Y : TopCat.{0}) {k l : ℕ} (hkl : k ≤ l)
    (h : StageBoundaryFinite Y k) (n : ℕ) (p : StageCell Y k n) :
    ∃ I : Π m, Finset (StageCell Y l m), ∀ a : Boundary n,
      stageCharacteristic Y l n (stageCellMap Y hkl n p) (boundaryInclusion n a) ∈
        ⋃ (m < n) (j ∈ I m), range (stageCharacteristic Y l m j) := by
  classical
  obtain ⟨I, hI⟩ := h n p
  let J (m : ℕ) := (I m).image (stageCellMap Y hkl m)
  refine ⟨J, ?_⟩
  intro a
  have ha := hI a
  simp only [mem_iUnion, exists_prop, mem_range] at ha ⊢
  obtain ⟨m, hmn, j, hj, v, hv⟩ := ha
  refine ⟨m, hmn, stageCellMap Y hkl m j, Finset.mem_image_of_mem _ hj, v, ?_⟩
  have hjmap := ConcreteCategory.congr_hom (stageCharacteristic_comp Y hkl j) v
  have hpmap := ConcreteCategory.congr_hom (stageCharacteristic_comp Y hkl p)
    (boundaryInclusion n a)
  exact hjmap.symm.trans ((congrArg ((stages Y).map (homOfLE hkl)) hv).trans hpmap)

theorem attaching_finite_cover (Y : TopCat.{0}) (n : ℕ) (h : StageBoundaryFinite Y n)
    (p : Cell Y n) :
    ∃ I : Π m, Finset (StageCell Y n m), ∀ a : Boundary n,
      p.attaching a ∈ ⋃ m, ⋃ j ∈ I m, range (stageCharacteristic Y n m j) := by
  have : T2Space (stage Y n).space := stage_t2Space Y n
  have hc : IsCompact (range p.attaching) := isCompact_range p.attaching.continuous
  obtain ⟨I, hI⟩ := (stagePresentation Y n h).exists_finite_characteristic_cover hc
  exact ⟨I, fun a ↦ hI (mem_range_self a)⟩

theorem stageBoundaryFinite (Y : TopCat.{0}) (k : ℕ) : StageBoundaryFinite Y k := by
  classical
  induction k with
  | zero =>
    intro n p
    exact (Nat.not_lt_zero n p.property).elim
  | succ k ih =>
    intro n p
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ p.property) with hnk | heq
    · exact stageBoundaryFinite_transport Y (Nat.le_succ k) ih n ⟨p.val, hnk⟩
    · subst n
      obtain ⟨I, hI⟩ := attaching_finite_cover Y k ih p.val
      let J (m : ℕ) := (I m).image (stageCellMap Y (Nat.le_succ k) m)
      refine ⟨J, ?_⟩
      intro a
      have ha := hI a
      simp only [mem_iUnion, exists_prop, mem_range] at ha ⊢
      obtain ⟨m, j, hj, v, hv⟩ := ha
      refine ⟨m, j.property, stageCellMap Y (Nat.le_succ k) m j,
        Finset.mem_image_of_mem _ hj, v, ?_⟩
      have hjmap := ConcreteCategory.congr_hom (stageCharacteristic_inclusion Y j) v
      have hp := ConcreteCategory.congr_hom (stageCharacteristic_succ Y k p.val)
        (boundaryInclusion k a)
      exact hjmap.symm.trans ((congrArg (inclusion k (stage Y k)) hv).trans
        ((characteristic_boundary k p.val a).symm.trans hp.symm))

/-- The finite skeleta are classical CW complexes with the specified cells. -/
@[instance_reducible]
def stageCWComplex (Y : TopCat.{0}) (k : ℕ) : CWComplex (univ : Set (stage Y k).space) :=
  (stagePresentation Y k (stageBoundaryFinite Y k)).toCWComplex

theorem modelCharacteristic_boundary (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n)
    (a : Boundary n) :
    modelCharacteristic Y n p (boundaryInclusion n a) =
      colimit.ι (stages Y) n (p.attaching a) :=
  (congrArg (colimit.ι (stages Y) (n + 1)) (characteristic_boundary n p a)).trans
    (ConcreteCategory.congr_hom (inclusion_colimit Y n) (p.attaching a))

theorem modelBoundaryFinite (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n) :
    ∃ I : Π m, Finset (Cell Y m), ∀ a : Boundary n,
      modelCharacteristic Y n p (boundaryInclusion n a) ∈
        ⋃ (m < n) (j ∈ I m), range (modelCharacteristic Y m j) := by
  classical
  obtain ⟨I, hI⟩ := attaching_finite_cover Y n (stageBoundaryFinite Y n) p
  let J (m : ℕ) := (I m).image Subtype.val
  refine ⟨J, ?_⟩
  intro a
  have ha := hI a
  simp only [mem_iUnion, exists_prop, mem_range] at ha ⊢
  obtain ⟨m, j, hj, v, hv⟩ := ha
  refine ⟨m, j.property, j.val, Finset.mem_image_of_mem _ hj, v, ?_⟩
  have hjmap := ConcreteCategory.congr_hom (stageCharacteristic_model Y j) v
  exact hjmap.symm.trans ((congrArg (colimit.ι (stages Y) n) hv).trans
    (modelCharacteristic_boundary Y n p a).symm)

def modelPresentation (Y : TopCat.{0}) : CellPresentation.Data (model Y) where
  cell := Cell Y
  characteristic n p := (modelCharacteristic Y n p).hom
  embedding := modelCharacteristic_isEmbedding Y
  disjoint := modelCharacteristic_pairwiseDisjoint Y
  finiteBoundary := modelBoundaryFinite Y
  closed_iff := modelCharacteristic_isClosed_iff Y
  cover := by
    ext x
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    exact modelCharacteristic_cover Y x

/-- The skeletal small-object model has a classical CW structure. -/
@[instance_reducible]
def modelCWComplex (Y : TopCat.{0}) : CWComplex (univ : Set (model Y)) :=
  (modelPresentation Y).toCWComplex

theorem model_classical_cw (Y : TopCat.{0}) :
    ∃ _ : CWComplex (univ : Set (model Y)), T2Space (model Y) :=
  ⟨modelCWComplex Y, model_t2Space Y⟩

theorem skeleton_eq_characteristicUnion (Y : TopCat.{0}) (k : ℕ) :
    skeleton Y k = ⋃ (n < k) (p : Cell Y n), range (modelCharacteristic Y n p) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨n, p, a, ha⟩ := stageCharacteristic_cover Y k z
    simp only [mem_iUnion, exists_prop, mem_range]
    refine ⟨n, p.property, p.val, a, ?_⟩
    exact (ConcreteCategory.congr_hom (stageCharacteristic_model Y p) a).symm.trans
      (congrArg (colimit.ι (stages Y) k) ha)
  · intro hx
    simp only [mem_iUnion, exists_prop, mem_range] at hx
    obtain ⟨n, hn, p, a, ha⟩ := hx
    exact ⟨stageCharacteristic Y k n ⟨p, hn⟩ a,
      (ConcreteCategory.congr_hom (stageCharacteristic_model Y ⟨p, hn⟩) a).trans ha⟩

theorem model_closedCell_eq (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n) :
    letI := modelCWComplex Y
    CWComplex.closedCell (C := (univ : Set (model Y))) n p =
      range (modelCharacteristic Y n p) := by
  letI := modelCWComplex Y
  change (modelPresentation Y).toDiskCellPresentation.extended n p '' closedBall 0 1 = _
  exact (modelPresentation Y).toDiskCellPresentation.extended_image_closedBall n p

theorem model_openCell_eq (Y : TopCat.{0}) (n : ℕ) (p : Cell Y n) :
    letI := modelCWComplex Y
    CWComplex.openCell (C := (univ : Set (model Y))) n p =
      range (CellPresentation.openCharacteristic (modelCharacteristic Y n p).hom) := by
  letI := modelCWComplex Y
  change (modelPresentation Y).toDiskCellPresentation.extended n p '' ball 0 1 = _
  exact (modelPresentation Y).toDiskCellPresentation.extended_image_ball n p

theorem skeleton_eq_CW_skeletonLT (Y : TopCat.{0}) (k : ℕ) :
    letI := modelCWComplex Y
    letI := model_t2Space Y
    skeleton Y k = (CWComplex.skeletonLT (univ : Set (model Y)) k : Set (model Y)) := by
  letI := modelCWComplex Y
  letI := model_t2Space Y
  rw [CWComplex.coe_skeletonLT, empty_union]
  simp only [ENat.natCast_lt_natCast, model_closedCell_eq Y]
  convert skeleton_eq_characteristicUnion Y k using 1 <;> rfl

end Submission.Obl.hs304_simply_connected_cw_comparison.M1
