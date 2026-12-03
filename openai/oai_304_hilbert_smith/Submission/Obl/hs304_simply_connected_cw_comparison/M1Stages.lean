import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.ContinuousMap.Sigma

set_option backward.isDefEq.respectTransparency false

/-!
The skeletal disk-attachment construction of a CW approximation.  Stage `n`
contains cells of dimensions strictly less than `n`.  The next stage adjoins a
disk for every compatible boundary map and disk map into the target.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Metric

namespace Submission.Obl.hs304_simply_connected_cw_comparison.M1

abbrev Disk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)
abbrev Boundary (n : ℕ) := ↥(sphere (0 : Fin n → ℝ) 1)

def boundaryInclusion (n : ℕ) : C(Boundary n, Disk n) where
  toFun x := ⟨x.val, sphere_subset_closedBall x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

structure Stage (Y : TopCat.{0}) where
  space : TopCat.{0}
  map : space ⟶ Y

structure LiftingProblem (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) where
  attaching : C(Boundary n, P.space)
  extension : C(Disk n, Y)
  comm : P.map.hom.comp attaching = extension.comp (boundaryInclusion n)

abbrev attachingSource (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) : TopCat.{0} :=
  TopCat.of (Σ _ : LiftingProblem n P, Boundary n)

abbrev diskSource (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) : TopCat.{0} :=
  TopCat.of (Σ _ : LiftingProblem n P, Disk n)

def boundaryMap (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    attachingSource n P ⟶ diskSource n P :=
  TopCat.ofHom ⟨fun p ↦ ⟨p.1, boundaryInclusion n p.2⟩,
    continuous_sigma (fun _ ↦ continuous_sigmaMk.comp (boundaryInclusion n).continuous)⟩

def attachingMap (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    attachingSource n P ⟶ P.space :=
  TopCat.ofHom ⟨fun p ↦ p.1.attaching p.2,
    continuous_sigma (fun p ↦ p.attaching.continuous)⟩

def diskEvaluation (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) : diskSource n P ⟶ Y :=
  TopCat.ofHom ⟨fun p ↦ p.1.extension p.2,
    continuous_sigma (fun p ↦ p.extension.continuous)⟩

theorem attaching_comm (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    boundaryMap n P ≫ diskEvaluation n P = attachingMap n P ≫ P.map := by
  ext ⟨p, a⟩
  exact (ContinuousMap.congr_fun p.comm a).symm

def nextStage (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) : Stage Y where
  space := pushout (boundaryMap n P) (attachingMap n P)
  map := pushout.desc (diskEvaluation n P) P.map (attaching_comm n P)

abbrev inclusion (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) : P.space ⟶ (nextStage n P).space :=
  pushout.inr (boundaryMap n P) (attachingMap n P)

@[simp]
theorem inclusion_map (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    inclusion n P ≫ (nextStage n P).map = P.map :=
  pushout.inr_desc _ _ _

def characteristic (n : ℕ) {Y : TopCat.{0}} {P : Stage Y} (p : LiftingProblem n P) :
    TopCat.of (Disk n) ⟶ (nextStage n P).space :=
  TopCat.ofHom (⟨@Sigma.mk (LiftingProblem n P) (fun _ ↦ Disk n) p, by
    exact @continuous_sigmaMk (LiftingProblem n P) (fun _ ↦ Disk n)
      (fun _ ↦ inferInstance) p⟩ :
      C(Disk n, diskSource n P)) ≫
    pushout.inl (boundaryMap n P) (attachingMap n P)

@[simp]
theorem characteristic_map (n : ℕ) {Y : TopCat.{0}} {P : Stage Y} (p : LiftingProblem n P) :
    characteristic n p ≫ (nextStage n P).map = TopCat.ofHom p.extension := by
  simp only [characteristic, nextStage, Category.assoc, pushout.inl_desc]
  rfl

theorem characteristic_boundary (n : ℕ) {Y : TopCat.{0}} {P : Stage Y}
    (p : LiftingProblem n P) (a : Boundary n) :
    characteristic n p (boundaryInclusion n a) = inclusion n P (p.attaching a) := by
  exact ConcreteCategory.congr_hom
    (pushout.condition (f := boundaryMap n P) (g := attachingMap n P)) ⟨p, a⟩

/-- Every compatible disk lifting problem at stage `n` is solved at the next
stage by its specified characteristic disk. -/
theorem nextStage_lifting (n : ℕ) {Y : TopCat.{0}} (P : Stage Y)
    (u : C(Boundary n, P.space)) (v : C(Disk n, Y))
    (h : P.map.hom.comp u = v.comp (boundaryInclusion n)) :
    ∃ l : C(Disk n, (nextStage n P).space),
      (nextStage n P).map.hom.comp l = v ∧
        l.comp (boundaryInclusion n) = (inclusion n P).hom.comp u := by
  let p : LiftingProblem n P := ⟨u, v, h⟩
  refine ⟨(characteristic n p).hom, ?_, ?_⟩
  · exact congrArg TopCat.Hom.hom (characteristic_map n p)
  · ext a
    exact characteristic_boundary n p a

def initialStage (Y : TopCat.{0}) : Stage Y where
  space := TopCat.of PEmpty
  map := TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩

def stage (Y : TopCat.{0}) : ℕ → Stage Y
  | 0 => initialStage Y
  | n + 1 => nextStage n (stage Y n)

def stages (Y : TopCat.{0}) : ℕ ⥤ TopCat.{0} :=
  Functor.ofSequence (fun n ↦ inclusion n (stage Y n))

def evaluationCocone (Y : TopCat.{0}) : Cocone (stages Y) where
  pt := Y
  ι := NatTrans.ofSequence (fun n ↦ (stage Y n).map) (fun n ↦ by
    change (Functor.ofSequence (fun n ↦ inclusion n (stage Y n))).map
      (homOfLE (n.le_add_right 1)) ≫ (stage Y (n + 1)).map = (stage Y n).map ≫ 𝟙 Y
    rw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
    exact inclusion_map n (stage Y n))

abbrev model (Y : TopCat.{0}) : TopCat.{0} := colimit (stages Y)

def evaluation (Y : TopCat.{0}) : model Y ⟶ Y :=
  colimit.desc (stages Y) (evaluationCocone Y)

@[simp]
theorem inclusion_evaluation (Y : TopCat.{0}) (n : ℕ) :
    colimit.ι (stages Y) n ≫ evaluation Y = (stage Y n).map :=
  colimit.ι_desc _ _

local instance : IsEmpty (Boundary 0) := by
  constructor
  intro a
  have h : ‖a.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using a.property
  have he : a.val = 0 := Subsingleton.elim _ _
  rw [he, norm_zero] at h
  exact zero_ne_one h

def diskZero (n : ℕ) : Disk n := ⟨0, mem_closedBall_self zero_le_one⟩

def vertexProblem (Y : TopCat.{0}) (y : Y) : LiftingProblem 0 (stage Y 0) where
  attaching := ⟨isEmptyElim, continuous_of_discreteTopology⟩
  extension := ContinuousMap.const _ y
  comm := by ext a; exact isEmptyElim a

def vertex (Y : TopCat.{0}) (y : Y) : model Y :=
  colimit.ι (stages Y) 1 (characteristic 0 (vertexProblem Y y) (diskZero 0))

@[simp]
theorem evaluation_vertex (Y : TopCat.{0}) (y : Y) : evaluation Y (vertex Y y) = y := by
  exact (ConcreteCategory.congr_hom (inclusion_evaluation Y 1)
    (characteristic 0 (vertexProblem Y y) (diskZero 0))).trans
      (ConcreteCategory.congr_hom (characteristic_map 0 (vertexProblem Y y)) (diskZero 0))

theorem evaluation_surjective (Y : TopCat.{0}) : Function.Surjective (evaluation Y) :=
  fun y ↦ ⟨vertex Y y, evaluation_vertex Y y⟩

end Submission.Obl.hs304_simply_connected_cw_comparison.M1
