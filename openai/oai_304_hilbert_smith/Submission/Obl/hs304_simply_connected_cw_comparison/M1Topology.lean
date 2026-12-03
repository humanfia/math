import Submission.Obl.hs304_simply_connected_cw_comparison.Gluing
import Submission.Obl.hs304_simply_connected_cw_comparison.M1Stages
import Submission.Obl.hs304_simply_connected_cw_comparison.SequenceExtension
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.EMetricSpace.Paracompact

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Metric Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison.M1

theorem boundaryInclusion_isClosedEmbedding (n : ℕ) :
    IsClosedEmbedding (boundaryInclusion n) := by
  have : CompactSpace (Boundary n) := isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : Fin n → ℝ) 1)
  apply (boundaryInclusion n).continuous.isClosedEmbedding
  intro a b hab
  apply Subtype.ext
  exact congrArg (fun x : Disk n ↦ x.val) hab

theorem boundaryMap_isClosedEmbedding (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    IsClosedEmbedding (boundaryMap n P) := by
  have he : IsEmbedding (boundaryMap n P) := by
    change IsEmbedding (@Sigma.map (LiftingProblem n P) (LiftingProblem n P)
      (fun _ ↦ Boundary n) (fun _ ↦ Disk n) id (fun _ a ↦ boundaryInclusion n a))
    exact (Topology.isEmbedding_sigmaMap Function.injective_id).mpr
      (fun _ ↦ (boundaryInclusion_isClosedEmbedding n).isEmbedding)
  refine ⟨he, ?_⟩
  have hr : Set.range (boundaryMap n P) =
      {p : diskSource n P | p.2.val ∈ sphere (0 : Fin n → ℝ) 1} := by
    ext ⟨p, a⟩
    constructor
    · rintro ⟨⟨p', b⟩, h⟩
      cases h
      exact b.property
    · intro ha
      exact ⟨⟨p, ⟨a.val, ha⟩⟩, rfl⟩
  rw [hr]
  exact isClosed_sphere.preimage (continuous_sigma (fun _ ↦ continuous_subtype_val))

theorem inclusion_isClosedEmbedding (n : ℕ) {Y : TopCat.{0}} (P : Stage Y) :
    IsClosedEmbedding (inclusion n P) :=
  pushout_inr_isClosedEmbedding (boundaryMap n P) (attachingMap n P)
    (boundaryMap_isClosedEmbedding n P)

theorem stages_map_isClosedEmbedding (Y : TopCat.{0}) (n m : ℕ) (u : n ⟶ m) :
    IsClosedEmbedding ((stages Y).map u) := by
  have H (k : ℕ) : ∀ n : ℕ,
      IsClosedEmbedding ((stages Y).map (homOfLE (n.le_add_right k))) := by
    induction k with
    | zero =>
      intro n
      have he : homOfLE (n.le_add_right 0) = 𝟙 n := Subsingleton.elim _ _
      rw [he, CategoryTheory.Functor.map_id]
      exact IsClosedEmbedding.id
    | succ k ih =>
      intro n
      have he : homOfLE (n.le_add_right (k + 1)) =
          homOfLE (n.le_add_right k) ≫ homOfLE ((n + k).le_add_right 1) :=
        Subsingleton.elim _ _
      rw [he, CategoryTheory.Functor.map_comp]
      have hs : (stages Y).map (homOfLE ((n + k).le_add_right 1)) =
          inclusion (n + k) (stage Y (n + k)) :=
        Functor.ofSequence_map_homOfLE_succ _ _
      rw [hs]
      exact (inclusion_isClosedEmbedding (n + k) (stage Y (n + k))).comp (ih n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom u)
  have hu : u = homOfLE (n.le_add_right k) := Subsingleton.elim _ _
  rw [hu]
  exact H k n

theorem stageInclusion_isClosedEmbedding (Y : TopCat.{0}) (n : ℕ) :
    IsClosedEmbedding (colimit.ι (stages Y) n) :=
  sequentialCocone_isClosedEmbedding (stages Y) (colimit.cocone (stages Y))
    (colimit.isColimit (stages Y)) (stages_map_isClosedEmbedding Y) n

theorem stage_separates_continuous_real (Y : TopCat.{0}) (n : ℕ) :
    Set.SeparatesPoints {h : (stage Y n).space → ℝ | Continuous h} := by
  induction n with
  | zero =>
    intro x
    change PEmpty at x
    exact PEmpty.elim x
  | succ n ih =>
    have : NormalSpace (diskSource n (stage Y n)) := by
      change NormalSpace (Σ _ : LiftingProblem n (stage Y n), Disk n)
      letI : MetricSpace (Σ _ : LiftingProblem n (stage Y n), Disk n) :=
        Metric.Sigma.metricSpace
      infer_instance
    have : T1Space (diskSource n (stage Y n)) := by
      change T1Space (Σ _ : LiftingProblem n (stage Y n), Disk n)
      infer_instance
    exact pushout_separates_continuous_real (boundaryMap n (stage Y n))
      (attachingMap n (stage Y n)) (boundaryMap_isClosedEmbedding n (stage Y n)) ih

theorem stage_t2Space (Y : TopCat.{0}) (n : ℕ) : T2Space (stage Y n).space :=
  t2Space_of_separates_continuous_real (stage_separates_continuous_real Y n)

theorem nextStage_extend_continuous (n : ℕ) {Y : TopCat.{0}} (P : Stage Y)
    (h : C(P.space, ℝ)) :
    ∃ H : C((nextStage n P).space, ℝ), H.comp (inclusion n P).hom = h := by
  have : NormalSpace (diskSource n P) := by
    change NormalSpace (Σ _ : LiftingProblem n P, Disk n)
    letI : MetricSpace (Σ _ : LiftingProblem n P, Disk n) := Metric.Sigma.metricSpace
    infer_instance
  exact pushout_extend_continuous (boundaryMap n P) (attachingMap n P)
    (boundaryMap_isClosedEmbedding n P) h

theorem model_separates_continuous_real (Y : TopCat.{0}) :
    Set.SeparatesPoints {h : model Y → ℝ | Continuous h} := by
  apply sequentialCocone_separates_continuous_real (stages Y)
    (colimit.cocone (stages Y)) (colimit.isColimit (stages Y))
  · intro m h
    change ∃ H : C((nextStage m (stage Y m)).space, ℝ),
      H.comp ((Functor.ofSequence (fun n ↦ inclusion n (stage Y n))).map
        (homOfLE (m.le_add_right 1))).hom = h
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact nextStage_extend_continuous m (stage Y m) h
  · exact stage_separates_continuous_real Y

theorem model_t2Space (Y : TopCat.{0}) : T2Space (model Y) :=
  t2Space_of_separates_continuous_real (model_separates_continuous_real Y)

end Submission.Obl.hs304_simply_connected_cw_comparison.M1
