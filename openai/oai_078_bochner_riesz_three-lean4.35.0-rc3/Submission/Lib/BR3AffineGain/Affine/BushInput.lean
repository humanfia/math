-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/BushInput.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.FiniteBush

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- The unit-normal bush estimate in the set/ncard interface used by WZ.
The interface was checked using the permitted LOT global theorem listing. -/
def SetBushAt (R s κ e : ℝ) : Prop :=
  ∀ (P : Set Plane) (D : Set (Plane × Plane)), P.Finite → P.Nonempty → D.Finite →
    (∀ p ∈ P, ‖p‖ ≤ 4) →
    (∀ (x : Plane) (r : ℝ), R ≤ r →
      ((P ∩ Metric.closedBall x r).ncard : ℝ) ≤ R ^ (-κ) * r * P.ncard) →
    (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) →
    (∀ p ∈ P, R ^ (κ - s) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)) →
    (∀ p u v, (p, u) ∈ D → (p, v) ∈ D → u ≠ v → R ≤ dist u v) →
    (∀ p ∈ P, ∀ z : Plane, ‖z‖ = 1 → ∀ r : ℝ, R ≤ r →
      ({e | (p, e) ∈ D ∧ dist e z ≤ r}.ncard : ℝ) ≤ R ^ (-κ) * (r / R) ^ s) →
    ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (R ≤ dist q.2 q'.2 ∧ R ≤ dist q.2 (-q'.2)) ∨
        R ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ R ^ (-(2 * s) - e) ≤ (J.ncard : ℝ)

/-- Set cardinality of a directional fiber equals the corresponding finite
pair count, also after any directional restriction. -/
theorem fiber_ncard (D : Finset (Plane × Plane)) (p : Plane) (F : Plane → Prop) [DecidablePred F] :
    {e | (p, e) ∈ D ∧ F e}.ncard =
      (D.filter (fun q => q.1 = p ∧ F q.2)).card := by
  classical
  let A := D.filter (fun q => q.1 = p ∧ F q.2)
  have hset : {e | (p, e) ∈ D ∧ F e} = (A.image Prod.snd : Set Plane) := by
    ext e
    constructor
    · rintro ⟨he, hF⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(p, e), Finset.mem_filter.mpr ⟨he, rfl, hF⟩, rfl⟩)
    · intro he
      obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp he
      obtain ⟨hqD, hqp, hqF⟩ := Finset.mem_filter.mp hq
      have hqe' : q = (p, e) := Prod.ext hqp hqe
      subst q
      exact ⟨hqD, hqF⟩
  have hinj : Set.InjOn Prod.snd (A : Set (Plane × Plane)) := by
    intro q hq q' hq' he
    have hqp := (Finset.mem_filter.mp hq).2.1
    have hqp' := (Finset.mem_filter.mp hq').2.1
    exact Prod.ext (hqp.trans hqp'.symm) he
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

theorem finiteBushAt_of_set {R s κ e : ℝ} (h : SetBushAt R s κ e) :
    FiniteBushAt R s κ e := by
  classical
  intro P D hP hPb hPn hDb hDm hDs hDn
  have hPn' : ∀ (z : Plane) (r : ℝ), R ≤ r →
      (((P : Set Plane) ∩ Metric.closedBall z r).ncard : ℝ) ≤
        R ^ (-κ) * r * (P : Set Plane).ncard := by
    intro z r hr
    have heq : (P : Set Plane) ∩ Metric.closedBall z r =
        (P.filter (fun x => dist x z ≤ r) : Set Plane) := by ext x; simp
    simpa only [heq, Set.ncard_coe_finset] using hPn z r hr
  have hDm' : ∀ p ∈ (P : Set Plane), R ^ (κ - s) ≤
      ({e | (p, e) ∈ (D : Set (Plane × Plane))}.ncard : ℝ) := by
    intro p hp
    have heq := fiber_ncard D p (fun _ => True)
    simp only [and_true] at heq
    change R ^ (κ - s) ≤ ({e | (p, e) ∈ D}.ncard : ℝ)
    rw [heq]
    exact hDm p hp
  have hDn' : ∀ p ∈ (P : Set Plane), ∀ z : Plane, ‖z‖ = 1 → ∀ r : ℝ, R ≤ r →
      ({e | (p, e) ∈ (D : Set (Plane × Plane)) ∧ dist e z ≤ r}.ncard : ℝ) ≤
        R ^ (-κ) * (r / R) ^ s := by
    intro p hp z hz r hr
    change ({e | (p, e) ∈ D ∧ dist e z ≤ r}.ncard : ℝ) ≤ _
    rw [fiber_ncard D p (fun e => dist e z ≤ r)]
    exact hDn p hp z r hz hr
  obtain ⟨J, hJD, hJs, hJm⟩ := h P D P.finite_toSet hP D.finite_toSet
    hPb hPn' hDb hDm' hDs hDn'
  have hJf : J.Finite := D.finite_toSet.subset hJD
  refine ⟨hJf.toFinset, ?_, ?_, ?_⟩
  · intro q hq
    exact hJD (hJf.mem_toFinset.mp hq)
  · intro q hq q' hq' hne
    exact hJs q (hJf.mem_toFinset.mp hq) q' (hJf.mem_toFinset.mp hq') hne
  · simpa only [Set.ncard_eq_toFinset_card J hJf] using hJm

end Submission.Lib.BR3AffineGain.Affine.NormalChart
