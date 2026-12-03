-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/FiniteBush.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.NormalPreparation

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- The finite set of point/direction pairs of a family indexed by its points. -/
noncomputable def pairs (P : Finset Plane) (V : P → Finset Plane) :
    Finset (Plane × Plane) := by
  classical
  exact P.attach.biUnion (fun x => (V x).image (fun e => ((x : Plane), e)))

theorem mem_pairs {P : Finset Plane} {V : P → Finset Plane} {q : Plane × Plane} :
    q ∈ pairs P V ↔ ∃ hq : q.1 ∈ P, q.2 ∈ V ⟨q.1, hq⟩ := by
  classical
  constructor
  · intro hq
    obtain ⟨x, hx, hqe⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨e, he, hxe⟩ := Finset.mem_image.mp hqe
    subst q
    exact ⟨x.property, he⟩
  · rintro ⟨hq, he⟩
    exact Finset.mem_biUnion.mpr ⟨⟨q.1, hq⟩, Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨q.2, he, Prod.eta q⟩⟩

/-- The fiber of `pairs` is exactly its original direction set. -/
theorem pairs_fiber {P : Finset Plane} (V : P → Finset Plane) (x : P) :
    (pairs P V).filter (fun q => q.1 = (x : Plane)) = (V x).image (fun e => ((x : Plane), e)) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨hq, hqx⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqP, hqe⟩ := mem_pairs.mp hq
    have hsub : (⟨q.1, hqP⟩ : P) = x := Subtype.ext hqx
    rw [hsub] at hqe
    exact Finset.mem_image.mpr ⟨q.2, hqe, by ext <;> simp [hqx]⟩
  · intro hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨x.property, he⟩, rfl⟩

theorem pairs_fiber_card {P : Finset Plane} (V : P → Finset Plane) (x : P) :
    ((pairs P V).filter (fun q => q.1 = (x : Plane))).card = (V x).card := by
  classical
  rw [pairs_fiber, Finset.card_image_of_injective]
  intro e e' he
  exact Prod.mk.inj he |>.2

theorem pairs_fiber_ball_card {P : Finset Plane} (V : P → Finset Plane) (x : P)
    (z : Plane) (r : ℝ) :
    ((pairs P V).filter (fun q => q.1 = (x : Plane) ∧ dist q.2 z ≤ r)).card =
      ((V x).filter (fun e => dist e z ≤ r)).card := by
  classical
  have hfilter : (pairs P V).filter (fun q => q.1 = (x : Plane) ∧ dist q.2 z ≤ r) =
      ((V x).filter (fun e => dist e z ≤ r)).image (fun e => ((x : Plane), e)) := by
    rw [← Finset.filter_filter, pairs_fiber]
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hd⟩
      exact ⟨e, ⟨he, hd⟩, rfl⟩
    · rintro ⟨e, ⟨he, hd⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hd⟩
  rw [hfilter, Finset.card_image_of_injective]
  intro e e' he
  exact Prod.mk.inj he |>.2

/-- The unit-normal epsilon input in finite-pair counting form. -/
def FiniteBushAt (R s κ e : ℝ) : Prop := by
  classical
  exact ∀ (P : Finset Plane) (D : Finset (Plane × Plane)),
    P.Nonempty → (∀ x ∈ P, ‖x‖ ≤ 4) →
    (∀ (z : Plane) (r : ℝ), R ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ R ^ (-κ) * r * P.card) →
    (∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1) →
    (∀ x ∈ P, R ^ (κ - s) ≤ ((D.filter (fun q => q.1 = (x : Plane))).card : ℝ)) →
    (∀ p u v, (p, u) ∈ D → (p, v) ∈ D → u ≠ v → R ≤ dist u v) →
    (∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ‖z‖ = 1 → R ≤ r →
      ((D.filter (fun q => q.1 = (x : Plane) ∧ dist q.2 z ≤ r)).card : ℝ) ≤
        R ^ (-κ) * (r / R) ^ s) →
    ∃ J ⊆ D, (∀ q ∈ J, ∀ q' ∈ J, q ≠ q' →
      (R ≤ dist q.2 q'.2 ∧ R ≤ dist q.2 (-q'.2)) ∨
        R ≤ |inner ℝ (q.1 - q'.1) q.2|) ∧ R ^ (-(2 * s) - e) ≤ (J.card : ℝ)

/-- Applying a finite bush estimate to prepared data gives a lower bound on
the global sample of affine lines. -/
theorem NormalBushData.sample_lower {ρ κ s M e : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (b : NormalBushData ρ κ s M P T)
    (hρ : 0 < ρ) (hP : P.Nonempty) (hb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hest : FiniteBushAt (4 * ρ) s κ e) :
    (4 * ρ) ^ (-(2 * s) - e) ≤ (b.sample.card : ℝ) := by
  classical
  let D := pairs P b.directions
  have hDb : ∀ q ∈ D, q.1 ∈ P ∧ ‖q.2‖ = 1 := by
    intro q hq
    obtain ⟨hqP, hqe⟩ := mem_pairs.mp hq
    exact ⟨hqP, b.unit ⟨q.1, hqP⟩ q.2 hqe⟩
  have hDm : ∀ x ∈ P, (4 * ρ) ^ (κ - s) ≤
      ((D.filter (fun q => q.1 = (x : Plane))).card : ℝ) := by
    intro x hx
    simpa only [D, pairs_fiber_card b.directions ⟨x, hx⟩] using b.mass ⟨x, hx⟩
  have hDs : ∀ p u v, (p, u) ∈ D → (p, v) ∈ D → u ≠ v → 4 * ρ ≤ dist u v := by
    intro p u v hu hv hne
    obtain ⟨hp, hu⟩ := mem_pairs.mp hu
    obtain ⟨hp', hv⟩ := mem_pairs.mp hv
    exact b.separated ⟨p, hp⟩ u hu v hv hne
  have hDn : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), ‖z‖ = 1 → 4 * ρ ≤ r →
      ((D.filter (fun q => q.1 = (x : Plane) ∧ dist q.2 z ≤ r)).card : ℝ) ≤
        (4 * ρ) ^ (-κ) * (r / (4 * ρ)) ^ s := by
    intro x hx z r hz hr
    simpa only [D, pairs_fiber_ball_card b.directions ⟨x, hx⟩ z r] using b.count ⟨x, hx⟩ z r hr
  obtain ⟨J, hJD, hJs, hJm⟩ := hest P D hP (fun x hx => by
    have h : dist x 0 ≤ |x 0| + |x 1| := by simpa using plane_dist_le x 0
    rw [dist_zero_right] at h
    exact h.trans (by linarith [(hb x hx).1, (hb x hx).2]))
    b.point_count hDb hDm hDs hDn
  have hex : ∀ q ∈ J, ∃ l ∈ b.sample,
      q.2 = normal (l 0) ∧ |residual q.1 l| ≤ ρ := by
    intro q hq
    obtain ⟨hqP, hqe⟩ := mem_pairs.mp (hJD hq)
    obtain ⟨l, hl, he⟩ := b.represented ⟨q.1, hqP⟩ q.2 hqe
    exact ⟨l, (Finset.mem_inter.mp hl).1, he, hinc q.1 hqP l (Finset.mem_inter.mp hl).2⟩
  let L (q : Plane × Plane) : Plane := if hq : q ∈ J then (hex q hq).choose else 0
  have hL (q : Plane × Plane) (hq : q ∈ J) :
      L q ∈ b.sample ∧ q.2 = normal (L q 0) ∧ |residual q.1 (L q)| ≤ ρ := by
    simpa only [L, dite_eq_left hq] using (hex q hq).choose_spec
  have hcard : J.card ≤ b.sample.card := card_le_line_union (by linarith : 2 * ρ < 4 * ρ)
    L (fun q hq => (hL q hq).1) (fun q hq => (hL q hq).2.1)
      (fun q hq => (hL q hq).2.2) hJs
  exact hJm.trans (by exact_mod_cast hcard)

end Submission.Lib.BR3AffineGain.Affine.NormalChart
