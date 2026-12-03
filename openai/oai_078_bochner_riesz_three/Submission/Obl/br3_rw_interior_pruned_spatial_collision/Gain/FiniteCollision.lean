import Mathlib
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/FiniteCollision.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

set_option linter.unusedSectionVars false

/-!
# Collision of the original uniform incidence law

The point and line spaces, and the angular and spatial labels, are arbitrary.
This keeps the finite identities independent of any geometric regularization.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open scoped BigOperators

section FiniteCollision

variable {X Y K I : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq K] [DecidableEq I]

/-- The number of original incidences carrying one angular label. -/
noncomputable def tagCount (P : Finset X) (T : X → Finset Y) (p : Y → K) (k : K) : ℝ :=
  ∑ x ∈ P, (((T x).filter (fun l => p l = k)).card : ℝ)

/-- Its probability under the original uniform point and uniform row law. -/
noncomputable def tagMass (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) (k : K) : ℝ :=
  tagCount P T p k / ((P.card : ℝ) * m)

/-- Angular collision of the actual incidence law. -/
noncomputable def collision (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) : ℝ :=
  ∑ k ∈ (P.biUnion T).image p, (tagMass P m T p k) ^ 2

/-- Average collision conditional on the original point cells. -/
noncomputable def conditionalCollision (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) (q : X → I) : ℝ :=
  ∑ i ∈ P.image q,
    (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
      collision (P.filter (fun x => q x = i)) m T p

theorem tagCount_nonneg (P : Finset X) (T : X → Finset Y) (p : Y → K) (k : K) :
    0 ≤ tagCount P T p k := by
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem tagMass_nonneg (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) (k : K) : 0 ≤ tagMass P m T p k := by
  exact div_nonneg (tagCount_nonneg P T p k) (by positivity)

theorem collision_nonneg (P : Finset X) (m : ℕ) (T : X → Finset Y) (p : Y → K) :
    0 ≤ collision P m T p := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem conditionalCollision_nonneg (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) (q : X → I) : 0 ≤ conditionalCollision P m T p q := by
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity)
    (collision_nonneg _ _ _ _))

theorem tagCount_eq_zero_of_notMem {P : Finset X} {T : X → Finset Y}
    {p : Y → K} {k : K} (hk : k ∉ (P.biUnion T).image p) :
    tagCount P T p k = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hempty : (T x).filter (fun l => p l = k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hlT, hlp⟩ := Finset.mem_filter.mp hl
    exact hk (Finset.mem_image.mpr
      ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hlT⟩, hlp⟩)
  simp only [hempty, Finset.card_empty, Nat.cast_zero]

theorem tagMass_eq_zero_of_notMem {P : Finset X} {m : ℕ} {T : X → Finset Y}
    {p : Y → K} {k : K} (hk : k ∉ (P.biUnion T).image p) :
    tagMass P m T p k = 0 := by
  simp only [tagMass, tagCount_eq_zero_of_notMem hk, zero_div]

theorem sum_tagCount (P : Finset X) (T : X → Finset Y) (p : Y → K) :
    ∑ k ∈ (P.biUnion T).image p, tagCount P T p k =
      ∑ x ∈ P, ((T x).card : ℝ) := by
  classical
  unfold tagCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have heq : (∑ k ∈ (P.biUnion T).image p,
      ((T x).filter (fun l => p l = k)).card) = (T x).card := by
    simpa using
      Finset.sum_fiberwise_of_maps_to
        (s := T x) (t := (P.biUnion T).image p) (g := p)
        (fun l hl => Finset.mem_image.mpr
          ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hl⟩, rfl⟩) (fun _ => (1 : ℕ))
  exact_mod_cast heq

theorem sum_tagMass {P : Finset X} {m : ℕ} {T : X → Finset Y} (p : Y → K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m) :
    ∑ k ∈ (P.biUnion T).image p, tagMass P m T p k = 1 := by
  unfold tagMass
  rw [← Finset.sum_div, sum_tagCount]
  have hsum : (∑ x ∈ P, ((T x).card : ℝ)) = (P.card : ℝ) * m := by
    simp only [Finset.sum_congr rfl (fun x hx => congrArg (Nat.cast : ℕ → ℝ) (hcard x hx)),
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_self (by positivity : (P.card : ℝ) * m ≠ 0)]

theorem tagMass_le_one {P : Finset X} {m : ℕ} {T : X → Finset Y} (p : Y → K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m) (k : K) :
    tagMass P m T p k ≤ 1 := by
  by_cases hk : k ∈ (P.biUnion T).image p
  · rw [← sum_tagMass p hP hm hcard]
    exact Finset.single_le_sum (fun k _ => tagMass_nonneg P m T p k) hk
  · rw [tagMass_eq_zero_of_notMem hk]
    exact zero_le_one

theorem collision_le_one {P : Finset X} {m : ℕ} {T : X → Finset Y} (p : Y → K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m) :
    collision P m T p ≤ 1 := by
  calc
    _ ≤ ∑ k ∈ (P.biUnion T).image p, tagMass P m T p k := by
      apply Finset.sum_le_sum
      intro k hk
      have h0 := tagMass_nonneg P m T p k
      have h1 := tagMass_le_one p hP hm hcard k
      nlinarith
    _ = 1 := sum_tagMass p hP hm hcard

/-- Collision controls the original probability in atoms above a threshold. -/
theorem heavy_tag_mass_le_collision {P : Finset X} {m : ℕ} {T : X → Finset Y}
    (p : Y → K) (θ : ℝ) :
    θ * (∑ k ∈ ((P.biUnion T).image p).filter (fun k => θ ≤ tagMass P m T p k),
      tagMass P m T p k) ≤ collision P m T p := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k hk
  split_ifs with hθ
  · have hnonneg := tagMass_nonneg P m T p k
    nlinarith
  · exact sq_nonneg _

theorem collision_le_atom_cap {P : Finset X} {m : ℕ} {T : X → Finset Y}
    (p : Y → K) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m) {M : ℝ}
    (hcap : ∀ k ∈ (P.biUnion T).image p, tagMass P m T p k ≤ M) :
    collision P m T p ≤ M := by
  calc
    _ ≤ ∑ k ∈ (P.biUnion T).image p, M * tagMass P m T p k := by
      apply Finset.sum_le_sum
      intro k hk
      nlinarith [tagMass_nonneg P m T p k, hcap k hk]
    _ = M := by rw [← Finset.mul_sum, sum_tagMass p hP hm hcard, mul_one]

theorem one_le_support_card_mul_collision {P : Finset X} {m : ℕ}
    {T : X → Finset Y} (p : Y → K) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m) :
    1 ≤ (((P.biUnion T).image p).card : ℝ) * collision P m T p := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (P.biUnion T).image p) (f := tagMass P m T p)
  rwa [sum_tagMass p hP hm hcard, one_pow] at h

end FiniteCollision

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
