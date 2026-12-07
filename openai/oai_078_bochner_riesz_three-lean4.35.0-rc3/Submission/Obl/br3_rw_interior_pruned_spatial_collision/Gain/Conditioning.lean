import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.FiniteCollision
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Conditioning.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open scoped BigOperators

section Conditioning

variable {X Y K I : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq K] [DecidableEq I]

theorem cell_nonempty {P : Finset X} {q : X → I} {i : I} (hi : i ∈ P.image q) :
    (P.filter (fun x => q x = i)).Nonempty := by
  obtain ⟨x, hx, hqx⟩ := Finset.mem_image.mp hi
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, hqx⟩⟩

theorem sum_cell_card (P : Finset X) (q : X → I) :
    (∑ i ∈ P.image q, ((P.filter (fun x => q x = i)).card : ℝ)) = P.card := by
  simpa using Finset.sum_fiberwise_of_maps_to
    (s := P) (t := P.image q) (g := q)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) (fun _ => (1 : ℝ))

theorem sum_cell_weight {P : Finset X} (q : X → I) (hP : P.Nonempty) :
    (∑ i ∈ P.image q, ((P.filter (fun x => q x = i)).card : ℝ) / P.card) = 1 := by
  rw [← Finset.sum_div, sum_cell_card, div_self]
  exact_mod_cast hP.card_pos.ne'

theorem tagCount_eq_sum_cells (P : Finset X) (T : X → Finset Y)
    (p : Y → K) (q : X → I) (k : K) :
    tagCount P T p k = ∑ i ∈ P.image q, tagCount (P.filter (fun x => q x = i)) T p k := by
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (s := P) (t := P.image q) (g := q)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (fun x => (((T x).filter (fun l => p l = k)).card : ℝ))

theorem tagMass_eq_average {P : Finset X} {m : ℕ} (T : X → Finset Y)
    (p : Y → K) (q : X → I) (hP : P.Nonempty) (hm : 0 < m) (k : K) :
    tagMass P m T p k = ∑ i ∈ P.image q,
      (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
        tagMass (P.filter (fun x => q x = i)) m T p k := by
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    _ = (∑ i ∈ P.image q, tagCount (P.filter (fun x => q x = i)) T p k) /
        ((P.card : ℝ) * m) := by rw [← tagCount_eq_sum_cells]; rfl
    _ = ∑ i ∈ P.image q, tagCount (P.filter (fun x => q x = i)) T p k /
        ((P.card : ℝ) * m) := Finset.sum_div ..
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hipos : 0 < ((P.filter (fun x => q x = i)).card : ℝ) :=
        Nat.cast_pos.mpr (cell_nonempty hi).card_pos
      unfold tagMass
      field_simp

theorem collision_eq_sum_on {P Q : Finset X} {m : ℕ} {T : X → Finset Y}
    (p : Y → K) (hQP : Q ⊆ P) :
    collision Q m T p = ∑ k ∈ (P.biUnion T).image p, (tagMass Q m T p k) ^ 2 := by
  apply Finset.sum_subset
  · apply Finset.image_subset_image
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hl⟩
  · intro k hk hkQ
    rw [tagMass_eq_zero_of_notMem hkQ, zero_pow (by decide)]

/-- Conditioning the actual incidence law on point cells increases collision.
No line populations or geometry are assumed in this finite Jensen inequality. -/
theorem collision_le_conditionalCollision {P : Finset X} {m : ℕ}
    (T : X → Finset Y) (p : Y → K) (q : X → I)
    (hP : P.Nonempty) (hm : 0 < m) :
    collision P m T p ≤ conditionalCollision P m T p q := by
  have hJ (k : K) : (tagMass P m T p k) ^ 2 ≤
      ∑ i ∈ P.image q, (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
        (tagMass (P.filter (fun x => q x = i)) m T p k) ^ 2 := by
    rw [tagMass_eq_average T p q hP hm k]
    exact (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
      (fun i _ => by positivity) (sum_cell_weight q hP)
      (fun i _ => tagMass_nonneg _ _ _ _ _)
  unfold collision conditionalCollision
  calc
    _ ≤ ∑ k ∈ (P.biUnion T).image p, ∑ i ∈ P.image q,
        (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
          (tagMass (P.filter (fun x => q x = i)) m T p k) ^ 2 :=
      Finset.sum_le_sum (fun k _ => hJ k)
    _ = ∑ i ∈ P.image q, ∑ k ∈ (P.biUnion T).image p,
        (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
          (tagMass (P.filter (fun x => q x = i)) m T p k) ^ 2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, ← collision_eq_sum_on p (Finset.filter_subset _ _)]

theorem conditionalCollision_le_one {P : Finset X} {m : ℕ}
    (T : X → Finset Y) (p : Y → K) (q : X → I)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m) :
    conditionalCollision P m T p q ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ P.image q, ((P.filter (fun x => q x = i)).card : ℝ) / P.card := by
      apply Finset.sum_le_sum
      intro i hi
      have hrow : ∀ x ∈ P.filter (fun x => q x = i), (T x).card = m :=
        fun x hx => hcard x (Finset.mem_filter.mp hx).1
      exact mul_le_of_le_one_right (by positivity)
        (collision_le_one p (cell_nonempty hi) hm hrow)
    _ = 1 := sum_cell_weight q hP

theorem conditionalCollision_eq_point_average (P : Finset X) (m : ℕ)
    (T : X → Finset Y) (p : Y → K) (q : X → I) :
    conditionalCollision P m T p q =
      (∑ x ∈ P, collision (P.filter (fun y => q y = q x)) m T p) / P.card := by
  unfold conditionalCollision
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := P) (t := P.image q) (g := q)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (fun x => collision (P.filter (fun y => q y = q x)) m T p)]
  apply Finset.sum_congr rfl
  intro i hi
  have heq : (∑ x ∈ P.filter (fun x => q x = i),
      collision (P.filter (fun y => q y = q x)) m T p) =
      ∑ _x ∈ P.filter (fun x => q x = i),
        collision (P.filter (fun y => q y = i)) m T p := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [heq, Finset.sum_const, nsmul_eq_mul]

/-- An actual refinement of the point partition increases average collision.
The hypothesis is refinement on the finite source, so no global factorization
of the two label maps is required. -/
theorem conditionalCollision_mono_refinement {J : Type*} [DecidableEq J]
    {P : Finset X} {m : ℕ} (T : X → Finset Y) (p : Y → K)
    (q : X → I) (r : X → J) (hP : P.Nonempty) (hm : 0 < m)
    (href : ∀ x ∈ P, ∀ y ∈ P, r x = r y → q x = q y) :
    conditionalCollision P m T p q ≤ conditionalCollision P m T p r := by
  have hn : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  rw [conditionalCollision_eq_point_average P m T p r]
  unfold conditionalCollision
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hn.le
  have hcell (i : I) (hi : i ∈ P.image q) :
      ((P.filter (fun x => q x = i)).card : ℝ) *
        collision (P.filter (fun x => q x = i)) m T p ≤
      ∑ x ∈ P.filter (fun x => q x = i),
        collision (P.filter (fun y => r y = r x)) m T p := by
    have hne := cell_nonempty hi
    have hcn : 0 < ((P.filter (fun x => q x = i)).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have h := collision_le_conditionalCollision T p r hne hm
    rw [conditionalCollision_eq_point_average, le_div_iff₀ hcn] at h
    have heq (x : X) (hx : x ∈ P.filter (fun x => q x = i)) :
        (P.filter (fun x => q x = i)).filter (fun y => r y = r x) =
          P.filter (fun y => r y = r x) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · exact fun hy => ⟨hy.1.1, hy.2⟩
      · intro hy
        exact ⟨⟨hy.1, (href y hy.1 x (Finset.mem_filter.mp hx).1 hy.2).trans
          (Finset.mem_filter.mp hx).2⟩, hy.2⟩
    simpa only [mul_comm, Finset.sum_congr rfl (fun x hx => congrArg
      (fun Q => collision Q m T p) (heq x hx))] using h
  calc
    _ ≤ ∑ i ∈ P.image q, ∑ x ∈ P.filter (fun x => q x = i),
        collision (P.filter (fun y => r y = r x)) m T p := Finset.sum_le_sum hcell
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (s := P) (t := P.image q) (g := q)
      (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (fun x => collision (P.filter (fun y => r y = r x)) m T p)

end Conditioning

section HeavyConditional

variable {X Y K I : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq K] [DecidableEq I]

/-- Original incidence mass lying in heavy angular atoms of each point cell. -/
noncomputable def conditionalHeavyMass (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) (q : X → I) (θ : ℝ) : ℝ :=
  ∑ i ∈ P.image q,
    (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
      ∑ k ∈ (((P.filter (fun x => q x = i)).biUnion T).image p).filter
        (fun k => θ ≤ tagMass (P.filter (fun x => q x = i)) m T p k),
        tagMass (P.filter (fun x => q x = i)) m T p k

theorem conditionalHeavyMass_le {P : Finset X} {m : ℕ} {T : X → Finset Y}
    (p : Y → K) (q : X → I) {θ : ℝ} (hθ : 0 < θ) :
    conditionalHeavyMass P m T p q θ ≤ conditionalCollision P m T p q / θ := by
  apply (le_div_iff₀ hθ).mpr
  unfold conditionalHeavyMass conditionalCollision
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h := heavy_tag_mass_le_collision
    (P := P.filter (fun x => q x = i)) (m := m) (T := T) p θ
  convert mul_le_mul_of_nonneg_left h
    (show 0 ≤ ((P.filter (fun x => q x = i)).card : ℝ) / P.card by positivity) using 1
  ring

end HeavyConditional

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
