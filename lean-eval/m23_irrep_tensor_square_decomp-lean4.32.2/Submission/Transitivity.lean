import Submission.GroupOrder
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

namespace Submission.M23.Design

open MulAction

noncomputable local instance transitivityOrbitFintype {H X : Type*} [Group H] [MulAction H X]
    [Finite X] (x : X) : Fintype (orbit H x) := Fintype.ofFinite _

theorem orbit_eq_allowed (level : Fin 6) :
    orbit (fixingFirst level.val) (pointOfNat level.val) =
      (allowedFinset level : Set Point) := by
  apply Set.Subset.antisymm (orbit_subset_allowed level)
  intro x hx
  let f : orbit (fixingFirst level.val) (pointOfNat level.val) →
      {y // y ∈ allowedFinset level} := fun y =>
    ⟨y.1, orbit_subset_allowed level y.2⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : {y // y ∈ allowedFinset level} => z.1) h)
  have hc : Fintype.card (orbit (fixingFirst level.val) (pointOfNat level.val)) =
      Fintype.card {y // y ∈ allowedFinset level} := by
    rw [card_level_orbit, Fintype.card_coe, allowedFinset_card]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩
  obtain ⟨y, hy⟩ := hbij.surjective ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  simpa [this] using y.2

theorem exists_fixingFirst_map (level : Fin 4) (y : Point)
    (hy : ∀ j : Fin level.val, y ≠ pointOfNat j.val) :
    ∃ g : fixingFirst level.val, g.1 • pointOfNat level.val = y := by
  let level6 : Fin 6 := ⟨level.val, level.isLt.trans (by decide)⟩
  have hallowed : y ∈ allowedFinset level6 := by
    change y ∈ Finset.univ.filter (AllowedN level6.val)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hy, ?_, ?_⟩
    · intro h
      have hval : level.val = 4 := by simpa only [level6] using h
      omega
    · intro h
      have hval : level.val = 5 := by simpa only [level6] using h
      omega
  have horbit : y ∈ orbit (fixingFirst level6.val) (pointOfNat level6.val) := by
    rw [orbit_eq_allowed]
    exact hallowed
  obtain ⟨g, hg⟩ := horbit
  refine ⟨g, ?_⟩
  simpa only [level6, subgroup_smul_def] using hg

def standardFour : Fin 4 ↪ Point where
  toFun i := pointOfNat i.val
  inj' := by
    intro i j h
    apply Fin.ext
    have hi23 : i.val < 23 := i.isLt.trans (show 4 < 23 by decide)
    have hj23 : j.val < 23 := j.isLt.trans (show 4 < 23 by decide)
    simpa [pointOfNat, Nat.mod_eq_of_lt hi23, Nat.mod_eq_of_lt hj23] using
      congrArg Fin.val h

theorem normalize_four (x : Fin 4 ↪ Point) :
    ∃ g : GroupType, g • x = standardFour := by
  obtain ⟨h0, hh0⟩ := exists_fixingFirst_map (0 : Fin 4) (x 0) (by simp)
  let g0 : GroupType := h0.1⁻¹
  have hg0 : g0 • x 0 = pointOfNat 0 := by
    change h0.1⁻¹ • x 0 = pointOfNat 0
    rw [← hh0]
    simp
  have hy1 : g0 • x 1 ≠ pointOfNat 0 := by
    intro h
    exact (show (1 : Fin 4) ≠ 0 by decide)
      (x.injective ((MulAction.injective g0) (h.trans hg0.symm)))
  obtain ⟨h1, hh1⟩ := exists_fixingFirst_map (1 : Fin 4) (g0 • x 1) (by
    intro j
    fin_cases j
    exact hy1)
  let g1 : GroupType := h1.1⁻¹ * g0
  have hg1_0 : g1 • x 0 = pointOfNat 0 := by
    change h1.1⁻¹ • (g0 • x 0) = pointOfNat 0
    rw [hg0]
    apply MulAction.injective h1.1
    simp [h1.property ⟨0, by decide⟩]
  have hg1_1 : g1 • x 1 = pointOfNat 1 := by
    change h1.1⁻¹ • (g0 • x 1) = pointOfNat 1
    rw [← hh1]
    simp
  have hy2 : ∀ j : Fin 2, g1 • x 2 ≠ pointOfNat j.val := by
    intro j h
    fin_cases j
    · exact (show (2 : Fin 4) ≠ 0 by decide)
        (x.injective ((MulAction.injective g1) (h.trans hg1_0.symm)))
    · exact (show (2 : Fin 4) ≠ 1 by decide)
        (x.injective ((MulAction.injective g1) (h.trans hg1_1.symm)))
  obtain ⟨h2, hh2⟩ := exists_fixingFirst_map (2 : Fin 4) (g1 • x 2) hy2
  let g2 : GroupType := h2.1⁻¹ * g1
  have hg2_0 : g2 • x 0 = pointOfNat 0 := by
    change h2.1⁻¹ • (g1 • x 0) = pointOfNat 0
    rw [hg1_0]
    apply MulAction.injective h2.1
    simp [h2.property ⟨0, by decide⟩]
  have hg2_1 : g2 • x 1 = pointOfNat 1 := by
    change h2.1⁻¹ • (g1 • x 1) = pointOfNat 1
    rw [hg1_1]
    apply MulAction.injective h2.1
    simp [h2.property ⟨1, by decide⟩]
  have hg2_2 : g2 • x 2 = pointOfNat 2 := by
    change h2.1⁻¹ • (g1 • x 2) = pointOfNat 2
    rw [← hh2]
    simp
  have hy3 : ∀ j : Fin 3, g2 • x 3 ≠ pointOfNat j.val := by
    intro j h
    fin_cases j
    · exact (show (3 : Fin 4) ≠ 0 by decide)
        (x.injective ((MulAction.injective g2) (h.trans hg2_0.symm)))
    · exact (show (3 : Fin 4) ≠ 1 by decide)
        (x.injective ((MulAction.injective g2) (h.trans hg2_1.symm)))
    · exact (show (3 : Fin 4) ≠ 2 by decide)
        (x.injective ((MulAction.injective g2) (h.trans hg2_2.symm)))
  obtain ⟨h3, hh3⟩ := exists_fixingFirst_map (3 : Fin 4) (g2 • x 3) hy3
  refine ⟨h3.1⁻¹ * g2, Function.Embedding.ext fun i => ?_⟩
  simp only [Function.Embedding.smul_apply]
  fin_cases i
  · change (h3.1⁻¹ * g2) • x 0 = pointOfNat 0
    rw [mul_smul]
    rw [hg2_0]
    apply MulAction.injective h3.1
    simp [h3.property ⟨0, by decide⟩]
  · change (h3.1⁻¹ * g2) • x 1 = pointOfNat 1
    rw [mul_smul]
    rw [hg2_1]
    apply MulAction.injective h3.1
    simp [h3.property ⟨1, by decide⟩]
  · change (h3.1⁻¹ * g2) • x 2 = pointOfNat 2
    rw [mul_smul]
    rw [hg2_2]
    apply MulAction.injective h3.1
    simp [h3.property ⟨2, by decide⟩]
  · change (h3.1⁻¹ * g2) • x 3 = pointOfNat 3
    rw [mul_smul]
    rw [← hh3]
    simp

instance isMultiplyPretransitive_four :
    IsMultiplyPretransitive GroupType Point 4 where
  exists_smul_eq x y := by
    obtain ⟨gx, hx⟩ := normalize_four x
    obtain ⟨gy, hy⟩ := normalize_four y
    refine ⟨gy⁻¹ * gx, ?_⟩
    rw [mul_smul, hx, ← hy]
    simp

theorem isMultiplyPretransitive_of_le_four (n : ℕ) (hn : n ≤ 4) :
    IsMultiplyPretransitive GroupType Point n :=
  MulAction.isMultiplyPretransitive_of_le hn (by norm_num [Point])

end Submission.M23.Design
