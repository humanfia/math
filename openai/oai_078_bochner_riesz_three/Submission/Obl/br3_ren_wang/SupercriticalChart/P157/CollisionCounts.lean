-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CollisionCounts.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.StripCells

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CollisionCounts.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- Double count actual point/coarse-tube support incidences. The pencils
remain attached to their own points throughout the equality. -/
theorem coarse_support_sum {X Y Z : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : Finset X) (T : X → Finset Y) (q : Y → Z) :
    (∑ b ∈ (P.biUnion T).image q,
      (P.filter (fun x => b ∈ (T x).image q)).card) =
      ∑ x ∈ P, ((T x).image q).card := by
  classical
  calc
    _ = ∑ b ∈ (P.biUnion T).image q, ∑ x ∈ P,
        if b ∈ (T x).image q then 1 else 0 := by simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ x ∈ P, ∑ b ∈ (P.biUnion T).image q,
        if b ∈ (T x).image q then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext b
      simp only [Finset.mem_filter]
      exact and_iff_right_of_imp (fun hb => by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image_of_mem q (Finset.mem_biUnion.mpr ⟨x, hx, hl⟩))

/-- Uniform actual pencil-prefix counts give the exact total support mass. -/
theorem coarse_support_sum_of_uniform {X Y Z : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (P : Finset X) (T : X → Finset Y) (q : Y → Z) (F : ℕ)
    (hF : ∀ x ∈ P, ((T x).image q).card = F) :
    (∑ b ∈ (P.biUnion T).image q,
      ((P.filter (fun x => b ∈ (T x).image q)).card : ℝ)) = (P.card : ℝ) * F := by
  have h := coarse_support_sum P T q
  have h' : (∑ b ∈ (P.biUnion T).image q,
      (P.filter (fun x => b ∈ (T x).image q)).card) = P.card * F := by
    rw [h]
    simp only [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  exact_mod_cast h'

/-- Grid populations bound the entire anisotropic collision energy on any
actual coarse-tube supports. The supports may overlap and may differ. -/
theorem strip_collision_energy_le {Z : Type*} [DecidableEq Z]
    {M ρ h B : ℝ} (hM : 0 < M) (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hB : 0 ≤ B) (hwidth : M * ρ ≤ B) (P : Finset Plane) (p : ℕ)
    (hpop : ∀ c ∈ P.image (fun x i => (⌊M * x i⌋ : ℤ)),
      (P.filter (fun x => (fun i => (⌊M * x i⌋ : ℤ)) = c)).card ≤ p)
    (J : Finset Z) (V : Z → Finset Plane) (a : Z → ℝ)
    (hV : ∀ b ∈ J, V b ⊆ P) (ha : ∀ b ∈ J, |a b| ≤ 1) :
    (∑ b ∈ J, ∑ x ∈ V b,
      (((V b).filter (fun y => |y 0 - x 0| ≤ ρ / h ∧
        |y 1 - x 1 - a b * (y 0 - x 0)| ≤ ρ)).card : ℝ)) ≤
      ((4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p) *
        (∑ b ∈ J, ((V b).card : ℝ)) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  have hpoint : ∀ x ∈ V b,
      (((V b).filter (fun y => |y 0 - x 0| ≤ ρ / h ∧
        |y 1 - x 1 - a b * (y 0 - x 0)| ≤ ρ)).card : ℝ) ≤
        (4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p := by
    intro x hx
    refine (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (hV b hb)))).trans ?_
    exact strip_population_le hM (div_nonneg hρ hh.le) hB hwidth (ha b hb) P x p hpop
  calc
    _ ≤ ∑ _x ∈ V b, (4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p :=
      Finset.sum_le_sum hpoint
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- A reflexive collision count splits exactly into its off-diagonal count
and one diagonal contribution for each actual support row. -/
theorem collision_eq_offdiag_add_support {X Z : Type*} [DecidableEq X]
    (J : Finset Z) (V : Z → Finset X) (R : Z → X → X → Prop)
    [∀ b x, DecidablePred (R b x)]
    (hself : ∀ b ∈ J, ∀ x ∈ V b, R b x x) :
    (∑ b ∈ J, ∑ x ∈ V b, (((V b).filter (R b x)).card : ℝ)) =
      (∑ b ∈ J, ∑ x ∈ V b,
        (((V b).filter (fun y => y ≠ x ∧ R b x y)).card : ℝ)) +
      ∑ b ∈ J, ((V b).card : ℝ) := by
  classical
  have hcard : ∀ b ∈ J, ∀ x ∈ V b,
      (((V b).filter (R b x)).card : ℝ) =
        (((V b).filter (fun y => y ≠ x ∧ R b x y)).card : ℝ) + 1 := by
    intro b hb x hx
    let S := (V b).filter (R b x)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hself b hb x hx⟩
    have heq : S.erase x = (V b).filter (fun y => y ≠ x ∧ R b x y) := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_filter, S]
      tauto
    have h := Finset.card_erase_add_one hxS
    rw [heq] at h
    exact_mod_cast h.symm
  calc
    _ = ∑ b ∈ J, ∑ x ∈ V b,
        ((((V b).filter (fun y => y ≠ x ∧ R b x y)).card : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_congr rfl (hcard b hb)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The collision bound also applies to rounded coarse slopes. Each support
may use its own actual bounded line slope within `h` of the rounded slope. -/
theorem rounded_strip_collision_energy_le {Z : Type*} [DecidableEq Z]
    {M ρ h B : ℝ} (hM : 0 < M) (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hB : 0 ≤ B) (hwidth : M * (2 * ρ) ≤ B) (P : Finset Plane) (p : ℕ)
    (hpop : ∀ c ∈ P.image (fun x i => (⌊M * x i⌋ : ℤ)),
      (P.filter (fun x => (fun i => (⌊M * x i⌋ : ℤ)) = c)).card ≤ p)
    (J : Finset Z) (V : Z → Finset Plane) (a : Z → ℝ)
    (hV : ∀ b ∈ J, V b ⊆ P)
    (ha : ∀ b ∈ J, ∃ a' : ℝ, |a'| ≤ 1 ∧ |a b - a'| ≤ h) :
    (∑ b ∈ J, ∑ x ∈ V b,
      (((V b).filter (fun y => |y 0 - x 0| ≤ ρ / h ∧
        |y 1 - x 1 - a b * (y 0 - x 0)| ≤ ρ)).card : ℝ)) ≤
      ((4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p) *
        (∑ b ∈ J, ((V b).card : ℝ)) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨a', ha', haclose⟩ := ha b hb
  have hpoint : ∀ x ∈ V b,
      (((V b).filter (fun y => |y 0 - x 0| ≤ ρ / h ∧
        |y 1 - x 1 - a b * (y 0 - x 0)| ≤ ρ)).card : ℝ) ≤
        (4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p := by
    intro x hx
    refine (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (hV b hb)))).trans ?_
    exact rounded_strip_population_le hM hρ hh hB hwidth ha' haclose P x p hpop
  calc
    _ ≤ ∑ _x ∈ V b, (4 * B + 7) ^ 2 * (2 * M * (ρ / h) + 2) * p :=
      Finset.sum_le_sum hpoint
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
