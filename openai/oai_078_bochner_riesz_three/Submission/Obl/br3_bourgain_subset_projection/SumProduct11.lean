import Submission.Obl.br3_bourgain_subset_projection.SumProduct10

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.far_scalar_collision_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCollisionCounts.lean:92-101, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Far-coordinate collisions determine the scalar up to a short interval. -/
theorem far_scalar_collision_count (T : Finset ℝ) {δ q a b a' b' : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (hq1 : q ≤ 1) (hfar : q ≤ dist b b')
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ dist x y) :
    q * ((T.filter (fun t => |a - a' + t * (b - b')| ≤ 2 * δ)).card : ℝ) ≤ 6 := by
  apply real_separated_affine_window hδ hq hq1
    (a := b - b') (b := a - a') (by simpa only [Real.dist_eq] using hfar) _
    (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
  intro x hx
  simpa only [mul_comm, add_comm] using (Finset.mem_filter.mp hx).2

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.collision_card_by_second_coordinates, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCollisionCounts.lean:15-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

theorem collision_card_by_second_coordinates {I : Type*} [Fintype I]
    (R : I → I → I → I → Prop) :
    ((Finset.univ.filter (fun p : (I × I) × (I × I) => R p.1.1 p.1.2 p.2.1 p.2.2)).card : ℝ) =
      ∑ b : I, ∑ b' : I, ∑ a : I, ((Finset.univ.filter (fun a' => R a b a' b')).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  calc
    (∑ a : I, ∑ a' : I, ∑ b' : I, if R a b a' b' then (1 : ℝ) else 0) =
        ∑ a : I, ∑ b' : I, ∑ a' : I, if R a b a' b' then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.near_scalar_collision_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCollisionCounts.lean:31-90, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Collisions with nearby second coordinates contribute only a small
fraction of the cubic energy. -/
theorem near_scalar_collision_count (A : Finset ℝ) {δ C σ q t : ℝ}
    (hδ : 0 < δ) (hδq : δ ≤ q) (hC : 0 ≤ C)
    (hAF : RealFiniteFrostman δ C σ A)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    ((Finset.univ.filter (fun p : (A × A) × (A × A) =>
      |(p.1.1 : ℝ) - p.2.1 + t * ((p.1.2 : ℝ) - p.2.2)| ≤ 2 * δ ∧
        dist (p.1.2 : ℝ) p.2.2 ≤ q)).card : ℝ) ≤
      6 * C * q ^ σ * (A.card : ℝ) ^ 3 := by
  classical
  have hq : 0 < q := hδ.trans_le hδq
  have hlocal (b b' a : A) :
      ((Finset.univ.filter (fun a' : A =>
        |(a : ℝ) - a' + t * ((b : ℝ) - b')| ≤ 2 * δ ∧ dist (b : ℝ) b' ≤ q)).card : ℝ) ≤
      if dist (b : ℝ) b' ≤ q then 6 else 0 := by
    by_cases hn : dist (b : ℝ) b' ≤ q
    · simp only [hn, and_true, ite_true]
      rw [finset_subtype_filter_card A (fun x : ℝ => |(a : ℝ) - x + t * ((b : ℝ) - b')| ≤ 2 * δ)]
      apply real_separated_two_radius_card hδ _
        (fun x hx y hy hne => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      have hid : dist x ((a : ℝ) + t * ((b : ℝ) - b')) =
          |(a : ℝ) - x + t * ((b : ℝ) - b')| := by
        rw [Real.dist_eq, abs_sub_comm]
        congr 1
        ring
      rw [hid]
      exact hh
    · simp only [hn, and_false, ite_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero, le_refl]
  have hrow (b : A) : (∑ b' : A, ∑ a : A,
      ((Finset.univ.filter (fun a' : A =>
        |(a : ℝ) - a' + t * ((b : ℝ) - b')| ≤ 2 * δ ∧ dist (b : ℝ) b' ≤ q)).card : ℝ)) ≤
      6 * C * q ^ σ * (A.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ b' : A, ∑ _a : A, if dist (b : ℝ) b' ≤ q then (6 : ℝ) else 0 :=
        Finset.sum_le_sum (fun b' _ => Finset.sum_le_sum (fun a _ => hlocal b b' a))
      _ = ((Finset.univ.filter (fun b' : A => dist (b : ℝ) b' ≤ q)).card : ℝ) * (6 * (A.card : ℝ)) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (C * q ^ σ * (A.card : ℝ)) * (6 * (A.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [finset_subtype_filter_card A (fun x : ℝ => dist (b : ℝ) x ≤ q)]
        simpa only [dist_comm] using hAF (b : ℝ) q hδq
      _ = _ := by ring
  calc
    _ = ∑ b : A, ∑ b' : A, ∑ a : A,
        ((Finset.univ.filter (fun a' : A =>
          |(a : ℝ) - a' + t * ((b : ℝ) - b')| ≤ 2 * δ ∧ dist (b : ℝ) b' ≤ q)).card : ℝ) := by
      simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        (collision_card_by_second_coordinates (fun a b a' b' : A =>
          |(a : ℝ) - a' + t * ((b : ℝ) - b')| ≤ 2 * δ ∧ dist (b : ℝ) b' ≤ q))
    _ ≤ ∑ _b : A, 6 * C * q ^ σ * (A.card : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun b _ => hrow b)
    _ = _ := by simp; ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.relation_count_near_far, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/NearFarCounting.lean:30-72, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Bound the near part row by row and the far part column by column. -/
theorem relation_count_near_far {I J : Type*} [Fintype I] [Fintype J]
    (R : I → J → Prop) (Near : J → Prop) {B T : ℝ} (hT : 0 ≤ T)
    (hnear : ∀ i, ((Finset.univ.filter (fun j => R i j ∧ Near j)).card : ℝ) ≤ B)
    (hfar : ∀ j, ¬Near j → ((Finset.univ.filter (fun i => R i j)).card : ℝ) ≤ T) :
    (∑ i, ((Finset.univ.filter (R i)).card : ℝ)) ≤
      (Fintype.card I : ℝ) * B + (Fintype.card J : ℝ) * T := by
  classical
  have hrow (i : I) : ((Finset.univ.filter (R i)).card : ℝ) ≤
      B + ((Finset.univ.filter (fun j => R i j ∧ ¬Near j)).card : ℝ) := by
    have hsub : Finset.univ.filter (R i) ⊆
        Finset.univ.filter (fun j => R i j ∧ Near j) ∪
          Finset.univ.filter (fun j => R i j ∧ ¬Near j) := by
      intro j hj
      have hij := (Finset.mem_filter.mp hj).2
      by_cases hn : Near j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hn⟩)
    have hc : ((Finset.univ.filter (R i)).card : ℝ) ≤
        ((Finset.univ.filter (fun j => R i j ∧ Near j)).card : ℝ) +
          ((Finset.univ.filter (fun j => R i j ∧ ¬Near j)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact hc.trans (add_le_add (hnear i) le_rfl)
  have hcolumn (j : J) : ((Finset.univ.filter (fun i => R i j ∧ ¬Near j)).card : ℝ) ≤ T := by
    by_cases hn : Near j
    · simp only [hn, not_true_eq_false, and_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      exact hT
    · simpa only [hn, not_false_eq_true, and_true] using hfar j hn
  calc
    (∑ i, ((Finset.univ.filter (R i)).card : ℝ)) ≤
        ∑ i, (B + ((Finset.univ.filter (fun j => R i j ∧ ¬Near j)).card : ℝ)) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = (Fintype.card I : ℝ) * B +
        ∑ j, ((Finset.univ.filter (fun i => R i j ∧ ¬Near j)).card : ℝ) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    _ ≤ (Fintype.card I : ℝ) * B + ∑ _j : J, T :=
      add_le_add le_rfl (Finset.sum_le_sum (fun j _ => hcolumn j))
    _ = _ := by simp

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.small_projection_scalar_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SmallProjectionScalars.lean:14-90, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- Few separated scalars can simultaneously have small projections `A+tA`.
The near-coordinate contribution is absorbed using Frostman control of `A`;
all remaining collisions determine the scalar to accuracy `δ/q`. -/
theorem small_projection_scalar_count (A T : Finset ℝ) {δ q C σ K : ℝ}
    (hδ : 0 < δ) (hδq : δ ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C) (hK : 0 < K)
    (hAne : A.Nonempty) (hAF : RealFiniteFrostman δ C σ A)
    (hAsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hTsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ ≤ dist a b)
    (hbudget : 12 * K * C * q ^ σ ≤ 1)
    (hsmall : ∀ t ∈ T, ∃ (m : ℕ) (cc : Fin m → ℝ),
      Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ))) cc ∧
        (m : ℝ) ≤ K * (A.card : ℝ)) :
    q * (T.card : ℝ) ≤ 12 * K * (A.card : ℝ) := by
  classical
  have hq : 0 < q := hδ.trans_le hδq
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hAne
  let R (t : T) (p : (A × A) × (A × A)) : Prop :=
    |(p.1.1 : ℝ) - p.2.1 + (t : ℝ) * ((p.1.2 : ℝ) - p.2.2)| ≤ 2 * δ
  let Near (p : (A × A) × (A × A)) : Prop := dist (p.1.2 : ℝ) p.2.2 ≤ q
  let E (t : T) : ℝ := (Finset.univ.filter (R t)).card
  have hrow (t : T) : (A.card : ℝ) ^ 3 ≤ K * E t := by
    obtain ⟨m, cc, hc, hm⟩ := hsmall t t.2
    let f (p : A × A) : ℝ := (p.1 : ℝ) + (t : ℝ) * (p.2 : ℝ)
    have hcov : Covers δ (Set.range f) cc := by
      rintro x ⟨p, rfl⟩
      exact hc ⟨((p.1 : ℝ), (p.2 : ℝ)), Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, rfl⟩
    have hcs := card_sq_le_cover_mul_closePairs f δ hcov
    have heq : closePairs f (2 * δ) = Finset.univ.filter (R t) := by
      ext p
      simp only [closePairs, Finset.mem_filter, Finset.mem_univ, true_and, R, f, Real.dist_eq]
      congr 2
      ring
    rw [heq, Fintype.card_prod, Fintype.card_coe] at hcs
    push_cast at hcs
    have hbound : ((A.card : ℝ) * (A.card : ℝ)) ^ 2 ≤ K * (A.card : ℝ) * E t :=
      hcs.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
    apply (mul_le_mul_iff_right₀ hAp).mp
    convert hbound using 1 <;> ring
  have hnear (t : T) : ((Finset.univ.filter (fun p => R t p ∧ Near p)).card : ℝ) ≤
      6 * C * q ^ σ * (A.card : ℝ) ^ 3 :=
    near_scalar_collision_count A hδ hδq hC hAF hAsep
  have hfar (p : (A × A) × (A × A)) (hp : ¬Near p) :
      ((Finset.univ.filter (fun t : T => R t p)).card : ℝ) ≤ 6 / q := by
    have hh := far_scalar_collision_count T hδ hq hq1 (le_of_not_ge hp) hTsep
      (a := (p.1.1 : ℝ)) (a' := (p.2.1 : ℝ))
    apply (le_div_iff₀ hq).mpr
    dsimp only [R]
    rw [finset_subtype_filter_card T (fun t : ℝ =>
      |(p.1.1 : ℝ) - p.2.1 + t * ((p.1.2 : ℝ) - p.2.2)| ≤ 2 * δ)]
    simpa only [mul_comm] using hh
  have htotal := relation_count_near_far R Near (by positivity : 0 ≤ 6 / q) hnear hfar
  simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul] at htotal
  have hlow : (T.card : ℝ) * (A.card : ℝ) ^ 3 ≤ K * ∑ t : T, E t := by
    calc
      (T.card : ℝ) * (A.card : ℝ) ^ 3 = ∑ _t : T, (A.card : ℝ) ^ 3 := by simp
      _ ≤ ∑ t : T, K * E t := Finset.sum_le_sum (fun t _ => hrow t)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hmix : (T.card : ℝ) * (A.card : ℝ) ^ 3 ≤
      (6 * K * C * q ^ σ) * ((T.card : ℝ) * (A.card : ℝ) ^ 3) +
        (6 * K / q) * (A.card : ℝ) ^ 4 := by
    apply hlow.trans
    have hh := mul_le_mul_of_nonneg_left htotal hK.le
    convert hh using 1 <;> ring
  have hsave : (6 * K * C * q ^ σ) * ((T.card : ℝ) * (A.card : ℝ) ^ 3) ≤
      ((T.card : ℝ) * (A.card : ℝ) ^ 3) / 2 := by
    have hh := mul_le_mul_of_nonneg_right hbudget
      (by positivity : 0 ≤ (T.card : ℝ) * (A.card : ℝ) ^ 3)
    nlinarith only [hh]
  have hhalf : (T.card : ℝ) * (A.card : ℝ) ^ 3 ≤
      2 * ((6 * K / q) * (A.card : ℝ) ^ 4) := by linarith
  have hm := mul_le_mul_of_nonneg_right hhalf hq.le
  have hid : (2 * ((6 * K / q) * (A.card : ℝ) ^ 4)) * q = 12 * K * (A.card : ℝ) ^ 4 := by
    field_simp
    ring
  rw [hid] at hm
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (A.card : ℝ) ^ 3)).mp
  convert hm using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.small_scalar_card_power, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCountPower.lean:12-63, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- An entropy bound for a separated family of good scalars. Its exponent
loss only depends on a positive lower bound for coordinate nonconcentration. -/
theorem small_scalar_card_power (A R : Finset ℝ) {δ d α β σ C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 0 < d) (hβ : 0 < β)
    (hσ : β ≤ σ) (hdβ : 4 * d / β ≤ 1)
    (hconst : 12 ≤ δ ^ (-d)) (hC : 0 ≤ C) (hCb : C ≤ δ ^ (-d))
    (hA : A.Nonempty) (hAF : RealFiniteFrostman δ C σ A)
    (hAsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hAc : (A.card : ℝ) ≤ δ ^ (-α - d))
    (hRsep : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → δ ≤ dist a b)
    (hgood : ∀ t ∈ R, SmallScalarProjection δ A (δ ^ (-d)) t) :
    (R.card : ℝ) ≤ δ ^ (-α - (3 + 4 / β) * d) := by
  let q := δ ^ (4 * d / β)
  have hq : 0 < q := Real.rpow_pos_of_pos hδ _
  have hδq : δ ≤ q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hdβ
  have hq1 : q ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hpow : q ^ σ ≤ δ ^ (4 * d) := by
    have hexp : 4 * d ≤ (4 * d / β) * σ := by
      have hh := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ 4 * d / β)
      have hid : (4 * d / β) * β = 4 * d := by field_simp
      rwa [hid] at hh
    dsimp [q]
    rw [← Real.rpow_mul hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hexp
  have hbudget : 12 * δ ^ (-d) * C * q ^ σ ≤ 1 := by
    calc
      _ ≤ δ ^ (-d) * δ ^ (-d) * δ ^ (-d) * δ ^ (4 * d) := by gcongr
      _ = δ ^ d := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hd.le
  have hs (t : ℝ) (ht : t ∈ R) : ∃ (m : ℕ) (cc : Fin m → ℝ),
      Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ))) cc ∧
        (m : ℝ) ≤ δ ^ (-d) * (A.card : ℝ) := by
    obtain ⟨m, cc, hc, hm⟩ := hgood t ht
    refine ⟨m, cc, ?_, hm⟩
    rintro x ⟨p, hp, rfl⟩
    exact hc (Finset.add_mem_add (Finset.mem_product.mp hp).1
      (Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hp).2, rfl⟩))
  have hcount := small_projection_scalar_count A R hδ hδq hq1 hC
    (Real.rpow_pos_of_pos hδ _) hA hAF hAsep hRsep hbudget hs
  calc
    (R.card : ℝ) ≤ 12 * δ ^ (-d) * (A.card : ℝ) / q :=
      (le_div_iff₀ hq).mpr (by nlinarith)
    _ ≤ δ ^ (-d) * δ ^ (-d) * δ ^ (-α - d) / q := by gcongr
    _ = _ := by
      dsimp [q]
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
      congr 1
      ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.no_small_scalar_family, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosureIteration.lean:15-158, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Iterating bounded scalar algebra rules out a small-projection family
with positive nonconcentration, regardless of its cardinality relative to A. -/
theorem no_small_scalar_family (ε b β : ℝ) (hε : 0 < ε) (hb : 0 < b)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ ζ δ₀ : ℝ, 0 < ζ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ α : ℝ, 0 < δ → δ ≤ δ₀ → b ≤ σ →
        0 ≤ α → α ≤ 1 - ε →
        ∀ A S : Finset ℝ, A.Nonempty → S.Nonempty →
          RealFiniteFrostman δ (δ ^ (-ζ)) σ A →
          RealFiniteFrostman δ (δ ^ (-ζ)) β S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (A.card : ℝ) ≤ δ ^ (-α - ζ) →
          (∀ s ∈ S, δ ^ ζ ≤ s ∧ s ≤ 1) →
          SmallScalarProjection δ A (δ ^ (-ζ)) 1 →
          (∀ s ∈ S, SmallScalarProjection δ A (δ ^ (-ζ)) s) → False := by
  classical
  obtain ⟨η, g, r₀, hη, hg, hr₀, hr₀1, hgrow⟩ := scalar_enlargement_grows ε β hε hβ hβ1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / g)
  have hNg : 2 < (N : ℝ) * g := (div_lt_iff₀ hg).mp hN
  let D : ℝ := 100 ^ N
  let E : ℝ := 3 + 4 / b
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hE : 0 < E := by dsimp [E]; positivity
  let ζ := min (g / 2) (min (η / (2 * E * D)) (b / (8 * D)))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζg : ζ ≤ g := (min_le_left _ _).trans (by linarith)
  have hζη : ζ ≤ η / (2 * E * D) := (min_le_right _ _).trans (min_le_left _ _)
  have hζb : ζ ≤ b / (8 * D) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨rC, hrC, hrC1, hcut⟩ := exists_power_bound 1000 hζ
  refine ⟨ζ, min r₀ (min rC (1 / 4)), hζ, by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ σ α hδ hδs hσ hα0 hα A S hA hS hAF hSF hAsep hAc hSb hbase hgood
  have hδr : δ ≤ r₀ := hδs.trans (min_le_left _ _)
  have hδC : δ ≤ rC := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδq : δ ≤ 1 / 4 := hδs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 := by linarith
  have hconst : 1000 ≤ δ ^ (-ζ) := hcut δ hδ hδC
  let d (n : ℕ) : ℝ := 100 ^ n * ζ
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdζ (n : ℕ) : ζ ≤ d n := by
    have hh : (1 : ℝ) ≤ 100 ^ n := one_le_pow₀ (by norm_num)
    dsimp [d]
    nlinarith
  have hdD (n : ℕ) (hn : n ≤ N) : d n ≤ D * ζ := by
    dsimp [d, D]
    gcongr
    norm_num
  have hdη (n : ℕ) (hn : n ≤ N) : E * d n ≤ η := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * E * D)).mp hζη
    have hh' := mul_le_mul_of_nonneg_left (hdD n hn) hE.le
    nlinarith
  have hdb (n : ℕ) (hn : n ≤ N) : 4 * d n / b ≤ 1 := by
    apply (div_le_one hb).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * D)).mp hζb
    have hh' := hdD n hn
    nlinarith
  have hweaken (n : ℕ) : δ ^ (-ζ) ≤ δ ^ (-(d n)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [hdζ n])
  have hbase' (n : ℕ) : SmallScalarProjection δ A (δ ^ (-(d n))) 1 :=
    hbase.weaken (hweaken n)
  have hgood' (n : ℕ) (s : ℝ) (hs : s ∈ S) : SmallScalarProjection δ A (δ ^ (-(d n))) s :=
    (hgood s hs).weaken (hweaken n)
  have hSFg : RealFiniteFrostman δ (δ ^ (-g)) β S := hSF.weaken hδ
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hbuild : ∀ n : ℕ, n ≤ N → ∃ R : Finset ℝ, R.Nonempty ∧
      (∀ t ∈ R, δ ^ (d n) ≤ t ∧ t ≤ 1) ∧
      (∀ t ∈ R, ∀ u ∈ R, t ≠ u → δ ≤ dist t u) ∧
      (∀ t ∈ R, SmallScalarProjection δ A (δ ^ (-(d n))) t) ∧
      δ ^ (-((n : ℝ) * g)) ≤ (R.card : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨{1}, by simp, ?_, ?_, ?_, ?_⟩
      · intro t ht
        have ht1 : t = 1 := Finset.mem_singleton.mp ht
        subst t
        exact ⟨Real.rpow_le_one hδ.le hδ1 (hd 0).le, le_rfl⟩
      · simp
      · intro t ht
        have ht1 : t = 1 := Finset.mem_singleton.mp ht
        subst t
        exact hbase' 0
      · simp
    | succ n ih =>
      intro hn
      have hnN : n ≤ N := by omega
      obtain ⟨R, hR, hRb, hRsep, hgoodR, hRc⟩ := ih hnN
      have hdp := hd n
      have hconstn : 1000 ≤ δ ^ (-(d n)) := hconst.trans (hweaken n)
      have hRcard : (R.card : ℝ) ≤ δ ^ (-α - η) := by
        have hAc' : (A.card : ℝ) ≤ δ ^ (-α - d n) := hAc.trans
          (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [hdζ n]))
        have hh := small_scalar_card_power A R hδ hδ1 hdp hb hσ (hdb n hnN)
          (by linarith) (Real.rpow_nonneg hδ.le _) (hweaken n) hA hAF hAsep hAc' hRsep hgoodR
        exact hh.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by
          have := hdη n hnN
          dsimp [E] at this
          linarith))
      have hSbn (s : ℝ) (hs : s ∈ S) : δ ^ (d n) ≤ s ∧ s ≤ 1 :=
        ⟨(Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (hdζ n)).trans (hSb s hs).1, (hSb s hs).2⟩
      obtain ⟨U, hU, hUb, hUsep, hgoodU, hsum, hprod⟩ := scalar_closure_net A R S hδ
        (Real.rpow_pos_of_pos hδ _) (Real.rpow_le_one hδ.le hδ1 hdp.le)
        (by linarith) hA hR hAsep hRb hSbn (hbase' n) hgoodR (hgood' n)
      have hUcard := hgrow δ α hδ hδr hα0 hα R S U hR hS
        (fun t ht => ⟨(Real.rpow_nonneg hδ.le _).trans (hRb t ht).1, (hRb t ht).2⟩)
        hRsep hRcard hSFg hsum hprod
      have hdsucc : d (n + 1) = 100 * d n := by dsimp [d]; rw [pow_succ]; ring
      refine ⟨U, hU, ?_, hUsep, ?_, ?_⟩
      · intro u hu
        refine ⟨?_, (hUb u hu).2⟩
        apply le_trans _ (hUb u hu).1
        rw [hdsucc, ← Real.rpow_mul_natCast hδ.le]
        apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
        norm_num
        linarith
      · intro u hu
        apply (hgoodU u hu).weaken
        rw [hdsucc]
        exact scalar_closure_rpow_bound hδ hδ1 hdp hconstn
      · calc
          δ ^ (-(((n + 1 : ℕ) : ℝ) * g)) = δ ^ (-g) * δ ^ (-((n : ℝ) * g)) := by
            rw [← Real.rpow_add hδ]
            congr 1
            push_cast
            ring
          _ ≤ δ ^ (-g) * (R.card : ℝ) := mul_le_mul_of_nonneg_left hRc (Real.rpow_nonneg hδ.le _)
          _ ≤ _ := hUcard
  obtain ⟨R, hR, hRb, hRsep, hgoodR, hRcard⟩ := hbuild N le_rfl
  have hpack := real_separated_ball_card hδ (by norm_num : (0 : ℝ) ≤ 1 / 2) R hRsep
    (c := 1 / 2) (fun t ht => by
      rw [Real.dist_eq]
      apply abs_le.mpr
      constructor <;> linarith [(hRb t ht).2, (Real.rpow_pos_of_pos hδ (d N)).trans_le (hRb t ht).1])
  have hcard2 : δ ^ (-2 : ℝ) ≤ (R.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)).trans hRcard
  have hmul := mul_le_mul_of_nonneg_right hcard2 (sq_nonneg δ)
  have hid : δ ^ (-2 : ℝ) * δ ^ 2 = 1 := by
    rw [Real.rpow_neg hδ.le, Real.rpow_two]
    exact inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')
  rw [hid] at hmul
  have hupper := mul_le_mul_of_nonneg_right hpack hδ.le
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.arbitrary_scalar_expansion, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ArbitraryScalarExpansion.lean:15-110, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- A nonconcentrated scalar family expands a separated coordinate set of
entropy below one. No comparison between their cardinalities is required. -/
theorem arbitrary_scalar_expansion (ε b β : ℝ)
    (hε : 0 < ε) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → b ≤ σ → β ≤ τ →
        0 ≤ α → α ≤ 1 - ε → 1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A S : Finset ℝ, A.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C σ A → RealFiniteFrostman δ C τ S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (A.card : ℝ) ≤ δ ^ (-α - η) →
          ∃ t ∈ S, CoverLower δ
            ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ)))
            (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  let β' := min β 1
  have hβ' : 0 < β' := lt_min hβ (by norm_num)
  have hβ'1 : β' ≤ 1 := min_le_right _ _
  have hβ'β : β' ≤ β := min_le_left _ _
  obtain ⟨ζ, r₀, hζ, hr₀, hr₀1, hno⟩ := no_small_scalar_family ε b β' hε hb hβ' hβ'1
  let k := min ζ 1
  have hk : 0 < k := lt_min hζ (by norm_num)
  have hkζ : k ≤ ζ := min_le_left _ _
  have hk1 : k ≤ 1 := min_le_right _ _
  let η := k * β' / 100
  have hη : 0 < η := by dsimp [η]; positivity
  have hηk : 100 * η ≤ k := by dsimp [η]; nlinarith
  have hηζ : η ≤ ζ := by linarith
  have hηβ : 2 * η ≤ k / 4 * β' := by dsimp [η]; nlinarith
  obtain ⟨d, hd, hd1, hcut⟩ := exists_power_bound 144 hη
  refine ⟨η, min r₀ d, hη, lt_min hr₀ hd, (min_le_left _ _).trans hr₀1, ?_⟩
  intro δ σ τ α C hδ hδs hσ hτ hα0 hα hC hCb A S hA hS hSb hAF hSF hAsep hAc
  have hδr : δ ≤ r₀ := hδs.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδr.trans hr₀1
  have hconst : 144 ≤ δ ^ (-η) := hcut δ hδ (hδs.trans (min_le_right _ _))
  have hSF' : RealFiniteFrostman δ C β' S := hSF.lower_exponent hδ hC hβ'.le (hβ'β.trans hτ)
  have hδc : δ ≤ δ ^ (k / 4) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : k / 4 ≤ 1)
  have htrim : C * (δ ^ (k / 4)) ^ β' ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hδ.le η)
    have hid : δ ^ (-η) * δ ^ η = 1 := by rw [← Real.rpow_add hδ]; simp
    rw [hid] at hh
    calc
      C * (δ ^ (k / 4)) ^ β' ≤ δ ^ (-η) * (δ ^ (k / 4)) ^ β' := by gcongr
      _ = δ ^ (k / 4 * β' - η) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ 1 / 2 := by nlinarith [Real.rpow_pos_of_pos hδ η]
  obtain ⟨B, hBS, hB, hBlow, hBcard, hBF⟩ := hSF'.trim_zero hδ (by linarith) hδc hS
    (fun s hs => (hSb s hs).1) htrim
  have hCbζ : C ≤ δ ^ (-ζ) := hCb.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have h2Cbζ : 2 * C ≤ δ ^ (-ζ) := by
    calc
      2 * C ≤ δ ^ (-η) * δ ^ (-η) := by gcongr; linarith
      _ = δ ^ (-(2 * η)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hAFζ : RealFiniteFrostman δ (δ ^ (-ζ)) σ A := hAF.weaken hδ hCbζ
  have hBFζ : RealFiniteFrostman δ (δ ^ (-ζ)) β' B := hBF.weaken hδ h2Cbζ
  have hAcζ : (A.card : ℝ) ≤ δ ^ (-α - ζ) := hAc.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  by_contra hfail
  have hsmall (s : ℝ) (hs : s ∈ S) : SmallScalarProjection δ A (δ ^ (-η)) s := by
    have hh : ¬ CoverLower δ
        ((fun p : ℝ × ℝ => p.1 + s * p.2) '' (↑(A ×ˢ A) : Set (ℝ × ℝ)))
        (δ ^ (-η) * (A.card : ℝ)) := fun h => hfail ⟨s, hs, h⟩
    unfold CoverLower at hh
    push_neg at hh
    obtain ⟨m, cc, hc, hm⟩ := hh
    refine ⟨m, cc, ?_, hm.le⟩
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hc ⟨(a, v), Finset.mem_product.mpr ⟨ha, hv⟩, rfl⟩
  obtain ⟨u, hu⟩ := hB
  have hu0 : 0 < u := (Real.rpow_pos_of_pos hδ _).trans_le (hBlow u hu)
  have hbase := (hsmall u (hBS hu)).self_sum hδ hu0 (hSb u (hBS hu)).2
    (Real.rpow_nonneg hδ.le _) hA hAsep
  have hbaseζ : SmallScalarProjection δ A (δ ^ (-ζ)) 1 := by
    apply hbase.weaken
    calc
      144 * (δ ^ (-η)) ^ 2 / u ≤ δ ^ (-η) * (δ ^ (-η)) ^ 2 / δ ^ (k / 4) := by gcongr <;> linarith [hBlow u hu]
      _ = δ ^ (-(3 * η + k / 4)) := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_sub hδ]
        congr 1
        norm_num
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  exact hno δ σ α hδ hδr hσ hα0 hα A B hA ⟨u, hu⟩ hAFζ hBFζ hAsep hAcζ
    (fun s hs => ⟨(Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : k / 4 ≤ ζ)).trans
      (hBlow s hs), (hSb s (hBS hs)).2⟩)
    hbaseζ (fun s hs => (hsmall s (hBS hs)).weaken
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)))

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_scalar_power_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularNumerics.lean:30-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem rectangular_scalar_power_budget {δ κ a N M : ℝ} (hδ : 0 < δ)
    (ha : δ ^ (100 * κ) ≤ a) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hNM : N ≤ δ ^ (-2 * κ) * M) (hconst : 108 ≤ δ ^ (-κ)) :
    (108 * (δ ^ (-κ)) ^ 2 / a) * N ≤ δ ^ (-105 * κ) * M := by
  have hap : 0 < a := (Real.rpow_pos_of_pos hδ _).trans_le ha
  calc
    (108 * (δ ^ (-κ)) ^ 2 / a) * N ≤
        (δ ^ (-κ) * (δ ^ (-κ)) ^ 2 / δ ^ (100 * κ)) * (δ ^ (-2 * κ) * M) := by gcongr
    _ = δ ^ (-105 * κ) * M := by
      rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ, ← Real.rpow_sub hδ,
        ← mul_assoc, ← Real.rpow_add hδ]
      congr 1
      congr 1
      norm_num
      ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_scalar_transfer, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularScalarTransfer.lean:56-88, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Two small rectangular projections yield a small square projection
at the ratio of their scalars. -/
theorem rectangular_scalar_transfer (A B : Finset ℝ) {δ a t K : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 0 ≤ K) (hA : A.Nonempty)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hfirst : RealCoverBound δ (A + realScalarImage a B) (K * (A.card : ℝ)))
    (hsecond : RealCoverBound δ (A + realScalarImage t B) (K * (A.card : ℝ))) :
    RealCoverBound δ (B + realScalarImage (t / a) B) ((108 * K ^ 2 / a) * (A.card : ℝ)) := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := hfirst
  obtain ⟨n, ct, hct, hn⟩ := hsecond
  have hca' : Covers δ (↑(realScalarImage a B + A) : Set ℝ) ca := by
    simpa only [add_comm] using hca
  obtain ⟨k, cc, hc, hk⟩ := real_ruzsa_sum hδ (realScalarImage a B) A (realScalarImage t B)
    ca ct hca' hct
  have hAc : (A.image (realGridIndex δ)).card = A.card :=
    Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)
  rw [hAc] at hk
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hprod : (m : ℝ) * (n : ℝ) ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
    mul_le_mul hm hn (Nat.cast_nonneg _) (by positivity)
  have hk' : (k : ℝ) ≤ 36 * K ^ 2 * (A.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hAp).mp
    nlinarith
  have hcover : RealCoverBound δ (realScalarImage a B + realScalarImage t B)
      (36 * K ^ 2 * (A.card : ℝ)) := ⟨k, cc, hc, hk'⟩
  have haInv : 1 ≤ 1 / a := (le_div_iff₀ ha).mpr (by simpa using ha1)
  have hh := hcover.scale hδ haInv (show |1 / a| ≤ 1 / a by rw [abs_of_pos (by positivity)])
  change RealCoverBound δ (realScalarImage (1 / a) (realScalarImage a B + realScalarImage t B)) _ at hh
  rw [realScalarImage_add, realScalarImage_mul, realScalarImage_mul,
    show 1 / a * a = 1 by field_simp, realScalarImage_one,
    show 1 / a * t = t / a by ring] at hh
  convert hh using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_scalar_cutoff_budget, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakScalarCutoff.lean:11-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- An arbitrarily small positive Frostman exponent still permits a power
cutoff when the input error is chosen sufficiently small. -/
theorem weak_scalar_cutoff_budget {δ κ η τ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10000) (hbudget : 2 * η ≤ 100 * κ * τ)
    (hC : C ≤ δ ^ (-η)) (hconst : 2 ≤ δ ^ (-η)) :
    δ ≤ δ ^ (100 * κ) ∧ δ ^ (100 * κ) ≤ 1 ∧
      C * (δ ^ (100 * κ)) ^ τ ≤ 1 / 2 := by
  refine ⟨?_, Real.rpow_le_one hδ.le hδ1 (by positivity), ?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  · have hh := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hδ.le η)
    have hid : δ ^ (-η) * δ ^ η = 1 := by rw [← Real.rpow_add hδ]; simp
    rw [hid] at hh
    calc
      C * (δ ^ (100 * κ)) ^ τ ≤ δ ^ (-η) * (δ ^ (100 * κ)) ^ τ := by gcongr
      _ = δ ^ (100 * κ * τ - η) := by
        rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        congr 1
        ring
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      _ ≤ 1 / 2 := by linarith

end Submission.Obl.br3_bourgain_subset_projection.SP

