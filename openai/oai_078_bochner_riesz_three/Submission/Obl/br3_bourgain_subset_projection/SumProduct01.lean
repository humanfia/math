import Submission.Obl.br3_bourgain_subset_projection.SumProduct00

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scaled_grid_card_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScaledGridCount.lean:50-60, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Grid entropy loses at most the contraction factor, up to four. -/
theorem scaled_grid_card_lower {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1)
    (A : Finset ℝ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    u * (A.card : ℝ) ≤ 4 * (((A.image (fun a => u * a)).image (realGridIndex δ)).card : ℝ) := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := cover_of_grid_nsmul_sub_nsmul hδ (A.image (fun a => u * a)) 1 0
  simp only [one_nsmul, zero_nsmul, sub_zero] at hc hm
  norm_num only at hc
  have hh := scaled_separated_cover_lower hδ hu hu1 A hsep cc (by
    simpa only [Finset.coe_image, one_mul] using hc)
  simpa only [hm] using hh

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.ruzsa_sum_scaled, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CoverRuzsaBounds.lean:39-52, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.ruzsa_sum_scaled {δ t M N : ℝ} {A B C : Finset ℝ}
    (hAB : RealCoverBound δ (A + realScalarImage t B) M)
    (hBC : RealCoverBound δ (realScalarImage t B + C) N)
    (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1) (hB : B.Nonempty)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y) :
    RealCoverBound δ (A + C) (144 * M * N / (t * (B.card : ℝ))) := by
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hgrid : t * (B.card : ℝ) / 4 ≤
      (((realScalarImage t B).image (realGridIndex δ)).card : ℝ) := by
    have hh := scaled_grid_card_lower hδ ht ht1 B hsep
    dsimp only [realScalarImage]
    linarith
  have hh := hAB.ruzsa_sum_grid hBC hδ (by positivity : 0 < t * (B.card : ℝ) / 4) hgrid
  convert hh using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.ruzsa_sum_separated, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CoverRuzsaBounds.lean:31-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.ruzsa_sum_separated {δ M N : ℝ} {A B C : Finset ℝ}
    (hAB : RealCoverBound δ (A + B) M) (hBC : RealCoverBound δ (B + C) N)
    (hδ : 0 < δ) (hB : B.Nonempty)
    (hsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y) :
    RealCoverBound δ (A + C) (36 * M * N / (B.card : ℝ)) := by
  apply hAB.ruzsa_sum_grid hBC hδ (by exact_mod_cast Finset.card_pos.mpr hB)
  rw [Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.mono_radius, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/Basic.lean:28-32, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric
open scoped NNReal ENNReal
section Cover
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {r s N M : ℝ} {S T : Set X} {U : Set Y}

theorem Covers.mono_radius {m : ℕ} {c : Fin m → X} (h : Covers r S c)
    (hrs : r ≤ s) : Covers s S c := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  exact Set.mem_iUnion.mpr ⟨i, hi.trans hrs⟩

end Cover
end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.real_scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:46-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem Covers.real_scale {δ u : ℝ} {A : Set ℝ} {m : ℕ} {cc : Fin m → ℝ}
    (hc : Covers δ A cc) :
    Covers (|u| * δ) ((fun x : ℝ => u * x) '' A) (fun i => u * cc i) := by
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc ha)
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change dist (u * a) (u * cc i) ≤ |u| * δ
  simpa only [Real.dist_eq, ← mul_sub, abs_mul] using
    mul_le_mul_of_nonneg_left hi (abs_nonneg u)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.scale_contract, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:56-64, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.scale_contract {δ M u : ℝ} {A : Finset ℝ}
    (hδ : 0 ≤ δ) (hu : |u| ≤ 1) (h : RealCoverBound δ A M) :
    RealCoverBound δ (A.image (fun x => u * x)) M := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := h
  refine ⟨m, fun i => u * cc i, ?_, hm⟩
  have hs := Covers.real_scale (u := u) hc
  have hr : |u| * δ ≤ δ := by nlinarith
  simpa only [Finset.coe_image] using hs.mono_radius hr

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage_add, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:18-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem realScalarImage_add (u : ℝ) (A B : Finset ℝ) :
    realScalarImage u (A + B) = realScalarImage u A + realScalarImage u B := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
    exact Finset.mem_add.mpr ⟨u * a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      u * b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, (mul_add _ _ _).symm⟩
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨a + b, Finset.add_mem_add ha hb, mul_add _ _ _⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.overlapping_rectangle_projection, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/OverlappingRectangles.lean:14-51, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Large overlaps transfer small projection covers to a fixed rectangle
whose two self-sum sets have small covers. -/
theorem overlapping_rectangle_projection (A B X Y : Finset ℝ) {δ t K L M : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hU : (A ∩ X).Nonempty) (hV : (B ∩ Y).Nonempty)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hAA : RealCoverBound δ (A + A) K) (hBB : RealCoverBound δ (B + B) L)
    (hXY : RealCoverBound δ (X + realScalarImage t Y) M) :
    RealCoverBound δ (A + realScalarImage t B)
      (5184 * K * L * M / (t * ((A ∩ X).card : ℝ) * ((B ∩ Y).card : ℝ))) := by
  classical
  let U := A ∩ X
  let V := B ∩ Y
  have hUV : RealCoverBound δ (U + realScalarImage t V) M := hXY.mono (by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.add_mem_add (Finset.mem_inter.mp hx).2
      (Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).2, rfl⟩)) le_rfl
  have hBB' : RealCoverBound δ (realScalarImage t B + realScalarImage t B) L := by
    have hh := hBB.scale_contract hδ.le (show |t| ≤ 1 by rwa [abs_of_pos ht])
    change RealCoverBound δ (realScalarImage t (B + B)) L at hh
    rwa [realScalarImage_add] at hh
  have hVB : RealCoverBound δ (realScalarImage t V + realScalarImage t B) L := hBB'.mono (by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.add_mem_add (Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1, rfl⟩) hy) le_rfl
  have hUB := hUV.ruzsa_sum_scaled hVB hδ ht ht1 hV
    (fun x hx y hy hne => hBsep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne)
  have hAU : RealCoverBound δ (A + U) K := hAA.mono (by
    intro z hz
    obtain ⟨a, ha, u, hu, rfl⟩ := Finset.mem_add.mp hz
    exact Finset.add_mem_add ha (Finset.mem_inter.mp hu).1) le_rfl
  have hh := hAU.ruzsa_sum_separated hUB hδ hU
    (fun x hx y hy hne => hAsep x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hne)
  convert hh using 1 <;> dsimp only [U, V] <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finite_family_intersection_energy, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/FiniteFamilyEnergy.lean:14-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- The intersection energy of a finite family is bounded below by
Cauchy-Schwarz on the union supporting it. -/
theorem finite_family_intersection_energy {I X : Type*} [Fintype I] [DecidableEq X]
    (F : I → Finset X) (S : Finset X) (hsub : ∀ i, F i ⊆ S) :
    (∑ i, ((F i).card : ℝ)) ^ 2 ≤ (S.card : ℝ) *
      (∑ i, ∑ j, ((F i ∩ F j).card : ℝ)) := by
  classical
  have hfilter (i : I) : S.filter (fun z => z ∈ F i) = F i := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hz => ⟨hsub i hz, hz⟩⟩
  have hfilterPair (i j : I) : S.filter (fun z => z ∈ F i ∧ z ∈ F j) = F i ∩ F j := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun hz => hz.2, fun hz => ⟨hsub i hz.1, hz⟩⟩
  have hrow (i : I) : ((F i).card : ℝ) = ∑ z ∈ S, if z ∈ F i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hfilter]
  have hpair (i j : I) : ((F i ∩ F j).card : ℝ) =
      ∑ z ∈ S, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hfilterPair]
  have hsum : (∑ i, ((F i).card : ℝ)) = ∑ z ∈ S, ∑ i : I, if z ∈ F i then (1 : ℝ) else 0 := by
    simp_rw [hrow]
    exact Finset.sum_comm
  have hsquare (z : X) : (∑ i : I, if z ∈ F i then (1 : ℝ) else 0) ^ 2 =
      ∑ i : I, ∑ j : I, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hzi : z ∈ F i <;> by_cases hzj : z ∈ F j <;> simp [hzi, hzj]
  have henergy : (∑ i, ∑ j, ((F i ∩ F j).card : ℝ)) =
      ∑ z ∈ S, (∑ i : I, if z ∈ F i then (1 : ℝ) else 0) ^ 2 := by
    simp_rw [hpair]
    calc
      _ = ∑ i : I, ∑ z ∈ S, ∑ j : I, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ z ∈ S, ∑ i : I, ∑ j : I, if z ∈ F i ∧ z ∈ F j then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun z _ => (hsquare z).symm)
  rw [hsum, henergy]
  exact sq_sum_le_card_mul_sum_sq

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.finite_many_large_values, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/FiniteValueSelection.lean:13-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A bounded nonnegative function with large sum has many values at
least half its average lower bound. -/
theorem finite_many_large_values {X : Type*} (S : Finset X) (f : X → ℝ)
    {M d : ℝ} (hM : 0 < M) (hd : 0 ≤ d)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ M)
    (hsum : d * M * (S.card : ℝ) ≤ ∑ x ∈ S, f x) :
    ∃ T : Finset X, T ⊆ S ∧ (d / 2) * (S.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, (d / 2) * M ≤ f x := by
  classical
  let T := S.filter (fun x => (d / 2) * M ≤ f x)
  have hT : T ⊆ S := Finset.filter_subset _ _
  have hterm (x : X) (hx : x ∈ S) : f x ≤ (if x ∈ T then M else 0) + (d / 2) * M := by
    by_cases hxt : x ∈ T
    · rw [if_pos hxt]
      exact (hf x hx).2.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hxt, zero_add]
      exact le_of_lt (lt_of_not_ge (fun hh => hxt (Finset.mem_filter.mpr ⟨hx, hh⟩)))
  have hupper : (∑ x ∈ S, f x) ≤ (T.card : ℝ) * M + (S.card : ℝ) * ((d / 2) * M) := by
    have hh := Finset.sum_le_sum (fun x hx => hterm x hx)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hh
    have heq : S.filter (fun x => x ∈ T) = T := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hT)
    simpa only [heq, Finset.sum_const, nsmul_eq_mul] using hh
  refine ⟨T, hT, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  apply (mul_le_mul_iff_left₀ hM).mp
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.popular_family_intersections, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PopularFamilyIntersections.lean:15-55, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped BigOperators

/-- A family of large subsets has an anchor with large intersections
with a positive proportion of the whole family. -/
theorem popular_family_intersections {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    (F : I → Finset X) (S : Finset X) {q : ℝ} (hq : 0 < q) (hS : S.Nonempty)
    (hsub : ∀ i, F i ⊆ S) (hsize : ∀ i, q * (S.card : ℝ) ≤ ((F i).card : ℝ)) :
    ∃ (a : I) (T : Finset I), T.Nonempty ∧
      (q ^ 2 / 2) * (Fintype.card I : ℝ) ≤ (T.card : ℝ) ∧
      ∀ i ∈ T, (q ^ 2 / 2) * (S.card : ℝ) ≤ ((F a ∩ F i).card : ℝ) := by
  classical
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hM : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  let f (i : I) : ℝ := ∑ j : I, ((F i ∩ F j).card : ℝ)
  obtain ⟨a, ha, hmax⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have hsum : q * (S.card : ℝ) * (Fintype.card I : ℝ) ≤ ∑ i, ((F i).card : ℝ) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hsize i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    convert hh using 1 <;> ring
  have henergy := finite_family_intersection_energy F S hsub
  have hupper : (∑ i : I, ∑ j : I, ((F i ∩ F j).card : ℝ)) ≤
      (Fintype.card I : ℝ) * f a := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i hi => hmax i hi)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, f] using hh
  have hrow : q ^ 2 * (S.card : ℝ) * (Fintype.card I : ℝ) ≤ f a := by
    have hh := (pow_le_pow_left₀ (by positivity : 0 ≤ q * (S.card : ℝ) * (Fintype.card I : ℝ)) hsum 2).trans
      (henergy.trans (mul_le_mul_of_nonneg_left hupper hN.le))
    apply (mul_le_mul_iff_right₀ (mul_pos hN hM)).mp
    convert hh using 1 <;> ring
  let g (i : I) : ℝ := (F a ∩ F i).card
  have hg (i : I) : 0 ≤ g i ∧ g i ≤ (S.card : ℝ) := by
    constructor
    · exact Nat.cast_nonneg _
    · dsimp only [g]
      exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left).trans (hsub a))
  obtain ⟨T, hTsub, hTsize, hTlarge⟩ := finite_many_large_values (Finset.univ : Finset I) g hN
    (sq_nonneg q) (fun i _ => hg i) (by simpa only [Finset.card_univ, f, g] using hrow)
  simp only [Finset.card_univ] at hTsize
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have hh : (0 : ℝ) < T.card := (mul_pos (by positivity : 0 < q ^ 2 / 2) hM).trans_le hTsize
    exact_mod_cast hh
  exact ⟨a, T, hT, hTsize, hTlarge⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.popular_rectangles, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PopularRectangles.lean:12-61, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- Rectangles of positive density have an anchor with large overlaps in
both coordinates for a positive proportion of their indices. -/
theorem popular_rectangles {I α β : Type*} [Fintype I] [Nonempty I]
    [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (X : I → Finset α) (Y : I → Finset β)
    {e : ℝ} (he : 0 < e) (hA : A.Nonempty) (hB : B.Nonempty)
    (hXA : ∀ i, X i ⊆ A) (hYB : ∀ i, Y i ⊆ B)
    (hX : ∀ i, e * (A.card : ℝ) ≤ ((X i).card : ℝ))
    (hY : ∀ i, e * (B.card : ℝ) ≤ ((Y i).card : ℝ)) :
    ∃ (a : I) (T : Finset I), T.Nonempty ∧
      (e ^ 4 / 2) * (Fintype.card I : ℝ) ≤ (T.card : ℝ) ∧
      ∀ i ∈ T,
        (e ^ 4 / 2) * (A.card : ℝ) ≤ ((X a ∩ X i).card : ℝ) ∧
        (e ^ 4 / 2) * (B.card : ℝ) ≤ ((Y a ∩ Y i).card : ℝ) := by
  classical
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  let F (i : I) := X i ×ˢ Y i
  have hsub (i : I) : F i ⊆ A ×ˢ B := by
    intro p hp
    exact Finset.mem_product.mpr ⟨hXA i (Finset.mem_product.mp hp).1,
      hYB i (Finset.mem_product.mp hp).2⟩
  have hsize (i : I) : e ^ 2 * ((A ×ˢ B).card : ℝ) ≤ ((F i).card : ℝ) := by
    simp only [F, Finset.card_product, Nat.cast_mul]
    have hh := mul_le_mul (hX i) (hY i) (by positivity) (Nat.cast_nonneg _)
    convert hh using 1 <;> ring
  obtain ⟨a, T, hT, hTsize, hTlarge⟩ := popular_family_intersections F (A ×ˢ B)
    (by positivity : 0 < e ^ 2) (hA.product hB) hsub hsize
  have heid : (e ^ 2) ^ 2 / 2 = e ^ 4 / 2 := by ring
  rw [heid] at hTsize hTlarge
  refine ⟨a, T, hT, hTsize, ?_⟩
  intro i hi
  have hident : F a ∩ F i = (X a ∩ X i) ×ˢ (Y a ∩ Y i) := by
    ext p
    simp only [F, Finset.mem_inter, Finset.mem_product]
    tauto
  have hp := hTlarge i hi
  rw [hident, Finset.card_product, Finset.card_product] at hp
  push_cast at hp
  have hU : (((X a ∩ X i).card : ℕ) : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left).trans (hXA a))
  have hV : (((Y a ∩ Y i).card : ℕ) : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card ((Finset.inter_subset_left).trans (hYB a))
  constructor
  · apply (mul_le_mul_iff_left₀ hBp).mp
    have hh := hp.trans (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _))
    convert hh using 1 <;> ring
  · apply (mul_le_mul_iff_left₀ hAp).mp
    have hh := hp.trans (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _))
    convert hh using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_card_ratio, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularNumerics.lean:23-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem rectangular_card_ratio {δ κ σ N M : ℝ} (hδ : 0 < δ)
    (hN : N ≤ δ ^ (-σ - κ)) (hM : δ ^ (κ - σ) ≤ M) : N ≤ δ ^ (-2 * κ) * M := by
  calc
    N ≤ δ ^ (-σ - κ) := hN
    _ = δ ^ (-2 * κ) * δ ^ (κ - σ) := by rw [← Real.rpow_add hδ]; congr 1; ring
    _ ≤ δ ^ (-2 * κ) * M := mul_le_mul_of_nonneg_left hM (by positivity)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_projection_image, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularScalarTransfer.lean:12-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem rectangular_projection_image (A B : Finset ℝ) (t : ℝ) :
    ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(A ×ˢ B) : Set (ℝ × ℝ))) =
      (↑(A + realScalarImage t B) : Set ℝ) := by
  classical
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact Finset.add_mem_add (Finset.mem_product.mp hp).1
      (Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hp).2, rfl⟩)
  · intro hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.refine, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:47-55, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric

theorem Covers.refine {X : Type*} [PseudoMetricSpace X] {r R : ℝ} {S : Set X}
    {m n : ℕ} {c : Fin m → X} (h : Covers R S c)
    (d : Fin m → Fin n → X) (hd : ∀ i, Covers r (Metric.closedBall (c i) R) (d i)) :
    Covers r S (fun j : Fin (m * n) =>
      d (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hd i hi)
  exact Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simpa using hj⟩

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.real_closedBall_mul_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:7-34, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric

/-- An interval of radius `(n+1)r` is covered by `n+1` closed intervals of radius `r`. -/
theorem real_closedBall_mul_cover (r : ℝ) (n : ℕ) :
    ∃ c : Fin (n + 1) → ℝ,
      Covers r (Metric.closedBall 0 (((n + 1 : ℕ) : ℝ) * r)) c := by
  induction n with
  | zero =>
      refine ⟨fun _ => 0, ?_⟩
      intro x hx
      exact Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩
  | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      let d : Fin (n + 1 + 1) → ℝ := Fin.snoc (fun i => c i - r) (((n + 1 : ℕ) : ℝ) * r)
      refine ⟨d, ?_⟩
      intro x hx
      have hx' : -(((n + 2 : ℕ) : ℝ) * r) ≤ x ∧ x ≤ ((n + 2 : ℕ) : ℝ) * r := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] using hx
      by_cases hleft : x ≤ (n : ℝ) * r
      · have hxr : x + r ∈ Metric.closedBall 0 (((n + 1 : ℕ) : ℝ) * r) := by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, Nat.cast_add,
            Nat.cast_one, Nat.cast_ofNat] at hx' ⊢
          constructor <;> nlinarith
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc hxr)
        refine Set.mem_iUnion.mpr ⟨i.castSucc, ?_⟩
        simpa [d, Metric.mem_closedBall, Real.dist_eq, sub_sub_eq_add_sub] using hi
      · refine Set.mem_iUnion.mpr ⟨Fin.last (n + 1), ?_⟩
        simp only [d, Fin.snoc_last, Metric.mem_closedBall, Real.dist_eq, abs_le,
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hx' ⊢
        constructor <;> nlinarith

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.real_closedBall_radius_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RadiusTransfer.lean:7-29, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric

theorem real_closedBall_radius_cover {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ n : ℕ, (n : ℝ) ≤ 3 * (R / r) ∧
      ∀ c : ℝ, ∃ d : Fin n → ℝ, Covers r (Metric.closedBall c R) d := by
  let n := Nat.ceil (R / r)
  have hR : 0 < R := hr.trans_le hrR
  have hratio : 1 ≤ R / r := (le_div_iff₀ hr).mpr (by simpa using hrR)
  have hn : R / r ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) < R / r + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n + 1, ?_, ?_⟩
  · push_cast
    linarith
  · intro c
    obtain ⟨u, hu⟩ := real_closedBall_mul_cover r n
    refine ⟨fun i => c + u i, ?_⟩
    intro x hx
    have hx' : x - c ∈ Metric.closedBall 0 (((n + 1 : ℕ) : ℝ) * r) := by
      have hxR : |x - c| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
      have hR' : R ≤ (n : ℝ) * r := (div_le_iff₀ hr).mp hn
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, Nat.cast_add, Nat.cast_one]
      nlinarith
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu hx')
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    simpa [Metric.mem_closedBall, Real.dist_eq, sub_sub, add_comm] using hi

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.refine_radius, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RadiusTransfer.lean:31-37, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric

theorem Covers.refine_radius {r R : ℝ} {S : Set ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {m : ℕ} {c : Fin m → ℝ} (h : Covers R S c) :
    ∃ (n : ℕ) (d : Fin n → ℝ), Covers r S d ∧ (n : ℝ) ≤ (m : ℝ) * (3 * (R / r)) := by
  obtain ⟨k, hk, hcover⟩ := real_closedBall_radius_cover hr hrR
  choose d hd using fun i : Fin m => hcover (c i)
  refine ⟨m * k, _, h.refine d hd, ?_⟩
  simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg m)

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.scale, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:66-78, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.scale {δ M u U : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hU : 1 ≤ U) (hu : |u| ≤ U) (h : RealCoverBound δ A M) :
    RealCoverBound δ (A.image (fun x => u * x)) (3 * U * M) := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := h
  have hs : Covers (U * δ) (↑(A.image (fun x => u * x)) : Set ℝ) (fun i => u * cc i) := by
    simpa only [Finset.coe_image] using
      (Covers.real_scale (u := u) hc).mono_radius (mul_le_mul_of_nonneg_right hu hδ.le)
  obtain ⟨n, centers, hcov, hn⟩ := hs.refine_radius hδ (by nlinarith)
  refine ⟨n, centers, hcov, ?_⟩
  have hid : U * δ / δ = U := mul_div_cancel_right₀ U hδ.ne'
  rw [hid] at hn
  nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 3 * U)]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage_mul, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:34-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem realScalarImage_mul (u v : ℝ) (A : Finset ℝ) :
    realScalarImage u (realScalarImage v A) = realScalarImage (u * v) A := by
  classical
  simp only [realScalarImage, Finset.image_image, Function.comp_def, mul_assoc]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage_one, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:39-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem realScalarImage_one (A : Finset ℝ) : realScalarImage 1 A = A := by
  classical
  simp [realScalarImage]

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.rectangular_projection_self_sums, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/CoverRuzsaBounds.lean:54-73, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- One small rectangular projection controls both self-sum sets. -/
theorem rectangular_projection_self_sums (A B : Finset ℝ) {δ t M : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ dist x y)
    (hBsep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y)
    (hcov : RealCoverBound δ (A + realScalarImage t B) M) :
    RealCoverBound δ (A + A) (144 * M ^ 2 / (t * (B.card : ℝ))) ∧
      RealCoverBound δ (B + B) (108 * M ^ 2 / (t * (A.card : ℝ))) := by
  have hcov' : RealCoverBound δ (realScalarImage t B + A) M := by simpa only [add_comm] using hcov
  constructor
  · have hh := hcov.ruzsa_sum_scaled hcov' hδ ht ht1 hB hBsep
    convert hh using 1 <;> ring
  · have hh := hcov'.ruzsa_sum_separated hcov hδ hA hAsep
    have hinv : 1 ≤ 1 / t := (le_div_iff₀ ht).mpr (by simpa using ht1)
    have hh' := hh.scale hδ hinv (show |1 / t| ≤ 1 / t by rw [abs_of_pos (by positivity)])
    change RealCoverBound δ
      (realScalarImage (1 / t) (realScalarImage t B + realScalarImage t B)) _ at hh'
    rw [realScalarImage_add, realScalarImage_mul, show 1 / t * t = 1 by field_simp,
      realScalarImage_one] at hh'
    convert hh' using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.graph_projection_bound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RobustProjectionNumerics.lean:12-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- Solving the three-path inequality loses only polynomial factors in
the graph density and the lower slope cutoff. -/
theorem graph_projection_bound {c d N M X K J m n : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hN : 0 < N) (hM : 0 < M)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hm : 0 ≤ m)
    (hsize : (d / 4) * N ≤ X) (hratio : N ≤ J * M)
    (hmK : m ≤ K * N)
    (hcount : c * (d ^ 7 / 524288) * N * M * n ≤ 288 * m ^ 3) :
    n ≤ (603979776 * K ^ 3 * J / (c * d ^ 8)) * X := by
  have hden : 0 < c * (d ^ 7 / 524288) * N * M := by positivity
  have hNX : N ≤ (4 / d) * X := by
    have hh : N ≤ (4 * X) / d := (le_div_iff₀ hd).mpr (by nlinarith)
    convert hh using 1 <;> ring
  have hratio' : N / M ≤ J := (div_le_iff₀ hM).mpr hratio
  calc
    n ≤ 288 * m ^ 3 / (c * (d ^ 7 / 524288) * N * M) :=
      (le_div_iff₀ hden).mpr (by nlinarith [hcount])
    _ ≤ 288 * (K * N) ^ 3 / (c * (d ^ 7 / 524288) * N * M) := by gcongr
    _ = (150994944 * K ^ 3 / (c * d ^ 7)) * (N / M) * N := by
      field_simp
      <;> ring
    _ ≤ (150994944 * K ^ 3 / (c * d ^ 7)) * J * ((4 / d) * X) := by gcongr
    _ = _ := by field_simp <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

