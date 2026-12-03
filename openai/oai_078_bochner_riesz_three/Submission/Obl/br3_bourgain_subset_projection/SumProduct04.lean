import Submission.Obl.br3_bourgain_subset_projection.SumProduct03

noncomputable section

set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.self_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarSelfSum.lean:12-38, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- One small projection with a nonzero scalar already bounds the self-sum. -/
theorem SmallScalarProjection.self_sum {δ u K : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1) (hK : 0 ≤ K)
    (hA : A.Nonempty) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (ha : SmallScalarProjection δ A K u) :
    SmallScalarProjection δ A (144 * K ^ 2 / u) 1 := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := ha
  have hcb : Covers δ (↑(realScalarImage u A + A) : Set ℝ) ca := by
    simpa only [add_comm] using hca
  obtain ⟨k, centers, hc, hk⟩ := real_ruzsa_sum hδ A (realScalarImage u A) A ca ca hca hcb
  refine ⟨k, centers, ?_, ?_⟩
  · simpa only [realScalarImage_one] using hc
  · have hG := scaled_grid_card_lower hδ hu hu1 A hsep
    have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
    have hprod : (m : ℝ) * (m : ℝ) ≤ (K * (A.card : ℝ)) * (K * (A.card : ℝ)) :=
      mul_le_mul hm hm (Nat.cast_nonneg _) (by positivity)
    have hfirst : (k : ℝ) * (u * (A.card : ℝ)) ≤ 4 * ((k : ℝ) *
        ((realScalarImage u A).image (realGridIndex δ)).card) := by
      have hh := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg k)
      dsimp only [realScalarImage]
      convert hh using 1 <;> ring
    have hlast : ((k : ℝ) * u) * (A.card : ℝ) ≤
        (144 * K ^ 2 * (A.card : ℝ)) * (A.card : ℝ) := by nlinarith [hk, hprod]
    have hcancel := (mul_le_mul_iff_left₀ hAp).mp hlast
    have hdiv := (le_div_iff₀ hu).mpr hcancel
    convert hdiv using 1 <;> field_simp <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.weaken, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarFamilyCover.lean:13-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem SmallScalarProjection.weaken {δ K L t : ℝ} {A : Finset ℝ}
    (h : SmallScalarProjection δ A K t) (hKL : K ≤ L) : SmallScalarProjection δ A L t :=
  h.mono Finset.Subset.rfl (mul_le_mul_of_nonneg_right hKL (Nat.cast_nonneg _))

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalarClosureBound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosure.lean:13-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

noncomputable def scalarClosureBound (c K : ℝ) : ℝ :=
  K + 288 * (9 * (6 * K) ^ 3) *
    (9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3 +
      9 * (6 * (K + K + K)) ^ 3)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.real_union, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:25-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem Covers.real_union {δ : ℝ} {A B : Set ℝ} {m n : ℕ}
    {ca : Fin m → ℝ} {cb : Fin n → ℝ} (ha : Covers δ A ca) (hb : Covers δ B cb) :
    Covers δ (A ∪ B) (fun i : Fin (m + n) => Sum.elim ca cb (finSumFinEquiv.symm i)) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ha hx)
    exact Set.mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inl i), by simpa using hi⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb hx)
    exact Set.mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inr i), by simpa using hi⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealCoverBound.union, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoverAlgebra.lean:35-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

theorem RealCoverBound.union {δ M N : ℝ} {A B : Finset ℝ}
    (ha : RealCoverBound δ A M) (hb : RealCoverBound δ B N) :
    RealCoverBound δ (A ∪ B) (M + N) := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := ha
  obtain ⟨n, cb, hcb, hn⟩ := hb
  refine ⟨m + n, fun i => Sum.elim ca cb (finSumFinEquiv.symm i), ?_, ?_⟩
  · simpa only [Finset.coe_union] using Covers.real_union hca hcb
  · push_cast
    exact add_le_add hm hn

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.real_closedBall_nine_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:36-45, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric

theorem real_closedBall_nine_cover (r c : ℝ) :
    ∃ d : Fin 9 → ℝ, Covers r (Metric.closedBall c (9 * r)) d := by
  obtain ⟨u, hu⟩ := real_closedBall_mul_cover r 8
  refine ⟨fun i => c + u i, ?_⟩
  intro x hx
  have hx' : x - c ∈ Metric.closedBall 0 (((8 + 1 : ℕ) : ℝ) * r) := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hu hx')
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  simpa [Metric.mem_closedBall, Real.dist_eq, sub_sub, add_comm] using hi

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.refine_nine, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RealCover.lean:57-60, lib da2150fe199f.
namespace Submission.Obl.br3_bourgain_subset_projection.Counting
attribute [local instance] Classical.propDecidable
open Set Metric

theorem Covers.refine_nine {r : ℝ} {S : Set ℝ} {m : ℕ} {c : Fin m → ℝ}
    (h : Covers (9 * r) S c) : ∃ d : Fin (m * 9) → ℝ, Covers r S d := by
  choose d hd using fun i : Fin m => real_closedBall_nine_cover r (c i)
  exact ⟨_, h.refine d hd⟩

end Submission.Obl.br3_bourgain_subset_projection.Counting

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.mixed_plunnecke_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/MixedPlunnecke.lean:32-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Plunnecke's inequality permits a different base set from the set being
iterated. The denominator is the number of occupied base grid cells. -/
theorem mixed_plunnecke_cover {δ : ℝ} (hδ : 0 < δ) (A B : Finset ℝ) (hA : A.Nonempty)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(A + B) : Set ℝ) cc) (k l : ℕ) :
    ∃ (n : ℕ) (centers : Fin n → ℝ),
      Covers (((k + l : ℕ) : ℝ) * δ) (↑(k • B - l • B) : Set ℝ) centers ∧
      (n : ℝ) ≤ (6 * (m : ℝ) / (A.image (realGridIndex δ)).card) ^ (k + l) *
        (A.image (realGridIndex δ)).card := by
  classical
  let G := A.image (realGridIndex δ)
  let H := B.image (realGridIndex δ)
  have hG : G.Nonempty := hA.image _
  have hGc : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr hG
  have hsum := grid_mixed_sum_card_le hδ A B cc hcov
  obtain ⟨n, centers, hcover, hn⟩ := cover_of_grid_nsmul_sub_nsmul hδ B k l
  refine ⟨n, centers, hcover, ?_⟩
  rw [hn]
  have hp : ((k • H - l • H).card : ℝ) ≤
      (((G + H).card : ℝ) / (G.card : ℝ)) ^ (k + l) * (G.card : ℝ) := by
    have hh := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hG H k l
    have hh' := (NNRat.cast_le (K := ℝ)).mpr hh
    push_cast at hh'
    exact hh'
  apply hp.trans
  gcongr

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.mixed_plunnecke_nine, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/MixedPlunnecke.lean:58-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- For a separated base, a nine-term mixed expansion has a cover at the
original radius with an absolute factor nine. -/
theorem mixed_plunnecke_nine {δ K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (A B : Finset ℝ) (hA : A.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers δ (↑(A + B) : Set ℝ) cc)
    (hm : (m : ℝ) ≤ K * (A.card : ℝ)) (k l : ℕ) (hkl : k + l ≤ 9) :
    ∃ (n : ℕ) (centers : Fin n → ℝ), Covers δ (↑(k • B - l • B) : Set ℝ) centers ∧
      (n : ℝ) ≤ 9 * (6 * K) ^ (k + l) * (A.card : ℝ) := by
  classical
  obtain ⟨n, centers, hc, hn⟩ := mixed_plunnecke_cover hδ A B hA cc hcov k l
  have hcard : (A.image (realGridIndex δ)).card = A.card :=
    Finset.card_image_iff.mpr (realGridIndex_injective hδ hsep)
  rw [hcard] at hn
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hquot : 6 * (m : ℝ) / (A.card : ℝ) ≤ 6 * K := by
    apply (div_le_iff₀ hAp).mpr
    nlinarith
  have hn' : (n : ℝ) ≤ (6 * K) ^ (k + l) * (A.card : ℝ) := by
    apply hn.trans
    gcongr
  have hc' : Covers (9 * δ) (↑(k • B - l • B) : Set ℝ) centers :=
    hc.mono_radius (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hδ.le)
  obtain ⟨centers', hc''⟩ := hc'.refine_nine
  refine ⟨n * 9, centers', hc'', ?_⟩
  push_cast
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.add, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:76-106, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Addition of two good scalars is controlled by mixed Plunnecke, once
the unscaled sumset is also small. -/
theorem SmallScalarProjection.add {δ u v K L M : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hA : A.Nonempty) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hbase : SmallScalarProjection δ A K 1)
    (hu : SmallScalarProjection δ A L u) (hv : SmallScalarProjection δ A M v) :
    SmallScalarProjection δ A (9 * (6 * (K + L + M)) ^ 3) (u + v) := by
  classical
  let B := A ∪ realScalarImage u A ∪ realScalarImage v A
  have hb : RealCoverBound δ (A + B) ((K + L + M) * (A.card : ℝ)) := by
    have hh := (hbase.union hu).union hv
    rw [realScalarImage_one] at hh
    convert hh using 1
    · simp only [B, Finset.add_union]
    · ring
  obtain ⟨m, cc, hc, hm⟩ := hb
  obtain ⟨n, centers, hcover, hn⟩ := mixed_plunnecke_nine hδ (by positivity) A B hA hsep cc hc hm 3 0 (by norm_num)
  norm_num only at hn
  have hsub : A + realScalarImage (u + v) A ⊆ (3 : ℕ) • B - (0 : ℕ) • B := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have haB : a ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ ha)
    have huB : u * b ∈ B := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
    have hvB : v * b ∈ B := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    have hmem := Finset.add_mem_add (Finset.add_mem_add haB huB) hvB
    simpa only [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, one_nsmul, zero_nsmul,
      sub_zero, zero_add, add_mul, add_assoc] using hmem
  exact ⟨n, centers, hcover.mono_set hsub, hn⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.mul, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:43-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Products of positive bounded scalars with small projections again have
small projections. The loss records the smaller scalar explicitly. -/
theorem SmallScalarProjection.mul {δ u v K L : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hA : A.Nonempty) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (ha : SmallScalarProjection δ A K u) (hb : SmallScalarProjection δ A L v) :
    SmallScalarProjection δ A (144 * K * L / u) (u * v) := by
  classical
  obtain ⟨m, ca, hca, hm⟩ := ha
  have hscaled : RealCoverBound δ (realScalarImage u A + realScalarImage (u * v) A)
      (L * (A.card : ℝ)) := by
    have hh := hb.scale_contract hδ.le (show |u| ≤ 1 by rwa [abs_of_pos hu])
    change RealCoverBound δ (realScalarImage u (A + realScalarImage v A)) _ at hh
    simpa only [realScalarImage_add, realScalarImage_mul] using hh
  obtain ⟨n, cb, hcb, hn⟩ := hscaled
  obtain ⟨k, centers, hc, hk⟩ := real_ruzsa_sum hδ A (realScalarImage u A)
    (realScalarImage (u * v) A) ca cb hca hcb
  refine ⟨k, centers, hc, ?_⟩
  have hG := scaled_grid_card_lower hδ hu hu1 A hsep
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hprod : (m : ℝ) * (n : ℝ) ≤ (K * (A.card : ℝ)) * (L * (A.card : ℝ)) :=
    mul_le_mul hm hn (Nat.cast_nonneg _) (by positivity)
  have hfirst : (k : ℝ) * (u * (A.card : ℝ)) ≤ 4 * ((k : ℝ) *
      ((realScalarImage u A).image (realGridIndex δ)).card) := by
    have hh := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg k)
    dsimp only [realScalarImage]
    convert hh using 1 <;> ring
  have hlast : ((k : ℝ) * u) * (A.card : ℝ) ≤
      (144 * K * L * (A.card : ℝ)) * (A.card : ℝ) := by nlinarith [hk, hprod]
  have hcancel := (mul_le_mul_iff_left₀ hAp).mp hlast
  have hdiv := (le_div_iff₀ hu).mpr hcancel
  convert hdiv using 1 <;> field_simp <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.one_half, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarHalf.lean:12-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Small additive doubling controls the scalar one half, with a fixed loss. -/
theorem SmallScalarProjection.one_half {δ K : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hA : A.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hbase : SmallScalarProjection δ A K 1) :
    SmallScalarProjection δ A (9 * (6 * K) ^ 3) (1 / 2) := by
  classical
  obtain ⟨m, cc, hc, hm⟩ := hbase
  rw [realScalarImage_one] at hc
  obtain ⟨n, centers, hcov, hn⟩ :=
    mixed_plunnecke_nine hδ hK A A hA hsep cc hc hm 3 0 (by norm_num)
  have hbound : RealCoverBound δ ((3 : ℕ) • A) (9 * (6 * K) ^ 3 * (A.card : ℝ)) := by
    refine ⟨n, centers, ?_, ?_⟩
    · simpa only [zero_nsmul, sub_zero] using hcov
    · simpa only [Nat.add_zero] using hn
  have hscaled := hbound.scale_contract hδ.le (by norm_num : |(1 / 2 : ℝ)| ≤ 1)
  apply hscaled.mono _ le_rfl
  intro x hx
  obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨a + a + b, ?_, by ring⟩
  have hmem := Finset.add_mem_add (Finset.add_mem_add ha ha) hb
  simpa only [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, one_nsmul,
    zero_nsmul, zero_add] using hmem

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.half, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarHalf.lean:37-47, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Halving a good scalar keeps it good when the unscaled sum is small. -/
theorem SmallScalarProjection.half {δ K L t : ℝ} {A : Finset ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hA : A.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hbase : SmallScalarProjection δ A K 1)
    (ht : SmallScalarProjection δ A L t) :
    SmallScalarProjection δ A (288 * (9 * (6 * K) ^ 3) * L) (t / 2) := by
  have hh := (hbase.one_half hδ hK hA hsep).mul hδ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by positivity) hL hA hsep ht
  convert hh using 1 <;> ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_sum_scalar_small, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarFamilyCover.lean:62-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Two products of initial small-projection scalars remain small after
one addition. Only the initial multiplicative factors need a lower bound. -/
theorem product_sum_scalar_small (A S : Finset ℝ) {δ c K : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hK : 0 ≤ K) (hA : A.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hS : ∀ s ∈ S, c ≤ s ∧ s ≤ 1)
    (hbase : SmallScalarProjection δ A K 1)
    (hsmall : ∀ s ∈ S, SmallScalarProjection δ A K s) :
    ∀ t ∈ S * S + S * S,
      SmallScalarProjection δ A (9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3) t := by
  classical
  have hprod (t : ℝ) (ht : t ∈ S * S) :
      SmallScalarProjection δ A (144 * K ^ 2 / c) t := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp ht
    have hup : 0 < u := hc.trans_le (hS u hu).1
    have hh := (hsmall u hu).mul hδ hup (hS u hu).2 hK hK hA hsep (hsmall v hv)
    apply hh.weaken
    have hm := div_le_div_of_nonneg_left (by positivity : 0 ≤ 144 * K ^ 2) hc (hS u hu).1
    convert hm using 1 <;> ring
  intro t ht
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp ht
  exact SmallScalarProjection.add hδ hK (by positivity) (by positivity) hA hsep hbase
    (hprod u hu) (hprod v hv)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_closure_net, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosure.lean:18-123, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- A bounded algebraic enlargement admits an internal separated net.
Its covering estimates record both the additive and product enlargements. -/
theorem scalar_closure_net (A R S : Finset ℝ) {δ c K : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K)
    (hA : A.Nonempty) (hR : R.Nonempty)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hRb : ∀ r ∈ R, c ≤ r ∧ r ≤ 1)
    (hSb : ∀ s ∈ S, c ≤ s ∧ s ≤ 1)
    (hbase : SmallScalarProjection δ A K 1)
    (hgoodR : ∀ t ∈ R, SmallScalarProjection δ A K t)
    (hgoodS : ∀ t ∈ S, SmallScalarProjection δ A K t) :
    ∃ U : Finset ℝ, U.Nonempty ∧
      (∀ u ∈ U, c ^ 2 ≤ u ∧ u ≤ 1) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → δ ≤ dist u v) ∧
      (∀ u ∈ U, SmallScalarProjection δ A (scalarClosureBound c K) u) ∧
      RealCoverBound (2 * δ) (R + S) (U.card : ℝ) ∧
      RealCoverBound (2 * δ) (R * R + R * R) (U.card : ℝ) := by
  classical
  let H := R ∪ (R + S).image (fun t => t / 2) ∪
    (R * R + R * R).image (fun t => t / 2)
  have hRH : R ⊆ H := fun _ ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht)
  have hH : H.Nonempty := hR.mono hRH
  have hKb : 0 ≤ K := by linarith
  have hKclosure : K ≤ scalarClosureBound c K := by
    unfold scalarClosureBound
    exact le_add_of_nonneg_right (by positivity)
  have hgood (t : ℝ) (ht : t ∈ H) : SmallScalarProjection δ A (scalarClosureBound c K) t := by
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact (hgoodR t ht).weaken hKclosure
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
        have hh := SmallScalarProjection.half hδ hKb (by positivity) hA hsep hbase
          (SmallScalarProjection.add hδ hKb hKb hKb hA hsep hbase (hgoodR u hu) (hgoodS v hv))
        apply hh.weaken
        unfold scalarClosureBound
        have : 0 ≤ 288 * (9 * (6 * K) ^ 3) *
            (9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3) := by positivity
        nlinarith
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      have hh := SmallScalarProjection.half hδ hKb (by positivity) hA hsep hbase
        (product_sum_scalar_small A R hδ hc hKb hA hsep hRb hbase hgoodR x hx)
      apply hh.weaken
      unfold scalarClosureBound
      have : 0 ≤ 288 * (9 * (6 * K) ^ 3) * (9 * (6 * (K + K + K)) ^ 3) := by positivity
      nlinarith
  have hbound (t : ℝ) (ht : t ∈ H) : c ^ 2 ≤ t ∧ t ≤ 1 := by
    have hcc : c ^ 2 ≤ c := by nlinarith
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact ⟨hcc.trans (hRb t ht).1, (hRb t ht).2⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
        constructor <;> linarith [(hRb u hu).1, (hRb u hu).2, (hSb v hv).1, (hSb v hv).2]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      have hmul : ∀ z ∈ R * R, c ^ 2 ≤ z ∧ z ≤ 1 := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
        constructor
        · simpa only [pow_two] using mul_le_mul (hRb a ha).1 (hRb b hb).1 hc.le
            (hc.le.trans (hRb a ha).1)
        · nlinarith [(hRb a ha).1, (hRb a ha).2, (hRb b hb).1, (hRb b hb).2,
            mul_nonneg (hc.le.trans (hRb a ha).1) (by linarith [(hRb b hb).2] : 0 ≤ 1 - b)]
      constructor <;> linarith [(hmul u hu).1, (hmul u hu).2, (hmul v hv).1, (hmul v hv).2]
  obtain ⟨m, cc, hccH, hccsep, hcover⟩ := exists_separated_cover H.finite_toSet.totallyBounded hδ
  let U := Finset.univ.image cc
  have hUH : U ⊆ H := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hccH i
  have hinj : Function.Injective cc := by
    intro i j hij
    by_contra hh
    have := hccsep i j hh
    rw [hij, dist_self] at this
    linarith
  have hUm : U.card = m := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ hij => hinj hij)]
    simp
  have hUsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → δ ≤ dist u v := by
    intro u hu v hv hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact (hccsep i j (fun hij => hne (hij ▸ rfl))).le
  have hUne : U.Nonempty := by
    obtain ⟨t, ht⟩ := hH
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ht)
    exact ⟨cc i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hcov (V : Finset ℝ) (hV : V.image (fun t => t / 2) ⊆ H) :
      RealCoverBound (2 * δ) V (U.card : ℝ) := by
    refine ⟨m, fun i => 2 * cc i, ?_, by rw [hUm]⟩
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (hV (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change dist x (2 * cc i) ≤ 2 * δ
    change dist (x / 2) (cc i) ≤ δ at hi
    rw [Real.dist_eq] at *
    have hid : x - 2 * cc i = 2 * (x / 2 - cc i) := by ring
    rw [hid, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨U, hUne, fun t ht => hbound t (hUH ht), hUsep,
    fun t ht => hgood t (hUH ht),
    hcov (R + S) (fun _ ht => Finset.mem_union_left _ (Finset.mem_union_right _ ht)),
    hcov (R * R + R * R) (fun _ ht => Finset.mem_union_right _ ht)⟩

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_closure_bound_pow, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosureNumerics.lean:8-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

theorem scalar_closure_bound_pow {c K x : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K)
    (hx : 1000 ≤ x) (hKx : K ≤ x) (hcx : c⁻¹ ≤ x) :
    scalarClosureBound c K ≤ x ^ 25 := by
  unfold scalarClosureBound
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hx4 : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hprod : 144 * K ^ 2 / c ≤ x ^ 4 := by
    calc
      144 * K ^ 2 / c = 144 * K ^ 2 * c⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ x * x ^ 2 * x := by gcongr <;> linarith
      _ = _ := by ring
  have hinput : 6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c) ≤ x ^ 5 := by
    calc
      _ ≤ 18 * x ^ 4 := by linarith
      _ ≤ x * x ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have hinput' : 6 * (K + K + K) ≤ x ^ 5 := by
    calc
      _ ≤ 18 * x ^ 4 := by linarith
      _ ≤ x * x ^ 4 := by gcongr; linarith
      _ = _ := by ring
  have hlarge : 9 * (6 * (K + 144 * K ^ 2 / c + 144 * K ^ 2 / c)) ^ 3 ≤ x ^ 16 := by
    calc
      _ ≤ x * (x ^ 5) ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  have hlarge' : 9 * (6 * (K + K + K)) ^ 3 ≤ x ^ 16 := by
    calc
      _ ≤ x * (x ^ 5) ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  have hbase : 9 * (6 * K) ^ 3 ≤ x ^ 7 := by
    calc
      _ ≤ x * (x * x) ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  calc
    _ ≤ x + 288 * x ^ 7 * (x ^ 16 + x ^ 16) := by gcongr
    _ = x + 576 * x ^ 23 := by ring
    _ ≤ x ^ 23 + x * x ^ 23 := by gcongr <;> first | linarith | exact le_self_pow₀ hx1 (by norm_num)
    _ = (1 + x) * x ^ 23 := by ring
    _ ≤ x ^ 2 * x ^ 23 := by gcongr; nlinarith
    _ = _ := by ring

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_closure_rpow_bound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosureNumerics.lean:51-69, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- One algebraic enlargement costs at most a factor one hundred in the
small exponent used to budget scalar projections. -/
theorem scalar_closure_rpow_bound {δ d : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 0 < d)
    (hconst : 1000 ≤ δ ^ (-d)) :
    scalarClosureBound (δ ^ d) (δ ^ (-d)) ≤ δ ^ (-(100 * d)) := by
  have hp : 0 < δ ^ d := Real.rpow_pos_of_pos hδ _
  have hc1 : δ ^ d ≤ 1 := Real.rpow_le_one hδ.le hδ1 hd.le
  have hK : 1 ≤ δ ^ (-d) := by linarith
  have hinv : (δ ^ d)⁻¹ ≤ δ ^ (-d) := by rw [Real.rpow_neg hδ.le]
  calc
    _ ≤ (δ ^ (-d)) ^ (25 : ℕ) :=
      scalar_closure_bound_pow hp hc1 hK hconst le_rfl hinv
    _ = δ ^ (-(25 * d)) := by
      rw [← Real.rpow_mul_natCast hδ.le]
      congr 1
      norm_num
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.cover_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarPacking.lean:14-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Frostman control supplies a covering lower bound at every allowed scale. -/
theorem RealFiniteFrostman.cover_lower {δ C β ρ : ℝ} {S : Finset ℝ}
    (hF : RealFiniteFrostman δ C β S) (hS : S.Nonempty)
    (hC : 0 < C) (hρ : 0 < ρ) (hδρ : δ ≤ ρ) :
    CoverLower ρ (↑S : Set ℝ) (C * ρ ^ β)⁻¹ := by
  intro m cc hc
  have hcard := Submission.Obl.br3_bourgain_subset_projection.Dichotomy.card_le_cover_mul_fiber_bound
    S id (by simpa only [Covers, Submission.Obl.br3_bourgain_subset_projection.Dichotomy.Covers, Set.image_id] using hc) (fun i => hF (cc i) ρ hδρ)
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hpos : 0 < C * ρ ^ β := mul_pos hC (Real.rpow_pos_of_pos hρ _)
  have hunit : 1 ≤ (m : ℝ) * (C * ρ ^ β) := by nlinarith
  apply (inv_le_iff_one_le_mul₀ hpos).mpr
  nlinarith

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_coarse_separated_subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoarseSubset.lean:12-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting

/-- A real separated set has a coarser separated subset of controlled size. -/
theorem real_coarse_separated_subset (A : Finset ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    ∃ B : Finset ℝ, B ⊆ A ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ρ ≤ dist a b) ∧
      (A.card : ℝ) ≤ (2 * ρ / δ + 2) * (B.card : ℝ) := by
  classical
  obtain ⟨n, cc, hcA, hccsep, hcov⟩ := exists_separated_cover A.finite_toSet.totallyBounded hρ
  let B := Finset.univ.image cc
  have hinj : Function.Injective cc := by
    intro i j hij
    by_contra hne
    have hh := hccsep i j hne
    rw [hij, dist_self] at hh
    linarith
  have hBn : B.card = n := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ hij => hinj hij)]
    simp
  have hBA : B ⊆ A := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact hcA i
  have hBsep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ρ ≤ dist a b := by
    intro a ha b hb hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact (hccsep i j (fun hij => hne (hij ▸ rfl))).le
  have hcov' : Covers ρ ((fun x : ℝ => x) '' (↑A : Set ℝ)) cc := by simpa using hcov
  have hbound (j : Fin n) : ((A.filter (fun a => dist a (cc j) ≤ ρ)).card : ℝ) ≤ 2 * ρ / δ + 2 := by
    have hh := real_separated_ball_card hδ hρ.le (A.filter (fun a => dist a (cc j) ≤ ρ))
      (fun a ha b hb hne => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    have hh' := (le_div_iff₀ hδ).mpr hh
    convert hh' using 1 <;> field_simp <;> ring
  have hh := Submission.Obl.br3_bourgain_subset_projection.Dichotomy.card_le_cover_mul_fiber_bound A (fun x : ℝ => x) hcov' hbound
  refine ⟨B, hBA, hBsep, ?_⟩
  rw [hBn]
  simpa only [mul_comm] using hh

end Submission.Obl.br3_bourgain_subset_projection.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.separated_indexed_card_le_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumCover.lean:13-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Obl.br3_bourgain_subset_projection.SP
attribute [local instance] Classical.propDecidable
open Submission.Obl.br3_bourgain_subset_projection.Counting
open scoped Pointwise

/-- Distinct points more than twice the cover radius apart occupy distinct
members of every cover. -/
theorem separated_indexed_card_le_cover {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (f : I → X) {δ : ℝ} (hsep : ∀ i j, i ≠ j → 2 * δ < dist (f i) (f j))
    {m : ℕ} (cc : Fin m → X) (hcov : Covers δ (Set.range f) cc) :
    (Fintype.card I : ℝ) ≤ (m : ℝ) := by
  classical
  have hchoice (i : I) : ∃ j : Fin m, dist (f i) (cc j) ≤ δ := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ⟨i, rfl⟩)
    exact ⟨j, hj⟩
  choose g hg using hchoice
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hdist := dist_triangle (f i) (cc (g i)) (f j)
    rw [hij, dist_comm (cc (g j)) (f j)] at hdist
    have hi := hg i
    rw [hij] at hi
    linarith [hg j, hsep i j hne]
  have hcard := Fintype.card_le_of_injective g hinj
  simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hcard

end Submission.Obl.br3_bourgain_subset_projection.SP

