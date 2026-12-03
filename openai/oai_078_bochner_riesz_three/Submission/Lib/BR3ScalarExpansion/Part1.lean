import Submission.Lib.BR3ScalarExpansion.Part0

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage_add, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:18-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.realScalarImage_mul, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:34-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

theorem realScalarImage_mul (u v : ℝ) (A : Finset ℝ) :
    realScalarImage u (realScalarImage v A) = realScalarImage (u * v) A := by
  classical
  simp only [realScalarImage, Finset.image_image, Function.comp_def, mul_assoc]

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.mul, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarAlgebra.lean:43-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.one_half, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarHalf.lean:12-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.SmallScalarProjection.half, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarHalf.lean:37-47, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_sum_scalar_small, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarFamilyCover.lean:62-84, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_closure_net, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosure.lean:18-123, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_closure_bound_pow, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosureNumerics.lean:8-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_closure_rpow_bound, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarClosureNumerics.lean:51-69, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.real_closedBall_radius_cover, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RadiusTransfer.lean:7-29, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.Covers.refine_radius, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/RadiusTransfer.lean:31-37, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Set Metric

theorem Covers.refine_radius {r R : ℝ} {S : Set ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {m : ℕ} {c : Fin m → ℝ} (h : Covers R S c) :
    ∃ (n : ℕ) (d : Fin n → ℝ), Covers r S d ∧ (n : ℝ) ≤ (m : ℝ) * (3 * (R / r)) := by
  obtain ⟨k, hk, hcover⟩ := real_closedBall_radius_cover hr hrR
  choose d hd using fun i : Fin m => hcover (c i)
  refine ⟨m * k, _, h.refine d hd, ?_⟩
  simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg m)

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.cover_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarPacking.lean:14-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Frostman control supplies a covering lower bound at every allowed scale. -/
theorem RealFiniteFrostman.cover_lower {δ C β ρ : ℝ} {S : Finset ℝ}
    (hF : RealFiniteFrostman δ C β S) (hS : S.Nonempty)
    (hC : 0 < C) (hρ : 0 < ρ) (hδρ : δ ≤ ρ) :
    CoverLower ρ (↑S : Set ℝ) (C * ρ ^ β)⁻¹ := by
  intro m cc hc
  have hcard := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound
    S id (by simpa only [Covers, Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.Covers, Set.image_id] using hc) (fun i => hF (cc i) ρ hδρ)
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hpos : 0 < C * ρ ^ β := mul_pos hC (Real.rpow_pos_of_pos hρ _)
  have hunit : 1 ≤ (m : ℝ) * (C * ρ ^ β) := by nlinarith
  apply (inv_le_iff_one_le_mul₀ hpos).mpr
  nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_coarse_separated_subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealCoarseSubset.lean:12-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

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
  have hh := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound A (fun x : ℝ => x) hcov' hbound
  refine ⟨B, hBA, hBsep, ?_⟩
  rw [hBn]
  simpa only [mul_comm] using hh

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.separated_indexed_card_le_cover, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumCover.lean:13-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.local_sum_packing_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/LocalSumPacking.lean:15-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A local portion of a separated set and a coarse net in a summand
produce disjoint translated packets in a global sumset cover. -/
theorem local_sum_packing_count {δ r L x : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (A R : Finset ℝ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hR : CoverLower (8 * r) (↑R : Set ℝ) L)
    {m : ℕ} (cc : Fin m → ℝ) (hcov : Covers (3 * δ) (↑(A + R) : Set ℝ) cc) :
    ((A.filter (fun a => dist a x ≤ r)).card : ℝ) * L ≤ 18 * (m : ℝ) := by
  classical
  have hr : 0 < r := hδ.trans_le hδr
  let U := A.filter (fun a => dist a x ≤ r)
  obtain ⟨V, hVU, hVsep, hVc⟩ := real_coarse_separated_subset U hδ (by positivity : 0 < 8 * δ)
    (fun a ha b hb hne => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
  have hUV : (U.card : ℝ) ≤ 18 * (V.card : ℝ) := by
    convert hVc using 1 <;> field_simp <;> ring
  obtain ⟨n, z, hzR, hzsep, hzcover⟩ := exists_separated_cover R.finite_toSet.totallyBounded (by positivity : 0 < 8 * r)
  have hLn : L ≤ (n : ℝ) := hR n z hzcover
  let f (p : V × Fin n) := (p.1 : ℝ) + z p.2
  have hfsep (p q : V × Fin n) (hne : p ≠ q) : 2 * (3 * δ) < dist (f p) (f q) := by
    by_cases hsecond : p.2 = q.2
    · have hfirst : (p.1 : ℝ) ≠ (q.1 : ℝ) := by
        intro hh
        exact hne (Prod.ext (Subtype.ext hh) hsecond)
      have hh := hVsep p.1 p.1.property q.1 q.1.property hfirst
      simpa only [f, hsecond, dist_add_right] using (by linarith : 2 * (3 * δ) < dist (p.1 : ℝ) q.1)
    · have hz := hzsep p.2 q.2 hsecond
      have hp := (Finset.mem_filter.mp (hVU p.1.property)).2
      have hq := (Finset.mem_filter.mp (hVU q.1.property)).2
      have hdist : dist (p.1 : ℝ) q.1 ≤ 2 * r := by
        have hh := dist_triangle (p.1 : ℝ) x (q.1 : ℝ)
        rw [dist_comm x (q.1 : ℝ)] at hh
        linarith
      have hh := dist_triangle ((p.1 : ℝ) + z p.2) ((q.1 : ℝ) + z q.2) ((p.1 : ℝ) + z q.2)
      rw [dist_add_left, dist_add_right, dist_comm (q.1 : ℝ) (p.1 : ℝ)] at hh
      dsimp [f]
      linarith
  have hfcov : Covers (3 * δ) (Set.range f) cc := by
    rintro y ⟨p, rfl⟩
    exact hcov (Finset.add_mem_add (Finset.mem_filter.mp (hVU p.1.property)).1 (hzR p.2))
  have hprod := separated_indexed_card_le_cover f hfsep cc hfcov
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul] at hprod
  calc
    (U.card : ℝ) * L ≤ (U.card : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hLn (Nat.cast_nonneg _)
    _ ≤ (18 * (V.card : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hUV (Nat.cast_nonneg _)
    _ ≤ 18 * (m : ℝ) := by nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.frostman_of_small_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarPacking.lean:28-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- If adding a nonconcentrated set does not increase entropy much, the
other summand inherits its nonconcentration. -/
theorem frostman_of_small_sum (R S : Finset ℝ) {δ C β K : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hK : 0 ≤ K) (hS : S.Nonempty) (hSF : RealFiniteFrostman δ C β S)
    (hRsep : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → δ ≤ dist a b)
    (hsmall : RealCoverBound (2 * δ) (R + S) (K * (R.card : ℝ))) :
    RealFiniteFrostman δ (144 * C * K) β R := by
  obtain ⟨m, cc, hc, hm⟩ := hsmall
  intro x ρ hδρ
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have h8ρ : 0 < 8 * ρ := by positivity
  have hL := hSF.cover_lower hS hC h8ρ (by linarith)
  have hh := local_sum_packing_count (x := x) hδ hδρ R S hRsep hL cc
    (hc.mono_radius (by linarith : 2 * δ ≤ 3 * δ))
  have hp : 0 < C * (8 * ρ) ^ β := by positivity
  have hmul := mul_le_mul_of_nonneg_right hh hp.le
  rw [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at hmul
  have hp8 : (8 : ℝ) ^ β ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hβ1
  calc
    ((R.filter (fun a => dist a x ≤ ρ)).card : ℝ) ≤ 18 * (m : ℝ) * (C * (8 * ρ) ^ β) := hmul
    _ ≤ 18 * (K * (R.card : ℝ)) * (C * ((8 : ℝ) ^ β * ρ ^ β)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hρ.le]
      gcongr
    _ ≤ 18 * (K * (R.card : ℝ)) * (C * (8 * ρ ^ β)) := by gcongr
    _ = _ := by ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nonconcentrated_dot_products.exists_monomial_bound, obligation o142, Submission/Obl/wz_nonconcentrated_dot_products/PowerBudget.lean:28-36, lib da2150fe199f.
namespace Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem exists_monomial_bound (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → C * δ ^ a ≤ δ ^ b := by
  obtain ⟨δ₀, hδ₀, hδ₀1, hbound⟩ := exists_power_bound C (sub_pos.mpr hab)
  refine ⟨δ₀, hδ₀, hδ₀1, ?_⟩
  intro δ hδ hδsmall
  calc C * δ ^ a ≤ δ ^ (-(a - b)) * δ ^ a :=
      mul_le_mul_of_nonneg_right (hbound δ hδ hδsmall) (Real.rpow_nonneg hδ.le _)
    _ = δ ^ b := by rw [← Real.rpow_add hδ]; congr 1; ring

end Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.Covers.div_product_sum, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealNormalization.lean:39-63, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A cover of the sum of two products rescales exactly under division. -/
theorem Covers.div_product_sum {δ t : ℝ} {A : Finset ℝ} (ht : 0 < t)
    {m : ℕ} {cc : Fin m → ℝ} (hcov : Covers δ (↑(A * A + A * A) : Set ℝ) cc) :
    Covers (δ / t ^ 2)
      (↑((A.image (fun a => a / t)) * (A.image (fun a => a / t)) +
        (A.image (fun a => a / t)) * (A.image (fun a => a / t))) : Set ℝ)
      (fun j => cc j / t ^ 2) := by
  classical
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_mul.mp hu
  obtain ⟨c', hc', d', hd', rfl⟩ := Finset.mem_mul.mp hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (Finset.add_mem_add
    (Finset.mul_mem_mul ha hb) (Finset.mul_mem_mul hc hd)))
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  change dist (a / t * (b / t) + c / t * (d / t)) (cc j / t ^ 2) ≤ δ / t ^ 2
  have hid : a / t * (b / t) + c / t * (d / t) - cc j / t ^ 2 =
      (a * b + c * d - cc j) / t ^ 2 := by field_simp
  rw [Real.dist_eq, hid, abs_div, abs_of_pos (by positivity : 0 < t ^ 2)]
  exact div_le_div_of_nonneg_right (show |a * b + c * d - cc j| ≤ δ by
    simpa only [Metric.mem_closedBall, Real.dist_eq] using hj) (sq_nonneg t)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealNormalization.lean:12-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Division by a number at most one preserves normalized Frostman bounds
at scales whose inverse images are above the original cutoff. -/
theorem RealFiniteFrostman.div_image {δ ρ C σ t : ℝ} {A : Finset ℝ}
    (hA : RealFiniteFrostman δ C σ A) (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hscale : δ ≤ t * ρ) :
    RealFiniteFrostman ρ C σ (A.image (fun a => a / t)) := by
  classical
  intro x r hr
  have htr : δ ≤ t * r := hscale.trans (mul_le_mul_of_nonneg_left hr ht.le)
  have hrpos : 0 < r := by nlinarith
  have hinj : Function.Injective (fun a : ℝ => a / t) := by
    intro a b hab
    exact (div_left_inj' ht.ne').mp hab
  have hcap (a : ℝ) : dist (a / t) x ≤ r ↔ dist a (t * x) ≤ t * r := by
    have hid : dist (a / t) x = dist a (t * x) / t := by
      rw [Real.dist_eq, Real.dist_eq,
        show a / t - x = (a - t * x) / t by field_simp, abs_div, abs_of_pos ht]
    rw [hid, div_le_iff₀ ht]
    constructor <;> intro hh <;> nlinarith
  rw [Finset.filter_image]
  simp_rw [hcap]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  have hc := hA (t * x) (t * r) htr
  exact hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by nlinarith : t * r ≤ r) hσ) hC)
    (Nat.cast_nonneg _))

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.exists_separated_pair, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealFrostmanPair.lean:10-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem RealFiniteFrostman.exists_separated_pair {δ C σ q : ℝ} {A : Finset ℝ}
    (hA : RealFiniteFrostman δ C σ A) (hAne : A.Nonempty) (hδq : δ ≤ q)
    (hsmall : C * q ^ σ < 1) :
    ∃ c ∈ A, ∃ d ∈ A, q ≤ |c - d| := by
  classical
  obtain ⟨c, hc⟩ := hAne
  by_contra h
  push Not at h
  have hfilter : A.filter (fun d => dist d c ≤ q) = A := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    simpa only [Real.dist_eq, abs_sub_comm] using (h c hc d hd).le
  have hh := hA c q hδq
  rw [hfilter] at hh
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨c, hc⟩
  nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.product_normalized_mesh_upper, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductNormalizationNumerics.lean:10-20, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem product_normalized_mesh_upper {δ κ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hsize : δ ^ (100 * κ) ≤ t) :
    δ / t ^ 2 ≤ δ ^ (1 - 200 * κ) := by
  have hq := Real.rpow_pos_of_pos hδ (100 * κ)
  calc
    δ / t ^ 2 ≤ δ / (δ ^ (100 * κ)) ^ 2 := by gcongr
    _ = δ ^ (1 - 200 * κ) := by
      rw [pow_two, ← Real.rpow_add hδ, Real.rpow_sub hδ, Real.rpow_one]
      congr 2
      congr 1
      ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_covering_subset_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PinnedCoarseSubset.lean:14-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

theorem real_covering_subset_card (A B : Finset ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b)
    (hcov : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ρ) :
    (A.card : ℝ) ≤ (2 * ρ / δ + 2) * (B.card : ℝ) := by
  classical
  let F (b : ℝ) := A.filter (fun a => dist a b ≤ ρ)
  have hsub : A ⊆ B.biUnion F := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
  have hcount (b : ℝ) : ((F b).card : ℝ) ≤ 2 * ρ / δ + 2 := by
    have hh := real_separated_ball_card hδ hρ (F b)
      (fun a ha c hc hne => hsep a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1 hne)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    have hh' := (le_div_iff₀ hδ).mpr hh
    convert hh' using 1 <;> field_simp
  calc
    (A.card : ℝ) ≤ ((B.biUnion F).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, ((F b).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ B, (2 * ρ / δ + 2) := Finset.sum_le_sum (fun b hb => hcount b)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_pinned_coarse_subset, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/PinnedCoarseSubset.lean:36-71, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped BigOperators

/-- A prescribed point can be retained when passing to a coarser net. -/
theorem real_pinned_coarse_subset (A : Finset ℝ) {δ ρ p : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hp : p ∈ A) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) :
    ∃ B : Finset ℝ, B ⊆ A ∧ p ∈ B ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ρ ≤ dist a b) ∧
      (A.card : ℝ) ≤ (2 * ρ / δ + 2) * (B.card : ℝ) := by
  classical
  let U := A.filter (fun a => ρ ≤ dist a p)
  obtain ⟨n, cc, hcU, hccsep, hcov⟩ := exists_separated_cover U.finite_toSet.totallyBounded hρ
  let B := insert p (Finset.univ.image cc)
  have hBA : B ⊆ A := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp (hcU i)).1
  have hBp : p ∈ B := Finset.mem_insert_self _ _
  have hBsep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ρ ≤ dist a b := by
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
        simpa only [dist_comm] using (Finset.mem_filter.mp (hcU i)).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (Finset.mem_filter.mp (hcU i)).2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact (hccsep i j (fun hij => hne (hij ▸ rfl))).le
  have hcover : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ ρ := by
    intro a ha
    by_cases hfar : ρ ≤ dist a p
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Finset.mem_filter.mpr ⟨ha, hfar⟩))
      exact ⟨cc i, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hi⟩
    · exact ⟨p, hBp, (lt_of_not_ge hfar).le⟩
  exact ⟨B, hBA, hBp, hBsep, real_covering_subset_card A B hδ hρ.le hsep hcover⟩

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.relative_normalized_bounds, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RelativeNormalizationNumerics.lean:11-35, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem relative_normalized_bounds {δ ρ κ g α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ : 0 < ρ) (hupper : ρ ≤ δ ^ (1 - 200 * κ))
    (hκ : 0 < κ) (hg : 0 < g) (hg1 : g ≤ 1) (hκg : κ ≤ g / 10000)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    δ ^ (-(102 * κ)) ≤ ρ ^ (-g) ∧
    δ ^ (-α - κ) ≤ ρ ^ (-α - g) ∧
    δ ^ (-κ) ≤ ρ ^ (-g) * δ ^ (101 * κ) := by
  have hkg := mul_le_mul_of_nonneg_left hg1 hκ.le
  have hka := mul_le_mul_of_nonneg_left hα1 hκ.le
  have hfirst : δ ^ (-(102 * κ)) ≤ ρ ^ (-g) := by
    calc
      _ ≤ δ ^ ((1 - 200 * κ) * (-g)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
      _ = (δ ^ (1 - 200 * κ)) ^ (-g) := Real.rpow_mul hδ.le _ _
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hρ hupper (by linarith)
  refine ⟨hfirst, ?_, ?_⟩
  · calc
      _ ≤ δ ^ ((1 - 200 * κ) * (-α - g)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
      _ = (δ ^ (1 - 200 * κ)) ^ (-α - g) := Real.rpow_mul hδ.le _ _
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hρ hupper (by linarith)
  · calc
      δ ^ (-κ) = δ ^ (-(102 * κ)) * δ ^ (101 * κ) := by
        rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfirst (Real.rpow_nonneg hδ.le _)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.grid_power_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ProductSumNumerics.lean:22-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem grid_power_lower {δ η σ C G : ℝ} (hδ : 0 < δ) (hG : 0 ≤ G)
    (hC : C ≤ δ ^ (-η)) (hcount : 1 ≤ G * C * δ ^ σ) :
    δ ^ (η - σ) ≤ G := by
  have hh : 1 ≤ G * δ ^ (σ - η) := by
    calc 1 ≤ G * C * δ ^ σ := hcount
      _ ≤ G * δ ^ (-η) * δ ^ σ := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
  have hm := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hδ.le (η - σ))
  have hid : δ ^ (σ - η) * δ ^ (η - σ) = 1 := by rw [← Real.rpow_add hδ]; simp
  simpa only [one_mul, mul_assoc, hid, mul_one] using hm

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.card_power_lower, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RectangularNumerics.lean:10-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A nonempty normalized Frostman set has the expected cardinality lower bound. -/
theorem RealFiniteFrostman.card_power_lower {δ κ C σ : ℝ} {B : Finset ℝ}
    (hBF : RealFiniteFrostman δ C σ B) (hδ : 0 < δ) (hB : B.Nonempty)
    (hC : C ≤ δ ^ (-κ)) : δ ^ (κ - σ) ≤ (B.card : ℝ) := by
  classical
  obtain ⟨b, hb⟩ := hB
  have hpoint : b ∈ B.filter (fun x => dist x b ≤ δ) := Finset.mem_filter.mpr ⟨hb, by simpa using hδ.le⟩
  have hc : (1 : ℝ) ≤ (B.filter (fun x => dist x b ≤ δ)).card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨b, hpoint⟩
  have hh := hc.trans (hBF b δ le_rfl)
  apply grid_power_lower hδ (Nat.cast_nonneg _) hC
  nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
