import Submission.Lib.BR3ScalarExpansion.Part5

/-! Allowed LOT-tree reuse. Each declaration below retains the attribution
returned by `lot search --global --use`; owned namespaces have been renamed. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_unit_product_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakUnitProductGrowth.lean:16-77, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- Product sums grow relative to cardinality under any fixed positive
Frostman exponent and any entropy upper exponent bounded away from one.
This normalized version retains one as an element. -/
theorem weak_unit_product_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ τ → α ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, (1 : ℝ) ∈ A → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C τ A →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
          (A.card : ℝ) ≤ δ ^ (-α - η) →
          CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  let e := min ε (1 / 4)
  let b := min β (1 / 4)
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hb1 : b ≤ 1 / 4 := min_le_right _ _
  have hbβ : b ≤ β := min_le_left _ _
  obtain ⟨g, hg, hiter⟩ := product_frostman_iteration (e / 2) b (by positivity) hb
  have hex : ∃ N : ℕ, 1 - e / 2 < b + (N : ℝ) * g := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 - e / 2 - b) / g)
    have hh := (div_lt_iff₀ hg).mp hN
    exact ⟨N, by linarith⟩
  let N := Nat.find hex
  have hNlow : 1 - e / 2 < b + (N : ℝ) * g := Nat.find_spec hex
  have hNhigh : b + (N : ℝ) * g ≤ 1 - e / 2 + g := by
    by_cases hN0 : N = 0
    · simp only [hN0, Nat.cast_zero, zero_mul, add_zero]
      linarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have hbefore : ¬ (1 - e / 2 < b + (k : ℝ) * g) := Nat.find_min hex (by change k < N; omega)
      have hbefore' : b + (k : ℝ) * g ≤ 1 - e / 2 := le_of_not_gt hbefore
      rw [hk]
      push_cast
      nlinarith
  obtain ⟨ηI, dI, hηI, hdI, hdI1, hfinal⟩ := hiter N hNhigh (e / 8) (by positivity)
  let η := min ηI (e / 8)
  have hη : 0 < η := lt_min hηI (by positivity)
  have hηI' : η ≤ ηI := min_le_left _ _
  have hηe : η ≤ e / 8 := min_le_right _ _
  refine ⟨η, min dI (1 / 2), hη, lt_min hdI (by norm_num),
    (min_le_left _ _).trans hdI1, ?_⟩
  intro δ τ α C hδ hδs hτ hα hC hCb A hA1 hAb hAF hsep hAc
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdI1
  have hδlt : δ < 1 := by have hh := hδs.trans (min_le_right _ _); linarith
  have herr : δ ^ (-η) ≤ δ ^ (-ηI) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hAFb := hAF.lower_exponent hδ hC hb.le (hbβ.trans hτ)
  by_contra hbad
  unfold CoverLower at hbad
  push_neg at hbad
  obtain ⟨m, cc, hc, hm⟩ := hbad
  have hsmall : RealCoverBound δ (A * A + A * A) (δ ^ (-ηI) * (A.card : ℝ)) :=
    ⟨m, cc, hc, hm.le.trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))⟩
  have hFend := hfinal δ hδ (hδs.trans (min_le_left _ _)) A hA1 hAb
    (hAFb.weaken hδ (hCb.trans herr)) hsep hsmall
  have hlower := hFend.card_power_lower hδ (show A.Nonempty from ⟨1, hA1⟩) le_rfl
  have hstrict : δ ^ (-α - η) < δ ^ (e / 8 - (b + (N : ℝ) * g)) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by linarith)
  exact (not_le_of_gt hstrict) (hlower.trans hAc)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.weak_product_growth, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/WeakProductGrowth.lean:18-162, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

set_option maxHeartbeats 400000 in
/-- Relative two-product growth under any fixed positive nonconcentration
exponent and an independent entropy upper exponent below one. -/
theorem weak_product_growth (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → β ≤ τ →
        0 ≤ α → α ≤ 1 - ε → 1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          RealFiniteFrostman δ C τ A →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ ≤ dist a b) →
          (A.card : ℝ) ≤ δ ^ (-α - η) →
          CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-η) * (A.card : ℝ)) := by
  classical
  obtain ⟨ηU, rU, hηU, hrU, hrU1, hunit⟩ := weak_unit_product_growth ε β hε hβ
  let g := min ηU 1
  have hg : 0 < g := lt_min hηU (by norm_num)
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgη : g ≤ ηU := min_le_left _ _
  let κ := g / 100000
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκg : κ ≤ g / 10000 := by dsimp [κ]; linarith
  have hκ1 : κ ≤ 1 / 10000 := by dsimp [κ]; linarith
  let b := min β 1
  let η := κ * b
  have hb : 0 < b := lt_min hβ (by norm_num)
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbβ : b ≤ β := min_le_left _ _
  have hη : 0 < η := mul_pos hκ hb
  have hηκ : η ≤ κ := by dsimp [η]; nlinarith
  obtain ⟨dC, hdC, hdC1, hcut⟩ := exists_monomial_bound 128 (a := κ) (b := 0) hκ
  obtain ⟨dR, hdR, hdR1, hscale⟩ := exists_monomial_bound (1 / rU)
    (a := 1 - 200 * κ) (b := 0) (by linarith)
  refine ⟨η, min dC dR, hη, lt_min hdC hdR, (min_le_left _ _).trans hdC1, ?_⟩
  intro δ τ α C hδ hδs hτ hα0 hα hC hCb A hAne hAb hAF hsep hAc m cc hcov
  have hδ1 : δ ≤ 1 := (hδs.trans (min_le_left _ _)).trans hdC1
  have hsmall : 128 * δ ^ κ ≤ 1 := by
    simpa only [Real.rpow_zero] using hcut δ hδ (hδs.trans (min_le_left _ _))
  have hδlt : δ < 1 := by
    by_contra hh
    have heq : δ = 1 := le_antisymm hδ1 (le_of_not_gt hh)
    simp only [heq, Real.one_rpow] at hsmall
    norm_num at hsmall
  have hCbκ : C ≤ δ ^ (-κ) := hCb.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hAcκ : (A.card : ℝ) ≤ δ ^ (-α - κ) := hAc.trans
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hδq : δ ≤ δ ^ (100 * κ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : 100 * κ ≤ 1)
  have hpairbudget : C * (δ ^ (100 * κ)) ^ τ < 1 := by
    have hκτ := mul_le_mul_of_nonneg_left (hbβ.trans hτ) hκ.le
    calc
      C * (δ ^ (100 * κ)) ^ τ ≤ δ ^ (-η) * (δ ^ (100 * κ)) ^ τ := by gcongr
      _ = δ ^ (100 * κ * τ - η) := by rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [η] at *; nlinarith)
      _ < 1 := Real.rpow_lt_one hδ.le hδlt hη
  obtain ⟨c, hc, d, hd, hcd⟩ := hAF.exists_separated_pair hAne hδq hpairbudget
  let t := A.max' hAne
  have htA : t ∈ A := Finset.max'_mem A hAne
  have hmax (a : ℝ) (ha : a ∈ A) : a ≤ t := Finset.le_max' A a ha
  have hsize : δ ^ (100 * κ) ≤ t := hcd.trans (abs_le.mpr
    ⟨by linarith [(hAb c hc).1, hmax d hd], by linarith [(hAb d hd).1, hmax c hc]⟩)
  have ht : 0 < t := (Real.rpow_pos_of_pos hδ _).trans_le hsize
  have ht1 : t ≤ 1 := (hAb t htA).2
  obtain ⟨B, hBA, htB, hBsep, hBcount⟩ := real_pinned_coarse_subset A hδ
    (div_pos hδ ht) htA hsep
  have hBN : t * (A.card : ℝ) ≤ 4 * (B.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hBcount ht.le
    have hid : t * (2 * (δ / t) / δ + 2) = 2 + 2 * t := by field_simp <;> ring
    rw [← mul_assoc, hid] at hh
    have hh' := mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
    nlinarith
  let d₀ := δ ^ (101 * κ)
  have hd₀ : 0 < d₀ := Real.rpow_pos_of_pos hδ _
  have hretain : d₀ * (A.card : ℝ) ≤ (B.card : ℝ) := by
    have hq : 4 * d₀ ≤ t := by
      calc
        4 * d₀ = (4 * δ ^ κ) * δ ^ (100 * κ) := by
          rw [mul_assoc, ← Real.rpow_add hδ]; dsimp [d₀]; congr 1; ring
        _ ≤ 1 * δ ^ (100 * κ) := mul_le_mul_of_nonneg_right (by nlinarith [Real.rpow_pos_of_pos hδ κ])
          (Real.rpow_nonneg hδ.le _)
        _ ≤ t := by simpa only [one_mul] using hsize
    have hh := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    nlinarith
  have hd₀1 : d₀ ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hBF := hAF.subset hδ (by linarith) hd₀ hBA hretain
  let S := B.image (fun a => a / t)
  have hinj : Function.Injective (fun a : ℝ => a / t) := fun _ _ hab => (div_left_inj' ht.ne').mp hab
  have hScard : S.card = B.card := Finset.card_image_of_injective _ hinj
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_image.mpr ⟨t, htB, div_self ht.ne'⟩
  have hSb (b : ℝ) (hb : b ∈ S) : b ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨div_nonneg (hAb a (hBA ha)).1 ht.le, (div_le_one ht).mpr (hmax a (hBA ha))⟩
  let ρ := δ / t ^ 2
  have hρ : 0 < ρ := div_pos hδ (by positivity)
  have hρbound : ρ ≤ δ ^ (1 - 200 * κ) := product_normalized_mesh_upper hδ ht hsize
  have hρU : ρ ≤ rU := by
    apply hρbound.trans
    have hh := hscale δ hδ (hδs.trans (min_le_right _ _))
    rw [Real.rpow_zero] at hh
    have hh' : δ ^ (1 - 200 * κ) / rU ≤ 1 := by convert hh using 1 <;> ring
    have hh'' := (div_le_iff₀ hrU).mp hh'
    simpa only [one_mul] using hh''
  have hρ1 : ρ ≤ 1 := hρU.trans hrU1
  have hscale' : δ ≤ t * ρ := by
    have hid : t * ρ = δ / t := by dsimp [ρ]; field_simp
    rw [hid]
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have hSF : RealFiniteFrostman ρ (C / d₀) τ S :=
    hBF.div_image hδ ht ht1 (by positivity) (by linarith) hscale'
  have hSsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ dist a b := by
    intro a ha b hb hne
    change a ∈ B.image (fun a => a / t) at ha
    change b ∈ B.image (fun a => a / t) at hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hh := hBsep u hu v hv (fun huv => hne (huv ▸ rfl))
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos ht]
    have hdiv := div_le_div_of_nonneg_right hh ht.le
    convert hdiv using 1 <;> dsimp [ρ] <;> field_simp <;> ring
  have hnum := relative_normalized_bounds hδ hδ1 hρ hρbound hκ hg hg1 hκg hα0 (by linarith : α ≤ 1)
  have hCρ : C / d₀ ≤ ρ ^ (-ηU) := by
    calc
      C / d₀ ≤ δ ^ (-κ) / δ ^ (101 * κ) := div_le_div_of_nonneg_right hCbκ hd₀.le
      _ = δ ^ (-(102 * κ)) := by rw [← Real.rpow_sub hδ]; congr 1; ring
      _ ≤ ρ ^ (-g) := hnum.1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hSupper : (S.card : ℝ) ≤ ρ ^ (-α - ηU) := by
    calc
      (S.card : ℝ) = (B.card : ℝ) := by rw [hScard]
      _ ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hBA
      _ ≤ δ ^ (-α - κ) := hAcκ
      _ ≤ ρ ^ (-α - g) := hnum.2.1
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hCS : 1 ≤ C / d₀ := (le_div_iff₀ hd₀).mpr (by linarith)
  have hcoverB := Covers.div_product_sum ht (hcov.mono_set (Finset.add_subset_add
    (Finset.mul_subset_mul hBA hBA) (Finset.mul_subset_mul hBA hBA)))
  have hcount := hunit ρ τ α (C / d₀) hρ hρU hτ hα hCS hCρ S hS1 hSb hSF hSsep hSupper m _ hcoverB
  calc
    δ ^ (-η) * (A.card : ℝ) ≤ δ ^ (-κ) * (A.card : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (Nat.cast_nonneg _)
    _ ≤ (ρ ^ (-g) * d₀) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right hnum.2.2 (Nat.cast_nonneg _)
    _ ≤ ρ ^ (-g) * (S.card : ℝ) := by rw [hScard, mul_assoc]; gcongr
    _ ≤ ρ ^ (-ηU) * (S.card : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := hcount

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.scalar_enlargement_grows, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarGrowth.lean:14-71, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
open scoped Pointwise

/-- A net covering both additive and product enlargements must grow. The
Frostman hypothesis on the original summand is enough; none is assumed
on the set being enlarged. -/
theorem scalar_enlargement_grows (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ η g δ₀ : ℝ, 0 < η ∧ 0 < g ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ α : ℝ, 0 < δ → δ ≤ δ₀ → 0 ≤ α → α ≤ 1 - ε →
        ∀ R S U : Finset ℝ, R.Nonempty → S.Nonempty →
          (∀ r ∈ R, r ∈ Set.Icc (0 : ℝ) 1) →
          (∀ a ∈ R, ∀ b ∈ R, a ≠ b → δ ≤ dist a b) →
          (R.card : ℝ) ≤ δ ^ (-α - η) →
          RealFiniteFrostman δ (δ ^ (-g)) β S →
          RealCoverBound (2 * δ) (R + S) (U.card : ℝ) →
          RealCoverBound (2 * δ) (R * R + R * R) (U.card : ℝ) →
          δ ^ (-g) * (R.card : ℝ) ≤ (U.card : ℝ) := by
  obtain ⟨η, r₀, hη, hr₀, hr₀1, hprod⟩ := weak_product_growth ε β hε hβ
  let g := η / 4
  have hg : 0 < g := by dsimp [g]; positivity
  obtain ⟨d, hd, hd1, hcut⟩ := exists_power_bound 144 hg
  refine ⟨η, g, min r₀ (min d (1 / 2)), hη, hg, by positivity,
    (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)), ?_⟩
  intro δ α hδ hδs hα0 hα R S U hR hS hRb hRsep hRcard hSF hsum hmul
  have hδr : δ ≤ r₀ := hδs.trans (min_le_left _ _)
  have hδd : δ ≤ d := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδlt : δ < 1 := lt_of_le_of_lt
    (hδs.trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
  have hδ1 : δ ≤ 1 := hδlt.le
  have hconst : 144 ≤ δ ^ (-g) := hcut δ hδ hδd
  have hp : 0 < δ ^ (-g) := Real.rpow_pos_of_pos hδ _
  by_contra hfail
  have hUc : (U.card : ℝ) ≤ δ ^ (-g) * (R.card : ℝ) := le_of_lt (lt_of_not_ge hfail)
  have hsum' : RealCoverBound (2 * δ) (R + S) (δ ^ (-g) * (R.card : ℝ)) :=
    hsum.mono Finset.Subset.rfl hUc
  have hRF := frostman_of_small_sum R S hδ hp hβ.le hβ1 hp.le hS hSF hRsep hsum'
  have hcoeff : 144 * δ ^ (-g) * δ ^ (-g) ≤ δ ^ (-η) := by
    calc
      _ ≤ δ ^ (-g) * δ ^ (-g) * δ ^ (-g) := by gcongr
      _ = δ ^ (-(3 * g)) := by rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [g]; linarith)
  have hRF' : RealFiniteFrostman δ (δ ^ (-η)) β R := hRF.weaken hδ hcoeff
  have hC : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hlower := hprod δ β α (δ ^ (-η)) hδ hδr le_rfl hα0 hα hC le_rfl R hR hRb hRF' hRsep hRcard
  obtain ⟨m, cc, hc, hm⟩ := hmul
  obtain ⟨n, centers, hcov, hn⟩ := hc.refine_radius hδ (by linarith : δ ≤ 2 * δ)
  have hn' : (n : ℝ) ≤ 6 * (U.card : ℝ) := by
    have hid : 2 * δ / δ = 2 := by field_simp
    rw [hid] at hn
    nlinarith
  have hlow := hlower n centers hcov
  have hupper : (n : ℝ) ≤ δ ^ (-(2 * g)) * (R.card : ℝ) := by
    calc
      (n : ℝ) ≤ 6 * (U.card : ℝ) := hn'
      _ ≤ δ ^ (-g) * (δ ^ (-g) * (R.card : ℝ)) := by gcongr; linarith
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hδ]; congr 2; ring
  have hRc : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr hR
  have hstrict : δ ^ (-(2 * g)) * (R.card : ℝ) < δ ^ (-η) * (R.card : ℝ) := by
    apply mul_lt_mul_of_pos_right _ hRc
    exact Real.rpow_lt_rpow_of_exponent_gt hδ hδlt (by dsimp [g]; linarith)
  exact (not_le_of_gt hstrict) (hlow.trans hupper)

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_separated_affine_window, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealSeparatedCounts.lean:46-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

/-- A narrow affine window contains few separated scalars when its slope
is bounded away from zero. -/
theorem real_separated_affine_window {δ q a b : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hq1 : q ≤ 1)
    (ha : q ≤ |a|) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    (hwindow : ∀ x ∈ S, |a * x + b| ≤ 2 * δ) :
    q * (S.card : ℝ) ≤ 6 := by
  have hap : 0 < |a| := hq.trans_le ha
  have hane : a ≠ 0 := abs_pos.mp hap
  have hball (x : ℝ) (hx : x ∈ S) : dist x (-b / a) ≤ 2 * δ / q := by
    rw [Real.dist_eq, show x - -b / a = (a * x + b) / a by field_simp; ring, abs_div]
    exact (div_le_div_of_nonneg_right (hwindow x hx) (abs_nonneg a)).trans
      (div_le_div_of_nonneg_left (by positivity) hq ha)
  have hh := real_separated_ball_card hδ (by positivity) S hsep hball
  have hm := mul_le_mul_of_nonneg_right hh hq.le
  have hid : (2 * (2 * δ / q) + 2 * δ) * q = (4 + 2 * q) * δ := by field_simp; ring
  rw [hid] at hm
  have hfinal : (q * (S.card : ℝ)) * δ ≤ 6 * δ := by
    nlinarith [mul_le_mul_of_nonneg_left hq1 hδ.le]
  exact (mul_le_mul_iff_left₀ hδ).mp hfinal

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.far_scalar_collision_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCollisionCounts.lean:92-101, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.collision_card_by_second_coordinates, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCollisionCounts.lean:15-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.real_separated_two_radius_card, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/RealSeparatedCounts.lean:40-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products

theorem real_separated_two_radius_card {δ c : ℝ} (hδ : 0 < δ) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    (hball : ∀ x ∈ S, dist x c ≤ 2 * δ) : (S.card : ℝ) ≤ 6 := by
  have hh := real_separated_ball_card hδ (by positivity) S hsep hball
  nlinarith

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.near_scalar_collision_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCollisionCounts.lean:31-90, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.relation_count_near_far, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/NearFarCounting.lean:30-72, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.small_projection_scalar_count, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/SmallProjectionScalars.lean:14-90, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_square_frostman_graph_projection.SP.small_scalar_card_power, obligation o223, Submission/Obl/wz_square_frostman_graph_projection/SP/ScalarCountPower.lean:12-63, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from workspace o157/x0572, commit 9dec67f2c5b299a992cba3feba903e42a6e4275b.
--     Ported from x0563 on o141, commit b3b5488; owned namespace renamed.
namespace Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products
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

end Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
