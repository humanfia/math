-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part12.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part11

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.dense_family_expansion, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseFamily.lean:188-446, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option maxHeartbeats 1000000 in
/-- **Projection gain for families of dense subsets of products.** If for every `t ∈ S` the
set `G t ⊆ A × B` has density `δ ^ κ`, then some `t ∈ S` has
`|{a + t b : (a, b) ∈ G t}|_δ ≥ δ ^ (-κ) |A|`. -/
theorem dense_family_expansion (ε : ℝ) (hε : 0 < ε) :
    ∃ κ δ₀ : ℝ, 0 < κ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-κ) →
        ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ B →
          Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') →
          (A.card : ℝ) ≤ δ ^ (-σ - κ) → (B.card : ℝ) ≤ δ ^ (-σ - κ) →
          ∀ G : ℝ → Finset (ℝ × ℝ), (∀ t ∈ S, G t ⊆ A ×ˢ B) →
            (∀ t ∈ S, δ ^ κ * (A.card : ℝ) * (B.card : ℝ) ≤ ((G t).card : ℝ)) →
            ∃ t ∈ S, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ
              ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(G t) : Set (ℝ × ℝ)))
              (δ ^ (-κ) * (A.card : ℝ)) := by
  classical
  obtain ⟨η, δ₁, hη, hδ₁, hδ₁1, hrect⟩ := rectangular_scalar_expansion ε hε
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (η / 200) (1 / 100) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min (by positivity) (by norm_num)
  have hκη : 200 * κ ≤ η := by
    have := min_le_left (η / 200) (1 / 100)
    rw [hκdef]
    linarith
  have hκ1 : κ ≤ 1 / 100 := by rw [hκdef]; exact min_le_right _ _
  obtain ⟨d1, hd1, hd11, hc1⟩ := exists_power_bound 2 hκ
  obtain ⟨d2, hd2, hd21, hc2⟩ := exists_power_bound 2304 (show 0 < η - 5 * κ by linarith)
  obtain ⟨d3, hd3, hd31, hc3⟩ :=
    exists_power_bound (6 * transferConst + 1) (show 0 < 99 * κ by positivity)
  refine ⟨κ, min δ₁ (min d1 (min d2 d3)), hκ,
    lt_min hδ₁ (lt_min hd1 (lt_min hd2 hd3)), (min_le_left _ _).trans hδ₁1, ?_⟩
  intro δ σ C hδ hδs hσ hσmax hC hCb A B S hA hB hS hSunit hAF hBF hSF hAsep hBsep
    hAc hBc G hGAB hdense
  have hδ₁' : δ ≤ δ₁ := hδs.trans (min_le_left _ _)
  have hδd1 : δ ≤ d1 := hδs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd2 : δ ≤ d2 :=
    hδs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδd3 : δ ≤ d3 :=
    hδs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ1 : δ ≤ 1 := hδ₁'.trans hδ₁1
  by_contra hnone
  push Not at hnone
  -- trim the scalars away from zero
  have hc0 : δ ≤ δ ^ (4 * κ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show 4 * κ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have htrim : C * (δ ^ (4 * κ)) ^ σ ≤ 1 / 2 := by
    have h1 : (δ ^ (4 * κ)) ^ σ ≤ δ ^ (2 * κ) := by
      rw [← Real.rpow_mul hδ.le]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith)
    have h2 : C * (δ ^ (4 * κ)) ^ σ ≤ δ ^ (-κ) * δ ^ (2 * κ) :=
      mul_le_mul hCb h1 (by positivity) (by positivity)
    have h3 : δ ^ (-κ) * δ ^ (2 * κ) = δ ^ κ := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    have h4 : δ ^ κ ≤ 1 / 2 := by
      have h := hc1 δ hδ hδd1
      have hp : 0 < δ ^ κ := Real.rpow_pos_of_pos hδ κ
      rw [Real.rpow_neg hδ.le] at h
      rw [le_inv_comm₀ (by norm_num) hp] at h
      linarith
    linarith
  obtain ⟨S', hS'S, hS'ne, hS'low, hS'card, hS'F⟩ :=
    hSF.trim_zero hδ (by linarith) hc0 hS (fun s hs => (hSunit s hs).1) htrim
  have hα : (0 : ℝ) < δ ^ κ := Real.rpow_pos_of_pos hδ κ
  have hnA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hnB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hnBl : 1 ≤ (B.card : ℝ) * C * δ ^ σ := by
    have h := hBF.grid_card_lower hδ hB
    have hle : ((B.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_image_le
    have : ((B.image (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ)).card : ℝ) * C * δ ^ σ ≤ (B.card : ℝ) * C * δ ^ σ := by
      gcongr
    linarith
  have hratio := factor_ratio_budget hδ hCb hnA hnB hAc hnBl
  -- for every scalar, a product with a small projection
  have hdata : ∀ t ∈ S', ∃ At ⊆ A, ∃ Bt ⊆ B, δ ^ κ * (A.card : ℝ) / 6 ≤ (At.card : ℝ) ∧
      δ ^ κ * (B.card : ℝ) / 4 ≤ (Bt.card : ℝ) ∧
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (At + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t Bt) (23887872 * δ ^ (-(14 * κ)) * A.card) := by
    intro t ht
    have htS : t ∈ S := hS'S ht
    have ht0 : δ ^ (4 * κ) ≤ t := hS'low t ht
    have htpos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hδ _) ht0
    have ht1 : t ≤ 1 := (hSunit t htS).2
    obtain ⟨A', hA'A, B', hB'B, hA'c, hB'c, hpaths⟩ :=
      bsg_path_lemma A B (G t) (hGAB t htS) hA hB hα (hdense t htS)
    obtain ⟨m, c, hcov, hm⟩ : ∃ (m : ℕ) (c : Fin m → ℝ),
        Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(G t) : Set (ℝ × ℝ))) c ∧
          (m : ℝ) < δ ^ (-κ) * (A.card : ℝ) := by
      have h := hnone t htS
      unfold Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower at h
      push Not at h
      exact h
    have hcover := path_projection_cover A B (G t) A' B' hδ htpos ht1
      (show 0 < (δ ^ κ) ^ 5 * (A.card : ℝ) * (B.card : ℝ) / 3072 by positivity)
      hAsep hBsep hpaths c hcov
    refine ⟨A', hA'A, B', hB'B, hA'c, hB'c, hcover.mono subset_rfl ?_⟩
    have e5 : (δ ^ κ) ^ 5 = δ ^ (5 * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 1
      push_cast
      ring
    rw [e5]
    exact path_cover_budget hδ hnA hnB hratio (Nat.cast_nonneg m) hm.le ht0
  choose! Af hAfA Bf hBfB hAfc hBfc hAfcov using hdata
  -- a popular scalar
  have hfam : ∀ t ∈ S', δ ^ (2 * κ) / 24 * (A.card : ℝ) * (B.card : ℝ) ≤
      ((Af t).card : ℝ) * ((Bf t).card : ℝ) := by
    intro t ht
    have h := mul_le_mul (hAfc t ht) (hBfc t ht) (by positivity) (Nat.cast_nonneg _)
    have e : δ ^ (2 * κ) = δ ^ κ * δ ^ κ := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    rw [e]
    calc δ ^ κ * δ ^ κ / 24 * (A.card : ℝ) * (B.card : ℝ) =
        δ ^ κ * (A.card : ℝ) / 6 * (δ ^ κ * (B.card : ℝ) / 4) := by ring
      _ ≤ _ := h
  obtain ⟨t₀, ht₀, S'', hS''S', hS''card, hover⟩ := popular_overlap S' A B Af Bf hS'ne hA hB
    hAfA hBfB (show 0 < δ ^ (2 * κ) / 24 by positivity) hfam
  have hA₀ne : (Af t₀).Nonempty := Finset.card_pos.mp (by
    have h := hAfc t₀ ht₀
    have h' : (0 : ℝ) < (Af t₀).card := lt_of_lt_of_le (by positivity) h
    exact_mod_cast h')
  have hB₀ne : (Bf t₀).Nonempty := Finset.card_pos.mp (by
    have h := hBfc t₀ ht₀
    have h' : (0 : ℝ) < (Bf t₀).card := lt_of_lt_of_le (by positivity) h
    exact_mod_cast h')
  have hA₀sep : ∀ x ∈ Af t₀, ∀ y ∈ Af t₀, x ≠ y → δ ≤ dist x y :=
    fun x hx y hy hne => hAsep x (hAfA t₀ ht₀ hx) y (hAfA t₀ ht₀ hy) hne
  have hB₀sep : ∀ x ∈ Bf t₀, ∀ y ∈ Bf t₀, x ≠ y → δ ≤ dist x y :=
    fun x hx y hy hne => hBsep x (hBfB t₀ ht₀ hx) y (hBfB t₀ ht₀ hy) hne
  -- transfer the small projections to `Af t₀ × Bf t₀`
  have htrans : ∀ t ∈ S'', Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound δ (Af t₀ + Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage t (Bf t₀))
      (transferConst * δ ^ (-(100 * κ)) * A.card) := by
    intro t ht
    have htS' : t ∈ S' := hS''S' ht
    have hτ : 0 < δ ^ (4 * κ) := Real.rpow_pos_of_pos hδ _
    have hab := hover t ht
    have h := projection_transfer hδ hτ (hS'low t₀ ht₀) (hSunit t₀ (hS'S ht₀)).2
      (hS'low t htS') (hSunit t (hS'S htS')).2
      (show 0 < (δ ^ (2 * κ) / 24) ^ 2 * (A.card : ℝ) / 2 by positivity)
      (show 0 < (δ ^ (2 * κ) / 24) ^ 2 * (B.card : ℝ) / 2 by positivity)
      hA₀ne hB₀ne hA₀sep hB₀sep (hAfcov t₀ ht₀) (hAfcov t htS') hab.1 hab.2
    apply h.mono subset_rfl
    have hb := transfer_budget hδ hnA hnB hratio (hAfc t₀ ht₀) (hBfc t₀ ht₀)
    have hpos : 0 < (δ ^ (4 * κ)) ^ 4 * ((δ ^ (2 * κ) / 24) ^ 2 * (A.card : ℝ) / 2) *
        ((δ ^ (2 * κ) / 24) ^ 2 * (B.card : ℝ) / 2) := by positivity
    calc 241864704 * (23887872 * δ ^ (-(14 * κ)) * (A.card : ℝ)) ^ 5 /
          ((δ ^ (4 * κ)) ^ 4 * ((δ ^ (2 * κ) / 24) ^ 2 * (A.card : ℝ) / 2) *
            ((δ ^ (2 * κ) / 24) ^ 2 * (B.card : ℝ) / 2) * ((Af t₀).card : ℝ) *
              ((Bf t₀).card : ℝ))
        ≤ transferConst * δ ^ (-(100 * κ)) * (A.card : ℝ) := hb
      _ = _ := rfl
  -- the frostman constants of the popular product and scalars
  have hκpos : 1 ≤ δ ^ (-κ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hκ4pos : 1 ≤ δ ^ (-(4 * κ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hκle : δ ^ (-κ) ≤ δ ^ (-(4 * κ)) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  set C' := 2304 * C * δ ^ (-(4 * κ)) with hC'def
  have hC'1 : 1 ≤ C' := by
    rw [hC'def]
    nlinarith
  have hC'η : C' ≤ δ ^ (-η) := by
    have h1 : C' ≤ 2304 * δ ^ (-κ) * δ ^ (-(4 * κ)) := by
      rw [hC'def]
      gcongr
    have h2 : 2304 * δ ^ (-κ) * δ ^ (-(4 * κ)) = 2304 * δ ^ (-(5 * κ)) := by
      rw [mul_assoc, ← Real.rpow_add hδ]
      congr 2
      ring
    have h3 : 2304 * δ ^ (-(5 * κ)) ≤ δ ^ (-(η - 5 * κ)) * δ ^ (-(5 * κ)) :=
      mul_le_mul_of_nonneg_right (hc2 δ hδ hδd2) (by positivity)
    have h4 : δ ^ (-(η - 5 * κ)) * δ ^ (-(5 * κ)) = δ ^ (-η) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    linarith
  have hAF₀ : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C' σ (Af t₀) := by
    have h := hAF.subset hδ (by linarith) (show 0 < δ ^ κ / 6 by positivity) (hAfA t₀ ht₀)
      (by have := hAfc t₀ ht₀; linarith)
    apply RealFiniteFrostman.weaken (C := C / (δ ^ κ / 6)) h hδ
    have e1 : C / (δ ^ κ / 6) = 6 * C * δ ^ (-κ) := by
      rw [Real.rpow_neg hδ.le]
      field_simp
    rw [e1, hC'def]
    have h1 : 6 * C * δ ^ (-κ) ≤ 6 * C * δ ^ (-(4 * κ)) :=
      mul_le_mul_of_nonneg_left hκle (by positivity)
    nlinarith
  have hBF₀ : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C' σ (Bf t₀) := by
    have h := hBF.subset hδ (by linarith) (show 0 < δ ^ κ / 4 by positivity) (hBfB t₀ ht₀)
      (by have := hBfc t₀ ht₀; linarith)
    apply RealFiniteFrostman.weaken (C := C / (δ ^ κ / 4)) h hδ
    have e1 : C / (δ ^ κ / 4) = 4 * C * δ ^ (-κ) := by
      rw [Real.rpow_neg hδ.le]
      field_simp
    rw [e1, hC'def]
    have h1 : 4 * C * δ ^ (-κ) ≤ 4 * C * δ ^ (-(4 * κ)) :=
      mul_le_mul_of_nonneg_left hκle (by positivity)
    nlinarith
  have hSF'' : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C' σ S'' := by
    have hc2' : (δ ^ (2 * κ) / 24) ^ 2 / 2 = δ ^ (4 * κ) / 1152 := by
      have e : (δ ^ (2 * κ)) ^ 2 = δ ^ (4 * κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
        congr 1
        push_cast
        ring
      rw [div_pow, e]
      ring
    have h := hS'F.subset hδ (by linarith) (show 0 < δ ^ (4 * κ) / 1152 by positivity) hS''S'
      (by rw [← hc2']; linarith)
    apply RealFiniteFrostman.weaken (C := 2 * C / (δ ^ (4 * κ) / 1152)) h hδ
    apply le_of_eq
    rw [hC'def, Real.rpow_neg hδ.le]
    field_simp
    ring
  have hS''ne : S''.Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (0 : ℝ) < S'.card := by exact_mod_cast hS'ne.card_pos
    have : (0 : ℝ) < S''.card := lt_of_lt_of_le (by positivity) hS''card
    exact_mod_cast this
  have hcardη (X : Finset ℝ) (hXA : (X.card : ℝ) ≤ δ ^ (-σ - κ)) :
      (X.card : ℝ) ≤ δ ^ (-σ - η) :=
    hXA.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  obtain ⟨t, htS'', hlower⟩ := hrect δ σ C' hδ hδ₁' hσ hσmax hC'1 hC'η (Af t₀) (Bf t₀) S''
    hA₀ne hB₀ne hS''ne (fun s hs => hSunit s (hS'S (hS''S' hs))) hAF₀ hBF₀ hSF''
    hA₀sep hB₀sep
    (hcardη _ ((show ((Af t₀).card : ℝ) ≤ A.card by
      exact_mod_cast Finset.card_le_card (hAfA t₀ ht₀)).trans hAc))
    (hcardη _ ((show ((Bf t₀).card : ℝ) ≤ B.card by
      exact_mod_cast Finset.card_le_card (hBfB t₀ ht₀)).trans hBc))
  rw [rectangular_projection_image] at hlower
  obtain ⟨n, cc, hcc, hn⟩ := htrans t htS''
  have hlow := hlower n cc hcc
  -- numeric contradiction
  have hA₀c := hAfc t₀ ht₀
  have hR : δ ^ (-(199 * κ)) * (A.card : ℝ) / 6 ≤ δ ^ (-η) * ((Af t₀).card : ℝ) := by
    have h1 : δ ^ (-(200 * κ)) ≤ δ ^ (-η) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have h2 : δ ^ (-(200 * κ)) * (δ ^ κ * (A.card : ℝ) / 6) ≤ δ ^ (-η) * ((Af t₀).card : ℝ) :=
      mul_le_mul h1 hA₀c (by positivity) (by positivity)
    have e : δ ^ (-(200 * κ)) * (δ ^ κ * (A.card : ℝ) / 6) =
        δ ^ (-(199 * κ)) * (A.card : ℝ) / 6 := by
      have e' : δ ^ (-(200 * κ)) * δ ^ κ = δ ^ (-(199 * κ)) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
      calc δ ^ (-(200 * κ)) * (δ ^ κ * (A.card : ℝ) / 6) =
          δ ^ (-(200 * κ)) * δ ^ κ * (A.card : ℝ) / 6 := by ring
        _ = δ ^ (-(199 * κ)) * (A.card : ℝ) / 6 := by rw [e']
    linarith
  have hcmp := family_final_budget hδ hnA (hc3 δ hδ hδd3)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_familyExpansionAt, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:33-35, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem exists_familyExpansionAt (ε : ℝ) (hε : 0 < ε) :
    ∃ κ δ₀ : ℝ, 0 < κ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ FamilyExpansionAt ε κ δ₀ :=
  dense_family_expansion ε hε

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.abs_alongCoord_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:28-33, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem abs_alongCoord_le {n p₀ q : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hn : ‖n‖ = 1) (hq : ‖q - p₀‖ ≤ 8) :
    |alongCoord n p₀ q| ≤ 8 := by
  unfold alongCoord
  calc |inner ℝ (q - p₀) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| ≤ ‖q - p₀‖ * ‖Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n‖ := abs_real_inner_le_norm _ _
    _ = ‖q - p₀‖ := by rw [perp_norm, hn, mul_one]
    _ ≤ 8 := hq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.between_bounds, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:73-85, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem between_bounds {h h₁ h₂ : ℝ} (hbet : 0 ≤ (h - h₁) * (h₂ - h))
    (hcl : |h - h₁| ≤ |h₂ - h|) :
    |h₂ - h| ≤ |h₂ - h₁| ∧ |h₂ - h₁| ≤ 2 * |h₂ - h| ∧ 0 ≤ (h₂ - h₁) * (h₂ - h) := by
  have e : h₂ - h₁ = (h₂ - h) + (h - h₁) := by ring
  refine ⟨?_, ?_, ?_⟩
  · apply sq_le_sq.mp
    rw [e]
    nlinarith [sq_nonneg (h - h₁)]
  · rw [e]
    calc |h₂ - h + (h - h₁)| ≤ |h₂ - h| + |h - h₁| := abs_add_le _ _
      _ ≤ 2 * |h₂ - h| := by linarith
  · rw [e]
    nlinarith [sq_nonneg (h₂ - h)]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.bush_card_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:59-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bush_card_le {r K : ℝ} {E : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hE : HalfBush r K E) (hr : 0 < r)
    (hr2 : r ≤ 2) : (E.card : ℝ) ≤ K * (2 / r) ^ (1 / 2 : ℝ) := by
  obtain ⟨hunit, _, hKT⟩ := hE
  let u : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have h := hKT u hu 2 hr2
  have hfil : E.filter (fun e => dist e u ≤ 2) = E := by
    apply Finset.filter_true_of_mem
    intro e he
    calc dist e u ≤ ‖e‖ + ‖u‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ = 2 := by rw [hunit e he, hu]; norm_num
  rw [hfil] at h
  exact h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cotNormal, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:25-26, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The cotangent of a unit normal `e` relative to the frame `(Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n, n)`. -/
noncomputable def cotNormal (n e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ℝ := -(inner ℝ e n) / inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.frame_sq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:52-56, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem frame_sq {n : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hn : ‖n‖ = 1) (e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (he : ‖e‖ = 1) :
    inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) ^ 2 + inner ℝ e n ^ 2 = 1 := by
  have h := inner_sq_add_perp_inner_sq e n
  rw [he, hn] at h
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.inner_frame, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:37-50, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Expansion of an inner product in the orthonormal frame `(Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n, n)`. -/
theorem inner_frame {n : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hn : ‖n‖ = 1) (x y : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    inner ℝ x y = inner ℝ x (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) * inner ℝ y (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) + inner ℝ x n * inner ℝ y n := by
  have hn2 : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq n
    rw [hn, Fin.sum_univ_two] at h
    linarith
  simp only [plane_inner, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp]
  simp
  have e : (x 0 * y 0 + x 1 * y 1) * (n 0 ^ 2 + n 1 ^ 2) =
      (-(x 0 * n 1) + x 1 * n 0) * (-(y 0 * n 1) + y 1 * n 0) +
        (x 0 * n 0 + x 1 * n 1) * (y 0 * n 0 + y 1 * n 1) := by ring
  rw [hn2, mul_one] at e
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cotNormal_expanding, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:175-233, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `cotNormal` is expanding on each half circle: for unit normals with
`⟪e, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n⟫, ⟪e', Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n⟫ ≥ c'`, `c' ‖e - e'‖ ≤ |cot e - cot e'|`. -/
theorem cotNormal_expanding {n e e' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {c' : ℝ} (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (hc' : 0 < c') (hw : c' ≤ inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n))
    (hw' : c' ≤ inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)) :
    c' * ‖e - e'‖ ≤ |cotNormal n e - cotNormal n e'| := by
  have hs := frame_sq hn e he
  have hs' := frame_sq hn e' he'
  set a := inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)
  set b := inner ℝ e n
  set a' := inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)
  set b' := inner ℝ e' n
  have ha : 0 < a := hc'.trans_le hw
  have ha' : 0 < a' := hc'.trans_le hw'
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have ha1' : a' ≤ 1 := by nlinarith [sq_nonneg b']
  -- ‖e - e'‖² in the frame
  have hnorm : ‖e - e'‖ ^ 2 = (a - a') ^ 2 + (b - b') ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_frame hn]
    simp only [inner_sub_left]
    ring
  have hcot : cotNormal n e - cotNormal n e' = (a * b' - a' * b) / (a * a') := by
    simp only [cotNormal]
    change -b / a - -b' / a' = (a * b' - a' * b) / (a * a')
    field_simp
    ring
  -- the Lagrange identity: (a b' - a' b)² = ‖e - e'‖² ‖e + e'‖² / 4
  have e1 : (a - a') ^ 2 + (b - b') ^ 2 = 2 - 2 * (a * a' + b * b') := by
    linear_combination hs + hs'
  have e2 : (a + a') ^ 2 + (b + b') ^ 2 = 2 + 2 * (a * a' + b * b') := by
    linear_combination hs + hs'
  have hlag : (a * b' - a' * b) ^ 2 =
      ((a - a') ^ 2 + (b - b') ^ 2) * ((a + a') ^ 2 + (b + b') ^ 2) / 4 := by
    have h1 : (a * b' - a' * b) ^ 2 =
        (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) - (a * a' + b * b') ^ 2 := by ring
    rw [h1, hs, hs', e1, e2]
    ring
  have hsum : 4 * c' ^ 2 ≤ (a + a') ^ 2 + (b + b') ^ 2 := by
    have h2 : 2 * c' ≤ a + a' := by linarith
    have h3 := mul_self_le_mul_self (by positivity) h2
    nlinarith [sq_nonneg (b + b')]
  have hdet : c' * ‖e - e'‖ ≤ |a * b' - a' * b| := by
    have hsq : (c' * ‖e - e'‖) ^ 2 ≤ (a * b' - a' * b) ^ 2 := by
      rw [hlag, mul_pow, hnorm]
      have hD : 0 ≤ (a - a') ^ 2 + (b - b') ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hsum hD
      nlinarith
    have h0 : 0 ≤ c' * ‖e - e'‖ := by positivity
    calc c' * ‖e - e'‖ = |c' * ‖e - e'‖| := (abs_of_nonneg h0).symm
      _ ≤ |a * b' - a' * b| := sq_le_sq.mp hsq
  rw [hcot, abs_div, abs_of_pos (mul_pos ha ha')]
  have haa : a * a' ≤ 1 := by nlinarith
  have hpos : 0 < a * a' := mul_pos ha ha'
  rw [le_div_iff₀ hpos]
  have h0 : 0 ≤ c' * ‖e - e'‖ := by positivity
  calc c' * ‖e - e'‖ * (a * a') ≤ c' * ‖e - e'‖ * 1 :=
        mul_le_mul_of_nonneg_left haa h0
    _ = c' * ‖e - e'‖ := mul_one _
    _ ≤ |a * b' - a' * b| := hdet

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cotNormal_neg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:235-237, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cotNormal_neg (n e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : cotNormal n (-e) = cotNormal n e := by
  simp only [cotNormal, inner_neg_left, neg_neg]
  rw [div_neg, neg_div]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cot_value_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:153-244, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Katz–Tao bushes give Frostman counts of their cotangents. -/
theorem cot_value_count {n : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {r K c' x R : ℝ} {E : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hn : ‖n‖ = 1)
    (hr : 0 < r) (hc' : 0 < c') (hK : 0 ≤ K) (hE : HalfBush r K E) (hR : r * c' ≤ 2 * R) :
    ((E.filter (fun e => c' ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| ∧ |cotNormal n e - x| ≤ R)).card : ℝ) ≤
      2 * K * (2 * R / (c' * r)) ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨hunit, _, hKT⟩ := hE
  set F := E.filter (fun e => c' ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| ∧ |cotNormal n e - x| ≤ R)
  set Fp := F.filter (fun e => 0 ≤ inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n))
  set Fm := F.filter (fun e => ¬ 0 ≤ inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n))
  have hsplit : (F.card : ℝ) = (Fp.card : ℝ) + (Fm.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have hRpos : 0 ≤ 2 * R / (c' * r) := by
    apply div_nonneg _ (by positivity)
    nlinarith [mul_pos hr hc']
  have hrad : r ≤ 2 * R / c' := by
    rw [le_div_iff₀ hc']
    linarith
  have hbound : ∀ e' ∈ E, ∀ G : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, G ⊆ E → (∀ e ∈ G, dist e e' ≤ 2 * R / c') →
      (G.card : ℝ) ≤ K * (2 * R / (c' * r)) ^ (1 / 2 : ℝ) := by
    intro e' he' G hGE hG
    have h := hKT e' (hunit e' he') (2 * R / c') hrad
    have hsub : G ⊆ E.filter (fun e => dist e e' ≤ 2 * R / c') := by
      intro e he
      exact Finset.mem_filter.mpr ⟨hGE he, hG e he⟩
    have hc : ((G.card : ℝ)) ≤ ((E.filter (fun e => dist e e' ≤ 2 * R / c')).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have e : 2 * R / c' / r = 2 * R / (c' * r) := by field_simp
    rw [e] at h
    linarith
  have hFp : (Fp.card : ℝ) ≤ K * (2 * R / (c' * r)) ^ (1 / 2 : ℝ) := by
    rcases Fp.eq_empty_or_nonempty with h0 | ⟨e', he'⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hK (Real.rpow_nonneg hRpos _)
    · have he'F := (Finset.mem_filter.mp he').1
      have he'E := (Finset.mem_filter.mp he'F).1
      apply hbound e' he'E Fp (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
      intro e he
      have heF := Finset.mem_filter.mp he
      have heE := Finset.mem_filter.mp heF.1
      have hw : c' ≤ inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) := by
        have := heE.2.1
        rwa [abs_of_nonneg heF.2] at this
      have hw' : c' ≤ inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) := by
        have := (Finset.mem_filter.mp he'F).2.1
        rwa [abs_of_nonneg (Finset.mem_filter.mp he').2] at this
      have hexp := cotNormal_expanding hn (hunit e heE.1) (hunit e' he'E) hc' hw hw'
      have hcot : |cotNormal n e - cotNormal n e'| ≤ 2 * R := by
        have h1 := heE.2.2
        have h2 := (Finset.mem_filter.mp he'F).2.2
        have := abs_sub_le (cotNormal n e) x (cotNormal n e')
        rw [abs_sub_comm x] at this
        linarith
      rw [dist_eq_norm, le_div_iff₀ hc']
      linarith
  have hFm : (Fm.card : ℝ) ≤ K * (2 * R / (c' * r)) ^ (1 / 2 : ℝ) := by
    rcases Fm.eq_empty_or_nonempty with h0 | ⟨e', he'⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hK (Real.rpow_nonneg hRpos _)
    · have he'F := (Finset.mem_filter.mp he').1
      have he'E := (Finset.mem_filter.mp he'F).1
      apply hbound e' he'E Fm (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
      intro e he
      have heF := Finset.mem_filter.mp he
      have heE := Finset.mem_filter.mp heF.1
      have hneg : inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) < 0 := lt_of_not_ge heF.2
      have hneg' : inner ℝ e' (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) < 0 := lt_of_not_ge (Finset.mem_filter.mp he').2
      have hw : c' ≤ inner ℝ (-e) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) := by
        have := heE.2.1
        rw [abs_of_neg hneg] at this
        rwa [inner_neg_left]
      have hw' : c' ≤ inner ℝ (-e') (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) := by
        have := (Finset.mem_filter.mp he'F).2.1
        rw [abs_of_neg hneg'] at this
        rwa [inner_neg_left]
      have hexp := cotNormal_expanding hn (by rw [norm_neg]; exact hunit e heE.1)
        (by rw [norm_neg]; exact hunit e' he'E) hc' hw hw'
      rw [cotNormal_neg, cotNormal_neg] at hexp
      have hcot : |cotNormal n e - cotNormal n e'| ≤ 2 * R := by
        have h1 := heE.2.2
        have h2 := (Finset.mem_filter.mp he'F).2.2
        have := abs_sub_le (cotNormal n e) x (cotNormal n e')
        rw [abs_sub_comm x] at this
        linarith
      have e2 : ‖-e - -e'‖ = dist e e' := by
        rw [dist_eq_norm, ← norm_neg]
        congr 1
        abel
      rw [e2] at hexp
      rw [le_div_iff₀ hc']
      linarith
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cover_of_centers, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:246-257, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A covering by closed balls around the points of a finite set of centers. -/
theorem cover_of_centers {δ : ℝ} (C : Finset ℝ) (S : Set ℝ)
    (h : ∀ x ∈ S, ∃ c ∈ C, dist x c ≤ δ) :
    ∃ (m : ℕ) (cc : Fin m → ℝ), Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ S cc ∧ (m : ℝ) = (C.card : ℝ) := by
  classical
  let e := C.equivFin
  refine ⟨C.card, fun i => (e.symm i : ℝ), ?_, rfl⟩
  intro x hx
  obtain ⟨c, hc, hxc⟩ := h x hx
  refine Set.mem_iUnion.mpr ⟨e ⟨c, hc⟩, ?_⟩
  simp only [Equiv.symm_apply_apply, Metric.mem_closedBall]
  exact hxc

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.acrossCoord_sub, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:64-68, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem acrossCoord_sub (n p₀ q p : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    acrossCoord n p₀ q - acrossCoord n p₀ p = inner ℝ (q - p) n := by
  simp only [acrossCoord, ← inner_sub_left]
  congr 1
  abel

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.alongCoord_sub, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:58-62, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem alongCoord_sub (n p₀ q p : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    alongCoord n p₀ q - alongCoord n p₀ p = inner ℝ (q - p) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) := by
  simp only [alongCoord, ← inner_sub_left]
  congr 1
  abel

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.joined_cot, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:70-116, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin `q` near the line through `p` with normal `e` has `(X q - X p) / Y q` close to
the cotangent of `e`. -/
theorem joined_cot {n p₀ p q e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {r c c' : ℝ} (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (hc : 0 < c) (hc' : 0 < c')
    (hjoin : |inner ℝ (q - p) e| ≤ r) (hp : |acrossCoord n p₀ p| ≤ r)
    (hq : c ≤ |acrossCoord n p₀ q|) (hew : c' ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)|) :
    |cotNormal n e - (alongCoord n p₀ q - alongCoord n p₀ p) / acrossCoord n p₀ q| ≤
      2 * r / (c * c') := by
  have hY : acrossCoord n p₀ q ≠ 0 := by
    intro h
    rw [h, abs_zero] at hq
    linarith
  have hw : inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hew
    linarith
  have hexp := inner_frame hn (q - p) e
  rw [(alongCoord_sub n p₀ q p).symm, (acrossCoord_sub n p₀ q p).symm] at hexp
  have hen : |inner ℝ e n| ≤ 1 := by
    have := frame_sq hn e he
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n))]
  set X := alongCoord n p₀ q - alongCoord n p₀ p with hX
  set Yq := acrossCoord n p₀ q
  set Yp := acrossCoord n p₀ p
  set w := inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)
  set m := inner ℝ e n
  -- X w + Yq m = ⟪q - p, e⟫ + Yp m
  have hkey : cotNormal n e - X / Yq = -(inner ℝ (q - p) e + Yp * m) / (Yq * w) := by
    simp only [cotNormal]
    change -m / w - X / Yq = -(inner ℝ (q - p) e + Yp * m) / (Yq * w)
    rw [hexp]
    field_simp
    ring
  rw [hkey, abs_div, abs_neg, abs_mul]
  have hnum : |inner ℝ (q - p) e + Yp * m| ≤ 2 * r := by
    have h1 : |Yp * m| ≤ r := by
      rw [abs_mul]
      calc |Yp| * |m| ≤ r * 1 := mul_le_mul hp hen (abs_nonneg _) ((abs_nonneg _).trans hp)
        _ = r := mul_one r
    calc |inner ℝ (q - p) e + Yp * m| ≤ |inner ℝ (q - p) e| + |Yp * m| := abs_add_le _ _
      _ ≤ 2 * r := by linarith
  have hden : c * c' ≤ |Yq| * |w| := mul_le_mul hq hew hc'.le ((hc.le).trans hq)
  have hr : 0 ≤ r := (abs_nonneg _).trans hjoin
  calc |inner ℝ (q - p) e + Yp * m| / (|Yq| * |w|) ≤ 2 * r / (|Yq| * |w|) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 2 * r / (c * c') := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.normal_along_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CotFrame.lean:118-165, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A line through a pin near `ℓ₀` which passes near a point far from `ℓ₀` is not nearly
parallel to `ℓ₀`. -/
theorem normal_along_lower {n p₀ p q e : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {r c : ℝ} (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (hc : 0 < c) (hc16 : c ≤ 16) (hr : r ≤ c / 8)
    (hjoin : |inner ℝ (q - p) e| ≤ r) (hp : |acrossCoord n p₀ p| ≤ r)
    (hq : c ≤ |acrossCoord n p₀ q|) (hdist : ‖q - p‖ ≤ 16) :
    c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| := by
  by_contra hlt
  push Not at hlt
  have hexp := inner_frame hn (q - p) e
  rw [(alongCoord_sub n p₀ q p).symm, (acrossCoord_sub n p₀ q p).symm] at hexp
  have hsq := frame_sq hn e he
  set w := inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)
  set m := inner ℝ e n
  have hw2 : w ^ 2 ≤ (c / 64) ^ 2 := by
    have := abs_le_abs_of_nonneg (abs_nonneg w) hlt.le
    nlinarith [sq_abs w, abs_nonneg w]
  have hm : 1 / 2 ≤ |m| := by
    have hm2 : 1 / 4 ≤ m ^ 2 := by nlinarith
    nlinarith [sq_abs m, abs_nonneg m]
  have hX : |alongCoord n p₀ q - alongCoord n p₀ p| ≤ 16 := by
    rw [alongCoord_sub]
    calc |inner ℝ (q - p) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| ≤ ‖q - p‖ * ‖Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n‖ := abs_real_inner_le_norm _ _
      _ = ‖q - p‖ := by rw [perp_norm, hn, mul_one]
      _ ≤ 16 := hdist
  have hY : 7 * c / 8 ≤ |acrossCoord n p₀ q - acrossCoord n p₀ p| := by
    have := abs_sub_abs_le_abs_sub (acrossCoord n p₀ q) (acrossCoord n p₀ p)
    linarith
  have h1 : |(acrossCoord n p₀ q - acrossCoord n p₀ p) * m| ≥ 7 * c / 16 := by
    rw [abs_mul]
    nlinarith [abs_nonneg m]
  have h2 : |(alongCoord n p₀ q - alongCoord n p₀ p) * w| ≤ c / 4 := by
    rw [abs_mul]
    calc |alongCoord n p₀ q - alongCoord n p₀ p| * |w| ≤ 16 * (c / 64) :=
          mul_le_mul hX hlt.le (abs_nonneg _) (by norm_num)
      _ = c / 4 := by ring
  have h3 : |inner ℝ (q - p) e| ≥ 7 * c / 16 - c / 4 := by
    rw [hexp]
    have := abs_sub_abs_le_abs_sub ((acrossCoord n p₀ q - acrossCoord n p₀ p) * m)
      (-((alongCoord n p₀ q - alongCoord n p₀ p) * w))
    rw [abs_neg] at this
    have e2 : (acrossCoord n p₀ q - acrossCoord n p₀ p) * m -
        -((alongCoord n p₀ q - alongCoord n p₀ p) * w) =
        (alongCoord n p₀ q - alongCoord n p₀ p) * w +
          (acrossCoord n p₀ q - acrossCoord n p₀ p) * m := by ring
    rw [e2] at this
    linarith
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.abs_acrossCoord_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:35-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem abs_acrossCoord_le {n p₀ q : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hn : ‖n‖ = 1) (hq : ‖q - p₀‖ ≤ 8) :
    |acrossCoord n p₀ q| ≤ 8 := by
  unfold acrossCoord
  calc |inner ℝ (q - p₀) n| ≤ ‖q - p₀‖ * ‖n‖ := abs_real_inner_le_norm _ _
    _ = ‖q - p₀‖ := by rw [hn, mul_one]
    _ ≤ 8 := hq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.norm_le_frame, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:18-26, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem norm_le_frame {n : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hn : ‖n‖ = 1) (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    ‖v‖ ≤ |inner ℝ v (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| + |inner ℝ v n| := by
  have h := inner_frame hn v v
  rw [real_inner_self_eq_norm_sq] at h
  have h2 : ‖v‖ ^ 2 ≤ (|inner ℝ v (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| + |inner ℝ v n|) ^ 2 := by
    rw [h]
    nlinarith [abs_nonneg (inner ℝ v (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)), abs_nonneg (inner ℝ v n),
      sq_abs (inner ℝ v (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)), sq_abs (inner ℝ v n)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.pin_dist_le_of_cots, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:42-136, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin far from `ℓ₀` is a Lipschitz function of its two cotangents. -/
theorem pin_dist_le_of_cots {n p₀ q q' : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {h₁ h₂ c : ℝ} (hn : ‖n‖ = 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hgap : c ≤ |h₂ - h₁|) (hh₁ : |h₁| ≤ 8)
    (hq : c ≤ acrossCoord n p₀ q) (hq' : c ≤ acrossCoord n p₀ q')
    (hqb : ‖q - p₀‖ ≤ 8) (hqb' : ‖q' - p₀‖ ≤ 8) :
    dist q q' ≤ 1100 / c ^ 2 *
      (|(alongCoord n p₀ q - h₁) / acrossCoord n p₀ q -
          (alongCoord n p₀ q' - h₁) / acrossCoord n p₀ q'| +
        |(alongCoord n p₀ q - h₂) / acrossCoord n p₀ q -
          (alongCoord n p₀ q' - h₂) / acrossCoord n p₀ q'|) := by
  set X := alongCoord n p₀ q
  set Y := acrossCoord n p₀ q
  set X' := alongCoord n p₀ q'
  set Y' := acrossCoord n p₀ q'
  have hY : 0 < Y := hc.trans_le hq
  have hY' : 0 < Y' := hc.trans_le hq'
  have hY8 : Y ≤ 8 := (le_abs_self Y).trans (abs_acrossCoord_le hn hqb)
  have hY8' : Y' ≤ 8 := (le_abs_self Y').trans (abs_acrossCoord_le hn hqb')
  have hX8' : |X'| ≤ 8 := abs_alongCoord_le hn hqb'
  set Δα := (X - h₁) / Y - (X' - h₁) / Y'
  set Δβ := (X - h₂) / Y - (X' - h₂) / Y'
  have hgap' : 0 < |h₂ - h₁| := hc.trans_le hgap
  have hgne : h₂ - h₁ ≠ 0 := abs_pos.mp hgap'
  -- the across coordinates
  have hinv : (h₂ - h₁) * (1 / Y - 1 / Y') = Δα - Δβ := by
    simp only [Δα, Δβ]
    field_simp
    ring
  have hYY : |Y - Y'| ≤ 64 / c * (|Δα| + |Δβ|) := by
    have h1 : |1 / Y - 1 / Y'| ≤ (|Δα| + |Δβ|) / c := by
      rw [le_div_iff₀ hc]
      have h2 : |(h₂ - h₁) * (1 / Y - 1 / Y')| ≤ |Δα| + |Δβ| := by
        rw [hinv]
        exact abs_sub _ _
      rw [abs_mul] at h2
      calc |1 / Y - 1 / Y'| * c ≤ |1 / Y - 1 / Y'| * |h₂ - h₁| :=
            mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
        _ = |h₂ - h₁| * |1 / Y - 1 / Y'| := mul_comm _ _
        _ ≤ |Δα| + |Δβ| := h2
    have h3 : Y - Y' = -(Y * Y') * (1 / Y - 1 / Y') := by
      field_simp
      ring
    rw [h3, abs_mul, abs_neg, abs_of_pos (mul_pos hY hY')]
    calc Y * Y' * |1 / Y - 1 / Y'| ≤ 64 * ((|Δα| + |Δβ|) / c) := by
          apply mul_le_mul _ h1 (abs_nonneg _) (by norm_num)
          nlinarith
      _ = 64 / c * (|Δα| + |Δβ|) := by ring
  -- the along coordinates
  have hα' : |(X' - h₁) / Y'| ≤ 16 / c := by
    rw [abs_div, abs_of_pos hY', div_le_div_iff₀ hY' hc]
    have : |X' - h₁| ≤ 16 := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg (X' - h₁)]
  have hXX : |X - X'| ≤ 8 * |Δα| + 16 / c * (64 / c * (|Δα| + |Δβ|)) := by
    have e : X - X' = Δα * Y + (X' - h₁) / Y' * (Y - Y') := by
      simp only [Δα]
      field_simp
      ring
    rw [e]
    calc |Δα * Y + (X' - h₁) / Y' * (Y - Y')| ≤ |Δα * Y| + |(X' - h₁) / Y' * (Y - Y')| :=
          abs_add_le _ _
      _ = |Δα| * Y + |(X' - h₁) / Y'| * |Y - Y'| := by
          rw [abs_mul, abs_mul, abs_of_pos hY]
      _ ≤ 8 * |Δα| + 16 / c * (64 / c * (|Δα| + |Δβ|)) := by
          have h1 : |Δα| * Y ≤ 8 * |Δα| := by nlinarith [abs_nonneg Δα]
          have h2 : |(X' - h₁) / Y'| * |Y - Y'| ≤ 16 / c * (64 / c * (|Δα| + |Δβ|)) :=
            mul_le_mul hα' hYY (abs_nonneg _) (by positivity)
          linarith
  -- the distance
  have hd : dist q q' ≤ |X - X'| + |Y - Y'| := by
    rw [dist_eq_norm]
    have h := norm_le_frame hn (q - q')
    have e1 : inner ℝ (q - q') (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) = X - X' := (alongCoord_sub n p₀ q q').symm
    have e2 : inner ℝ (q - q') n = Y - Y' := (acrossCoord_sub n p₀ q q').symm
    rwa [e1, e2] at h
  have hsum : 0 ≤ |Δα| + |Δβ| := by positivity
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  calc dist q q' ≤ |X - X'| + |Y - Y'| := hd
    _ ≤ 8 * |Δα| + 16 / c * (64 / c * (|Δα| + |Δβ|)) + 64 / c * (|Δα| + |Δβ|) := by linarith
    _ ≤ (8 + 1024 / c ^ 2 + 64 / c) * (|Δα| + |Δβ|) := by
        have : 8 * |Δα| ≤ 8 * (|Δα| + |Δβ|) := by nlinarith [abs_nonneg Δβ]
        have e : 16 / c * (64 / c * (|Δα| + |Δβ|)) = 1024 / c ^ 2 * (|Δα| + |Δβ|) := by
          field_simp
          ring
        nlinarith
    _ ≤ 1100 / c ^ 2 * (|Δα| + |Δβ|) := by
        apply mul_le_mul_of_nonneg_right _ hsum
        have h1 : 8 ≤ 8 / c ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have h2 : 64 / c ≤ 64 / c ^ 2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
        have e : 1100 / c ^ 2 = 8 / c ^ 2 + 1024 / c ^ 2 + 64 / c ^ 2 + 4 / c ^ 2 := by ring
        have h4 : 0 ≤ 4 / c ^ 2 := by positivity
        linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.extend, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/FiniteWitness.lean:72-80, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Set Metric
section Compactness
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

omit [ProperSpace X] in
theorem Covers.extend {r : ℝ} {S : Set X} {n m : ℕ} {c : Fin n → X}
    (h : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers r S c) (hnm : n ≤ m) : ∃ d : Fin m → X, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers r S d := by
  classical
  let d : Fin m → X := fun j => if hj : j.val < n then c ⟨j.val, hj⟩ else Classical.arbitrary X
  refine ⟨d, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hx)
  refine Set.mem_iUnion.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hnm⟩, ?_⟩
  simpa [d, i.isLt] using hi

end Compactness
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.separated_card_mul_radius_sq_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CoarseCover.lean:9-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Set Metric MeasureTheory
open scoped BigOperators ENNReal NNReal
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The elementary disjoint-ball packing bound in the plane, with both radii
left explicit for later coarse-scale localization. -/
theorem separated_card_mul_radius_sq_le {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (S : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (c : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (hball : ∀ x ∈ S, dist x c ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) * δ ^ 2 ≤ (2 * R + δ) ^ 2 := by
  classical
  let μ : Measure Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane := Measure.addHaar
  have hh : 0 < δ / 2 := half_pos hδ
  have hbig : 0 < R + δ / 2 := add_pos_of_nonneg_of_pos hR hh
  have hd : Set.Pairwise (S : Set Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)
      (fun x y => Disjoint (Metric.ball x (δ / 2)) (Metric.ball y (δ / 2))) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ S, Metric.ball x (δ / 2)) ⊆ Metric.ball c (R + δ / 2) := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply Metric.ball_subset_ball'
    linarith [hball x hx]
  have hm : (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ 2) * μ (Metric.ball 0 1) ≤
      ENNReal.ofReal ((R + δ / 2) ^ 2) * μ (Metric.ball 0 1) := by
    calc
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ 2) * μ (Metric.ball 0 1) =
          μ (⋃ x ∈ S, Metric.ball x (δ / 2)) := by
        rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hh, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, finrank_euclideanSpace_fin,
          Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (Metric.ball c (R + δ / 2)) := measure_mono hsub
      _ = ENNReal.ofReal ((R + δ / 2) ^ 2) * μ (Metric.ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ hbig, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, finrank_euclideanSpace_fin]
  have hm' : (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ 2) ≤
      ENNReal.ofReal ((R + δ / 2) ^ 2) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hm
  have hr := ENNReal.toReal_le_of_le_ofReal (sq_nonneg (R + δ / 2)) hm'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sq_nonneg (δ / 2))] at hr
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.plane_closedBall_radius_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/PlaneCover.lean:10-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Set Metric
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A plane ball admits a finer cover with the expected quadratic cost. -/
theorem plane_closedBall_radius_cover {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ n : ℕ, (n : ℝ) ≤ 9 * (R / r) ^ 2 ∧
      ∀ c : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, ∃ d : Fin n → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers r (Metric.closedBall c R) d := by
  classical
  let B : ℝ := 9 * (R / r) ^ 2
  refine ⟨Nat.floor B, Nat.floor_le (by dsimp [B]; positivity), ?_⟩
  intro c
  obtain ⟨m, f, hball, hsep, hcov⟩ :=
    exists_separated_cover (isCompact_closedBall c R).totallyBounded hr
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, dist_self] at h
    exact (not_lt_of_ge hr.le) h
  let S := Finset.univ.image f
  have hScard : S.card = m := by
    simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSball : ∀ x ∈ S, dist x c ≤ R := by
    rintro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hball i
  have hSsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y := by
    rintro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (hsep i j (fun hij => hxy (congrArg f hij))).le
  have hpack := separated_card_mul_radius_sq_le hr (hr.le.trans hrR) S c hSball hSsep
  rw [hScard] at hpack
  have hm : (m : ℝ) ≤ B := by
    dsimp [B]
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith
  have hmn : m ≤ Nat.floor B := Nat.le_floor hm
  exact Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.Covers.extend
    hcov hmn

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_le_twentyfive_of_separated, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Packing.lean:9-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Set Metric
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A radius-`δ` ball contains at most 25 points of a `δ`-separated plane set. -/
theorem card_le_twentyfive_of_separated {δ : ℝ} (hδ : 0 < δ)
    (S : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (c : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (hball : ∀ x ∈ S, dist x c ≤ δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) : S.card ≤ 25 := by
  classical
  let u : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane := fun x => δ⁻¹ • (x - c)
  have hu (x y : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) : ‖u x - u y‖ = δ⁻¹ * dist x y := by
    dsimp [u]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), dist_eq_norm]
  have huinj : Function.Injective u := by
    intro x y hxy
    have hz : δ⁻¹ * dist x y = 0 := by rw [← hu, hxy, sub_self, norm_zero]
    exact dist_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hδ.ne'))
  have hB := Besicovitch.card_le_of_separated (S.image u) (by
    rintro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hn : ‖u x‖ = δ⁻¹ * dist x c := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), dist_eq_norm]
    rw [hn]
    calc δ⁻¹ * dist x c ≤ δ⁻¹ * δ :=
        mul_le_mul_of_nonneg_left (hball x hx) (inv_nonneg.mpr hδ.le)
      _ = 1 := inv_mul_cancel₀ hδ.ne'
      _ ≤ 2 := by norm_num) (by
    rintro z hz w hw hzw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    rw [hu]
    calc 1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
      _ ≤ δ⁻¹ * dist x y := mul_le_mul_of_nonneg_left
        (hsep x hx y hy (fun h => hzw (congrArg u h))) (inv_nonneg.mpr hδ.le))
  rw [Finset.card_image_of_injective _ huinj] at hB
  simpa [Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, finrank_euclideanSpace_fin] using hB

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.separated_card_le_twentyfive_mul_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Packing.lean:44-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Set Metric
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite cover bounds the cardinality of a separated plane set. -/
theorem separated_card_le_twentyfive_mul_cover {δ : ℝ} (hδ : 0 < δ)
    (S : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
    {m : ℕ} {c : Fin m → Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hcov : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers δ (↑S : Set Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) c) :
    S.card ≤ 25 * m := by
  classical
  let T (i : Fin m) : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane := S.filter (fun x => dist x (c i) ≤ δ)
  have hS : S ⊆ Finset.univ.biUnion T := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hT (i : Fin m) : (T i).card ≤ 25 := by
    apply card_le_twentyfive_of_separated hδ (T i) (c i)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      exact hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
  calc S.card ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hS
    _ ≤ ∑ i, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin m, 25 := Finset.sum_le_sum (fun i hi => hT i)
    _ = 25 * m := by simp [Nat.mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.separated_card_le_ball, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameLemmas.lean:138-151, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- An `r`-separated plane set inside a ball of radius `R ≥ r` has at most `225 (R / r)²`
points. -/
theorem separated_card_le_ball {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (S : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane)
    (c : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (hball : ∀ x ∈ S, dist x c ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) :
    (S.card : ℝ) ≤ 225 * (R / r) ^ 2 := by
  obtain ⟨m, hm, hcov⟩ := plane_closedBall_radius_cover hr hrR
  obtain ⟨d, hd⟩ := hcov c
  have hS : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers r (↑S : Set Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) d := by
    intro x hx
    exact hd (Metric.mem_closedBall.mpr (hball x hx))
  have h := separated_card_le_twentyfive_mul_cover hr S hsep hS
  have h' : (S.card : ℝ) ≤ 25 * (m : ℝ) := by exact_mod_cast h
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.snap, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:37-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Grid snapping. -/
noncomputable def snap (δ x : ℝ) : ℝ := δ * (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ x : ℝ)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.snap_error, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:40-44, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem snap_error {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |snap δ x - x| ≤ δ := by
  have h := realGridIndex_error hδ x
  unfold snap
  rw [abs_le]
  constructor <;> linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
