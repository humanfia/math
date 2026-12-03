-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part20.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part19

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
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_tube_count_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseCount.lean:23-63, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The near-extremal fine line bound cancels the total fine bush size.
Consequently the number of coarse tubes is bounded by the square of the
number at one pin, with explicit losses. -/
theorem coarse_tube_count_le {r s ε₀ η η' c K : ℝ}
    {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    {cls tb : E2 × E2 → E2 × E2} {J₀ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hJcard : (J₀.card : ℝ) ≤ r ^ (-(2 * s) - ε₀))
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hS : FailData r s ε₀ η' (S.image Prod.fst) S)
    (hbcls : Balanced S cls K) (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q : E2 × E2} (hq : q ∈ S) :
    ((S.image (fun a => tb (cls a))).card : ℝ) ≤
      K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        ((pinTubes S cls tb q.1).card : ℝ) ^ 2 := by
  classical
  have hr := h.r_pos
  have hcount := shared_tubes_count h hs0 hs1 hc hK hclsJ hJ₀D hgeo hSD hbcls hbpt hfar hq
  have hpin := shared_tubes_pin hbpt hq
  have hsize := hS.D_card q.1 (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hh := coarse_count_arith (Nat.cast_nonneg _) hK
    (Real.rpow_nonneg hr.le _) hcount (hsize.trans hpin)
  have hC : 0 ≤ tubeConst r s η c K := tubeConst_nonneg hr hc hK.le
  have hJmul : K ^ 4 * tubeConst r s η c K * J₀.card * ((pinTubes S cls tb q.1).card : ℝ) ^ 2 ≤
      K ^ 4 * tubeConst r s η c K * r ^ (-(2 * s) - ε₀) *
        ((pinTubes S cls tb q.1).card : ℝ) ^ 2 := by
    gcongr
  have hpow : r ^ (-(2 * s) - ε₀) = r ^ (-ε₀ - 2 * η') * (r ^ (η' - s)) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr]
    congr 1
    ring
  have htotal := hh.trans hJmul
  rw [hpow] at htotal
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hr (η' - s)))).mp
  calc _ ≤ _ := htotal
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.normal_close_trans, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TubeUpper.lean:186-200, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Closeness of unit normals up to sign composes. -/
theorem normal_close_trans {a b c : E2} {d₁ d₂ : ℝ}
    (h₁ : dist a b < d₁ ∨ dist a (-b) < d₁) (h₂ : dist b c < d₂ ∨ dist b (-c) < d₂) :
    dist a c < d₁ + d₂ ∨ dist a (-c) < d₁ + d₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · left; linarith [dist_triangle a b c]
  · right; linarith [dist_triangle a b (-c)]
  · right
    have : dist (-b) (-c) = dist b c := by rw [dist_neg_neg]
    linarith [dist_triangle a (-b) (-c)]
  · left
    have : dist (-b) c = dist b (-c) := by
      rw [dist_eq_norm, dist_eq_norm]
      rw [show -b - c = -(b - -c) by abel, norm_neg]
    linarith [dist_triangle a (-b) c]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pin_near_tube, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedArcs.lean:111-157, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin with a label of class `ℓ`, where `ℓ` is assigned to the tube `j`, lies within
`9 r + 17 ρ` of the central line of `j`. -/
theorem pin_near_tube {q ℓ j : E2 × E2} {r ρ : ℝ} (hq4 : ‖q.1‖ ≤ 4) (hℓ4 : ‖ℓ.1‖ ≤ 4)
    (hℓ1 : ‖ℓ.2‖ = 1) (hj1 : ‖j.2‖ = 1)
    (hqℓ : |inner ℝ (q.1 - ℓ.1) ℓ.2| < 9 * r)
    (hℓj : |inner ℝ (ℓ.1 - j.1) j.2| < 9 * ρ) (hn : dist ℓ.2 j.2 < ρ ∨ dist ℓ.2 (-j.2) < ρ) :
    |inner ℝ (q.1 - j.1) j.2| < 9 * r + 17 * ρ := by
  have h8 : ‖q.1 - ℓ.1‖ ≤ 8 := norm_le_eight_of_norm_le_four hq4 hℓ4
  have hsplit : inner ℝ (q.1 - j.1) j.2 = inner ℝ (q.1 - ℓ.1) j.2 + inner ℝ (ℓ.1 - j.1) j.2 := by
    rw [← inner_add_left]; congr 1; abel
  -- the first term: compare `j.2` with `± ℓ.2`
  have hfirst : |inner ℝ (q.1 - ℓ.1) j.2| < 9 * r + 8 * ρ := by
    rcases hn with hp | hm
    · have hd : ‖j.2 - ℓ.2‖ < ρ := by rw [← dist_eq_norm, dist_comm]; exact hp
      have e1 : inner ℝ (q.1 - ℓ.1) j.2 =
          inner ℝ (q.1 - ℓ.1) ℓ.2 + inner ℝ (q.1 - ℓ.1) (j.2 - ℓ.2) := by
        rw [← inner_add_right]; congr 1; abel
      have e2 : |inner ℝ (q.1 - ℓ.1) (j.2 - ℓ.2)| ≤ ‖q.1 - ℓ.1‖ * ‖j.2 - ℓ.2‖ :=
        abs_real_inner_le_norm _ _
      have e3 : ‖q.1 - ℓ.1‖ * ‖j.2 - ℓ.2‖ ≤ 8 * ρ := by
        have := mul_le_mul h8 hd.le (norm_nonneg _) (by norm_num)
        linarith
      rw [e1]
      calc |inner ℝ (q.1 - ℓ.1) ℓ.2 + inner ℝ (q.1 - ℓ.1) (j.2 - ℓ.2)|
          ≤ |inner ℝ (q.1 - ℓ.1) ℓ.2| + |inner ℝ (q.1 - ℓ.1) (j.2 - ℓ.2)| := abs_add_le _ _
        _ < 9 * r + 8 * ρ := by linarith
    · have hd : ‖j.2 + ℓ.2‖ < ρ := by
        have : dist ℓ.2 (-j.2) = ‖j.2 + ℓ.2‖ := by
          rw [dist_eq_norm, sub_neg_eq_add, add_comm]
        rw [← this]; exact hm
      have e1 : inner ℝ (q.1 - ℓ.1) j.2 =
          -inner ℝ (q.1 - ℓ.1) ℓ.2 + inner ℝ (q.1 - ℓ.1) (j.2 + ℓ.2) := by
        rw [inner_add_right]; ring
      have e2 : |inner ℝ (q.1 - ℓ.1) (j.2 + ℓ.2)| ≤ ‖q.1 - ℓ.1‖ * ‖j.2 + ℓ.2‖ :=
        abs_real_inner_le_norm _ _
      have e3 : ‖q.1 - ℓ.1‖ * ‖j.2 + ℓ.2‖ ≤ 8 * ρ := by
        have := mul_le_mul h8 hd.le (norm_nonneg _) (by norm_num)
        linarith
      rw [e1]
      calc |-inner ℝ (q.1 - ℓ.1) ℓ.2 + inner ℝ (q.1 - ℓ.1) (j.2 + ℓ.2)|
          ≤ |-inner ℝ (q.1 - ℓ.1) ℓ.2| + |inner ℝ (q.1 - ℓ.1) (j.2 + ℓ.2)| := abs_add_le _ _
        _ = |inner ℝ (q.1 - ℓ.1) ℓ.2| + |inner ℝ (q.1 - ℓ.1) (j.2 + ℓ.2)| := by rw [abs_neg]
        _ < 9 * r + 8 * ρ := by linarith
  rw [hsplit]
  calc |inner ℝ (q.1 - ℓ.1) j.2 + inner ℝ (ℓ.1 - j.1) j.2|
      ≤ |inner ℝ (q.1 - ℓ.1) j.2| + |inner ℝ (ℓ.1 - j.1) j.2| := abs_add_le _ _
    _ < 9 * r + 17 * ρ := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.composed_class_geometry, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseAngularCount.lean:11-35, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Composing fine class and coarse tube assignments retains controlled
incidence and normal errors at the coarse scale. -/
theorem composed_class_geometry {r R s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hrR : r ≤ R)
    {cls tb : E2 × E2 → E2 × E2} {J₀ J₁ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hJ₁ : J₁ ⊆ J₀) (htbJ : ∀ j ∈ J₀, tb j ∈ J₁)
    (htbgeo : ∀ j ∈ J₀, |inner ℝ (j.1 - (tb j).1) (tb j).2| < 9 * R ∧
      (dist j.2 (tb j).2 < R ∨ dist j.2 (-(tb j).2) < R)) :
    ∀ q ∈ D, |inner ℝ (q.1 - (tb (cls q)).1) (tb (cls q)).2| < 32 * R ∧
      (dist q.2 (tb (cls q)).2 < 2 * R ∨ dist q.2 (-(tb (cls q)).2) < 2 * R) := by
  intro q hq
  have hR := h.r_pos.trans_le hrR
  have hclsD := hJ₀D (hclsJ q hq)
  have htbD := hJ₀D (hJ₁ (htbJ _ (hclsJ q hq)))
  have hinner := pin_near_tube (h.P_norm _ (h.D_mem q hq).1)
    (h.P_norm _ (h.D_mem _ hclsD).1) (h.D_mem _ hclsD).2 (h.D_mem _ htbD).2
    (hgeo q hq).1 (htbgeo _ (hclsJ q hq)).1 (htbgeo _ (hclsJ q hq)).2
  have hdir := normal_close_trans (hgeo q hq).2 (htbgeo _ (hclsJ q hq)).2
  refine ⟨by linarith, ?_⟩
  rcases hdir with hd | hd
  · exact Or.inl (hd.trans_le (by linarith))
  · exact Or.inr (hd.trans_le (by linarith))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.pinTubes_eq_bush_image, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseAngularCount.lean:37-47, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The tubes at a pin are the coarse class images of its bush. -/
theorem pinTubes_eq_bush_image (S : Finset (E2 × E2)) (cls tb : E2 × E2 → E2 × E2) (p : E2) :
    pinTubes S cls tb p = (bushOf S p).image (fun e => tb (cls (p, e))) := by
  classical
  ext j
  simp only [pinTubes, Finset.mem_image, Finset.mem_filter, mem_bushOf]
  constructor
  · rintro ⟨q, ⟨hq, hqp⟩, rfl⟩
    exact ⟨q.2, by simpa only [← hqp, Prod.mk.eta] using hq, by rw [← hqp]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨(p, e), ⟨he, rfl⟩, rfl⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coarse_tube_count_le_arcs, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CoarseAngularCount.lean:49-92, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The actual occupied coarse representatives are bounded by the square of
the angular grid count in one retained reference bush. -/
theorem coarse_tube_count_le_arcs {r R s ε₀ η η' c K : ℝ}
    {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) (hK : 0 < K)
    (hrR : r ≤ R) (hRsmall : R ≤ 1 / 8)
    {cls tb : E2 × E2 → E2 × E2} {J₀ J₁ : Finset (E2 × E2)}
    (hclsJ : ∀ q ∈ D, cls q ∈ J₀) (hJ₀D : J₀ ⊆ D)
    (hJcard : (J₀.card : ℝ) ≤ r ^ (-(2 * s) - ε₀))
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hJ₁ : J₁ ⊆ J₀) (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep R x y)
    (htbJ : ∀ j ∈ J₀, tb j ∈ J₁)
    (htbgeo : ∀ j ∈ J₀, |inner ℝ (j.1 - (tb j).1) (tb j).2| < 9 * R ∧
      (dist j.2 (tb j).2 < R ∨ dist j.2 (-(tb j).2) < R))
    {S : Finset (E2 × E2)} (hSD : S ⊆ D)
    (hS : FailData r s ε₀ η' (S.image Prod.fst) S)
    (hbcls : Balanced S cls K) (hbpt : Balanced S (fun q => (q.1, tb (cls q))) K)
    (hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card)
    {q : E2 × E2} (hq : q ∈ S) :
    ((S.image (fun a => tb (cls a))).card : ℝ) ≤
      67080 ^ (2 : ℕ) * K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        (((bushOf S q.1).image (arcOf R)).card : ℝ) ^ 2 := by
  classical
  have hr := h.r_pos
  have hR := hr.trans_le hrR
  have hJprop : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1 := by
    intro j hj
    have hjD := hJ₀D (hJ₁ hj)
    exact ⟨h.P_norm _ (h.D_mem _ hjD).1, (h.D_mem _ hjD).2⟩
  have hcoarse := composed_class_geometry h hrR hclsJ hJ₀D hgeo hJ₁ htbJ htbgeo
  have hstar := Columns.coarse_star_le_arc_count hR hRsmall hJprop hJ₁sep
    (fun a ha => htbJ _ (hclsJ a (hSD ha))) (fun a ha => (h.D_mem a (hSD ha)).2)
    (fun a ha => hcoarse a (hSD ha)) (h.P_norm _ (h.D_mem q (hSD hq)).1)
  rw [← pinTubes_eq_bush_image] at hstar
  have hcount := coarse_tube_count_le h hs0 hs1 hc hK hclsJ hJ₀D hJcard hgeo hSD hS hbcls hbpt hfar hq
  have hC : 0 ≤ tubeConst r s η c K := tubeConst_nonneg hr hc hK.le
  calc
    _ ≤ K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        ((pinTubes S cls tb q.1).card : ℝ) ^ 2 := hcount
    _ ≤ K ^ 4 * tubeConst r s η c K * r ^ (-ε₀ - 2 * η') *
        (67080 * (((bushOf S q.1).image (arcOf R)).card : ℝ)) ^ 2 := by gcongr
    _ = _ := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyClassCount.lean:35-67, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coarse class bound in terms of the actual reference angular
profile, with an explicit power loss. -/
theorem HighConfig.coarse_class_count
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {ℓ : ℝ} (hℓ1 : ℓ ≤ 1) (hsmall : r ^ (-κ + ℓ * (1 - s)) ≤ 1 / 2)
    {a : ℕ} (ha : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    ((S.image (fun q => tb a (cls q))).card : ℝ) ≤
      (67080 : ℝ) ^ (2 : ℕ) * 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) *
        (cellCount (bushOf S p₀) (palScale r n a) : ℝ) ^ (2 : ℕ) := by
  have hr := H.fail.r_pos
  obtain ⟨e, he⟩ := H.bush_nonempty hp₀
  have hh := coarse_tube_count_le_arcs H.fail hs0 hs1
    (Real.rpow_pos_of_pos hr ℓ) (Real.rpow_pos_of_pos hr (-ε))
    (r_le_palScale hr hr1 hn ha) hRsmall H.cls_mem H.lines_sub
    (H.fail.few_lines J₀ H.lines_sub H.lines_sep).le H.cls_geo
    (H.tubes_sub a) (H.tubes_sep a ha) (H.tube_mem a ha) (H.tube_geo a ha)
    H.sub H.failS H.bal_cls (H.bal_pin_tube a ha)
    (H.far_half hr1.le hℓ1 hsmall) (mem_bushOf.mp he)
  have hcoef := coarse_count_coefficient_le (η := ε) (η' := ε) (ε₀ := ε₀)
    (k := ε) (ℓ := ℓ) hr hr1.le hs1 hε
  have hpow : -3 * ε - 7 * ε - ℓ * s - ε₀ - 2 * ε = -(12 * ε + ε₀ + ℓ * s) := by ring
  rw [hpow] at hcoef
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoef (by positivity : (0 : ℝ) ≤ 67080 ^ (2 : ℕ)))
    (sq_nonneg (cellCount (bushOf S p₀) (palScale r n a) : ℝ))
  have hcount : ((bushOf S p₀).image (arcOf (palScale r n a))).card =
      cellCount (bushOf S p₀) (palScale r n a) := rfl
  dsimp only [Prod.fst] at hh
  rw [hcount] at hh
  apply hh.trans
  convert hmul using 1 <;> ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.class_pin_mass, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/ClassMass.lean:60-92, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- At most two radius-`r` angular caps contribute labels at one class and pin. -/
theorem class_pin_mass {D : Finset (E2 × E2)} {P : Finset E2}
    {cls : E2 × E2 → E2 × E2} {r B : ℝ}
    (hgeo : ∀ q ∈ D, dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)
    (hcap : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 →
      (((bushOf D p).filter (fun e => dist e u ≤ r)).card : ℝ) ≤ B)
    {j : E2 × E2} (hj : ‖j.2‖ = 1) {p : E2} (hp : p ∈ P) :
    ((D.filter (fun q => cls q = j ∧ q.1 = p)).card : ℝ) ≤ 2 * B := by
  classical
  let A := (bushOf D p).filter (fun e => dist e j.2 ≤ r)
  let A' := (bushOf D p).filter (fun e => dist e (-j.2) ≤ r)
  have hsub : D.filter (fun q => cls q = j ∧ q.1 = p) ⊆
      (A ∪ A').image (fun e => (p, e)) := by
    intro q hq
    obtain ⟨hqD, hqj, hqp⟩ := Finset.mem_filter.mp hq
    have hb : q.2 ∈ bushOf D p := by
      rw [mem_bushOf, ← hqp]
      exact hqD
    have hg := hgeo q hqD
    rw [hqj] at hg
    refine Finset.mem_image.mpr ⟨q.2, ?_, Prod.ext hqp.symm rfl⟩
    rcases hg with hg | hg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hg.le⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hg.le⟩)
  have hc : ((D.filter (fun q => cls q = j ∧ q.1 = p)).card : ℝ) ≤
      (A.card : ℝ) + A'.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_union_le _ _))
  have h₁ := hcap p hp j.2 hj
  have h₂ := hcap p hp (-j.2) (by simpa using hj)
  change (A.card : ℝ) ≤ B at h₁
  change (A'.card : ℝ) ≤ B at h₂
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.pinsOf_subset, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/ClassMass.lean:53-58, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem pinsOf_subset {D : Finset (E2 × E2)} {P : Finset E2}
    (hDP : ∀ q ∈ D, q.1 ∈ P) (cls : E2 × E2 → E2 × E2) (j : E2 × E2) :
    pinsOf D cls j ⊆ P := by
  intro p hp
  obtain ⟨e, he, _⟩ := mem_pinsOf.mp hp
  exact hDP (p, e) he

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.label_mass_le_class_incidence, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/ClassMass.lean:94-124, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Passing from labels to distinct point--class incidences costs at most `2B`. -/
theorem label_mass_le_class_incidence {D J : Finset (E2 × E2)} {P : Finset E2}
    {cls : E2 × E2 → E2 × E2} {r B : ℝ}
    (hDP : ∀ q ∈ D, q.1 ∈ P) (hcls : ∀ q ∈ D, cls q ∈ J)
    (hJ : ∀ j ∈ J, ‖j.2‖ = 1)
    (hgeo : ∀ q ∈ D, dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)
    (hcap : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 →
      (((bushOf D p).filter (fun e => dist e u ≤ r)).card : ℝ) ≤ B) :
    (D.card : ℝ) ≤ 2 * B * ∑ j ∈ J, ((pinsOf D cls j).card : ℝ) := by
  classical
  have hpiece : ∀ j ∈ J, ((D.filter (fun q => cls q = j)).card : ℝ) ≤
      2 * B * (pinsOf D cls j).card := by
    intro j hj
    have hm : ∀ q ∈ D.filter (fun q => cls q = j), q.1 ∈ pinsOf D cls j := by
      intro q hq
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have h := cls_card_le_sum hm (fun _ => 2 * B) (fun p hp => ?_)
    · simpa [mul_comm] using h
    have hpP := pinsOf_subset hDP cls j hp
    have heq : (D.filter (fun q => cls q = j)).filter (fun q => q.1 = p) =
        D.filter (fun q => cls q = j ∧ q.1 = p) := by
      ext q
      simp [and_assoc]
    rw [heq]
    exact class_pin_mass hgeo hcap (hJ j hj) hpP
  have hsum : (D.card : ℝ) = ∑ j ∈ J, ((D.filter (fun q => cls q = j)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) hcls]
    push_cast
    rfl
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_le_sum hpiece

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.selected_label_mass_le_incidence, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/SelectedMass.lean:11-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Passing to selected whole classes does not require balancing again.
The cap bound controls the conversion from retained labels to incidences. -/
theorem selected_label_mass_le_incidence {D J : Finset (E2 × E2)} {P : Finset E2}
    {cls : E2 × E2 → E2 × E2} {R V : ℝ} (hV : 0 ≤ V)
    (hDP : ∀ q ∈ D, q.1 ∈ P) (hJ : ∀ j ∈ J, ‖j.2‖ = 1)
    (hgeo : ∀ q ∈ D, dist q.2 (cls q).2 < R ∨ dist q.2 (-(cls q).2) < R)
    (hcap : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 →
      (((bushOf D p).filter fun e => dist e u ≤ R).card : ℝ) ≤ V) :
    ((D.filter fun q => cls q ∈ J).card : ℝ) ≤
      2 * V * ∑ j ∈ J, ((pinsOf D cls j).card : ℝ) := by
  let S := D.filter fun q => cls q ∈ J
  have hSD : S ⊆ D := Finset.filter_subset _ _
  have hbush (p : E2) : bushOf S p ⊆ bushOf D p :=
    fun e he => mem_bushOf.mpr (hSD (mem_bushOf.mp he))
  have hcap' : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 →
      (((bushOf S p).filter fun e => dist e u ≤ R).card : ℝ) ≤ V := by
    intro p hp u hu
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_left _ (hbush p)))).trans (hcap p hp u hu)
  have hmass := label_mass_le_class_incidence (D := S) (J := J) (cls := cls)
    (fun q hq => hDP q (hSD hq)) (fun q hq => (Finset.mem_filter.mp hq).2)
    hJ (fun q hq => hgeo q (hSD hq)) hcap'
  apply hmass.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * V)
  apply Finset.sum_le_sum
  intro j hj
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨e, he, hec⟩ := mem_pinsOf.mp hp
  exact mem_pinsOf.mpr ⟨e, hSD he, hec⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.leafFiber_fst_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Regularize.lean:37-44, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Fibers of `Prod.fst` are bushes. -/
theorem leafFiber_fst_card (S : Finset (E2 × E2)) (q : E2 × E2) :
    (leafFiber S Prod.fst q).card = (bushOf S q.1).card := by
  classical
  rw [card_bushOf]
  congr 1
  ext a
  simp [leafFiber]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bush_le_of_balanced, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Regularize.lean:46-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A balanced bush map compares any two bushes. -/
theorem bush_le_of_balanced {S : Finset (E2 × E2)} {K : ℝ}
    (hbal : Balanced S Prod.fst K) {p p' : E2} (hp : p ∈ S.image Prod.fst)
    (hp' : p' ∈ S.image Prod.fst) :
    ((bushOf S p).card : ℝ) ≤ K * (bushOf S p').card := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hp'
  have h := hbal q hq q' hq'
  rwa [leafFiber_fst_card, leafFiber_fst_card] at h

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.card_eq_sum_bushOf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:102-113, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A label set lying over `P` has as many labels as the sum of its bushes. -/
theorem card_eq_sum_bushOf {P : Finset E2} {D : Finset (E2 × E2)}
    (hD : ∀ q ∈ D, q.1 ∈ P) :
    (D.card : ℝ) = ∑ p ∈ P, ((bushOf D p).card : ℝ) := by
  classical
  have h1 : D.card = ∑ p ∈ P, (D.filter (fun q => q.1 = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun q hq => hD q hq)
  rw [h1]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  rw [card_bushOf]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Columns.coarse_selected_incidence_lower, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Columns/SelectedMass.lean:43-99, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Retaining a fraction of the labels in whole coarse classes retains the
predicted total incidence, measured by a fixed reference angular profile. -/
theorem coarse_selected_incidence_lower {R K lam : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hlam : 0 ≤ lam) {D J : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    (hJ : ∀ j ∈ J, ‖j.2‖ = 1)
    (hgeo : ∀ q ∈ D, dist q.2 (cls q).2 < 2 * R ∨ dist q.2 (-(cls q).2) < 2 * R)
    (hbal : Balanced D Prod.fst K)
    (harc : Balanced D (fun q => (q.1, arcOf R q.2)) K)
    (p₀ : E2) (hne : (bushOf D p₀).Nonempty)
    (hkeep : lam * (D.card : ℝ) ≤ (D.filter fun q => cls q ∈ J).card) :
    lam * (D.image Prod.fst).card * ((bushOf D p₀).image (arcOf R)).card ≤
      72 * K ^ 2 * ∑ j ∈ J, ((pinsOf D cls j).card : ℝ) := by
  let n : ℝ := (bushOf D p₀).card
  let A : ℝ := ((bushOf D p₀).image (arcOf R)).card
  let P := D.image Prod.fst
  let I : ℝ := ∑ j ∈ J, ((pinsOf D cls j).card : ℝ)
  let L : ℝ := (D.filter fun q => cls q ∈ J).card
  have hn : 0 < n := Nat.cast_pos.mpr hne.card_pos
  have hA : 0 < A := Nat.cast_pos.mpr (hne.image _).card_pos
  have hp₀ : p₀ ∈ P := by
    obtain ⟨e, he⟩ := hne
    exact Finset.mem_image.mpr ⟨(p₀, e), mem_bushOf.mp he, rfl⟩
  have hDP : ∀ q ∈ D, q.1 ∈ P := fun q hq => Finset.mem_image_of_mem _ hq
  have hlower : n * P.card ≤ K * (D.card : ℝ) := by
    rw [card_eq_sum_bushOf hDP, Finset.mul_sum]
    calc
      n * P.card = ∑ _p ∈ P, n := by simp [mul_comm]
      _ ≤ ∑ p ∈ P, K * ((bushOf D p).card : ℝ) :=
        Finset.sum_le_sum fun p hp => bush_le_of_balanced hbal hp₀ hp
  let V := 36 * K * n / A
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hcap : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 →
      (((bushOf D p).filter fun e => dist e u ≤ 2 * R).card : ℝ) ≤ V := by
    intro p hp u hu
    have hh := bush_ball_global D hR (by positivity : 0 < 2 * R) hK.le harc p₀ p u
    have heq : (2 * (2 * R) / R + 2) ^ 2 = 36 := by field_simp; ring
    rw [heq] at hh
    dsimp [V]
    rw [le_div_iff₀ hA]
    nlinarith only [hh]
  have hupper := selected_label_mass_le_incidence hV hDP hJ hgeo hcap
  change L ≤ 2 * V * I at hupper
  have hupper' : L * A ≤ 72 * K * n * I := by
    have hh := mul_le_mul_of_nonneg_right hupper hA.le
    have heq : 2 * V * I * A = 72 * K * n * I := by dsimp [V]; field_simp; ring
    rwa [heq] at hh
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    n * (lam * P.card * A) = (n * P.card) * (lam * A) := by ring
    _ ≤ (K * D.card) * (lam * A) :=
      mul_le_mul_of_nonneg_right hlower (mul_nonneg hlam hA.le)
    _ = K * (lam * D.card) * A := by ring
    _ ≤ K * L * A := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkeep hK.le) hA.le
    _ = K * (L * A) := by ring
    _ ≤ K * (72 * K * n * I) := mul_le_mul_of_nonneg_left hupper' hK.le
    _ = n * (72 * K ^ 2 * I) := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Columns


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_incidence_lower, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyIncidence.lean:16-47, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Every coarse class retains its original fine-pin incidences. The
reference bush size cancels, leaving the measured coarse angular count. -/
theorem HighConfig.coarse_incidence_lower
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) {a : ℕ} (ha : a ≤ n)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    (S.image Prod.fst).card * (cellCount (bushOf S p₀) (palScale r n a) : ℝ) /
        (72 * r ^ (-2 * ε)) ≤
      ∑ j ∈ S.image (fun q => tb a (cls q)),
        ((pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst).card : ℝ) := by
  have hr := H.fail.r_pos
  have hh := Columns.coarse_selected_incidence_lower (lam := 1)
    (palScale_pos (n := n) hr a) (Real.rpow_pos_of_pos hr (-ε)) (by norm_num)
    (fun j hj => (H.coarse_classes_norm ha hj).2)
    (fun q hq => H.coarse_class_angle hr1 hn ha hq)
    H.bal_pin (H.bal_pin_arc a ha) p₀ (H.bush_nonempty hp₀)
    (by
      rw [Finset.filter_eq_self.mpr (fun q hq => Finset.mem_image_of_mem _ hq), one_mul])
  have hpow : (r ^ (-ε)) ^ (2 : ℕ) = r ^ (-2 * ε) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    norm_num
    ring
  rw [one_mul, hpow] at hh
  have hinter : ∀ j, pinsOf S (fun q => tb a (cls q)) j ∩ S.image Prod.fst =
      pinsOf S (fun q => tb a (cls q)) j := by
    intro j
    exact Finset.inter_eq_left.mpr (Columns.pinsOf_subset
      (fun q hq => Finset.mem_image_of_mem _ hq) _ j)
  simp_rw [hinter]
  rw [div_le_iff₀ (show 0 < 72 * r ^ (-2 * ε) by positivity)]
  convert hh using 1 <;> first | rfl | ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.rpow_bushProfile, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyProfile.lean:25-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem rpow_bushProfile (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    {p₀ : E2} (hP : (bushOf S p₀).Nonempty) (i : ℕ) :
    palBase r n ^ bushProfile r n S p₀ i =
      (cellCount (bushOf S p₀) (palScale r n i) : ℝ) := by
  exact Real.rpow_logb (palBase_pos hr) (palBase_gt_one hr hr1 hn).ne'
    (Nat.cast_pos.mpr (cellCount_pos hP _))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.rpow_ptProfile, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyProfile.lean:17-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The original count is recovered exactly from its logarithmic profile. -/
theorem rpow_ptProfile (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n)
    (hP : (S.image Prod.fst).Nonempty) (i : ℕ) :
    palBase r n ^ ptProfile r n S i =
      (cellCount (S.image Prod.fst) (palScale r n i) : ℝ) := by
  exact Real.rpow_logb (palBase_pos hr) (palBase_gt_one hr hr1 hn).ne'
    (Nat.cast_pos.mpr (cellCount_pos hP _))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.dense_window_cells, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCells.lean:27-154, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     copied from `energy_witness_of_coefficients` (x0651, High/EnergyProfile.lean).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **A dense window tube in cells.** -/
theorem HighConfig.dense_window_cells
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hr1 : r < 1) (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    {h a : ℕ} (hha : h ≤ a) (han : a ≤ n) (hRsmall : palScale r n a ≤ 1 / 8)
    {ℓ ν e : ℝ} (hℓ1 : ℓ ≤ 1) (hfar : r ^ (-κ + ℓ * (1 - s)) ≤ 1 / 2) (he : 0 ≤ e)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst)
    (hsecond :
      (∑ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
        ((Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card : ℝ) ^ 2)
        ≤ 3 * r ^ (-(4 * ε + ν)) * (cellCount (S.image Prod.fst) (palScale r n h) : ℝ) ^ 2)
    (hWcoef : 8586240 * r ^ (-4 * ε) ≤ palBase r n ^ e)
    (hEcoef : 3 * r ^ (-(4 * ε + ν)) ≤ palBase r n ^ e)
    (hJcoef : (67080 : ℝ) ^ (2 : ℕ) * 5200 * r ^ (-(12 * ε + ε₀ + ℓ * s)) ≤ palBase r n ^ e)
    (hIcoef : 72 * r ^ (-2 * ε) ≤ palBase r n ^ e)
    (hUcoef : 4829760000000 * (palBase r n) ^ (2 : ℕ) * r ^ (-4 * ε) ≤ palBase r n ^ e)
    (hpalette : ((Finset.Icc h a).card : ℝ) ≤ palBase r n ^ e)
    {dn : ℝ}
    (hright : ∀ i : ℕ, h ≤ i → i ≤ a →
      ptProfile r n S h - s * h ≤ ptProfile r n S i - s * i)
    (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ dn) :
    ∃ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
      palBase r n ^ (-(3 * dn + 9 * e)) / 8 *
          ((((S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t)).card : ℝ) *
            (Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
              (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card) ≤
        ∑ j ∈ (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = t),
          ((Columns.cellsHit S (fun q => tb a (cls q)) (S.image Prod.fst)
            (cellOf (palScale r n h)) j).card : ℝ) := by
  have hr := H.fail.r_pos
  let B := palBase r n
  let Q := S.image Prod.fst
  let J := S.image (fun q => tb a (cls q))
  let F := bushProfile r n S p₀
  let G := ptProfile r n S
  let N := Real.logb B (Q.card : ℝ)
  let W := 8586240 * r ^ (-4 * ε) * Q.card *
    cellCount (bushOf S p₀) (palScale r n a) /
      ((cellCount Q (palScale r n h) : ℝ) * cellCount (bushOf S p₀) (palScale r n h))
  let E := 3 * r ^ (-(4 * ε + ν)) * (cellCount Q (palScale r n h) : ℝ) ^ (2 : ℕ)
  have hB : 1 < B := palBase_gt_one hr hr1 hn
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hQ : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr H.failS.P_ne.card_pos
  have hG (i : ℕ) : B ^ G i = (cellCount Q (palScale r n i) : ℝ) :=
    rpow_ptProfile hr hr1 hn H.failS.P_ne i
  have hF (i : ℕ) : B ^ F i = (cellCount (bushOf S p₀) (palScale r n i) : ℝ) :=
    rpow_bushProfile hr hr1 hn (H.bush_nonempty hp₀) i
  have hN : B ^ N = (Q.card : ℝ) := Real.rpow_logb hB0 hB.ne' hQ
  have hNh : (0 : ℝ) < cellCount Q (palScale r n h) :=
    Nat.cast_pos.mpr (cellCount_pos H.failS.P_ne _)
  have hMa : (0 : ℝ) < cellCount (bushOf S p₀) (palScale r n a) :=
    Nat.cast_pos.mpr (cellCount_pos (H.bush_nonempty hp₀) _)
  have hMh : (0 : ℝ) < cellCount (bushOf S p₀) (palScale r n h) :=
    Nat.cast_pos.mpr (cellCount_pos (H.bush_nonempty hp₀) _)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hwpow : W = (8586240 * r ^ (-4 * ε)) * B ^ (N - G h + F a - F h) := by
    simp only [Real.rpow_sub hB0, Real.rpow_add hB0, hN, hF, hG]
    dsimp only [W]
    ring
  have hWprofile : W ≤ B ^ (N - G h + F a - F h + e) := by
    rw [hwpow, Real.rpow_add hB0]
    exact mul_le_mul_of_nonneg_right hWcoef (Real.rpow_nonneg hB0.le _) |>.trans_eq (mul_comm _ _)
  have hep : E = (3 * r ^ (-(4 * ε + ν))) * B ^ (2 * G h) := by
    rw [show 2 * G h = G h * (2 : ℕ) by norm_num; ring,
      Real.rpow_mul_natCast hB0.le, hG]
  have hEprofile : E ≤ B ^ (2 * G h + e) := by
    rw [hep, Real.rpow_add hB0]
    exact (mul_le_mul_of_nonneg_right hEcoef (Real.rpow_nonneg hB0.le _)).trans_eq (mul_comm _ _)
  have hJprofile : (J.card : ℝ) ≤ B ^ (2 * F a + e) := by
    have hh := H.coarse_class_count hr1 hn hs0 hs1 hε hℓ1 hfar han hRsmall hp₀
    have hid : (cellCount (bushOf S p₀) (palScale r n a) : ℝ) ^ (2 : ℕ) = B ^ (2 * F a) := by
      rw [show 2 * F a = F a * (2 : ℕ) by norm_num; ring, Real.rpow_mul_natCast hB0.le, hF]
    rw [hid] at hh
    apply hh.trans
    rw [Real.rpow_add hB0]
    exact (mul_le_mul_of_nonneg_right hJcoef (Real.rpow_nonneg hB0.le _)).trans_eq (mul_comm _ _)
  have hIprofile : B ^ (N + F a - e) ≤
      ∑ j ∈ J, ((pinsOf S (fun q => tb a (cls q)) j ∩ Q).card : ℝ) := by
    have hh := H.coarse_incidence_lower hr1 hn han hp₀
    apply le_trans _ hh
    rw [Real.rpow_sub hB0, Real.rpow_add hB0, hN, hF]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hIcoef
  have hsum : (∑ i ∈ Finset.Icc h a, 1 /
      ((cellCount Q (palScale r n i) : ℝ) * cellCount (bushOf S p₀) (palScale r n (a - i)))) =
      ∑ i ∈ Finset.Icc h a, B ^ (-(G i + F (a - i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_neg hB0.le, Real.rpow_add hB0, hG, hF, one_div]
  have henergy : (∑ j ∈ J, ∑ c ∈ Q.image (cellOf (palScale r n h)),
      ((Columns.cellPins S (fun q => tb a (cls q)) Q (cellOf (palScale r n h)) j c).card : ℝ) ^ 2) ≤
      B ^ (2 * N + F a + 2 * e) * ∑ i ∈ Finset.Icc h a, B ^ (-(G i + F (a - i))) := by
    have hh := H.cell_energy_count hr1 hn hha han hRsmall hp₀
    change _ ≤ _ * ∑ i ∈ Finset.Icc h a, 1 /
      ((cellCount Q (palScale r n i) : ℝ) * cellCount (bushOf S p₀) (palScale r n (a - i))) at hh
    rw [hsum] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hB0.le _))
    have hid : (Q.card : ℝ) ^ (2 : ℕ) * cellCount (bushOf S p₀) (palScale r n a) =
        B ^ (2 * N + F a) := by
      rw [Real.rpow_add hB0, show 2 * N = N * (2 : ℕ) by norm_num; ring,
        Real.rpow_mul_natCast hB0.le, hN, hF]
    calc
      _ = (4829760000000 * B ^ (2 : ℕ) * r ^ (-4 * ε)) * B ^ (2 * N + F a) := by
        rw [← hid]
        ring
      _ ≤ B ^ e * B ^ (2 * N + F a) :=
        mul_le_mul_of_nonneg_right hUcoef (Real.rpow_nonneg hB0.le _)
      _ = B ^ (2 * N + F a + e) := by rw [← Real.rpow_add hB0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
  obtain ⟨t, ht, -, hdense⟩ := Columns.dense_cell_tube_of_profiles
    S J (fun q => tb a (cls q)) Q (cellOf (palScale r n h)) (tb h) F G hha hB hW hE
    (by
      intro t ht
      exact Columns.tube_mass_le_of_cell_bound S (fun q => tb a (cls q)) Q
        (cellOf (palScale r n h)) J (tb h) t
        (fun c _ => H.cell_tube_incidence_le hr1 hn hha han hRsmall hp₀ c t))
    hsecond hWprofile hEprofile hJprofile hIprofile henergy hpalette
    (fun i hi => hright i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
    (by have := (abs_le.mp (hunif a han)).2; linarith)
    (by have := (abs_le.mp (hunif h (hha.trans han))).1; linarith)
    (fun i hi => by
      have hia := (Finset.mem_Icc.mp hi).2
      have := (abs_le.mp (hunif (a - i) ((Nat.sub_le a i).trans han))).1
      linarith)
  exact ⟨t, ht, hdense⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.line_norms, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowDensity.lean:30-34, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Lines of `J₀` have unit normals and base points of norm at most `4`. -/
theorem HighConfig.line_norms (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {j : E2 × E2}
    (hj : j ∈ J₀) : ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 := by
  have hjD := H.lines_sub hj
  exact ⟨(H.fail.D_mem j hjD).2, H.fail.P_norm j.1 (H.fail.D_mem j hjD).1⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.coarse_class_mem, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/EnergyGeometry.lean:94-99, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Coarse representatives are still members of the original fine family. -/
theorem HighConfig.coarse_class_mem
    (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb)
    {a : ℕ} (ha : a ≤ n) {q : E2 × E2} (hq : q ∈ S) :
    tb a (cls q) ∈ J₀ :=
  H.tubes_sub a (H.tube_mem a ha (cls q) (H.cls_mem q (H.sub hq)))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.window_line_mem, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowDensity.lean:36-40, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The window lines are lines of `J₀`. -/
theorem HighConfig.window_line_mem (H : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a : ℕ}
    (ha : a ≤ n) {j : E2 × E2} (hj : j ∈ S.image (fun q => tb a (cls q))) : j ∈ J₀ := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
  exact H.coarse_class_mem ha hq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.roundZero_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:31-53, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem roundZero_close {w : ℝ} (hw : 0 < w) (t : ℝ) : |roundZero w t - t| ≤ w := by
  unfold roundZero
  split_ifs with ht
  · have h1 := Int.floor_le (t / w)
    have h2 := Int.lt_floor_add_one (t / w)
    have e1 : w * ⌊t / w⌋ ≤ t := by
      have := mul_le_mul_of_nonneg_left h1 hw.le
      rwa [mul_div_cancel₀ t hw.ne'] at this
    have e2 : t < w * ⌊t / w⌋ + w := by
      have := mul_lt_mul_of_pos_left h2 hw
      rw [mul_add, mul_one, mul_div_cancel₀ t hw.ne'] at this
      linarith
    rw [abs_le]; constructor <;> linarith
  · have h1 := Int.le_ceil (t / w)
    have h2 := Int.ceil_lt_add_one (t / w)
    have e1 : t ≤ w * ⌈t / w⌉ := by
      have := mul_le_mul_of_nonneg_left h1 hw.le
      rwa [mul_div_cancel₀ t hw.ne'] at this
    have e2 : w * ⌈t / w⌉ < t + w := by
      have := mul_lt_mul_of_pos_left h2 hw
      rw [mul_add, mul_one, mul_div_cancel₀ t hw.ne'] at this
      linarith
    rw [abs_le]; constructor <;> linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.tubeCol_close, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/ColumnCodes.lean:82-83, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem tubeCol_close (v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) {w : ℝ} (hw : 0 < w) (x : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) :
    |tubeCol v w x - (pointChart v x).1| ≤ w := roundZero_close hw _

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.GraphData.dist_le_of_same_tubeCol', obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/GraphData/AbstractCaseA.lean:147-201, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two points within `ι` of one transverse line and in one column are `6 w + 4 ι`-close. -/
theorem dist_le_of_same_tubeCol' {v n p p' a : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {w ι : ℝ} (hv : ‖v‖ = 1) (hw : 0 < w)
    (hn : ‖n‖ = 1) (hnv : 1 / 2 ≤ |inner ℝ n (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|)
    (hp : |inner ℝ (p - a) n| ≤ ι) (hp' : |inner ℝ (p' - a) n| ≤ ι)
    (hcol : tubeCol v w p = tubeCol v w p') : dist p p' ≤ 6 * w + 4 * ι := by
  set u := p - p' with hu
  have h1 : |inner ℝ u v| ≤ 2 * w := by
    have c1 := tubeCol_close v hw p
    have c2 := tubeCol_close v hw p'
    rw [hcol] at c1
    simp only [pointChart] at c1 c2
    rw [hu, inner_sub_left]
    calc |inner ℝ p v - inner ℝ p' v|
        = |(tubeCol v w p' - inner ℝ p' v) - (tubeCol v w p' - inner ℝ p v)| := by ring_nf
      _ ≤ |tubeCol v w p' - inner ℝ p' v| + |tubeCol v w p' - inner ℝ p v| := abs_sub _ _
      _ ≤ w + w := add_le_add c2 c1
      _ = 2 * w := by ring
  have h2 : |inner ℝ u n| ≤ 2 * ι := by
    have e : inner ℝ u n = inner ℝ (p - a) n - inner ℝ (p' - a) n := by
      rw [hu, ← inner_sub_left]; congr 1; abel
    rw [e]
    calc |inner ℝ (p - a) n - inner ℝ (p' - a) n|
        ≤ |inner ℝ (p - a) n| + |inner ℝ (p' - a) n| := abs_sub _ _
      _ ≤ ι + ι := add_le_add hp hp'
      _ = 2 * ι := by ring
  have hframe := inner_frame hv u n
  have hnv1 : |inner ℝ n v| ≤ 1 := by
    have := abs_real_inner_le_norm n v
    rw [hn, hv] at this; linarith
  have h3 : |inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| * |inner ℝ n (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ≤ 2 * ι + 2 * w := by
    rw [← abs_mul]
    have e : inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) * inner ℝ n (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) = inner ℝ u n - inner ℝ u v * inner ℝ n v := by
      linarith [hframe]
    rw [e]
    calc |inner ℝ u n - inner ℝ u v * inner ℝ n v|
        ≤ |inner ℝ u n| + |inner ℝ u v * inner ℝ n v| := abs_sub _ _
      _ ≤ 2 * ι + 2 * w := by
          rw [abs_mul]
          have := mul_le_mul h1 hnv1 (abs_nonneg _) (by linarith)
          linarith
  have h4 : |inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| ≤ 4 * ι + 4 * w := by
    have ha := abs_nonneg (inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v))
    nlinarith
  have hle : ‖u‖ ≤ |inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| + |inner ℝ u v| := by
    have hsq : ‖u‖ ^ 2 = inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v) ^ 2 + inner ℝ u v ^ 2 := by
      have := inner_frame hv u u
      rw [real_inner_self_eq_norm_sq] at this
      linarith
    have ha := abs_nonneg (inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v))
    have hb := abs_nonneg (inner ℝ u v)
    have hsa := sq_abs (inner ℝ u (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v))
    have hsb := sq_abs (inner ℝ u v)
    nlinarith [norm_nonneg u]
  rw [dist_eq_norm]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.int_window_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/GridCounts.lean:27-54, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Integers `m` with `|w m - u| ≤ L` number at most `2 L / w + 1`. -/
theorem int_window_card_le {w u L : ℝ} (hw : 0 < w) (hL : 0 ≤ L) (M : Finset ℤ)
    (hM : ∀ m ∈ M, |w * m - u| ≤ L) : (M.card : ℝ) ≤ 2 * L / w + 1 := by
  classical
  set lo : ℤ := ⌈(u - L) / w⌉ with hlo
  set hi : ℤ := ⌊(u + L) / w⌋ with hhi
  have hsub : M ⊆ Finset.Icc lo hi := by
    intro m hm
    have h := abs_le.mp (hM m hm)
    rw [Finset.mem_Icc]
    constructor
    · rw [hlo, Int.ceil_le, div_le_iff₀ hw]; linarith
    · rw [hhi, Int.le_floor, le_div_iff₀ hw]; linarith
  have hc := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  rw [Int.card_Icc] at hc
  refine hc.trans ?_
  by_cases hle : lo ≤ hi + 1
  · have h1 : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h1]
    push_cast
    have e1 : ((hi : ℤ) : ℝ) ≤ (u + L) / w := Int.floor_le _
    have e2 : (u - L) / w ≤ ((lo : ℤ) : ℝ) := Int.le_ceil _
    have e3 : (u + L) / w - (u - L) / w = 2 * L / w := by ring
    linarith
  · have h0 : (hi + 1 - lo).toNat = 0 := by omega
    rw [h0, Nat.cast_zero]
    positivity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellOf_image_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/GridCounts.lean:79-129, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Grid cells of a ball.** -/
theorem cellOf_image_card_le {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (x : E2) (Q : Finset E2)
    (hQ : ∀ p ∈ Q, dist p x ≤ R) :
    ((Q.image (cellOf c)).card : ℝ) ≤ (2 * (R + c) / c + 1) ^ 2 := by
  classical
  have hcoord : ∀ p ∈ Q, ∀ i : Fin 2, |p i - x i| ≤ R := by
    intro p hp i
    have h2 : |p i - x i| ≤ dist p x := by
      have := EuclideanSpace.dist_eq p x
      rw [this]
      calc |p i - x i| = Real.sqrt ((p i - x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ j, dist (p j) (x j) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hterm : (p i - x i) ^ 2 = dist (p i) (x i) ^ 2 := by
            rw [Real.dist_eq, sq_abs]
          rw [hterm]
          exact Finset.single_le_sum (f := fun j => dist (p j) (x j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact h2.trans (hQ p hp)
  have hwin : ∀ i : Fin 2,
      (((Q.image (fun p => ⌊p i / c⌋))).card : ℝ) ≤ 2 * (R + c) / c + 1 := by
    intro i
    apply int_window_card_le hc (by linarith) (u := x i)
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have h1 : c * (⌊p i / c⌋ : ℝ) ≤ p i := by
      have := Int.floor_le (p i / c)
      calc c * (⌊p i / c⌋ : ℝ) ≤ c * (p i / c) := mul_le_mul_of_nonneg_left this hc.le
        _ = p i := by field_simp
    have h2 : p i < c * (⌊p i / c⌋ : ℝ) + c := by
      have := Int.lt_floor_add_one (p i / c)
      calc p i = c * (p i / c) := by field_simp
        _ < c * ((⌊p i / c⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left this hc
        _ = c * (⌊p i / c⌋ : ℝ) + c := by ring
    have h3 := abs_le.mp (hcoord p hp i)
    rw [abs_le]
    constructor <;> linarith
  have hsub : Q.image (cellOf c) ⊆
      (Q.image (fun p => ⌊p 0 / c⌋)) ×ˢ (Q.image (fun p => ⌊p 1 / c⌋)) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hcard := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  rw [Finset.card_product] at hcard
  push_cast at hcard
  calc ((Q.image (cellOf c)).card : ℝ)
      ≤ ((Q.image (fun p => ⌊p 0 / c⌋)).card : ℝ) * ((Q.image (fun p => ⌊p 1 / c⌋)).card : ℝ) :=
        hcard
    _ ≤ (2 * (R + c) / c + 1) * (2 * (R + c) / c + 1) :=
        mul_le_mul (hwin 0) (hwin 1) (Nat.cast_nonneg _) (by positivity)
    _ = (2 * (R + c) / c + 1) ^ 2 := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.mem_windowLabels, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:52-55, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem mem_windowLabels {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2}
    {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ} {T q : E2 × E2} :
    q ∈ windowLabels S cls tb a h T ↔ q ∈ S ∧ tb h (tb a (cls q)) = T := by
  unfold windowLabels; exact Finset.mem_filter

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.windowLines_eq_filter, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowColumns.lean:37-44, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped BigOperators
section Objects
variable {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {tb : ℕ → E2 × E2 → E2 × E2} {a h : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem windowLines_eq_filter (T : E2 × E2) :
    windowLines S cls tb a h T =
      (S.image (fun q => tb a (cls q))).filter (fun j => tb h j = T) := by
  ext j
  simp only [windowLines, windowLabels, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hq, hqT⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hqT⟩
  · rintro ⟨⟨q, hq, rfl⟩, hqT⟩; exact ⟨q, ⟨hq, hqT⟩, rfl⟩

end Objects
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
