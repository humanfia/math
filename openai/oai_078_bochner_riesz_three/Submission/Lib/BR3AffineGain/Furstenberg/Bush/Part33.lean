-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part33.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part32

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.ceil_logb_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:262-314, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `C (⌈log₂ (8 / r)⌉ + 1) ≤ r ^ (-δ)` for small `r`. -/
theorem ceil_logb_le {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
      C * ((⌈Real.logb 2 (8 / r)⌉₊ : ℝ) + 1) ≤ r ^ (-δ) := by
  set C' : ℝ := 8 / ((δ / 2) * Real.log 2) + 2 with hC'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC'0 : 0 < C' := by positivity
  obtain ⟨r₁, hr₁, hsmall⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := δ / 2) (B := 1 / (C * C')) (by positivity) (by positivity)
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, ?_⟩
  intro r hr hrr
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  have hrs := hsmall r hr (hrr.trans (min_le_left _ _))
  have hhalf : 1 ≤ r ^ (-(δ / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
  -- log (8 / r) ≤ (8 / r) ^ (δ/2) / (δ/2) ≤ 8 r ^ (-δ/2) / (δ/2)
  have h8r : 0 ≤ 8 / r := by positivity
  have hlog := Real.log_le_rpow_div h8r (by positivity : 0 < δ / 2)
  have hpow : (8 / r) ^ (δ / 2) ≤ 8 * r ^ (-(δ / 2)) := by
    rw [Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (8 : ℝ) ^ (δ / 2) ≤ 8 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := Real.rpow_one 8
  have hlogb : Real.logb 2 (8 / r) ≤ 8 / ((δ / 2) * Real.log 2) * r ^ (-(δ / 2)) := by
    unfold Real.logb
    rw [div_le_iff₀ hlog2]
    have h1 : Real.log (8 / r) ≤ 8 * r ^ (-(δ / 2)) / (δ / 2) :=
      hlog.trans (div_le_div_of_nonneg_right hpow (by positivity))
    calc Real.log (8 / r) ≤ 8 * r ^ (-(δ / 2)) / (δ / 2) := h1
      _ = 8 / ((δ / 2) * Real.log 2) * r ^ (-(δ / 2)) * Real.log 2 := by
          field_simp
  have hceil : (⌈Real.logb 2 (8 / r)⌉₊ : ℝ) + 1 ≤ C' * r ^ (-(δ / 2)) := by
    have hlb0 : 0 ≤ Real.logb 2 (8 / r) := by
      apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ hr]; linarith
    have h1 := Nat.ceil_lt_add_one hlb0
    rw [hC']
    nlinarith
  -- C C' r^(-δ/2) ≤ r^(-δ) since r^(δ/2) ≤ 1 / (C C')
  have hsplit : r ^ (-δ) = r ^ (-(δ / 2)) * r ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hr]; ring_nf
  have hinv : C * C' ≤ r ^ (-(δ / 2)) := by
    rw [Real.rpow_neg hr.le]
    rw [le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hr _)]
    rw [one_div] at hrs
    exact hrs
  calc C * ((⌈Real.logb 2 (8 / r)⌉₊ : ℝ) + 1) ≤ C * (C' * r ^ (-(δ / 2))) :=
        mul_le_mul_of_nonneg_left hceil hC.le
    _ = (C * C') * r ^ (-(δ / 2)) := by ring
    _ ≤ r ^ (-(δ / 2)) * r ^ (-(δ / 2)) :=
        mul_le_mul_of_nonneg_right hinv (Real.rpow_pos_of_pos hr _).le
    _ = r ^ (-δ) := hsplit.symm

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cfgY, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Config.lean:31-35, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Codomains of the configuration maps. -/
def cfgY (n : ℕ) : Fin 12 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) → Type :=
  fun i => ![E2 × E2, ℤ × ℤ, ℤ × ℤ, E2 × E2, E2 × (ℤ × ℤ), E2 × (E2 × E2),
    (ℤ × ℤ) × (E2 × E2), (ℤ × ℤ) × (ℤ × ℤ), (ℤ × ℤ) × (E2 × E2), E2 × E2, E2 × (E2 × E2),
    (ℤ × ℤ) × (E2 × E2)] i.1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cfgMaps, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Config.lean:37-53, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The configuration maps: class, cell, arc, tube, (pin, arc), (pin, tube), (cell, class),
(cell, arc), (cell, tube), composed tube, (pin, composed tube), (cell, composed tube), at all
palette scales. -/
def cfgMaps (r : ℝ) (n : ℕ) (cls : E2 × E2 → E2 × E2) (tb : ℕ → E2 × E2 → E2 × E2) :
    ∀ i : Fin 12 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1), E2 × E2 → cfgY n i
  | ⟨0, _, _, _⟩ => fun q => cls q
  | ⟨1, i, _, _⟩ => fun q => cellOf (palScale r n i) q.1
  | ⟨2, _, j, _⟩ => fun q => arcOf (palScale r n j) q.2
  | ⟨3, _, j, _⟩ => fun q => tb j (cls q)
  | ⟨4, _, j, _⟩ => fun q => (q.1, arcOf (palScale r n j) q.2)
  | ⟨5, _, j, _⟩ => fun q => (q.1, tb j (cls q))
  | ⟨6, i, _, _⟩ => fun q => (cellOf (palScale r n i) q.1, cls q)
  | ⟨7, i, j, _⟩ => fun q => (cellOf (palScale r n i) q.1, arcOf (palScale r n j) q.2)
  | ⟨8, i, j, _⟩ => fun q => (cellOf (palScale r n i) q.1, tb j (cls q))
  | ⟨9, h, a, _⟩ => fun q => tb h (tb a (cls q))
  | ⟨10, h, a, _⟩ => fun q => (q.1, tb h (tb a (cls q)))
  | ⟨11, h, a, i⟩ => fun q => (cellOf (palScale r n i) q.1, tb h (tb a (cls q)))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cfgY.decEq, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Config.lean:55-67, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

noncomputable scoped instance cfgY.decEq {n : ℕ} : ∀ i, DecidableEq (cfgY n i)
  | ⟨0, _, _, _⟩ => inferInstanceAs (DecidableEq (E2 × E2))
  | ⟨1, _, _, _⟩ => inferInstanceAs (DecidableEq (ℤ × ℤ))
  | ⟨2, _, _, _⟩ => inferInstanceAs (DecidableEq (ℤ × ℤ))
  | ⟨3, _, _, _⟩ => inferInstanceAs (DecidableEq (E2 × E2))
  | ⟨4, _, _, _⟩ => inferInstanceAs (DecidableEq (E2 × (ℤ × ℤ)))
  | ⟨5, _, _, _⟩ => inferInstanceAs (DecidableEq (E2 × (E2 × E2)))
  | ⟨6, _, _, _⟩ => inferInstanceAs (DecidableEq ((ℤ × ℤ) × (E2 × E2)))
  | ⟨7, _, _, _⟩ => inferInstanceAs (DecidableEq ((ℤ × ℤ) × (ℤ × ℤ)))
  | ⟨8, _, _, _⟩ => inferInstanceAs (DecidableEq ((ℤ × ℤ) × (E2 × E2)))
  | ⟨9, _, _, _⟩ => inferInstanceAs (DecidableEq (E2 × E2))
  | ⟨10, _, _, _⟩ => inferInstanceAs (DecidableEq (E2 × (E2 × E2)))
  | ⟨11, _, _, _⟩ => inferInstanceAs (DecidableEq ((ℤ × ℤ) × (E2 × E2)))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.classSize_mul_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:103-129, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balance: `(size of any class) · #classes ≤ K |S|`. -/
theorem classSize_mul_le {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {K : ℝ}
    (hbal : Balanced S cls K) {q : E2 × E2} (hq : q ∈ S) :
    (classSize S cls q : ℝ) * (S.image cls).card ≤ K * S.card := by
  classical
  have hsum : (S.card : ℝ) = ∑ ℓ ∈ S.image cls, ((S.filter (fun q' => cls q' = ℓ)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := cls) (s := S) (t := S.image cls)
      (fun q' hq' => Finset.mem_image_of_mem cls hq')
    rw [this]; push_cast; rfl
  have hfib : ∀ ℓ ∈ S.image cls,
      (classSize S cls q : ℝ) ≤ K * ((S.filter (fun q' => cls q' = ℓ)).card : ℝ) := by
    intro ℓ hℓ
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hℓ
    have hb := hbal q hq q' hq'
    have e1 : leafFiber S cls q' = S.filter (fun a => cls a = cls q') := by
      ext a; rw [mem_leafFiber', Finset.mem_filter]
    have e2 : leafFiber S cls q = S.filter (fun a => cls a = cls q) := by
      ext a; rw [mem_leafFiber', Finset.mem_filter]
    rw [e1, e2] at hb
    unfold classSize
    exact hb
  calc (classSize S cls q : ℝ) * (S.image cls).card
      = ∑ _ℓ ∈ S.image cls, (classSize S cls q : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ ℓ ∈ S.image cls, K * ((S.filter (fun q' => cls q' = ℓ)).card : ℝ) :=
        Finset.sum_le_sum hfib
    _ = K * S.card := by rw [← Finset.mul_sum, ← hsum]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.config_const, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:161-178, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The line-Frostman constant. -/
theorem config_const {r δ κ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hδκ : 100 * δ ≤ κ) (hδ : 0 < δ)
    (h8δ : 8 ≤ r ^ (-δ)) :
    2 * r ^ (-(25 * δ)) * r ^ (-δ) * (4 * r ^ (-δ)) * r ^ (-δ) ≤ r ^ (-κ) := by
  have e : 2 * r ^ (-(25 * δ)) * r ^ (-δ) * (4 * r ^ (-δ)) * r ^ (-δ) =
      8 * r ^ (-(28 * δ)) := by
    have e' : r ^ (-(28 * δ)) = r ^ (-(25 * δ)) * r ^ (-δ) * r ^ (-δ) * r ^ (-δ) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
    rw [e']; ring
  have e2 : r ^ (-κ) = r ^ (-(28 * δ)) * r ^ (-(κ - 28 * δ)) := by
    rw [← Real.rpow_add hr]; ring_nf
  have h1 : r ^ (-δ) ≤ r ^ (-(κ - 28 * δ)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h2 : 0 ≤ r ^ (-(28 * δ)) := (Real.rpow_pos_of_pos hr _).le
  rw [e, e2]
  have h3 : r ^ (-(28 * δ)) * 8 ≤ r ^ (-(28 * δ)) * r ^ (-(κ - 28 * δ)) :=
    mul_le_mul_of_nonneg_left (h8δ.trans h1) h2
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.config_mass, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:136-159, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The mass of the final family. -/
theorem config_mass {r δ κ D1 S1 S2 S3 : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hδκ : 100 * δ ≤ κ)
    (hδ : 0 < δ) (hrδ : r ^ δ ≤ 1 / 8) (hD0 : 0 ≤ D1) (h1 : r ^ δ * D1 ≤ S1)
    (h2 : S1 ≤ 4 * S2) (h3 : r ^ δ * S2 ≤ S3) : r ^ κ * D1 ≤ S3 := by
  have hpos : 0 ≤ r ^ δ := (Real.rpow_pos_of_pos hr _).le
  have e : r ^ κ = r ^ δ * r ^ δ * r ^ (κ - 2 * δ) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  have h4 : r ^ (κ - 2 * δ) ≤ r ^ δ := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h5 : r ^ κ ≤ r ^ δ * r ^ δ / 4 := by
    rw [e]
    have h6 : r ^ δ * r ^ δ * r ^ (κ - 2 * δ) ≤ r ^ δ * r ^ δ * (1 / 8) :=
      mul_le_mul_of_nonneg_left (h4.trans hrδ) (by positivity)
    have h7 : 0 ≤ r ^ δ * r ^ δ := by positivity
    linarith
  calc r ^ κ * D1 ≤ r ^ δ * r ^ δ / 4 * D1 := mul_le_mul_of_nonneg_right h5 hD0
    _ = r ^ δ * (r ^ δ * D1) / 4 := by ring
    _ ≤ r ^ δ * S1 / 4 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h1 hpos
    _ ≤ r ^ δ * (4 * S2) / 4 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h2 hpos
    _ = r ^ δ * S2 := by ring
    _ ≤ S3 := h3

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.eight_le_rpow_neg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:24-28, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem eight_le_rpow_neg {r δ : ℝ} (hr : 0 < r) (h : r ^ δ ≤ 1 / 8) : 8 ≤ r ^ (-δ) := by
  rw [Real.rpow_neg hr.le]
  have hpos : 0 < r ^ δ := Real.rpow_pos_of_pos hr _
  rw [le_inv_comm₀ (by norm_num) hpos]
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.exists_coarse_tubes, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/SharedArcs.lean:27-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit 5a2c82ba2c9f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A1: coarse tubes at scale `ρ` for a family of lines. -/
theorem exists_coarse_tubes (J₀ : Finset (E2 × E2)) (hJ₀ : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (J₁ : Finset (E2 × E2)) (tb : E2 × E2 → E2 × E2), J₁ ⊆ J₀ ∧
      (∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep ρ x y) ∧
      (∀ ℓ ∈ J₀, tb ℓ ∈ J₁) ∧
      (∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tb ℓ).1) (tb ℓ).2| < 9 * ρ ∧
        (dist ℓ.2 (tb ℓ).2 < ρ ∨ dist ℓ.2 (-(tb ℓ).2) < ρ)) := by
  classical
  obtain ⟨J, hJD, hJpair, hJmax⟩ := exists_maximal_pairwise J₀ (StripSep ρ)
  have hch : ∀ ℓ : E2 × E2, ∃ j : E2 × E2,
      ℓ ∈ J₀ → j ∈ J ∧ (ℓ = j ∨ ¬ StripSep ρ ℓ j ∨ ¬ StripSep ρ j ℓ) := by
    intro ℓ
    by_cases hℓ : ℓ ∈ J₀
    · by_cases hℓJ : ℓ ∈ J
      · exact ⟨ℓ, fun _ => ⟨hℓJ, Or.inl rfl⟩⟩
      · obtain ⟨j, hj, hj'⟩ := hJmax ℓ hℓ hℓJ
        exact ⟨j, fun _ => ⟨hj, Or.inr hj'⟩⟩
    · exact ⟨ℓ, fun h' => absurd h' hℓ⟩
  choose tb htb using hch
  refine ⟨J, tb, hJD, hJpair, fun ℓ hℓ => (htb ℓ hℓ).1, ?_⟩
  intro ℓ hℓ
  have hj := htb ℓ hℓ
  exact near_of_not_stripSep (hJ₀ ℓ hℓ) (hJ₀ _ (hJD hj.1)) hj.2 hρ

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_D_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:72-85, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_card_D_ge {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) : r ^ (2 * η - 1 - s) ≤ (D.card : ℝ) := by
  have hr := h.r_pos
  have h2 : (D.card : ℝ) = ∑ p ∈ P, ((bushOf D p).card : ℝ) :=
    card_eq_sum_bushOf (fun q hq => (h.D_mem q hq).1)
  have h3 : ∑ _p ∈ P, r ^ (η - s) ≤ ∑ p ∈ P, ((bushOf D p).card : ℝ) :=
    Finset.sum_le_sum (fun p hp => h.D_card p hp)
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : r ^ (η - 1) * r ^ (η - s) ≤ (P.card : ℝ) * r ^ (η - s) :=
    mul_le_mul_of_nonneg_right h.P_card (Real.rpow_nonneg hr.le _)
  have h5 : r ^ (2 * η - 1 - s) = r ^ (η - 1) * r ^ (η - s) := by
    rw [← Real.rpow_add hr]; ring_nf
  rw [h5, h2]
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.keptPins, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:131-134, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pins kept after removing `Bad`: those that keep at least half of their bush. -/
def keptPins (S Bad : Finset (E2 × E2)) : Finset E2 :=
  (S.image Prod.fst).filter (fun p =>
    (S.filter (fun q => q.1 = p)).card ≤ 2 * ((S \ Bad).filter (fun q => q.1 = p)).card)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.keptLabels, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:136-138, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The labels kept after removing `Bad` and the pins that lost more than half their bush. -/
def keptLabels (S Bad : Finset (E2 × E2)) : Finset (E2 × E2) :=
  (S \ Bad).filter (fun q => q.1 ∈ keptPins S Bad)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.keptLabels_subset, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:140-141, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem keptLabels_subset (S Bad : Finset (E2 × E2)) : keptLabels S Bad ⊆ S :=
  fun _ hq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.prune, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:221-260, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The failure survives pruning, with a worse `η'`, given the pin count and the bush
lower bound of the pruned family. -/
theorem FailData.prune {r s ε₀ η η' : ℝ} {S S' : Finset (E2 × E2)}
    (h : FailData r s ε₀ η (S.image Prod.fst) S) (hsub : S' ⊆ S) (hne : S'.Nonempty)
    (hηη : η ≤ η') (hr1 : r ≤ 1)
    (hcard : r ^ (η' - 1) ≤ ((S'.image Prod.fst).card : ℝ))
    (hbush : ∀ p ∈ S'.image Prod.fst, r ^ (η' - s) ≤ ((bushOf S' p).card : ℝ)) :
    FailData r s ε₀ η' (S'.image Prod.fst) S' := by
  have hr := h.r_pos
  have hPsub : S'.image Prod.fst ⊆ S.image Prod.fst := Finset.image_subset_image hsub
  refine ⟨hr, hne.image _, fun p hp => h.P_norm p (hPsub hp),
    fun p hp p' hp' hne' => h.P_sep p (hPsub hp) p' (hPsub hp') hne', hcard, ?_, ?_, hbush,
    fun p e e' he he' hne' => h.D_sep p e e' (hsub he) (hsub he') hne', ?_, ?_⟩
  · intro x ρ hρ
    have h1 := h.P_kt x ρ hρ
    have h2 : ((S'.image Prod.fst).filter (fun p => dist p x ≤ ρ)).card ≤
        ((S.image Prod.fst).filter (fun p => dist p x ≤ ρ)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hPsub)
    have hρr : 0 ≤ ρ / r := div_nonneg (hr.le.trans hρ) hr.le
    calc (((S'.image Prod.fst).filter (fun p => dist p x ≤ ρ)).card : ℝ)
        ≤ ((S.image Prod.fst).filter (fun p => dist p x ≤ ρ)).card := by exact_mod_cast h2
      _ ≤ r ^ (-η) * (ρ / r) := h1
      _ ≤ r ^ (-η') * (ρ / r) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hρr
  · intro q hq
    exact ⟨Finset.mem_image_of_mem _ hq, (h.D_mem q (hsub hq)).2⟩
  · intro p hp u hu ρ hρ
    have h1 := h.D_kt p (hPsub hp) u hu ρ hρ
    have hb : bushOf S' p ⊆ bushOf S p := by
      intro e he
      exact mem_bushOf.mpr (hsub (mem_bushOf.mp he))
    have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun e => dist e u ≤ ρ) hb)
    have hρr : 0 ≤ (ρ / r) ^ s := Real.rpow_nonneg (div_nonneg (hr.le.trans hρ) hr.le) _
    calc (((bushOf S' p).filter (fun e => dist e u ≤ ρ)).card : ℝ)
        ≤ ((bushOf S p).filter (fun e => dist e u ≤ ρ)).card := by exact_mod_cast h2
      _ ≤ r ^ (-η) * (ρ / r) ^ s := h1
      _ ≤ r ^ (-η') * (ρ / r) ^ s := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) hρr
  · intro J hJ hsep
    exact h.few_lines J (hJ.trans hsub) hsep

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.kept_bush, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:203-219, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A kept pin keeps at least half of its bush. -/
theorem kept_bush {S Bad : Finset (E2 × E2)} {p : E2}
    (hp : p ∈ (keptLabels S Bad).image Prod.fst) :
    ((bushOf S p).card : ℝ) ≤ 2 * ((bushOf (keptLabels S Bad) p).card : ℝ) := by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  have hk : q.1 ∈ keptPins S Bad := (Finset.mem_filter.mp hq).2
  have h1 := (Finset.mem_filter.mp hk).2
  have hfil : (keptLabels S Bad).filter (fun q' => q'.1 = q.1) =
      (S \ Bad).filter (fun q' => q'.1 = q.1) := by
    ext q'
    simp only [keptLabels, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hk⟩, h3⟩
  rw [card_bushOf, card_bushOf, hfil]
  exact_mod_cast h1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.kept_failData, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:61-134, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pruned family is again a failed configuration, with `η₂ = 5 η + 4 δ`. -/
theorem kept_failData {r s ε₀ η δ : ℝ} {S₁ Bad : Finset (E2 × E2)}
    (hfail₁ : FailData r s ε₀ (3 * η + 2 * δ) (S₁.image Prod.fst) S₁)
    (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hrδ : r ^ δ ≤ 1 / 8)
    (hS₁lb : r ^ δ * r ^ (2 * η - 1 - s) ≤ (S₁.card : ℝ))
    (hS₂card : (S₁.card : ℝ) ≤ 4 * (keptLabels S₁ Bad).card)
    (hne : (keptLabels S₁ Bad).Nonempty) :
    FailData r s ε₀ (5 * η + 4 * δ) ((keptLabels S₁ Bad).image Prod.fst)
      (keptLabels S₁ Bad) := by
  have hr := hfail₁.r_pos
  have hS₂S₁ : keptLabels S₁ Bad ⊆ S₁ := keptLabels_subset S₁ Bad
  apply FailData.prune hfail₁ hS₂S₁ hne (by linarith) hr1
  · -- the pin count
    have hM : ∀ p ∈ (keptLabels S₁ Bad).image Prod.fst,
        ((bushOf (keptLabels S₁ Bad) p).card : ℝ) ≤ 2 * r ^ (-(3 * η + 2 * δ) - s) := by
      intro p hp
      have hp1 : p ∈ S₁.image Prod.fst := Finset.image_subset_image hS₂S₁ hp
      have h1 : bushOf (keptLabels S₁ Bad) p ⊆ bushOf S₁ p := by
        intro e he; exact mem_bushOf.mpr (hS₂S₁ (mem_bushOf.mp he))
      have h2 := hfail₁.bush_le (by linarith) hp1
      have h4 : (2 : ℝ) ^ s ≤ 2 := by
        rcases le_or_gt 0 s with hs0 | hs0
        · calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
            _ = 2 := Real.rpow_one 2
        · have : (2 : ℝ) ^ s ≤ 2 ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs0.le
          rw [Real.rpow_zero] at this; linarith
      have h3 : r ^ (-(3 * η + 2 * δ)) * (2 / r) ^ s ≤ 2 * r ^ (-(3 * η + 2 * δ) - s) := by
        have e : r ^ (-(3 * η + 2 * δ)) * (2 / r) ^ s =
            (2 : ℝ) ^ s * r ^ (-(3 * η + 2 * δ) - s) := by
          rw [Real.div_rpow (by norm_num) hr.le, Real.rpow_sub hr]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hr _).le
      calc ((bushOf (keptLabels S₁ Bad) p).card : ℝ) ≤ (bushOf S₁ p).card := by
            exact_mod_cast Finset.card_le_card h1
        _ ≤ r ^ (-(3 * η + 2 * δ)) * (2 / r) ^ s := h2
        _ ≤ 2 * r ^ (-(3 * η + 2 * δ) - s) := h3
    have hsum : ((keptLabels S₁ Bad).card : ℝ) ≤
        (((keptLabels S₁ Bad).image Prod.fst).card : ℝ) * (2 * r ^ (-(3 * η + 2 * δ) - s)) := by
      rw [card_eq_sum_bushOf (fun q hq => Finset.mem_image_of_mem Prod.fst hq)]
      calc ∑ p ∈ (keptLabels S₁ Bad).image Prod.fst, ((bushOf (keptLabels S₁ Bad) p).card : ℝ)
          ≤ ∑ _p ∈ (keptLabels S₁ Bad).image Prod.fst, 2 * r ^ (-(3 * η + 2 * δ) - s) :=
            Finset.sum_le_sum hM
        _ = (((keptLabels S₁ Bad).image Prod.fst).card : ℝ) *
              (2 * r ^ (-(3 * η + 2 * δ) - s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have e1 : r ^ (5 * η + 4 * δ - 1) * r ^ (-(3 * η + 2 * δ) - s) =
        r ^ δ * (r ^ δ * r ^ (2 * η - 1 - s)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
    have hpos : 0 < r ^ (-(3 * η + 2 * δ) - s) := Real.rpow_pos_of_pos hr _
    have hX0 : 0 ≤ r ^ δ * r ^ (2 * η - 1 - s) := by positivity
    have h1 : r ^ (5 * η + 4 * δ - 1) * r ^ (-(3 * η + 2 * δ) - s) ≤
        (((keptLabels S₁ Bad).image Prod.fst).card : ℝ) * r ^ (-(3 * η + 2 * δ) - s) := by
      rw [e1]
      have h2 : r ^ δ * (r ^ δ * r ^ (2 * η - 1 - s)) ≤ 1 / 8 * (r ^ δ * r ^ (2 * η - 1 - s)) :=
        mul_le_mul_of_nonneg_right hrδ hX0
      linarith
    exact le_of_mul_le_mul_right h1 hpos
  · -- the bushes
    intro p hp
    have h1 := kept_bush hp
    have hp1 : p ∈ S₁.image Prod.fst := Finset.image_subset_image hS₂S₁ hp
    have h2 := hfail₁.D_card p hp1
    have h3 : r ^ (5 * η + 4 * δ - s) = r ^ (3 * η + 2 * δ - s) * r ^ (2 * η + 2 * δ) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h4 : r ^ (2 * η + 2 * δ) ≤ r ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    have h5 : 0 ≤ r ^ (3 * η + 2 * δ - s) := (Real.rpow_pos_of_pos hr _).le
    have h6 : r ^ (3 * η + 2 * δ - s) * r ^ (2 * η + 2 * δ) ≤ r ^ (3 * η + 2 * δ - s) * (1 / 8) :=
      mul_le_mul_of_nonneg_left (h4.trans hrδ) h5
    rw [h3]
    linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.lines_exist, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:45-69, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The lines: a maximal `StripSep r`-separated `J₀ ⊆ D` and a class map with the 9r/r
geometry (x0538's `cls_exists`, keeping the separation). -/
theorem lines_exist {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) :
    ∃ (J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2),
      J₀ ⊆ D ∧ (∀ x ∈ J₀, ∀ y ∈ J₀, x ≠ y → StripSep r x y) ∧ (∀ q ∈ D, cls q ∈ J₀) ∧
      (∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) := by
  obtain ⟨J, hJD, hJpair, hJmax⟩ := exists_maximal_pairwise D (StripSep r)
  have hch : ∀ q : E2 × E2, ∃ j : E2 × E2,
      q ∈ D → j ∈ J ∧ (q = j ∨ ¬ StripSep r q j ∨ ¬ StripSep r j q) := by
    intro q
    by_cases hq : q ∈ D
    · by_cases hqJ : q ∈ J
      · exact ⟨q, fun _ => ⟨hqJ, Or.inl rfl⟩⟩
      · obtain ⟨j, hj, hj'⟩ := hJmax q hq hqJ
        exact ⟨j, fun _ => ⟨hj, Or.inr hj'⟩⟩
    · exact ⟨q, fun h' => absurd h' hq⟩
  choose cls hcls using hch
  refine ⟨J, cls, hJD, hJpair, fun q hq => (hcls q hq).1, ?_⟩
  intro q hq
  have hj := hcls q hq
  have hq4 : ‖q.1‖ ≤ 4 := h.P_norm _ (h.D_mem q hq).1
  have hj4 : ‖(cls q).1‖ ≤ 4 := h.P_norm _ (h.D_mem _ (hJD hj.1)).1
  exact near_of_not_stripSep hq4 hj4 hj.2 h.r_pos

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.near_le_of_good, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Config.lean:139-255, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem near_le_of_good {r s κ Bt X K₁ K₃ c : ℝ} {S₁ S₃ : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2} {K₀ : ℕ} {q : E2 × E2}
    (hr : 0 < r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hS₃ : S₃ ⊆ S₁) (hq : q ∈ S₃)
    (hgood : ∀ k ≤ K₀, ((nearClass S₁ cls q (r * 2 ^ k)).card : ℝ) ≤
      Bt * (r * 2 ^ k) ^ (1 - s) * (classSize S₁ cls q : ℝ))
    (hK₀ : Real.logb 2 (8 / r) ≤ K₀)
    (hcls1 : (classSize S₁ cls q : ℝ) * (S₁.image cls).card ≤ K₁ * S₁.card)
    (hcls3 : (S₃.card : ℝ) ≤ K₃ * (S₃.image cls).card * (classSize S₃ cls q : ℝ))
    (hsize : (S₁.card : ℝ) ≤ X * S₃.card)
    (hBt : 0 ≤ Bt) (hX : 0 ≤ X) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃)
    (hconst : 2 * Bt * K₁ * X * K₃ ≤ r ^ (-κ)) (hκ1 : 1 ≤ r ^ (-κ)) (hc : r ≤ c) :
    (((S₃.filter (fun q' => cls q' = cls q)).filter (fun q' => dist q'.1 q.1 < c)).card : ℝ) ≤
      r ^ (-κ) * c ^ (1 - s) * (S₃.filter (fun q' => cls q' = cls q)).card := by
  have hc0 : 0 < c := hr.trans_le hc
  have hcl0 : (0 : ℝ) ≤ (S₃.filter (fun q' => cls q' = cls q)).card := Nat.cast_nonneg _
  have hsub : ((S₃.filter (fun q' => cls q' = cls q)).filter (fun q' => dist q'.1 q.1 < c)) ⊆
      S₃.filter (fun q' => cls q' = cls q) := Finset.filter_subset _ _
  have hle := Finset.card_le_card hsub
  rcases le_or_gt 1 c with hc1 | hc1
  · -- `c ≥ 1`: trivial
    have h1 : 1 ≤ c ^ (1 - s) := Real.one_le_rpow hc1 (by linarith)
    have h2 : 1 ≤ r ^ (-κ) * c ^ (1 - s) := by nlinarith
    calc ((((S₃.filter (fun q' => cls q' = cls q)).filter
            (fun q' => dist q'.1 q.1 < c)).card : ℝ))
        ≤ (S₃.filter (fun q' => cls q' = cls q)).card := by exact_mod_cast hle
      _ = 1 * (S₃.filter (fun q' => cls q' = cls q)).card := by ring
      _ ≤ r ^ (-κ) * c ^ (1 - s) * (S₃.filter (fun q' => cls q' = cls q)).card :=
          mul_le_mul_of_nonneg_right h2 hcl0
  · -- `r ≤ c < 1`: the dyadic scale `r 2 ^ k ∈ [c, 2 c)`
    have hcr : 0 < c / r := div_pos hc0 hr
    have hlb0 : 0 ≤ Real.logb 2 (c / r) := by
      apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ hr]; linarith
    set k := ⌈Real.logb 2 (c / r)⌉₊ with hk
    have hkK : k ≤ K₀ := by
      apply Nat.ceil_le.mpr
      refine le_trans ?_ hK₀
      apply Real.logb_le_logb_of_le (by norm_num) hcr
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    have h2k : (2 : ℝ) ^ (k : ℝ) = 2 ^ k := Real.rpow_natCast 2 k
    have hup : c ≤ r * 2 ^ k := by
      have h1 : c / r = 2 ^ (Real.logb 2 (c / r)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hcr).symm
      have h2 : (2 : ℝ) ^ (Real.logb 2 (c / r)) ≤ 2 ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      rw [h2k] at h2
      have h3 : c / r ≤ 2 ^ k := h1 ▸ h2
      rw [div_le_iff₀ hr] at h3
      linarith
    have hdown : r * 2 ^ k ≤ 2 * c := by
      have h1 : (k : ℝ) < Real.logb 2 (c / r) + 1 := Nat.ceil_lt_add_one hlb0
      have h2 : (2 : ℝ) ^ (k : ℝ) ≤ 2 ^ (Real.logb 2 (c / r) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hcr,
        Real.rpow_one, h2k] at h2
      have h3 : r * 2 ^ k ≤ r * (c / r * 2) := mul_le_mul_of_nonneg_left h2 hr.le
      have h4 : r * (c / r * 2) = 2 * c := by field_simp
      linarith
    -- the near pins of `S₃` are near pins of `S₁` at the scale `r 2 ^ k`
    have hsub2 : ((S₃.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)) ⊆ nearClass S₁ cls q (r * 2 ^ k) := by
      intro q' hq'
      simp only [Finset.mem_filter] at hq'
      simp only [nearClass, Finset.mem_filter]
      refine ⟨hS₃ hq'.1.1, hq'.1.2, ?_⟩
      rw [dist_comm]
      linarith [hq'.2]
    have hnear0 : ((((S₃.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (nearClass S₁ cls q (r * 2 ^ k)).card := by
      exact_mod_cast Finset.card_le_card hsub2
    have hnear := hnear0.trans (hgood k hkK)
    -- `(r 2 ^ k) ^ (1 - s) ≤ 2 c ^ (1 - s)`
    have hpow : (r * 2 ^ k) ^ (1 - s) ≤ 2 * c ^ (1 - s) := by
      have h1 : (r * 2 ^ k) ^ (1 - s) ≤ (2 * c) ^ (1 - s) :=
        Real.rpow_le_rpow (by positivity) hdown (by linarith)
      rw [Real.mul_rpow (by norm_num) hc0.le] at h1
      have h2 : (2 : ℝ) ^ (1 - s) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - s) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h3 : 0 ≤ c ^ (1 - s) := Real.rpow_nonneg hc0.le _
      nlinarith
    -- class sizes: `classSize S₁ ≤ K₁ X K₃ classSize S₃`
    have hq1 : q ∈ S₁ := hS₃ hq
    have hN1 : (0 : ℝ) < (S₁.image cls).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨cls q, Finset.mem_image_of_mem cls hq1⟩
    have hN31 : ((S₃.image cls).card : ℝ) ≤ (S₁.image cls).card := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hS₃)
    have hc3 : (0 : ℝ) ≤ (classSize S₃ cls q : ℝ) := Nat.cast_nonneg _
    have hclass : (classSize S₁ cls q : ℝ) ≤ K₁ * X * K₃ * (classSize S₃ cls q : ℝ) := by
      have h1 : (classSize S₁ cls q : ℝ) * (S₁.image cls).card ≤
          K₁ * X * K₃ * (classSize S₃ cls q : ℝ) * (S₁.image cls).card := by
        calc (classSize S₁ cls q : ℝ) * (S₁.image cls).card ≤ K₁ * S₁.card := hcls1
          _ ≤ K₁ * (X * S₃.card) := mul_le_mul_of_nonneg_left hsize hK₁
          _ ≤ K₁ * (X * (K₃ * (S₃.image cls).card * (classSize S₃ cls q : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ hK₁
              exact mul_le_mul_of_nonneg_left hcls3 hX
          _ ≤ K₁ * (X * (K₃ * (S₁.image cls).card * (classSize S₃ cls q : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ hK₁
              apply mul_le_mul_of_nonneg_left _ hX
              apply mul_le_mul_of_nonneg_right _ hc3
              exact mul_le_mul_of_nonneg_left hN31 hK₃
          _ = K₁ * X * K₃ * (classSize S₃ cls q : ℝ) * (S₁.image cls).card := by ring
      exact le_of_mul_le_mul_right h1 hN1
    have hcs3 : (classSize S₃ cls q : ℝ) = (S₃.filter (fun q' => cls q' = cls q)).card := rfl
    have hc1s : 0 ≤ c ^ (1 - s) := Real.rpow_nonneg hc0.le _
    calc ((((S₃.filter (fun q' => cls q' = cls q)).filter
            (fun q' => dist q'.1 q.1 < c)).card : ℝ))
        ≤ Bt * (r * 2 ^ k) ^ (1 - s) * (classSize S₁ cls q : ℝ) := hnear
      _ ≤ Bt * (2 * c ^ (1 - s)) * (K₁ * X * K₃ * (classSize S₃ cls q : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hBt) hclass (Nat.cast_nonneg _)
          positivity
      _ = (2 * Bt * K₁ * X * K₃) * c ^ (1 - s) * (classSize S₃ cls q : ℝ) := by ring
      _ ≤ r ^ (-κ) * c ^ (1 - s) * (classSize S₃ cls q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hc3
          exact mul_le_mul_of_nonneg_right hconst hc1s
      _ = r ^ (-κ) * c ^ (1 - s) * (S₃.filter (fun q' => cls q' = cls q)).card := by rw [hcs3]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.not_mem_bad_of_kept, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:143-145, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem not_mem_bad_of_kept {S Bad : Finset (E2 × E2)} {q : E2 × E2}
    (hq : q ∈ keptLabels S Bad) : q ∉ Bad :=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.palScale_pos', obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:21-22, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem palScale_pos' {r : ℝ} (hr : 0 < r) (n j : ℕ) : 0 < palScale r n j :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.prune_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:147-201, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `|S| ≤ 2 |kept labels| + 2 |Bad|`. -/
theorem prune_card (S Bad : Finset (E2 × E2)) (hBad : Bad ⊆ S) :
    (S.card : ℝ) ≤ 2 * (keptLabels S Bad).card + 2 * Bad.card := by
  classical
  set P := S.image Prod.fst with hP
  have fib : ∀ T : Finset (E2 × E2), T ⊆ S →
      (T.card : ℝ) = ∑ p ∈ P, ((T.filter (fun q => q.1 = p)).card : ℝ) := by
    intro T hT
    have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := P)
      (fun q hq => Finset.mem_image_of_mem Prod.fst (hT hq))
    rw [this]; push_cast; rfl
  have hS2 : S \ Bad ⊆ S := Finset.sdiff_subset
  have hsplit : ∀ p, ((S.filter (fun q => q.1 = p)).card : ℕ) =
      ((S \ Bad).filter (fun q => q.1 = p)).card + (Bad.filter (fun q => q.1 = p)).card := by
    intro p
    have heq : (S \ Bad).filter (fun q => q.1 = p) =
        S.filter (fun q => q.1 = p) \ Bad.filter (fun q => q.1 = p) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hBad)]
    have := Finset.card_le_card (Finset.filter_subset_filter (fun q : E2 × E2 => q.1 = p) hBad)
    omega
  have hpt : ∀ p ∈ P, ((S.filter (fun q => q.1 = p)).card : ℝ) ≤
      2 * (((keptLabels S Bad).filter (fun q => q.1 = p)).card : ℝ) +
        2 * ((Bad.filter (fun q => q.1 = p)).card : ℝ) := by
    intro p hp
    by_cases hk : p ∈ keptPins S Bad
    · have hfil : (keptLabels S Bad).filter (fun q => q.1 = p) =
          (S \ Bad).filter (fun q => q.1 = p) := by
        ext q
        simp only [keptLabels, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hk⟩, h3⟩
      rw [hfil]
      have h1 := (Finset.mem_filter.mp hk).2
      have h1' : ((S.filter (fun q => q.1 = p)).card : ℝ) ≤
          2 * (((S \ Bad).filter (fun q => q.1 = p)).card : ℝ) := by exact_mod_cast h1
      have h2 : (0 : ℝ) ≤ ((Bad.filter (fun q => q.1 = p)).card : ℝ) := Nat.cast_nonneg _
      linarith
    · have h1 : ¬ ((S.filter (fun q => q.1 = p)).card ≤
          2 * ((S \ Bad).filter (fun q => q.1 = p)).card) := by
        intro hle; exact hk (Finset.mem_filter.mpr ⟨hp, hle⟩)
      have h2 := hsplit p
      have h3 : ((S.filter (fun q => q.1 = p)).card : ℕ) ≤
          2 * (Bad.filter (fun q => q.1 = p)).card := by omega
      have h3' : ((S.filter (fun q => q.1 = p)).card : ℝ) ≤
          2 * ((Bad.filter (fun q => q.1 = p)).card : ℝ) := by exact_mod_cast h3
      have h4 : (0 : ℝ) ≤ (((keptLabels S Bad).filter (fun q => q.1 = p)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
  rw [fib S le_rfl, fib (keptLabels S Bad) (keptLabels_subset S Bad), fib Bad hBad,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hpt

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.configLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:180-342, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **The configuration leaf.** -/
theorem configLeaf {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : ConfigLeaf s := by
  intro κ hκ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (κ / 100) (1 / 100) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδκ : 100 * δ ≤ κ := by
    have : δ ≤ κ / 100 := by rw [hδ]; exact min_le_left _ _
    linarith
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; exact min_le_right _ _
  refine ⟨κ, hκ, le_rfl, δ, hδ0, ?_⟩
  intro n _
  obtain ⟨rA, hrA, _, hregA⟩ := FailData.regularize s δ hs0.le hs1.le hδ0 1
  obtain ⟨rB, hrB, _, hregB⟩ :=
    FailData.regularize s δ hs0.le hs1.le hδ0 (12 * (n + 1) * (n + 1) * (n + 1))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 10 ^ 4 / (1 - (1 / 2 : ℝ) ^ (1 - s)) := ⟨_, rfl⟩
  have hq : (1 / 2 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hA0 : 0 < A := by rw [hA]; apply div_pos (by norm_num); linarith
  obtain ⟨rL, hrL, hlog⟩ := ceil_logb_le (C := 4 * A) (δ := 13 * δ) (by positivity)
    (by positivity) (by linarith)
  obtain ⟨r8, hr8, h8⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := δ) (B := 1 / 8) hδ0 (by norm_num)
  refine ⟨min (min (min rA rB) (min rL r8)) (1 / 100),
    lt_min (lt_min (lt_min hrA hrB) (lt_min hrL hr8)) (by norm_num), ?_⟩
  intro r ε₀ η P D hr hrr hε₀ hε₀δ hη hηδ h
  have hrA' : r ≤ rA := hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hrB' : r ≤ rB := hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hrL' : r ≤ rL := hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hr8' : r ≤ r8 := hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hr100 : r ≤ 1 / 100 := hrr.trans (min_le_right _ _)
  have hr1 : r ≤ 1 := by linarith
  have hrδ : r ^ δ ≤ 1 / 8 := h8 r hr hr8'
  have h8δ : 8 ≤ r ^ (-δ) := eight_le_rpow_neg hr hrδ
  have hlogr := hlog r hr hrL'
  -- lines and tubes
  obtain ⟨J₀, cls, hJD, hJsep, hcls, hgeo⟩ := lines_exist h
  have hJ4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4 := fun ℓ hℓ => h.P_norm _ (h.D_mem ℓ (hJD hℓ)).1
  have htubes : ∀ j : ℕ, ∃ (J₁ : Finset (E2 × E2)) (tb : E2 × E2 → E2 × E2), J₁ ⊆ J₀ ∧
      (∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep (palScale r n j) x y) ∧
      (∀ ℓ ∈ J₀, tb ℓ ∈ J₁) ∧
      (∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tb ℓ).1) (tb ℓ).2| < 9 * palScale r n j ∧
        (dist ℓ.2 (tb ℓ).2 < palScale r n j ∨ dist ℓ.2 (-(tb ℓ).2) < palScale r n j)) :=
    fun j => exists_coarse_tubes J₀ hJ4 (palScale_pos' hr n j)
  choose J₁ tb hJ₁sub hJ₁sep htbmem htbgeo using htubes
  -- first regularization: balanced classes
  obtain ⟨S₁, hS₁D, hmass₁, hfail₁, _, hbal₁⟩ := hregA r ε₀ η hrA' hη.le (by linarith) P D h
    (I := Unit) (Y := fun _ => E2 × E2) (by simp) (fun _ => cls)
  have hcls₁ : Balanced S₁ cls (r ^ (-δ)) := hbal₁ ()
  have hK0 : 0 < r ^ (-δ) := Real.rpow_pos_of_pos hr _
  -- the bad labels are at most a quarter
  obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℕ, K₀ = ⌈Real.logb 2 (8 / r)⌉₊ := ⟨_, rfl⟩
  have hK₀ : Real.logb 2 (8 / r) ≤ K₀ := by rw [hK₀def]; exact Nat.le_ceil _
  rw [← hK₀def] at hlogr
  have hBt0 : 0 < r ^ (-(25 * δ)) := Real.rpow_pos_of_pos hr _
  have hBadsub : badLabels S₁ cls r s (r ^ (-(25 * δ))) K₀ ⊆ S₁ := Finset.filter_subset _ _
  have hbadc := badLabels_card h hs0.le hs1 hr100 hη hgeo hS₁D hcls₁ hK0.le hBt0 K₀
  rw [← hA] at hbadc
  have hD := fcls_card_D_ge h
  have hS₁lb : r ^ δ * r ^ (2 * η - 1 - s) ≤ (S₁.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hD (Real.rpow_pos_of_pos hr _).le).trans hmass₁
  have hN : ((S₁.image cls).card : ℝ) ≤ r ^ (-(2 * s) - ε₀) := by
    have h1 : S₁.image cls ⊆ J₀ := by
      intro ℓ hℓ
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hℓ
      exact hcls q (hS₁D hq)
    have h2 := h.few_lines J₀ hJD hJsep
    have h3 : ((S₁.image cls).card : ℝ) ≤ J₀.card := by exact_mod_cast Finset.card_le_card h1
    linarith
  have hfour := bad_arith hr hr1 hηδ hε₀δ hA0.le (by positivity : (0 : ℝ) ≤ (K₀ : ℝ) + 1)
    (Nat.cast_nonneg _) hS₁lb hN hlogr
  have hS₁ne : S₁.Nonempty := by
    obtain ⟨p, hp⟩ := hfail₁.P_ne
    obtain ⟨q, hq, _⟩ := Finset.mem_image.mp hp
    exact ⟨q, hq⟩
  have hS₁pos : (0 : ℝ) < S₁.card := by exact_mod_cast hS₁ne.card_pos
  have hBad4 : 4 * ((badLabels S₁ cls r s (r ^ (-(25 * δ))) K₀).card : ℝ) ≤ S₁.card := by
    have h1 : 4 * ((badLabels S₁ cls r s (r ^ (-(25 * δ))) K₀).card : ℝ) * S₁.card ≤
        S₁.card * S₁.card := by linarith
    exact le_of_mul_le_mul_right h1 hS₁pos
  -- pruning
  set Bad := badLabels S₁ cls r s (r ^ (-(25 * δ))) K₀ with hBad
  set S₂ := keptLabels S₁ Bad with hS₂
  have hS₂S₁ : S₂ ⊆ S₁ := keptLabels_subset S₁ Bad
  have hS₂card : (S₁.card : ℝ) ≤ 4 * S₂.card := by
    have := prune_card S₁ Bad hBadsub
    linarith
  have hS₂ne : S₂.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S₂.card := by linarith
    exact_mod_cast this
  have hfail₂ : FailData r s ε₀ (5 * η + 4 * δ) (S₂.image Prod.fst) S₂ :=
    kept_failData hfail₁ hr1 hs1.le hη.le hδ0.le hrδ hS₁lb hS₂card hS₂ne
  -- second regularization: every palette map
  obtain ⟨S₃, hS₃S₂, hmass₃, hfail₃, hfst₃, hbal₃⟩ := hregB r ε₀ (5 * η + 4 * δ) hrB'
    (by positivity) (by linarith) _ _ hfail₂
    (I := Fin 12 × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (Y := cfgY n) (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring))
    (cfgMaps r n cls tb)
  have hS₃S₁ : S₃ ⊆ S₁ := hS₃S₂.trans hS₂S₁
  have hS₃D : S₃ ⊆ D := hS₃S₁.trans hS₁D
  have hKκ : r ^ (-δ) ≤ r ^ (-κ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hcls₃ : Balanced S₃ cls (r ^ (-δ)) := hbal₃ (0, 0, 0, 0)
  -- sizes
  have hS₃lb : r ^ δ * (S₂.card : ℝ) ≤ S₃.card := hmass₃
  have hsize : (S₁.card : ℝ) ≤ 4 * r ^ (-δ) * S₃.card := by
    have h1 : r ^ (-δ) * r ^ δ = 1 := by rw [← Real.rpow_add hr]; simp
    have h2 : (S₂.card : ℝ) ≤ r ^ (-δ) * S₃.card := by
      calc (S₂.card : ℝ) = r ^ (-δ) * (r ^ δ * S₂.card) := by rw [← mul_assoc, h1, one_mul]
        _ ≤ r ^ (-δ) * S₃.card := mul_le_mul_of_nonneg_left hS₃lb hK0.le
    linarith
  refine ⟨S₃, J₀, cls, J₁, tb, ?_⟩
  exact {
    fail := h.mono_eta (by linarith) hr1
    sub := hS₃D
    mass := config_mass hr hr1 hδκ hδ0 hrδ (Nat.cast_nonneg _) hmass₁ hS₂card hS₃lb
    failS := hfail₃.mono_eta (by linarith) hr1
    lines_sub := hJD
    lines_sep := hJsep
    cls_mem := hcls
    cls_geo := hgeo
    line_frostman := by
      intro q hq c hc
      have hq2 : q ∈ S₂ := hS₃S₂ hq
      have hq1 : q ∈ S₁ := hS₂S₁ hq2
      have hnb : q ∉ Bad := not_mem_bad_of_kept hq2
      have hgood : ∀ k ≤ K₀, ((nearClass S₁ cls q (r * 2 ^ k)).card : ℝ) ≤
          r ^ (-(25 * δ)) * (r * 2 ^ k) ^ (1 - s) * (classSize S₁ cls q : ℝ) := by
        intro k hk
        by_contra hlt
        push Not at hlt
        exact hnb (Finset.mem_filter.mpr ⟨hq1, k, hk, hlt⟩)
      have hconst := config_const hr hr1 hδκ hδ0 h8δ
      have hκ1 : 1 ≤ r ^ (-κ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith)
      exact near_le_of_good hr hs0.le hs1.le hS₃S₁ hq hgood hK₀ (classSize_mul_le hcls₁ hq1)
        (card_le_balanced hcls₃ hq) hsize hBt0.le (by positivity) hK0.le hK0.le hconst hκ1 hc
    tubes_sub := hJ₁sub
    tubes_sep := fun j _ => hJ₁sep j
    tube_mem := fun j _ => htbmem j
    tube_geo := fun j _ => htbgeo j
    bal_pin := Balanced.mono hfst₃ hKκ
    bal_cls := Balanced.mono hcls₃ hKκ
    bal_cell := fun i hi => Balanced.mono (hbal₃ (1, ⟨i, Nat.lt_succ_of_le hi⟩, 0, 0)) hKκ
    bal_arc := fun j hj => Balanced.mono (hbal₃ (2, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_tube := fun j hj => Balanced.mono (hbal₃ (3, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_pin_arc := fun j hj => Balanced.mono (hbal₃ (4, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_pin_tube := fun j hj => Balanced.mono (hbal₃ (5, 0, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_cell_cls := fun i hi => Balanced.mono (hbal₃ (6, ⟨i, Nat.lt_succ_of_le hi⟩, 0, 0)) hKκ
    bal_cell_arc := fun i hi j hj =>
      Balanced.mono (hbal₃ (7, ⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_cell_tube := fun i hi j hj =>
      Balanced.mono (hbal₃ (8, ⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩, 0)) hKκ
    bal_tube2 := fun h hh a ha =>
      Balanced.mono (hbal₃ (9, ⟨h, Nat.lt_succ_of_le hh⟩, ⟨a, Nat.lt_succ_of_le ha⟩, 0)) hKκ
    bal_pin_tube2 := fun h hh a ha =>
      Balanced.mono (hbal₃ (10, ⟨h, Nat.lt_succ_of_le hh⟩, ⟨a, Nat.lt_succ_of_le ha⟩, 0)) hKκ
    bal_cell_tube2 := fun i hi h hh a ha =>
      Balanced.mono (hbal₃ (11, ⟨h, Nat.lt_succ_of_le hh⟩, ⟨a, Nat.lt_succ_of_le ha⟩,
        ⟨i, Nat.lt_succ_of_le hi⟩)) hKκ }

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.UniformityLeaf, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Leaves.lean:121-133, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Leaf (U), the profile analysis: approximate monotonicity, slope `≤ 1`, endpoint `s n`,
the lower bounds and the premise, all with additive slack `e n`, force
`F t ≤ s t + d n`. (x0651's `small_frontloading_of_all_scale_energy` is the exact form.) -/
def UniformityLeaf (s : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ e : ℝ, 0 < e ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ F G : ℕ → ℝ,
    |F n - s * n| ≤ e * n →
    (∀ i j : ℕ, i ≤ j → j ≤ n → F i ≤ F j + e * n) →
    (∀ i j : ℕ, i ≤ j → j ≤ n → F j - F i ≤ ((j : ℝ) - i) + e * n) →
    (∀ t : ℕ, t ≤ n → s * t - e * n ≤ F t) →
    (∀ t : ℕ, t ≤ n → (t : ℝ) - e * n ≤ G t ∧ G t ≤ 2 * t + e * n) →
    (∀ h a : ℕ, 0 < h → h ≤ a → a ≤ n → ∃ y : ℕ, h ≤ y ∧ y ≤ a ∧
      G y + F (a - y) ≤ F a + G h - F h + e * n) →
    ∀ t : ℕ, t ≤ n → F t ≤ s * t + d * n

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushOf_unit, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:79-81, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bushOf_unit (h : FailData r s ε₀ ε (S.image Prod.fst) S) (p₀ : E2) :
    ∀ e ∈ bushOf S p₀, ‖e‖ = 1 :=
  fun _ he => (h.D_mem _ (mem_bushOf.mp he)).2

end Profiles
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.card_le_cellCount_mul, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:151-173, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- If every closed ball of radius `2 ρ` holds at most `A` pins, `#Q ≤ A · cellCount Q ρ`. -/
theorem card_le_cellCount_mul (Q : Finset E2) {ρ A : ℝ} (hρ : 0 < ρ)
    (hA : ∀ x ∈ Q, ((Q.filter (fun z => dist z x ≤ 2 * ρ)).card : ℝ) ≤ A) :
    (Q.card : ℝ) ≤ A * cellCount Q ρ := by
  classical
  unfold cellCount
  have hsum : (Q.card : ℝ) = ∑ c ∈ Q.image (cellOf ρ), ((Q.filter (fun z => cellOf ρ z = c)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := cellOf ρ) (s := Q) (t := Q.image (cellOf ρ))
      (fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    rw [this]; push_cast; rfl
  rw [hsum]
  calc ∑ c ∈ Q.image (cellOf ρ), ((Q.filter (fun z => cellOf ρ z = c)).card : ℝ)
      ≤ ∑ _c ∈ Q.image (cellOf ρ), A := by
        apply Finset.sum_le_sum
        intro c hc
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        refine le_trans ?_ (hA x hx)
        have hsub : Q.filter (fun z => cellOf ρ z = cellOf ρ x) ⊆ Q.filter (fun z => dist z x ≤ 2 * ρ) := by
          intro z hz
          obtain ⟨hzQ, hzc⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hzQ, dist_le_of_cellOf_eq hρ hzc⟩
        exact_mod_cast Finset.card_le_card hsub
    _ = A * (Q.image (cellOf ρ)).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.logb_le_of_le_mul_rpow, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:175-184, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `log_B` comparison: `X ≤ c B ^ k Y` gives `log_B X ≤ log_B Y + k + log_B c`. -/
theorem logb_le_of_le_mul_rpow {B X Y c k : ℝ} (hB : 1 < B) (hX : 0 < X) (hY : 0 < Y) (hc : 0 < c)
    (h : X ≤ c * B ^ k * Y) : Real.logb B X ≤ Real.logb B Y + k + Real.logb B c := by
  have hB0 : 0 < B := by linarith
  have hBk : 0 < B ^ k := Real.rpow_pos_of_pos hB0 k
  have h1 : Real.logb B X ≤ Real.logb B (c * B ^ k * Y) :=
    Real.logb_le_logb_of_le hB hX h
  rw [Real.logb_mul (by positivity) hY.ne', Real.logb_mul hc.ne' hBk.ne',
    Real.logb_rpow hB0 (by linarith)] at h1
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_ge_of_balls, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:328-344, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `F t ≥ α - β` if `#Q ≥ B ^ α` and every `2 B ^ (-t)`-ball around a point of `Q` holds at
most `B ^ β` points. -/
theorem cellProfile_ge_of_balls {Q : Finset E2} (hQ : Q.Nonempty) {B : ℝ} (hB : 1 < B)
    (t : ℕ) {α β : ℝ} (hcard : B ^ α ≤ (Q.card : ℝ))
    (hball : ∀ x ∈ Q, ((Q.filter (fun z => dist z x ≤ 2 * B ^ (-(t : ℝ)))).card : ℝ) ≤
      B ^ β) :
    α - β ≤ cellProfile Q B t := by
  have hB0 : 0 < B := by linarith
  have hρ : 0 < B ^ (-(t : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hcnt := card_le_cellCount_mul Q hρ hball
  have hpos : (0 : ℝ) < cellCount Q (B ^ (-(t : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have h' : B ^ α ≤ 1 * B ^ β * cellCount Q (B ^ (-(t : ℝ))) := by
    rw [one_mul]; exact hcard.trans hcnt
  have := logb_le_of_le_mul_rpow hB (Real.rpow_pos_of_pos hB0 α) hpos one_pos h'
  rw [Real.logb_rpow hB0 (by linarith), Real.logb_one] at this
  unfold cellProfile
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
