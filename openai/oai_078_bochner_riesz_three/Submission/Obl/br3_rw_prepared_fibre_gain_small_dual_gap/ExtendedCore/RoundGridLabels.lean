-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/RoundGridLabels.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.GlobalCoarse
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.RoundGridLabels

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (roundGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

noncomputable def realize (h : ℝ) (b : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => (b i : ℝ) * h)

theorem realize_injective {h : ℝ} (hh : h ≠ 0) : Function.Injective (realize h) := by
  intro a b hab
  funext i
  have hi := congrArg (fun x : Plane => x i) hab
  change (a i : ℝ) * h = (b i : ℝ) * h at hi
  exact_mod_cast (mul_right_cancel₀ hh hi)

theorem round_eq (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) (k : ℕ) (x : Plane) :
    roundGrid (mesh N k) x = realize (mesh N k) (q k x) := by
  ext i
  change (⌊x i / mesh N k⌋ : ℝ) * mesh N k = (q k x i : ℝ) * mesh N k
  rw [hq]
  congr 2
  dsimp [mesh]
  field_simp

theorem cells_iff (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) (k : ℕ) (x y : Plane) :
    roundGrid (mesh N k) x = roundGrid (mesh N k) y ↔ q k x = q k y := by
  rw [round_eq N q hq, round_eq N q hq]
  exact (realize_injective (mesh_pos N k).ne').eq_iff

theorem image_card (N : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) (k : ℕ) (P : Finset Plane) :
    (P.image (roundGrid (mesh N k))).card = (P.image (q k)).card := by
  classical
  have hfun : roundGrid (mesh N k) = fun x => realize (mesh N k) (q k x) := by
    funext x
    exact round_eq N q hq k x
  rw [hfun]
  change (P.image (realize (mesh N k) ∘ q k)).card = _
  rw [← image_image]
  exact card_image_of_injective _ (realize_injective (mesh_pos N k).ne')

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.RoundGridLabels
