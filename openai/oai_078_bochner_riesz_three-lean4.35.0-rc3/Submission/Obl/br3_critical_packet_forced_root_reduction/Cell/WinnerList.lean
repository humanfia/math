import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalizerList
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.GeometricSplit

/-!
# The incoming coarse label lists the current winner label

The current winner label of a sample is `(geometricTag O, tag)` with a numerical tag in
`Fin q`. In the isotropic cut (`b_* = 0`) the geometric part is the nominal grid localizer of
the original site, which the incoming coarse label lists (`Cell/LocalizerList`). Hence the
winner label lies in a list of at most `q · #localizerList` values determined by the
incoming coarse label: the hypothesis `hJlist` of `iso_cut_repayment`.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem

/-- The winner labels listed by an incoming coarse label. -/
noncomputable def winnerList (S : PacketSystem) (r : ℝ) (q : ℕ) (a : ℝ) (vc xc : E2)
    (Kt Nv Nx : ℕ) : Finset (Fin (geometricLocalizers S r 0).card × Fin q) := by
  classical
  exact (Finset.univ.filter (fun j => geometricLabel S r 0 j ∈
    localizerList S.ε r 1 a vc xc Kt Nv Nx)) ×ˢ Finset.univ

theorem card_winnerList_le (S : PacketSystem) (r : ℝ) (q : ℕ) (a : ℝ) (vc xc : E2)
    (Kt Nv Nx : ℕ) :
    (winnerList S r q a vc xc Kt Nv Nx).card ≤
      (2 * Kt + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) * q := by
  classical
  unfold winnerList
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  refine le_trans ?_ (card_localizerList_le S.ε r 1 a vc xc Kt Nv Nx)
  apply Finset.card_le_card_of_injOn (geometricLabel S r 0)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j _ l _ hjl
    exact geometricLabel_injective S r 0 hjl

/-- **Winner list.** The current winner label of a site is listed by its incoming coarse
label (isotropic cut, `b_* = 0`). -/
theorem winner_mem_winnerList {B : ClassBounds} (S : PacketSystem) (hS : S.InClass B) {r : ℝ}
    (hr : 0 ≤ r) {q : ℕ} (O : Fin S.m) (tag : Fin q) (a : ℝ) (vc xc : E2) {Ca Cv Cx : ℝ}
    (ha : |a - S.c O| ≤ Ca) (hv : ‖S.W O - vc‖ ≤ Cv) (hx : ‖S.Y O + (a - S.c O) • S.W O - xc‖ ≤ Cx)
    (Kt Nv Nx : ℕ) (hKt : Ca * 2 ^ TimeBoxes.exponent S.ε r + 2 ≤ Kt) (hNv : Cv / 1 + 1 ≤ Nv)
    (hNx : (Cx + (S.ε ^ r / 2 + Ca) * Cv) / (S.ε ^ r * 1) + 1 ≤ Nx) :
    (geometricTag S r 0 O, tag) ∈ winnerList S r q a vc xc Kt Nv Nx := by
  classical
  unfold winnerList
  refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_univ _⟩
  rw [geometricLabel_tag, Real.rpow_zero]
  have hc := ((hS.2.2.2.2.2.2.2.2.2.2.2.2.2) O).1
  exact localizerLabel_mem_localizerList hS.1 hS.2.1.le hr one_pos hc (S.W O) (S.Y O) a vc xc
    ha hv hx Kt Nv Nx hKt hNv hNx

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
