import Submission.Obl.k4_narrow_projected_row_parents.RowField
import Submission.Obl.k4_scalar_grid_density_extension.GridRelation

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_general_parent_projected_layers
open Submission.Obl.k4_general_parent_projected_layers.PreparedModel

noncomputable section

/-- At most two coarse bins meet a given fine bin. -/
def coarsenList (E E' : ℝ) (L : Finset ℤ) : Finset ℤ :=
  L.biUnion fun j => {⌊(j : ℝ) * E / E'⌋, ⌊(j : ℝ) * E / E'⌋ + 1}

theorem card_coarsenList (E E' : ℝ) (L : Finset ℤ) :
    (coarsenList E E' L).card ≤ 2 * L.card := by
  classical
  calc (coarsenList E E' L).card
      ≤ ∑ j ∈ L, ({⌊(j : ℝ) * E / E'⌋, ⌊(j : ℝ) * E / E'⌋ + 1} : Finset ℤ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ L, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.card_insert_le _ _).trans_eq (by simp)
    _ = 2 * L.card := by simp [mul_comm]

theorem mem_coarsenList {E E' x : ℝ} (hE : 0 < E) (hEE' : E ≤ E')
    {L : Finset ℤ} (hx : ⌊x / E⌋ ∈ L) : ⌊x / E'⌋ ∈ coarsenList E E' L := by
  apply Finset.mem_biUnion.mpr
  exact ⟨⌊x / E⌋, hx,
    Submission.Obl.k4_scalar_grid_density_extension.floorCompatible_coarse_mem hE hEE'
      ⌊x / E⌋ ⌊x / E'⌋ ⟨x, rfl, rfl⟩⟩

variable {α : Type} [MeasurableSpace α]

/-- Coarsening a listed transverse velocity costs only a factor two in its
subpower bound, regardless of the ratio between the two errors. -/
def ParentLists.coarsen_error {p : Parameters} {a : PreparedModel α} {k : ℕ}
    {r ξ E E' M : ℝ} (PL : ParentLists p a k r ξ E M)
    (hE : 0 < E) (hEE' : E ≤ E') (hM : 0 < M) : ParentLists p a k r ξ E' (2 * M) where
  Q := PL.Q
  W := PL.W
  measurable_W := PL.measurable_W
  W_sub := PL.W_sub
  measurable_A := PL.measurable_A
  B_sub_A := PL.B_sub_A
  prior_ne := PL.prior_ne
  mass := by
    apply le_trans _ PL.mass
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_left (PreparedModel.q_pos a k r).le hM (by linarith)
  pos_bound := fun z hz => (PL.pos_bound z hz).trans (by linarith)
  vel_bound := fun z hz => (PL.vel_bound z hz).trans (by linarith)
  yv_bound := fun z hz => (PL.yv_bound z hz).trans (by linarith)
  L := fun c v => coarsenList E E' (PL.L c v)
  L_card := by
    intro c v
    have hc : ((coarsenList E E' (PL.L c v)).card : ℝ) ≤ 2 * ((PL.L c v).card : ℝ) := by
      exact_mod_cast card_coarsenList E E' (PL.L c v)
    exact hc.trans (mul_le_mul_of_nonneg_left (PL.L_card c v) (by norm_num))
  L_mem := fun z hz => mem_coarsenList hE hEE' (PL.L_mem z hz)
  joint_cap := by
    intro c v₀
    apply (PL.joint_cap c v₀).trans
    gcongr
    linarith

end

end Submission.Obl.k4_narrow_projected_row_parents
