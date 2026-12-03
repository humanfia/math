-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.LayeredStackModels

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- Simultaneous finite triangulation for continuous weakly ordered stacks
over a finite coefficient polyhedron. Each adjacent collision locus is a full
subcomplex; any selected closed bands and isolated repeated sections are allowed.
The base, empty selection, and some or all of the bands may be empty. -/
theorem coefficient_model_closedSubstack_of_full_collisions {n k : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(realization K, ℝ))
    (hr : ∀ w, Monotone (fun j => r j w))
    (A : Fin (k + 1) → Finset (Fin n))
    (hzero : ∀ j w, r j.castSucc w = r j.succ w ↔ ∀ i ∈ A j, w.val.weights i = 0)
    (J : Set (Fin (k + 1))) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (closedSubstack r J ≃ₜ realization L) := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  let H := LayeredBand.cumulativeLevels A
  let s : Fin (k + 2) → C(realization K, ℝ) := LayeredBand.levelHeight K H
  have hs : ∀ w, Monotone (fun j => s j w) := by
    intro w i j hij
    change coefficientHeight (fun v => (H i v : ℝ)) w.val ≤
      coefficientHeight (fun v => (H j v : ℝ)) w.val
    apply coefficientHeight_mono
    intro v
    have hh : H i v ≤ H j v := LayeredBand.cumulativeLevels_monotone A v hij
    exact_mod_cast hh
  have hadj : ∀ (j : Fin (k + 1)) (w : realization K),
      r j.castSucc w = r j.succ w ↔ s j.castSucc w = s j.succ w := by
    intro j w
    have hgap : s j.succ w = s j.castSucc w + StaircaseBand.height (A j) w.val :=
      LayeredBand.levelHeight_gap K H (A j) j (LayeredBand.cumulativeLevels_gap A j) w
    have heq : s j.castSucc w = s j.succ w ↔ StaircaseBand.height (A j) w.val = 0 := by
      rw [hgap]
      constructor <;> intro h <;> linarith
    exact (hzero j w).trans (heq.trans
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.val.weights_nonneg i))).symm
  have heq : ∀ w i j, r i w = r j w ↔ s i w = s j w := by
    intro w
    exact monotone_fin_coincidences_of_adjacent (fun i => r i w) (fun i => s i w)
      (hr w) (hs w) (fun j => hadj j w)
  obtain ⟨m, L, ⟨e⟩⟩ := LayeredBand.exists_cumulative_stack_coefficient_model K A J
  exact ⟨m, L, ⟨(closedSubstackHomeomorph r s hr hs heq J).trans e⟩⟩

end

end Submission.Lib.HS304CylindricalGeometry
