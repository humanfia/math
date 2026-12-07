import Submission.ExteriorDiagonal
import Submission.TerminalCentralForm

open scoped BigOperators

namespace Submission.TerminalSiteScaling

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorDiagonal Submission.ExteriorPfaffian
open Submission.Helpers Submission.TerminalLocalForm
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

def siteScale (p : IsingSite L) (r : ℝ) :
    Terminal L → ℝ :=
  fun x => if x.1 = p then r else 1

def siteIncidenceWeight (p : IsingSite L) (r : ℝ)
    (e : IsingBond L) : ℝ :=
  (if bondStart e = p then r else 1) *
    (if bondEnd e = p then r else 1)

theorem prod_ite_eq_pow_filter_card
    {α : Type*} [DecidableEq α] (A : Finset α)
    (q : α → Prop) [DecidablePred q] (r : ℝ) :
    (∏ x ∈ A, if q x then r else 1) =
      r ^ (A.filter q).card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
      by_cases hqx : q x
      · rw [Finset.filter_insert, if_pos hqx,
          Finset.card_insert_of_notMem]
        · simp [hx, hqx, ih, pow_succ']
        · intro hxfilter
          exact hx (Finset.mem_of_mem_filter x hxfilter)
      · rw [Finset.filter_insert, if_neg hqx]
        simp [hx, hqx, ih]

theorem prod_siteIncidenceWeight
    (A : Finset (IsingBond L)) (p : IsingSite L) (r : ℝ) :
    (∏ e ∈ A, siteIncidenceWeight p r e) =
      r ^ incidenceCount A p := by
  simp_rw [siteIncidenceWeight]
  rw [Finset.prod_mul_distrib,
    prod_ite_eq_pow_filter_card, prod_ite_eq_pow_filter_card,
    ← pow_add, incidenceCount]

theorem prod_siteScale (p : IsingSite L) (r : ℝ) :
    ∏ x : Terminal L, siteScale p r x = r ^ 4 := by
  classical
  rw [Fintype.prod_prod_type]
  simp only [siteScale]
  rw [Finset.prod_eq_single p]
  · simp
  · intro q _ hqp
    simp [hqp]
  · simp

theorem map_siteLocalForm (p q : IsingSite L) (r : ℝ) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (siteLocalForm q) =
      (if q = p then r ^ 2 else 1) • siteLocalForm q := by
  by_cases hqp : q = p
  · subst q
    simp only [siteLocalForm, map_add,
      exteriorMap_coordinateDiagonal_edgeWedge, siteScale, if_pos]
    module
  · simp only [siteLocalForm, map_add,
      exteriorMap_coordinateDiagonal_edgeWedge, siteScale, hqp, if_false,
      one_mul, one_smul]

theorem map_siteTopWedge (p q : IsingSite L) (r : ℝ) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (siteTopWedge q) =
      (if q = p then r ^ 4 else 1) • siteTopWedge q := by
  by_cases hqp : q = p
  · subst q
    simp only [siteTopWedge, map_mul,
      exteriorMap_coordinateDiagonal_edgeWedge, siteScale, if_pos,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    ring_nf
  · simp only [siteTopWedge, map_mul,
      exteriorMap_coordinateDiagonal_edgeWedge, siteScale, hqp, if_false,
      one_mul, one_smul]

theorem map_terminalEdgeWedge
    (p : IsingSite L) (r : ℝ) (e : IsingBond L) :
    ExteriorAlgebra.map (coordinateDiagonal (siteScale p r))
        (edgeWedge (terminalBondStart e) (terminalBondEnd e)) =
      siteIncidenceWeight p r e •
        edgeWedge (terminalBondStart e) (terminalBondEnd e) := by
  rw [exteriorMap_coordinateDiagonal_edgeWedge]
  cases e <;>
    rfl

theorem topCoefficient_map_siteScale
    (p : IsingSite L) (r : ℝ)
    (x : ExteriorAlgebra ℝ (Coordinate (Terminal L))) :
    topCoefficient
        (ExteriorAlgebra.map (coordinateDiagonal (siteScale p r)) x) =
      r ^ 4 * topCoefficient x := by
  rw [topCoefficient_map_coordinateDiagonal, prod_siteScale]

end Submission.TerminalSiteScaling
