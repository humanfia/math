import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.TenCycleInputs
import Submission.Obl.localized_attachment_neutral_data.TenStateCover
import Submission.Obl.localized_attachment_neutral_data.NeutralCycleProducts
import Submission.Obl.localized_attachment_neutral_data.CuspOrbit

-- v4.36 port: noncomputable section
noncomputable section


/-! Passage from a neutral periodic orbit to the finite critical-phase cover. -/

open Complex Set Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

def tenOrbit (c q : ℂ) (j : Fin 10) : ℂ := (Tantibar c)^[j.val] q

lemma tenOrbit_step {c q : ℂ} (hfix : (Tantibar c)^[10] q = q) (j : Fin 10) :
    Tantibar c (tenOrbit c q j) = tenOrbit c q (tenNext j) := by
  have hp : IsPeriodicPt (Tantibar c) 10 q := hfix
  change Tantibar c ((Tantibar c)^[j.val] q) = (Tantibar c)^[(j.val + 1) % 10] q
  rw [hp.iterate_mod_apply, Function.iterate_succ_apply']

lemma tenOrbit_multiplier {c q : ℂ} (hd : deriv ((Tantibar c)^[10]) q = 1) :
    tenComplexProduct (tenOrbit c q) = 1 := by
  simpa [tenComplexProduct, tenOrbit] using
    (deriv_ten_explicit_product c q).symm.trans hd

lemma tenOrbit_secant {c q : ℂ} (hfix : (Tantibar c)^[10] q = q)
    (hd : deriv ((Tantibar c)^[10]) q = 1) : tenSecantProduct (tenOrbit c q) = 1 := by
  simpa [tenSecantProduct, tenOrbit] using
    neutral_ten_secant_product_explicit hfix hd

lemma tenOrbit_constraints {c q : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100)
    (hfix : (Tantibar c)^[10] q = q) (hd : deriv ((Tantibar c)^[10]) q = 1)
    (hz : TenDiskOrbit (tenOrbit c q)) (hm : ‖q‖ ≤ ‖(Tantibar c)^[5] q‖) :
    TenConstraints c (tenOrbit c q) :=
  tenConstraints_of_disk_orbit (tenOrbit_step hfix) hc hz hm (tenOrbit_multiplier hd)
    (tenOrbit_secant hfix hd)

lemma tenDiskOrbit_five {c q : ℂ} (hfix : (Tantibar c)^[10] q = q)
    (hz : TenDiskOrbit (tenOrbit c q)) : TenDiskOrbit (tenOrbit c ((Tantibar c)^[5] q)) := by
  have hp : IsPeriodicPt (Tantibar c) 10 q := hfix
  intro j
  let k : Fin 10 := ⟨(j.val + 5) % 10, Nat.mod_lt _ (by decide)⟩
  have hk : tenPhase k = tenPhase j := by
    apply Fin.ext
    dsimp [tenPhase, k]
    omega
  have he : tenOrbit c ((Tantibar c)^[5] q) j = tenOrbit c q k := by
    change (Tantibar c)^[j.val] ((Tantibar c)^[5] q) = (Tantibar c)^[(j.val + 5) % 10] q
    rw [hp.iterate_mod_apply, Function.iterate_add_apply]
  have hh := hz k
  rw [hk, ← he] at hh
  exact hh

theorem ten_phase_bounds_of_cover
    (hcover : TenBoxCovered 9 1600 tenStartBox) {c q : ℂ}
    (hc : ‖c - cW‖ ≤ 1 / 100) (hfix : (Tantibar c)^[10] q = q)
    (hd : deriv ((Tantibar c)^[10]) q = 1) (hz : TenDiskOrbit (tenOrbit c q)) :
    ‖q‖ ≤ 3 / 40 ∧ ‖(Tantibar c)^[5] q‖ ≤ 3 / 40 := by
  by_cases hm : ‖q‖ ≤ ‖(Tantibar c)^[5] q‖
  · exact TenBoxCovered.wide_phases hcover (tenOrbit_constraints hc hfix hd hz hm)
  · have hpfix : (Tantibar c)^[10] ((Tantibar c)^[5] q) = (Tantibar c)^[5] q := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfix]
    have hback : (Tantibar c)^[5] ((Tantibar c)^[5] q) = q := by
      simpa only [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply] using hfix
    have hdp := neutral_tenth_derivative_on_orbit hfix hd 5
    have hmin : ‖(Tantibar c)^[5] q‖ ≤ ‖(Tantibar c)^[5] ((Tantibar c)^[5] q)‖ := by
      rw [hback]
      exact le_of_not_ge hm
    have hb := TenBoxCovered.wide_phases hcover
      (tenOrbit_constraints hc hpfix hdp (tenDiskOrbit_five hfix hz) hmin)
    change ‖(Tantibar c)^[5] q‖ ≤ 3 / 40 ∧
      ‖(Tantibar c)^[5] ((Tantibar c)^[5] q)‖ ≤ 3 / 40 at hb
    rw [hback] at hb
    exact hb.symm

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
