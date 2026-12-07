import Submission.E8KillingData
import Submission.E8KillingRoot

namespace Submission.E8Killing

open RootPairing RootPairing.GeckConstruction
open Submission.E8Complex Submission.E8HighestWeight Submission.GeckAdjoint

noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem pairing_sum_simple (i j : Fin 8) :
    ∑ a : E8RootSystem.Index,
      pairingInt a (E8RootSystem.simple i) * pairingInt a (E8RootSystem.simple j) =
        60 * CartanMatrix.E₈ i j := by
  let P := E8Complex.e8Pairing
  let B := (P.flip.posRootForm ℤ).toInvariantForm
  let D : Fin 8 → ℂ := fun k =>
    P.CorootForm (P.coroot (E8RootSystem.simple k))
      (P.coroot (E8RootSystem.simple k))
  have hform := B.two_mul_apply_root_root
    (E8RootSystem.simple i) (E8RootSystem.simple j)
  have hdiagZero : D 0 = 120 := by
    change P.CorootForm (P.coroot (E8RootSystem.simple 0))
      (P.coroot (E8RootSystem.simple 0)) = (120 : ℂ)
    rw [P.corootForm_apply_apply]
    calc
      ∑ a : E8RootSystem.Index,
          P.root' a (P.coroot (E8RootSystem.simple 0)) *
            P.root' a (P.coroot (E8RootSystem.simple 0)) =
          ∑ a : E8RootSystem.Index,
            (pairingInt a (E8RootSystem.simple 0) : ℂ) *
              (pairingInt a (E8RootSystem.simple 0) : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        change E8Complex.e8Pairing.pairing a (E8RootSystem.simple 0) *
            E8Complex.e8Pairing.pairing a (E8RootSystem.simple 0) = _
        simp only [pairing_eq_int]
      _ = 120 := by
        exact_mod_cast pairing_sum_self_zero
  have diag_eq (u v : Fin 8)
      (huv : CartanMatrix.E₈ u v = -1)
      (hvu : CartanMatrix.E₈ v u = -1) : D u = D v := by
    have h := B.pairing_mul_eq_pairing_mul_swap
      (E8RootSystem.simple u) (E8RootSystem.simple v)
    change P.pairing (E8RootSystem.simple u) (E8RootSystem.simple v) * D u =
      P.pairing (E8RootSystem.simple v) (E8RootSystem.simple u) * D v at h
    rw [pairing_simple_simple v u, pairing_simple_simple u v, huv, hvu] at h
    simpa using h
  have h02 : D 0 = D 2 := diag_eq 0 2 (by decide) (by decide)
  have h23 : D 2 = D 3 := diag_eq 2 3 (by decide) (by decide)
  have h31 : D 3 = D 1 := diag_eq 3 1 (by decide) (by decide)
  have h34 : D 3 = D 4 := diag_eq 3 4 (by decide) (by decide)
  have h45 : D 4 = D 5 := diag_eq 4 5 (by decide) (by decide)
  have h56 : D 5 = D 6 := diag_eq 5 6 (by decide) (by decide)
  have h67 : D 6 = D 7 := diag_eq 6 7 (by decide) (by decide)
  have hdiag : D j = 120 := by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 := by omega
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdiagZero
    · rw [← h31, ← h23, ← h02, hdiagZero]
    · rw [← h02, hdiagZero]
    · rw [← h23, ← h02, hdiagZero]
    · rw [← h34, ← h23, ← h02, hdiagZero]
    · rw [← h45, ← h34, ← h23, ← h02, hdiagZero]
    · rw [← h56, ← h45, ← h34, ← h23, ← h02, hdiagZero]
    · rw [← h67, ← h56, ← h45, ← h34, ← h23, ← h02,
        hdiagZero]
  change 2 * P.CorootForm (P.coroot (E8RootSystem.simple i))
      (P.coroot (E8RootSystem.simple j)) =
    P.pairing (E8RootSystem.simple j) (E8RootSystem.simple i) *
      P.CorootForm (P.coroot (E8RootSystem.simple j))
        (P.coroot (E8RootSystem.simple j)) at hform
  change 2 * _ = _ * D j at hform
  rw [hdiag, pairing_simple_simple] at hform
  have hsum :
      (∑ a : E8RootSystem.Index,
          (pairingInt a (E8RootSystem.simple i) : ℂ) *
            (pairingInt a (E8RootSystem.simple j) : ℂ)) =
        60 * (CartanMatrix.E₈ i j : ℂ) := by
    rw [show (∑ a : E8RootSystem.Index,
        (pairingInt a (E8RootSystem.simple i) : ℂ) *
          (pairingInt a (E8RootSystem.simple j) : ℂ)) =
        P.CorootForm (P.coroot (E8RootSystem.simple i))
          (P.coroot (E8RootSystem.simple j)) by
      rw [P.corootForm_apply_apply]
      apply Finset.sum_congr rfl
      intro a _
      change _ = E8Complex.e8Pairing.pairing a (E8RootSystem.simple i) *
        E8Complex.e8Pairing.pairing a (E8RootSystem.simple j)
      rw [pairing_eq_int, pairing_eq_int]]
    linear_combination hform / 2
  exact_mod_cast hsum

set_option maxHeartbeats 0 in
theorem killingForm_h'_simple (i j : Fin 8) :
    killingForm ℂ GeckLie
        (e8Basis.h' (E8Complex.simpleEquiv i) : GeckLie)
        (e8Basis.h' (E8Complex.simpleEquiv j) : GeckLie) =
      60 * (CartanMatrix.E₈ i j : ℂ) := by
  have hk := LinearMap.congr_fun₂
    (LieAlgebra.IsKilling.restrict_killingForm_eq_sum (H := H))
    (e8Basis.h' (E8Complex.simpleEquiv i))
    (e8Basis.h' (E8Complex.simpleEquiv j))
  change killingForm ℂ GeckLie
      (e8Basis.h' (E8Complex.simpleEquiv i) : GeckLie)
      (e8Basis.h' (E8Complex.simpleEquiv j) : GeckLie) = _ at hk
  rw [LinearMap.BilinForm.sum_apply] at hk
  simp only [LinearMap.smulRight_apply] at hk
  rw [hk]
  rw [← Finset.sum_coe_sort (s := H.root)]
  calc
    ∑ a : H.root,
        (a : LieModule.Weight ℂ H GeckLie) (e8Basis.h' (E8Complex.simpleEquiv i)) *
          (a : LieModule.Weight ℂ H GeckLie) (e8Basis.h' (E8Complex.simpleEquiv j)) =
        ∑ a : E8RootSystem.Index,
          rootWeight a (e8Basis.h' (E8Complex.simpleEquiv i)) *
            rootWeight a (e8Basis.h' (E8Complex.simpleEquiv j)) := by
      symm
      exact rootIndexEquiv.sum_comp (fun a : H.root =>
        (a : LieModule.Weight ℂ H GeckLie) (e8Basis.h' (E8Complex.simpleEquiv i)) *
          (a : LieModule.Weight ℂ H GeckLie) (e8Basis.h' (E8Complex.simpleEquiv j)))
    _ = ∑ a : E8RootSystem.Index,
          (pairingInt a (E8RootSystem.simple i) : ℂ) *
            (pairingInt a (E8RootSystem.simple j) : ℂ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [rootWeight_h'_simple, rootWeight_h'_simple,
        E8Complex.simpleEquiv_apply, E8Complex.simpleEquiv_apply,
        pairing_eq_int, pairing_eq_int]
    _ = 60 * (CartanMatrix.E₈ i j : ℂ) := by
      exact_mod_cast pairing_sum_simple i j

end

end Submission.E8Killing
