/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/RegularQuantizer.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Submission.Lib.K4ScalarCoreAssembly.GridPencils
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory

/-- The actual bounded coordinate interval has a measurable regular
quantizer, controlled grid size and the required uniform pencils. -/
theorem exists_bounded_regular_quantizer (B step : ℝ) (hB : 1 ≤ B)
    (hstep : 0 < step) (hstep1 : step ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : ℝ → Fin n, Measurable q ∧
      Function.Injective (fun i : Fin n => -B+step*(i : ℝ)) ∧
      (∀ i : Fin n, |-B+step*(i : ℝ)| ≤ B+3) ∧
      (∀ x : ℝ, |x| ≤ B → |x-(-B+step*(q x : ℝ))| ≤ step) ∧
      1 ≤ (n : ℝ)*step ∧ (n : ℝ)*step ≤ 2*B+3 ∧
      ∀ radius : ℝ, step ≤ radius → ∀ center : ℝ,
        gridMean (finiteUniformWeights (Fin n))
          (fun i => if |-B+step*(i : ℝ)-center| < radius then 1 else 0) ≤ 7*radius := by
  let n := ⌈2*B/step⌉₊+2
  have hn : 0 < n := by dsimp only [n]; omega
  have hspan0 : 2*B ≤ (n : ℝ)*step := by
    have hc : 2*B ≤ (⌈2*B/step⌉₊ : ℝ)*step :=
      (div_le_iff₀ hstep).mp (Nat.le_ceil (2*B/step))
    dsimp only [n]
    push_cast
    nlinarith
  have hspan : 1 ≤ (n : ℝ)*step := by linarith
  have hsize : (n : ℝ)*step ≤ 2*B+3 := by
    have ha : 0 ≤ 2*B/step := by positivity
    have hc := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ha).le hstep.le
    have heq : (2*B/step)*step=2*B := div_mul_cancel₀ _ hstep.ne'
    dsimp only [n]
    push_cast
    nlinarith
  let index : ℕ → Fin n := fun k =>
    ⟨min k (n-1),(Nat.min_le_right _ _).trans_lt (Nat.sub_lt hn (by decide))⟩
  let q : ℝ → Fin n := fun x => index ⌊(x+B)/step⌋₊
  have hqm : Measurable q := (measurable_of_countable index).comp
    (Nat.measurable_floor.comp ((measurable_id.add_const B).div_const step))
  have hinj : Function.Injective (fun i : Fin n => -B+step*(i : ℝ)) := by
    intro i j hij
    have heq : step*(i : ℝ)=step*(j : ℝ) := by linarith
    apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ hstep.ne' heq)
  have hnorm (i : Fin n) : |-B+step*(i : ℝ)| ≤ B+3 := by
    have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt i.isLt
    have hm := mul_le_mul_of_nonneg_right hi hstep.le
    have h0 : 0 ≤ step*(i : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith,by nlinarith⟩
  have herror (x : ℝ) (hx : |x| ≤ B) : |x-(-B+step*(q x : ℝ))| ≤ step := by
    have ha : 0 ≤ (x+B)/step := div_nonneg (by linarith [(abs_le.mp hx).1]) hstep.le
    have haU : (x+B)/step ≤ (⌈2*B/step⌉₊ : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hstep.le).trans
        (Nat.le_ceil (2*B/step))
    have hfloor : ⌊(x+B)/step⌋₊ ≤ n-1 := by
      have h := Nat.floor_le_of_le haU
      dsimp only [n]
      omega
    have hq : (q x : ℕ)=⌊(x+B)/step⌋₊ := Nat.min_eq_left hfloor
    have hqReal : (q x : ℝ)=(⌊(x+B)/step⌋₊ : ℝ) := by exact_mod_cast hq
    rw [hqReal]
    have hl := (le_div_iff₀ hstep).mp (Nat.floor_le ha)
    have hu := (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one ((x+B)/step))
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨n,hn,q,hqm,hinj,hnorm,herror,hspan,hsize,?_⟩
  intro radius hmesh center
  exact regular_grid_pencil_small n (-B) step radius center hstep
    (hstep.le.trans hmesh) hspan hmesh

end Submission.Lib.K4ScalarCoreAssembly
