/-
Adapted from: here:o062
Original source: o062/x0212, d293fdb3, Submission/Obl/k4_scalar_mesh_projection/BinnedCartesian.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.Finalization.CartesianOriginalMass
import Submission.Lib.K4ScalarCoreAssembly.BinnedFiberFits
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory MvPolynomial
open scoped ENNReal

/-- Actual per-state qualifying polynomials and fixed coefficient bins
supply the Cartesian fiber models. The output is an original-source
measurable field fit, with no incoming fiber-polynomial oracle. -/
theorem exists_original_cartesian_field_from_binned_witnesses {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (cell : Ω → X × Y) (hcell : ∀ c, MeasurableSet {ω | cell ω = c})
    (D : ℕ) (v : X → ℝ) (w : Y → ℝ)
    (B gap Bx By η ε E₀ E₁ H θ m M : ℝ)
    (hB : 1 ≤ B) (hgap : 0 < gap) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By)
    (hη : 0 < η) (hε : 0 < ε) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hH : 0 ≤ H)
    (hθ : 0 < θ) (hm : 0 < m) (hM : 0 < M)
    (hv : ∀ x, |v x| ≤ B) (hw : ∀ y, |w y| ≤ B)
    (hlower : ENNReal.ofReal m ≤ μ A)
    (hcap : ∀ c, μ (A ∩ {ω | cell ω = c}) ≤ ENNReal.ofReal M)
    (hlight : θ*((Fintype.card X : ℝ)*(Fintype.card Y : ℝ)) ≤ m/2)
    (hηmass : 2*M*((Fintype.card X : ℝ)*(Fintype.card Y : ℝ))*η ≤ m)
    (hthinX : ∀ z, gridMean (finiteUniformWeights X)
      (fun x => if |v x-z| < gap then 1 else 0) ≤ Bx)
    (hthinY : ∀ z, gridMean (finiteUniformWeights Y)
      (fun y => if |w y-z| < gap then 1 else 0) ≤ By)
    (hloss : ((D : ℝ)+2)^2*Bx+((D : ℝ)+2)^2*By ≤ η^((D+2)^2)/2)
    (f : ℝ → ℝ → ℝ) (G : Ω → ℝ) (Pr Pc : Ω → Polynomial ℝ)
    (hG : ∀ ω ∈ A, |G ω| ≤ H)
    (hfield : ∀ ω ∈ A, |f (v (cell ω).1) (w (cell ω).2)-G ω| ≤ E₀)
    (hPr : ∀ ω ∈ A, (Pr ω).natDegree ≤ D)
    (hPc : ∀ ω ∈ A, (Pc ω).natDegree ≤ D)
    (hrowfit : ∀ ω ∈ A, |G ω-(Pr ω).eval (v (cell ω).1)| ≤ E₁)
    (hcolfit : ∀ ω ∈ A, |G ω-(Pc ω).eval (w (cell ω).2)| ≤ E₁)
    (hrowbins : ∀ ω ∈ A, ∀ ω' ∈ A, (cell ω).2=(cell ω').2 →
      ∀ k : Fin (D+1), ⌊(Pr ω).coeff k/ε⌋=⌊(Pr ω').coeff k/ε⌋)
    (hcolbins : ∀ ω ∈ A, ∀ ω' ∈ A, (cell ω).1=(cell ω').1 →
      ∀ k : Fin (D+1), ⌊(Pc ω).coeff k/ε⌋=⌊(Pc ω').coeff k/ε⌋) :
    let W := ((D : ℝ)+1)*(2*B/gap)^D
    let Err := E₀+E₁+2*((D : ℝ)+1)*ε*B^D
    ∃ (P : MvPolynomial (Fin 2) ℝ) (S : Set Ω),
      P.totalDegree ≤ 2*D ∧
      (∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |eval ![x,y] P| ≤ (E₀+H)*W^2) ∧
      MeasurableSet S ∧ S ⊆ A ∧
      ENNReal.ofReal (θ*((Fintype.card X : ℝ)*(Fintype.card Y : ℝ))*(η^((D+2)^2)/2)) ≤ μ S ∧
      ∀ ω ∈ S, |G ω-eval ![v (cell ω).1,w (cell ω).2] P| ≤ E₀+Err*(1+2*W+W^2) := by
  classical
  dsimp only
  let W := ((D : ℝ)+1)*(2*B/gap)^D
  let Err := E₀+E₁+2*((D : ℝ)+1)*ε*B^D
  have hErr : 0 ≤ Err := by dsimp [Err]; positivity
  have hfvals (x : X) (y : Y) (hx : ∃ ω ∈ A, cell ω=(x,y)) : |f (v x) (w y)| ≤ E₀+H := by
    obtain ⟨ω,hω,hc⟩ := hx
    have hf := hfield ω hω
    rw [hc] at hf
    have htri : |f (v x) (w y)| ≤ |f (v x) (w y)-G ω|+|G ω| := by
      simpa only [sub_add_cancel] using abs_add_le (f (v x) (w y)-G ω) (G ω)
    exact htri.trans (add_le_add hf (hG ω hω))
  have hfrows := exists_fiber_polynomial_of_common_bins A cell v (fun x y => f (v x) (w y))
    G Pr D ε B E₀ E₁ hε hB hv hPr hfield hrowfit hrowbins
  have hsfield : ∀ ω ∈ A,
      |(fun y x => f (v x) (w y)) ((cell ω).2) ((cell ω).1)-G ω| ≤ E₀ := hfield
  have hfcols' := exists_fiber_polynomial_of_common_bins A
    (fun ω => ((cell ω).2,(cell ω).1)) w (fun y x => f (v x) (w y))
    G Pc D ε B E₀ E₁ hε hB hw hPc hsfield hcolfit hcolbins
  have hfcols (x : X) : ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      ∀ y, (∃ ω ∈ A, cell ω=(x,y)) → |f (v x) (w y)-p.eval (w y)| ≤ Err := by
    obtain ⟨p,hp,hfit⟩ := hfcols' x
    refine ⟨p,hp,?_⟩
    intro y hy
    apply hfit y
    obtain ⟨ω,hω,hc⟩ := hy
    exact ⟨ω,hω,by rw [hc]⟩
  obtain ⟨P,hP,hNorm,hMeas,hMass⟩ := exists_cartesian_polynomial_field_original_mass
    μ A hA cell hcell D v w B gap Bx By η Err (E₀+H) θ m M
    (le_trans (by norm_num) hB) hgap hBx hBy hη hErr (by positivity)
    hθ hm hM hv hw hlower hcap hlight hηmass hthinX hthinY hloss f hfvals hfrows hfcols
  let S := {ω | ω ∈ A ∧ |f (v (cell ω).1) (w (cell ω).2)-
    eval ![v (cell ω).1,w (cell ω).2] P| ≤ Err*(1+2*W+W^2)}
  refine ⟨P,S,hP,hNorm,hMeas,(fun ω hω => hω.1),hMass,?_⟩
  intro ω hω
  have hf : |G ω-f (v (cell ω).1) (w (cell ω).2)| ≤ E₀ := by
    simpa only [abs_sub_comm] using hfield ω hω.1
  exact (abs_sub_le (G ω) (f (v (cell ω).1) (w (cell ω).2))
    (eval ![v (cell ω).1,w (cell ω).2] P)).trans (add_le_add hf hω.2)

end Submission.Lib.K4ScalarCoreAssembly
