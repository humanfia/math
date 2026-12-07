/-
Adapted from: here:o062
Original source: o062/x0212, d293fdb3, Submission/Obl/k4_scalar_mesh_projection/RegularCartesian.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.Finalization.CartesianOriginalMass
import Submission.Lib.K4ScalarCoreAssembly.GridPencils
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory MvPolynomial
open scoped ENNReal

/-- The actual regular-grid version: the thin-pencil bounds are derived
from the grid spacings and spans. No pencil-probability assumption is
needed in the incoming finite Cartesian construction. -/
theorem exists_regular_cartesian_field_original_mass {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (hA : MeasurableSet A)
    (nx ny : ℕ) (cell : Ω → Fin nx × Fin ny)
    (hcell : ∀ c, MeasurableSet {ω | cell ω = c})
    (D : ℕ) (ox oy sx sy B gap η E H θ m M : ℝ)
    (hsx : 0 < sx) (hsy : 0 < sy)
    (hspanx : 1 ≤ (nx : ℝ)*sx) (hspany : 1 ≤ (ny : ℝ)*sy)
    (hmeshx : sx ≤ gap) (hmeshy : sy ≤ gap)
    (hB : 0 ≤ B) (hgap : 0 < gap) (hη : 0 < η) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hθ : 0 < θ) (hm : 0 < m) (hM : 0 < M)
    (hv : ∀ i : Fin nx, |ox+sx*(i : ℝ)| ≤ B)
    (hw : ∀ j : Fin ny, |oy+sy*(j : ℝ)| ≤ B)
    (hlower : ENNReal.ofReal m ≤ μ A)
    (hcap : ∀ c, μ (A ∩ {ω | cell ω = c}) ≤ ENNReal.ofReal M)
    (hlight : θ*((nx : ℝ)*(ny : ℝ)) ≤ m/2)
    (hηmass : 2*M*((nx : ℝ)*(ny : ℝ))*η ≤ m)
    (hloss : 14*((D : ℝ)+2)^2*gap ≤ η^((D+2)^2)/2)
    (f : ℝ → ℝ → ℝ)
    (hvals : ∀ x y, (∃ ω ∈ A, cell ω = (x,y)) →
      |f (ox+sx*(x : ℝ)) (oy+sy*(y : ℝ))| ≤ H)
    (hrows : ∀ y, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      ∀ x, (∃ ω ∈ A, cell ω = (x,y)) →
        |f (ox+sx*(x : ℝ)) (oy+sy*(y : ℝ)) - p.eval (ox+sx*(x : ℝ))| ≤ E)
    (hcols : ∀ x, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      ∀ y, (∃ ω ∈ A, cell ω = (x,y)) →
        |f (ox+sx*(x : ℝ)) (oy+sy*(y : ℝ)) - p.eval (oy+sy*(y : ℝ))| ≤ E) :
    let W := ((D : ℝ)+1)*(2*B/gap)^D
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 2*D ∧
      (∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |eval ![x,y] P| ≤ H*W^2) ∧
      MeasurableSet {ω | ω ∈ A ∧
        |f (ox+sx*((cell ω).1 : ℝ)) (oy+sy*((cell ω).2 : ℝ)) -
          eval ![ox+sx*((cell ω).1 : ℝ),oy+sy*((cell ω).2 : ℝ)] P| ≤ E*(1+2*W+W^2)} ∧
      ENNReal.ofReal (θ*((nx : ℝ)*(ny : ℝ))*(η^((D+2)^2)/2)) ≤
        μ {ω | ω ∈ A ∧
          |f (ox+sx*((cell ω).1 : ℝ)) (oy+sy*((cell ω).2 : ℝ)) -
            eval ![ox+sx*((cell ω).1 : ℝ),oy+sy*((cell ω).2 : ℝ)] P| ≤ E*(1+2*W+W^2)} := by
  have hnx : nx ≠ 0 := by intro h; subst nx; norm_num at hspanx
  have hny : ny ≠ 0 := by intro h; subst ny; norm_num at hspany
  letI : NeZero nx := ⟨hnx⟩
  letI : NeZero ny := ⟨hny⟩
  have hlight' : θ*((Fintype.card (Fin nx) : ℝ)*(Fintype.card (Fin ny) : ℝ)) ≤ m/2 := by
    simpa only [Fintype.card_fin] using hlight
  have hηmass' : 2*M*((Fintype.card (Fin nx) : ℝ)*(Fintype.card (Fin ny) : ℝ))*η ≤ m := by
    simpa only [Fintype.card_fin] using hηmass
  have hloss' : ((D : ℝ)+2)^2*(7*gap) + ((D : ℝ)+2)^2*(7*gap) ≤
      η^((D+2)^2)/2 := by
    convert hloss using 1 <;> ring
  have hresult := exists_cartesian_polynomial_field_original_mass μ A hA cell hcell D
    (fun i => ox+sx*(i : ℝ)) (fun j => oy+sy*(j : ℝ))
    B gap (7*gap) (7*gap) η E H θ m M hB hgap (by positivity) (by positivity)
    hη hE hH hθ hm hM hv hw hlower hcap hlight' hηmass'
    (fun z => regular_grid_pencil_small nx ox sx gap z hsx hgap.le hspanx hmeshx)
    (fun z => regular_grid_pencil_small ny oy sy gap z hsy hgap.le hspany hmeshy)
    hloss' f hvals hrows hcols
  simpa only [Fintype.card_fin] using hresult

end Submission.Lib.K4ScalarCoreAssembly
