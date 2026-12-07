/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedPointSliceCaps.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedCoordinateCodes
import Submission.Lib.BR3OriginalMiddle.NormalizedGroupedSliceCaps

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- Instantiate the mixed slice estimate with the ACTUAL two-frame
finite codes. The fixed parents are the finest X code and the finest
rotated normal code; the point coordinates are `(L1,Z1)`. -/
theorem paired_frame_double_slice_cap {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ P, 0 ≤ p P) (hp1 : ∑ P, p P = 1)
    {ρ u v α : ℝ} (hρ : 0 < ρ) (hunit : u ^ 2 + v ^ 2 = 1)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (X Y0 W0 Z0 Y1 W1 Z1 : Ω → ℝ)
    (hY : ∀ P, Y1 P = Y0 P + α * u * X P)
    (hW : ∀ P, W1 P = W0 P + α * v * X P)
    (K : Fin 2 → ℝ) (hK : ∀ i, 0 ≤ K i)
    {A AX AZ x z : ℝ} (hA : 0 ≤ A) (hAX : 0 ≤ AX) (hAZ : 0 ≤ AZ)
    (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hprod : ∀ i a,
      fiberIn p univ (fun P => fun g => pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g P) a ≤
        K i * ∏ g, fiberIn p univ (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 i g) (a g))
    (hXcap : ∀ t R, ρ ≤ R →
      setMass p (univ.filter (fun P => |X P - t| ≤ R)) ≤ AX * R ^ x)
    (hZcap : ∀ t R, ρ ≤ R →
      setMass p (univ.filter (fun P => |Z1 P - t| ≤ R)) ≤ AZ * R ^ z)
    (a : PairedCoordinateCode) (b : ℤ)
    (hM : 0 < setMass p (univ.filter (fun P =>
      pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 P = a ∧
        FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P) = b)))
    (hratio : fiberIn p univ (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0) a *
        fiberIn p univ (fun P => FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P)) b ≤
      A * setMass p (univ.filter (fun P =>
        pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 P = a ∧
          FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P) = b)))
    (tL tZ r : ℝ) (hr : ρ ≤ r) :
    setMass (finiteCoreNormalizedLaw p (univ.filter (fun P =>
        pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1 0 P = a ∧
          FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P) = b)))
      (univ.filter (fun P => |pairedAlong u v Y1 W1 P - tL| ≤ r ∧ |Z1 P - tZ| ≤ r)) ≤
      (K 1 * A * (K 0 * AX * (4 / α) ^ x) * AZ * (2 : ℝ) ^ (x + z)) * r ^ (x + z) := by
  exact normalized_double_slice_box_cap p hp hp1
    (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 0)
    (pairedNewFrameCodes ρ u v X Y0 W0 Z0 Y1 W1 Z1 1)
    (fun P => FiniteBlocks.bin ρ (pairedNormal u v Y0 W0 P)) X (pairedAlong u v Y1 W1) Z1
    (pairedCellOffset ρ u v) (fun a => a 2) (fun a => a 0)
    (fun a => a 1) (fun a => a 0) (fun a => a 3)
    hρ hα hα1 (hK 0) (hK 1) hA hAX hAZ hx hz
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (pairedAlong_offset_error hρ hunit X Y0 W0 Z0 Y1 W1 Z1 hY hW)
    (hprod 0) (hprod 1) hXcap hZcap a b hM hratio tL tZ r hr

/-- Instantiate the other endpoint's slice with one ACTUAL frame.
The whole middle plane retains its joint q exponent on the finite
outer `(X,Z)` slice. -/
theorem frame_middle_slice_cap {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ P, 0 ≤ p P) {ρ : ℝ} (hρ : 0 < ρ)
    (X Y W Z : Ω → ℝ) {K A AU q : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hAU : 0 ≤ AU) (hq : 0 ≤ q)
    (hprod : ∀ a, fiberIn p univ (fun P => fun g => frameGroupCode ρ X Y W Z g P) a ≤
      K * ∏ g, fiberIn p univ (frameGroupCode ρ X Y W Z g) (a g))
    (hUcap : ∀ tY tW R, ρ ≤ R →
      setMass p (univ.filter (fun P => |Y P - tY| ≤ R ∧ |W P - tW| ≤ R)) ≤ AU * R ^ q)
    (x0 z0 : PairedCoordinateCode)
    (hM : 0 < setMass p (univ.filter (fun P =>
      frameGroupCode ρ X Y W Z 0 P = x0 ∧ frameGroupCode ρ X Y W Z 2 P = z0)))
    (hratio : fiberIn p univ (frameGroupCode ρ X Y W Z 0) x0 *
        fiberIn p univ (frameGroupCode ρ X Y W Z 2) z0 ≤
      A * setMass p (univ.filter (fun P =>
        frameGroupCode ρ X Y W Z 0 P = x0 ∧ frameGroupCode ρ X Y W Z 2 P = z0)))
    (tY tW r : ℝ) (hr : ρ ≤ r) :
    setMass (finiteCoreNormalizedLaw p (univ.filter (fun P =>
        frameGroupCode ρ X Y W Z 0 P = x0 ∧ frameGroupCode ρ X Y W Z 2 P = z0)))
      (univ.filter (fun P => |Y P - tY| ≤ r ∧ |W P - tW| ≤ r)) ≤
        (K * A * AU * (2 : ℝ) ^ q) * r ^ q := by
  have hcode : ∀ P j, (![ (frameGroupCode ρ X Y W Z 1 P) 1,
      (frameGroupCode ρ X Y W Z 1 P) 2] : Fin 2 → ℤ) j =
        FiniteBlocks.bin ρ ((![(Y P), W P] : Fin 2 → ℝ) j) := by
    intro P j
    fin_cases j <;> rfl
  have hcap : ∀ (t : Fin 2 → ℝ) (R : ℝ), ρ ≤ R →
      setMass p (univ.filter (fun P => ∀ j : Fin 2, |(![Y P, W P] : Fin 2 → ℝ) j - t j| ≤ R)) ≤ AU * R ^ q := by
    intro t R hR
    simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hUcap (t 0) (t 1) R hR
  have h := normalized_middle_slice_box_cap p hp (frameGroupCode ρ X Y W Z)
    (fun P => (![Y P, W P] : Fin 2 → ℝ)) (fun a => (![a 1, a 2] : Fin 2 → ℤ))
    hρ hK hA hAU hq hcode hprod hcap x0 z0 hM hratio ![tY, tW] r hr
  simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

end Submission.Lib.BR3OriginalMiddle
