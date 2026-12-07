-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/FourierEntry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ColorTrace

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped BigOperators

noncomputable section

/-- Sum a numerical weight over the circles lying in one component. -/
def fiberSum {I P : Type*} [Fintype I] [DecidableEq P] (owner : I → P)
    (w : I → ℕ) (p : P) := ∑ i with owner i = p, w i

/-- The normalized color eigenvalue on a union of dotted disks, with
each disk weighted by its number of boundary arcs minus one. -/
def diskCharacter {I : Type*} [Fintype I] (color dot : I → Bool)
    (power : I → ℕ) : ℂ :=
  ∏ i, (2 * scale (color i)) ^ power i * (eigenSign (color i)) ^ (dot i).toNat

private theorem regroup {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (owner : I → P) (base : Bool → ℂ) (color : P → Bool) (w d : I → ℕ) :
    (∏ i, base (color (owner i)) ^ w i * eigenSign (color (owner i)) ^ d i) =
      ∏ p, base (color p) ^ fiberSum owner w p * eigenSign (color p) ^ fiberSum owner d p := by
  rw [← Finset.prod_fiberwise Finset.univ owner]
  apply Finset.prod_congr rfl
  intro p _
  conv_rhs => simp only [fiberSum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

private theorem dual_factor (c x : Bool) :
    dualCoeff c x = (2 * scale c)⁻¹ ^ (1:ℕ) * eigenSign c ^ x.toNat := by
  cases c <;> cases x <;> simp [dualCoeff,eigenSign]

private theorem eigen_factor (c x : Bool) :
    eigenCoeff c x = scale c ^ (1:ℕ) * eigenSign c ^ x.toNat := by
  cases c <;> cases x <;> simp [eigenCoeff,eigenSign]

/-- Incidence maps identify the connected component containing each disk,
incoming circle and outgoing circle. -/
structure Incidence (S : Surface) (L R I O : Type*) where
  left : L → Fin S.pieces.length
  right : R → Fin S.pieces.length
  input : I → Fin S.pieces.length
  output : O → Fin S.pieces.length

/-- An ordinary-basis coefficient of the closed surface is the sum of the
two disk characters between the incoming and outgoing tensor Fourier factors.
The incidence hypotheses are finite identities of natural numbers. -/
theorem Surface.entry_eq_fourier {L R I O : Type*} [Fintype L] [Fintype R]
    [Fintype I] [Fintype O] (S : Surface) (A : Incidence S L R I O)
    (lw : L → ℕ) (rw : R → ℕ) (ld : L → Bool) (rd : R → Bool)
    (ix : I → Bool) (oy : O → Bool) (l r x y : ℕ)
    (balanced : ∀ p ∈ S.pieces, p.Balanced)
    (power : ∀ j, fiberSum A.left lw j + fiberSum A.right rw j = (S.pieces.get j).diskPower)
    (inputs : ∀ j, fiberSum A.input (fun _ => 1) j = pop (S.pieces.get j).inputs)
    (outputs : ∀ j, fiberSum A.output (fun _ => 1) j = pop (S.pieces.get j).outputs)
    (signs : ∀ j, fiberSum A.left (fun i => (ld i).toNat) j +
      fiberSum A.right (fun i => (rd i).toNat) j +
      fiberSum A.input (fun i => (ix i).toNat) j +
      fiberSum A.output (fun i => (oy i).toNat) j = (S.pieces.get j).signPower l r x y) :
    (S.entry l r x y : ℂ) =
      ∑ c : Fin S.pieces.length → Bool,
        diskCharacter (c ∘ A.left) ld lw * diskCharacter (c ∘ A.right) rd rw *
        dualTensorCoeff (c ∘ A.input) ix * tensorCoeff (c ∘ A.output) oy := by
  rw [S.entry_eq_color_sum _ _ _ _ balanced]
  apply Finset.sum_congr rfl
  intro c _
  simp only [diskCharacter, dualTensorCoeff, tensorCoeff, Function.comp_apply,
    dual_factor, eigen_factor]
  rw [regroup A.left (fun b => 2 * scale b) c, regroup A.right (fun b => 2 * scale b) c,
    regroup A.input (fun b => (2*scale b)⁻¹) c (fun _ => 1),
    regroup A.output scale c (fun _ => 1)]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [colorTerm, ← power j, ← inputs j, ← outputs j, ← signs j, pow_add]
  ring

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
