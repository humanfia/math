-- Adapted from: here:o042
import Mathlib
import Submission.Lib.CliffordSlice
import Submission.Lib.CliffordSlicePositive.Parity
import Submission.Lib.CliffordSlicePositive.Moment
import Submission.Lib.CliffordSlicePositive.Integral
import Submission.Lib.CliffordSlicePositive.Segments
import Submission.Lib.CliffordSlicePositive.Observations

/-! # Three slice certificates give constrained positivity of the energy

Let `0 < a < b < 1`. If `CliffordSlice.Certificate A` holds on `[0,a]`, `[a,b]` and
`[b,1]`, then for every smooth even amplitude `F` whose two cut moments
`CliffordSlice.moment a (√a F(a,·))` and `CliffordSlice.moment b (√b F(b,·))` vanish,
`CliffordWindow.energy A F` is nonnegative, and it is zero only if `F` vanishes on the
strip (`positive`). The two moments are the values of one linear map that does not
depend on `A` (`constrained`).

`sliceIntegral` is the statement for one segment; `segment`, `segment_add`,
`energy_segment` and `join_zero` join segments; `observations` extends the two moments
linearly to all functions.
-/
open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSlicePositive

variable {A F : Function2} {a b : ℝ}

/-- Certificates on the three segments and vanishing cut moments give a nonnegative
energy, which is zero only for an amplitude vanishing on the strip. -/
theorem positive (hA : Triangle.Data A) (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (ci : Certificate A 0 a) (cm : Certificate A a b) (co : Certificate A b 1)
    (hf : ContDiff ℝ ∞ F) (he : ∀ r z : ℝ, F (r,-z) = F (r,z))
    (ma : moment a (fun z => Real.sqrt a * F (a,z)) = 0)
    (mb : moment b (fun z => Real.sqrt b * F (b,z)) = 0) :
    0 ≤ energy A F ∧ (energy A F = 0 → ∀ x ∈ strip, F x = 0) := by
  have hi := sliceIntegral hA le_rfl h0 (hab.trans h1).le ci hf he (.inl rfl) (.inr ma)
  have hm := sliceIntegral hA h0.le hab h1.le cm hf he (.inr ma) (.inr mb)
  have ho := sliceIntegral hA (h0.trans hab).le h1 le_rfl co hf he (.inr mb) (.inl rfl)
  have sum : segment A F 0 a + segment A F a b + segment A F b 1 = energy A F := by
    rw [segment_add hA hf le_rfl h0.le hab.le h1.le,
      segment_add hA hf le_rfl (h0.trans hab).le h1.le le_rfl, energy_segment hA hf]
  have si : 0 ≤ segment A F 0 a := hi.1
  have sm : 0 ≤ segment A F a b := hm.1
  have so : 0 ≤ segment A F b 1 := ho.1
  refine ⟨by linarith only [sum,si,sm,so], fun hz => ?_⟩
  have ei : segment A F 0 a = 0 := by linarith only [sum,hz,si,sm,so]
  have em : segment A F a b = 0 := by linarith only [sum,hz,si,sm,so]
  have eo : segment A F b 1 = 0 := by linarith only [sum,hz,si,sm,so]
  have hleft := join_zero hf.continuous h0 (hi.2 ei) (hm.2 em)
  have hall := join_zero hf.continuous (h0.trans hab) hleft (ho.2 eo)
  exact fun x hx => hall x.1 hx.1 x.2 hx.2

/-- The form of the constrained statement: a nonpositive energy is zero and the
amplitude vanishes on the strip. -/
theorem rigid (hA : Triangle.Data A) (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (ci : Certificate A 0 a) (cm : Certificate A a b) (co : Certificate A b 1)
    (hf : ContDiff ℝ ∞ F) (he : ∀ r z : ℝ, F (r,-z) = F (r,z))
    (ma : moment a (fun z => Real.sqrt a * F (a,z)) = 0)
    (mb : moment b (fun z => Real.sqrt b * F (b,z)) = 0) (hn : energy A F ≤ 0) :
    energy A F = 0 ∧ ∀ x ∈ strip, F x = 0 := by
  obtain ⟨h, k⟩ := positive hA h0 hab h1 ci cm co hf he ma mb
  have e : energy A F = 0 := le_antisymm hn h
  exact ⟨e, k e⟩

/-- One linear observation with two components, independent of the comparison
function, serves every amplitude carrying the three certificates. -/
theorem constrained (h0 : 0 < a) (hab : a < b) (h1 : b < 1) :
    ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ A : Function2, Triangle.Data A →
      Certificate A 0 a → Certificate A a b → Certificate A b 1 →
      ∀ F : Function2, ContDiff ℝ ∞ F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → obs F = 0 →
        (0 ≤ energy A F ∧ (energy A F = 0 → ∀ x ∈ strip, F x = 0)) ∧
        (energy A F ≤ 0 → energy A F = 0 ∧ ∀ x ∈ strip, F x = 0) := by
  obtain ⟨obs, hobs⟩ := observations a b
  refine ⟨obs, fun A hA ci cm co F hf he ho => ?_⟩
  obtain ⟨ma, mb⟩ := hobs F hf.continuous ho
  exact ⟨positive hA h0 hab h1 ci cm co hf he ma mb,
    rigid hA h0 hab h1 ci cm co hf he ma mb⟩

end Submission.Lib.CliffordSlicePositive
