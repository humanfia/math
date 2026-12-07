import Submission.Obl.Entropy__first_chaos_absorption.Regularity

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace Submission.Obl.Root.MeasurableMatrixCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ
local instance : MeasurableSpace Mat := inferInstanceAs (MeasurableSpace (n → n → ℝ))
local instance : BorelSpace Mat := inferInstanceAs (BorelSpace (n → n → ℝ))
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Continuous scalar functional calculus preserves measurability of Hermitian
matrix fields; no continuity of the field is required. -/
theorem measurable_cfc {A : Ω → Mat} (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j)) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (fun x => cfc f (A x)) := by
  let S := {B : Mat // B.IsHermitian}
  have hc : Continuous (fun B : S => cfc f (B.val)) :=
    Continuous.cfc_of_mem_nhdsSet f (s := univ) Filter.univ_mem continuous_subtype_val
      (fun B => B.property.isSelfAdjoint) hf.continuousOn
  have hAm' : Measurable A := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hAm i j
  have hm : Measurable (fun x : Ω => (⟨A x, hA x⟩ : S)) := hAm'.subtype_mk
  exact hc.measurable.comp hm

/-- A common essential entry bound gives L-infinity membership. -/
theorem memLp_top_entries {A : Ω → Mat} (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hR : ∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ R) (i j : n) :
    MemLp (fun x => A x i j) ⊤ μ := by
  apply memLp_top_of_bound (hAm i j).aestronglyMeasurable R
  filter_upwards [hR] with x hx
  exact hx i j

/-- Continuous functional calculus of an essentially bounded Hermitian field
has essentially bounded entries. -/
theorem memLp_top_cfc {A : Ω → Mat} (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hR : ∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ R)
    {f : ℝ → ℝ} (hf : Continuous f) (i j : n) :
    MemLp (fun x => cfc f (A x) i j) ⊤ μ := by
  obtain ⟨C, hC⟩ := Submission.Obl.Entropy__first_chaos_absorption.cfc_entry_bound hf R i j
  apply memLp_top_of_bound ((measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_cfc hA hAm hf))).aestronglyMeasurable C
  filter_upwards [hR] with x hx
  exact hC (A x) (hA x) hx

end Submission.Obl.Root.MeasurableMatrixCalculus
