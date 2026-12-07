import Submission.Obl.br3_ren_wang.StripPrefixEntropy
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowTerm

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.StripPrefixEntropy

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open Submission.Obl.br3_rw_regularize (blockGrid)

-- This is the same product-instance workaround used in this tree's
-- o209/x0826 PencilEntropy (from o157/x0782 TubeChain a4e524d1).
local instance stripPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- The actual canonical point prefix carries its spatial entropy less
one dimension of ambiguity along a line. The current incidence law is
arbitrary: exact point regularity and angular NC are unnecessary. -/
theorem canonical_point_prefix_information
    {P : Finset Plane} {T : Plane → Finset Plane} [Nonempty (IΩ P T)]
    (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ] (N k a : ℕ)
    {ρ : ℝ} (hwidth : (2 : ℝ) ^ (N * k) * ρ ≤ 1)
    (hbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hslope : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) :
    conditional μ (cLab N k P T) (cLab N a P T) -
        ((N * k : ℕ) * Real.log 2 + Real.log 485) ≤
      information μ (cLab N k P T) (lineLab P T) (cLab N a P T) := by
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (N * k) := one_le_pow₀ (by norm_num)
  have hh := information_ge_point_prefix μ (cLab N k P T) (lineLab P T)
    (cLab N a P T) (fun ω : IΩ P T => ω.1.1)
    (fun y : IΩ P T × IΩ P T => y.1.1.2) hM hwidth
    (by
      intro y
      obtain ⟨hx, hl⟩ := mem_incPairs.mp y.1.2
      exact hslope _ hx _ hl)
    (by
      intro x y he
      apply (lab_eq_iff _ _ _).mpr
      exact he)
    (by
      apply Filter.Eventually.of_forall
      intro ω
      obtain ⟨hx, hl⟩ := mem_incPairs.mp ω.2
      refine ⟨hbox _ hx, ?_⟩
      have hlab : (lineLab P T ω).1.2 = ω.1.2 :=
        lab_key (fun v : IΩ P T => v.1.2) ω
      rw [hlab]
      exact hinc _ hx _ hl)
  have hlog : Real.log (485 * (2 : ℝ) ^ (N * k)) =
      (N * k : ℕ) * Real.log 2 + Real.log 485 := by
    rw [Real.log_mul (by norm_num : (485 : ℝ) ≠ 0) (by positivity), Real.log_pow]
    ring
  simpa only [hlog] using hh

end Submission.Obl.br3_ren_wang.StripPrefixEntropy
