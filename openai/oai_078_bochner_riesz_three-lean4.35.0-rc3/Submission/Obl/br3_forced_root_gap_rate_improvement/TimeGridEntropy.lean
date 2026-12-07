import Submission.Obl.br3_forced_root_gap_rate_improvement.BaseGrid

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketAssembly
open scoped Classical

namespace ExtendedLaw

/-- The fine time tag has only the missing time depth of entropy after the
base grid. Literal midpoint injectivity and closed dyadic coarsening supply
the complete finite reconstruction list. -/
theorem time_entropy_given_base
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u b : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ S.t)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b))
    (Times : FiniteMenu (fun O : Fin S.m => S.box (S.c O)))
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω) :
    conditional (tableMeasure p.probability) (fun ω => Times.index (p.site ω))
      (fun ω => N.index (M.output (p.site ω))) ≤ (S.t - r) * S.ℓ + Real.log 2 := by
  letI := tableMeasure_probability p.probability p.nonneg p.total
  have hpositive := Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p.probability p.nonneg
  haveI : Nonempty (Fin Times.count) := by
    obtain ⟨ω, hω⟩ := hpositive.exists
    exact ⟨Times.index (p.site ω)⟩
  let sites (q : Fin N.count) := Finset.univ.filter (fun O => N.index (M.output O) = q)
  let list (q : Fin N.count) := (sites q).image Times.index
  have hcard (q : Fin N.count) : (list q).card ≤ 2 ^ (S.nt - TimeBoxes.exponent S.ε r) := by
    by_cases hq : (sites q).Nonempty
    · obtain ⟨O₀, hO₀⟩ := hq
      have hsame (O : Fin S.m) (hO : O ∈ sites q) :
          PacketSystem.earlierBox S r (S.c O) = PacketSystem.earlierBox S r (S.c O₀) := by
        have hbase : N.index (M.output O) = N.index (M.output O₀) :=
          (Finset.mem_filter.mp hO).2.trans (Finset.mem_filter.mp hO₀).2.symm
        have ht := congrArg (fun a => (N.decode a).1) hbase
        rw [N.decode_index, N.decode_index] at ht
        change M.time (M.output O) = M.time (M.output O₀) at ht
        rw [M.output_time, M.output_time] at ht
        exact TimeBoxes.center_injective _ ht
      have hcount := PacketSystem.card_fine_boxes_le hS (sites q) hrt
        (PacketSystem.earlierBox S r (S.c O₀)) hsame
      have heq : (list q).image Times.decode = (sites q).image (fun O => S.box (S.c O)) := by
        change ((sites q).image Times.index).image Times.decode = _
        rw [Finset.image_image]
        congr 1
        funext O
        exact Times.decode_index O
      calc
        (list q).card = ((list q).image Times.decode).card :=
          (Finset.card_image_of_injective _ Times.decode_injective).symm
        _ = ((sites q).image (fun O => S.box (S.c O))).card := congrArg Finset.card heq
        _ ≤ _ := hcount
    · simp only [list, Finset.not_nonempty_iff_eq_empty.mp hq, Finset.image_empty, Finset.card_empty,
        zero_le]
  have h := conditional_le_log_of_lists (tableMeasure p.probability)
    (fun ω => Times.index (p.site ω)) (fun ω => N.index (M.output (p.site ω))) list
    (fun ω => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)) hcard
  have htime := log_time_refinement_bound hS.1 hS.2.1 hr hrt
  have hcast : ((2 ^ (S.nt - TimeBoxes.exponent S.ε r) : ℕ) : ℝ) =
      (2 : ℝ) ^ (S.nt - TimeBoxes.exponent S.ε r) := by norm_cast
  rw [hcast] at h
  exact h.trans htime

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
