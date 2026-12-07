import Submission.Obl.br3_forced_root_gap_rate_improvement.ComplexCoordinates
import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleBudget
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeRefinement
import Submission.Lib.BR3PacketCut.TransportBuffer

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3PacketCut

namespace PacketSystem

noncomputable def earlierBox (S : PacketSystem) (r c : ℝ) : ℤ :=
  TimeBoxes.box (TimeBoxes.exponent S.ε r) c

noncomputable def earlierCenter (S : PacketSystem) (r c : ℝ) : ℝ :=
  TimeBoxes.center (TimeBoxes.exponent S.ε r) (earlierBox S r c)

noncomputable def earlierPosition (S : PacketSystem) (r c : ℝ) (W Y : E2) : E2 :=
  Y + (earlierCenter S r c - c) • W

/-- The literal prepared coarse key, including its physical earlier time.
The four coordinates are the translated grids from the accepted buffer. -/
noncomputable def bufferedKey (S : PacketSystem) (C r u : ℝ) (j : Fin 16)
    (c : ℝ) (W Y : E2) : ℝ × (Fin 4 → ℤ) :=
  (earlierCenter S r c, complexColumnGrid (transportBufferWidth S.ε C r u) j
    (planeComplex W) (planeComplex (earlierPosition S r c W Y)))

theorem earlierCenter_mem {S : PacketSystem} {r c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    earlierCenter S r c ∈ Set.Icc (0 : ℝ) 1 := TimeBoxes.center_mem _ hc

theorem earlierCenter_near {S : PacketSystem} {r c : ℝ} (he : 0 < S.ε)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : |earlierCenter S r c - c| ≤ S.ε ^ r := by
  rw [abs_sub_comm]
  exact (TimeBoxes.dist_center_le _ hc).trans
    ((div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)).trans
      (TimeBoxes.width_le he r))

theorem earlierCenter_recovered {S : PacketSystem} {r c : ℝ}
    (he : 0 < S.ε) (he1 : S.ε < 1) (hrt : r ≤ S.t) :
    earlierCenter S r c = TimeBoxes.center (TimeBoxes.exponent S.ε r)
      (S.box c / (2 : ℤ) ^ (S.nt - TimeBoxes.exponent S.ε r)) := by
  unfold earlierCenter earlierBox
  rw [timeBox_at_earlier_depth he he1 hrt]
  rfl

end PacketSystem

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] (p : ExtendedLaw S D Ω)

/-- Simultaneous buffering against every possible physical earlier atom.
The grid shift is chosen before any winning class or contributor is chosen;
retention takes place on the full original sample space. -/
theorem exists_physical_buffered_event {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} (cT : T → ℝ) (VT YT : T → E2) (possible : Ω → T → Prop)
    {C r u h θ : ℝ} (hC : 0 < C) (hθ : θ ≤ h)
    (hproximity : ∀ ω i, possible ω i →
      cT i = PacketSystem.earlierCenter S r (S.c (p.site ω)) ∧
      ‖VT i - S.W (p.site ω)‖ ≤ C * S.ε ^ u ∧
      ‖YT i + (S.c (p.site ω) - cT i) • VT i - S.Y (p.site ω)‖ ≤
        C * S.ε ^ (r + u + h - θ)) :
    ∃ (j : Fin 16) (A : Finset Ω),
      (3 / 4 : ℝ) ≤ p.eventMass (fun ω => ω ∈ A) ∧
      ∀ ω ∈ A, ∀ i, possible ω i →
        (cT i, complexColumnGrid (transportBufferWidth S.ε C r u) j
          (planeComplex (VT i)) (planeComplex (YT i))) =
        PacketSystem.bufferedKey S C r u j (S.c (p.site ω))
          (S.W (p.site ω)) (S.Y (p.site ω)) := by
  classical
  have hc (O : Fin S.m) : S.c O ∈ Set.Icc (0 : ℝ) 1 :=
    (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  let earlier := fun ω => PacketSystem.earlierCenter S r (S.c (p.site ω))
  let later := fun ω => S.c (p.site ω)
  let Vout := fun ω => planeComplex (S.W (p.site ω))
  let Xout := fun ω => planeComplex (S.Y (p.site ω))
  let A0 := fun i => planeComplex (YT i - cT i • VT i)
  have hsupp : ∀ ω i, possible ω i → cT i = earlier ω ∧
      ‖planeComplex (VT i) - Vout ω‖ ≤ C * S.ε ^ u ∧
      |earlier ω - later ω| ≤ S.ε ^ r ∧
      ‖A0 i + later ω • planeComplex (VT i) - Xout ω‖ ≤
        C * S.ε ^ (r + u + h - θ) := by
    intro ω i hi
    obtain ⟨ha, hv, hx⟩ := hproximity ω i hi
    refine ⟨ha, ?_, PacketSystem.earlierCenter_near hS.1 (hc _), ?_⟩
    · simpa only [Vout, ← map_sub, planeComplex_norm] using hv
    · have hid : A0 i + later ω • planeComplex (VT i) - Xout ω =
          planeComplex (YT i + (S.c (p.site ω) - cT i) • VT i - S.Y (p.site ω)) := by
        simp only [A0, later, Xout, map_sub, map_add, map_smul]
        module
      simpa only [hid, planeComplex_norm] using hx
  obtain ⟨j, A, hmass, hbuffer⟩ := exists_transport_buffered_event p.probability p.nonneg
    earlier later Vout Xout cT (fun i => planeComplex (VT i)) A0 possible
    hS.1 hS.2.1 hC hθ hsupp
  refine ⟨j, A, ?_, ?_⟩
  · rw [p.total, mul_one] at hmass
    simpa only [eventMass, Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_filter] using hmass
  · intro ω hω i hi
    have h := hbuffer ω hω i hi
    have hsource : A0 i + cT i • planeComplex (VT i) = planeComplex (YT i) := by
      simp only [A0, map_sub, map_smul]
      abel
    rw [hsource] at h
    simpa only [PacketSystem.bufferedKey, PacketSystem.earlierPosition, map_add, map_smul,
      earlier, later, Vout, Xout] using h

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
