-- Adapted from this LOT tree, obligation o139, session x0595, commit 80f43d279b65212ec0426bee00268e9c54e404ad
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/CoarseningClassical.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.UniformLineCoarsening
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.SampleClassicalTransport
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.SourceCapExtension
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineTransportTime
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- The physical classical bound for the actual resampled line
coarsening. The finite clock, real/complex frame conversion, cap-horizon
clipping, biased source support and dyadic time separation are all
derived. Its geometric inputs are exactly the data constructed by
`exists_uniform_line_coarsening`. -/
theorem exists_coarsening_classical_precision
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      ∀ b a g : ℝ, 0 ≤ b → b ≤ a → a + S.t ≤ S.HP / 2 →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ S.HP / 2 →
        ((activeRootCap S U z w b₀ a₀).card : ℝ) ≤ (1 / S.ε) ^ (g - apWeight γ b₀ a₀)) →
      ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (NF NG : ℕ) (p : Ω → ℝ) (site : Ω → Fin S.m) (atom : Ω → Fin S.n)
        (F : Ω → Fin NF) (Y : Ω → Fin NG) (decode : Fin NG → ℤ × Cut.RootNormalLabel),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) → Function.Surjective Y →
        (∀ ω, (decode (Y ω)).1 = S.box (S.c (site ω))) →
        (let q := Submission.Lib.BR3PacketAssembly.resampledTable p F Y
          ∀ z : Ω × Fin NG, 0 < q z →
            (decode z.2).1 = S.box (S.c (site z.1)) ∧
            InRect (decode z.2).2.1
              (Cut.lineNormalVelocity (S.ε ^ b) (S.ε ^ a) (decode z.2).2)
              (2 * S.ε ^ b) (2 * S.ε ^ a) (S.V (atom z.1)) ∧
            InRect (decode z.2).2.1
              (Cut.lineNormalPosition (S.ε ^ (b + S.t) / 2) (S.ε ^ (a + S.t) / 2) (decode z.2).2)
              (2 * (S.ε ^ (b + S.t) / 2)) (2 * (S.ε ^ (a + S.t) / 2))
              (S.X (atom z.1) + (S.boxCenter (decode z.2).1 - (1 / 2 : ℝ)) • S.V (atom z.1))) →
        ∃ clockG : Fin NG → Fin (2 ^ S.nt),
          (∀ j, ((clockG j).val : ℤ) = (decode j).1) ∧
          let q := Submission.Lib.BR3PacketAssembly.resampledTable p F Y
          apWeight γ b a + (conditional (tableMeasure q) (fun z => atom z.1) Prod.snd +
            2 * conditional (tableMeasure q) (fun z => clockG z.2) (fun z => atom z.1)) / S.ℓ ≤
            g + γ * S.t + η := by
  classical
  have hR : 1 ≤ 2 * B.R := by linarith [hB.2.2.2.2.1]
  have hτK : B.tlo ≤ B.Hhi + 2 := by linarith [hB.2.2.1, hB.2.2.2.1]
  obtain ⟨εT, hεT, hclassical⟩ := exists_sample_classical_bound_doubled htransport
    γ (η / 4) (B.Hhi + 2) B.tlo (2 * B.R) hγ hγ1 (by positivity) hB.2.1 hτK hR
  obtain ⟨εδ, hεδ, hdelta⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log 2) (lt_min (by norm_num : (0 : ℝ) < 1) (show 0 < η / 8 by positivity))
  refine ⟨min εT εδ, lt_min hεT hεδ, ?_⟩
  intro S hS hsmall b a g hb hba hL hcounts Ω _ _ _ NF NG p site atom F Y decode
    hp hsum hsource hsurj hYtime hfaith
  have hsmallT : S.ε < min εT 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) hS.2.1
  have hsmallδ : S.ε < min εδ 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)) hS.2.1
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  let δ := Real.log 2 / S.ℓ
  have hδ : 0 ≤ δ := div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hell.le
  have hδsmall : δ < min 1 (η / 8) := hdelta S.ε hS.1 hsmallδ
  have hδ1 : δ ≤ 1 := hδsmall.le.trans (min_le_left _ _)
  have hδη : δ ≤ η / 8 := hδsmall.le.trans (min_le_right _ _)
  have ht : 0 ≤ S.t := hB.2.1.le.trans hS.2.2.2.2.2.1
  have hH : 0 ≤ S.HP / 2 := by linarith [hS.2.2.2.2.2.2.1]
  let t' := lineTransportDuration S
  let L := a + t'
  have ht' : t' = S.t + δ := rfl
  have hτ : B.tlo ≤ t' := by linarith [hS.2.2.2.2.2.1]
  have htL : t' ≤ L := by dsimp only [L]; linarith
  have hLH : L ≤ S.HP / 2 + δ := by dsimp only [L]; linarith
  have hLK : L ≤ B.Hhi + 2 := by
    have hHhi : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
    linarith [hS.2.2.2.2.1]
  have hclip := activeRootCap_clip_le hS.1 hS.2.1 hγ.le hγ1.le hH hδ hcounts
  have htime (O : Fin S.m) : S.c O ∈ Set.Icc (0 : ℝ) 1 := (inClass_siteWindow hS O).1
  have hrange (j : Fin NG) : 0 ≤ (decode j).1 ∧ (decode j).1 < (2 : ℤ) ^ S.nt := by
    obtain ⟨ω, rfl⟩ := hsurj j
    rw [hYtime]
    have hh := Submission.Lib.BR3PacketAssembly.TimeBoxes.box_bounds S.nt (htime (site ω))
    exact ⟨hh.1, hh.2.1⟩
  let clockG (j : Fin NG) : Fin (2 ^ S.nt) := ⟨(decode j).1.toNat, by
    have hh := (hrange j).2
    have heq : ((decode j).1.toNat : ℤ) = (decode j).1 := Int.toNat_of_nonneg (hrange j).1
    have hbound : (((decode j).1.toNat : ℕ) : ℤ) < ((2 ^ S.nt : ℕ) : ℤ) := by
      rw [heq]
      exact_mod_cast hh
    exact_mod_cast hbound⟩
  have hclock (j : Fin NG) : ((clockG j).val : ℤ) = (decode j).1 :=
    Int.toNat_of_nonneg (hrange j).1
  let time (c : Fin (2 ^ S.nt)) := S.boxCenter (c.val : ℤ)
  let rtime (j : Fin NG) := S.boxCenter (decode j).1
  have hclocktime (j : Fin NG) : rtime j = time (clockG j) := by dsimp only [rtime, time]; rw [hclock]
  have htimeInj : Function.Injective time := by
    intro c c' hh
    have he := Submission.Lib.BR3PacketAssembly.TimeBoxes.center_injective S.nt hh
    apply Fin.ext
    exact_mod_cast he
  have htimeMem (j : Fin NG) : rtime j ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨ω, rfl⟩ := hsurj j
    dsimp only [rtime]
    rw [hYtime]
    exact Submission.Lib.BR3PacketAssembly.TimeBoxes.center_mem S.nt (htime (site ω))
  choose r hr hframe using (fun j : Fin NG => Cut.exists_complex_rectangle_frame (decode j).2.1)
  let V (i : Fin S.n) := Cut.planeComplex (S.V i)
  let X (i : Fin S.n) := Cut.planeComplex (S.X i)
  let zG (j : Fin NG) := Cut.planeComplex (Cut.lineNormalVelocity (S.ε ^ b) (S.ε ^ a) (decode j).2)
  let wG (j : Fin NG) := Cut.planeComplex
    (Cut.lineNormalPosition (S.ε ^ (b + S.t) / 2) (S.ε ^ (a + S.t) / 2) (decode j).2)
  let cls := Finset.univ.filter fun i : Fin S.n => S.co i ≠ 0
  let q := Submission.Lib.BR3PacketAssembly.resampledTable p F Y
  have hq : ∀ z, 0 ≤ q z := Submission.Lib.BR3PacketAssembly.resampledTable_nonneg p hp F Y
  have hqsum : ∑ z, q z = 1 := Submission.Lib.BR3PacketAssembly.resampledTable_sum p hp hsum F Y
  have hqsource (z : Ω × Fin NG) (hz : 0 < q z) : atom z.1 ∈ cls := by
    have hpos := fiber_mass_pos q hq (fun z => z.1) z hz
    have hrow : fiberMass q (fun z => z.1) z.1 = p z.1 := by
      calc
        _ = fiberMass p id z.1 := by
          convert Submission.Lib.BR3PacketAssembly.resampledTable_old_fiber p hp F Y id z.1 using 1 <;> congr!
        _ = _ := Submission.Lib.BR3PacketAssembly.fiberMass_of_injective p id Function.injective_id z.1
    rw [hrow] at hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsource z.1 hpos⟩
  have hdomain (i : Fin S.n) : ‖V i‖ ≤ 2 * B.R ∧ ‖X i - (1 / 2 : ℝ) • V i‖ ≤ 2 * B.R := by
    have hi := inClass_atomWindow hS i
    constructor
    · dsimp only [V]
      rw [Cut.planeComplex_norm]
      linarith [hi.1]
    · have hid : X i - (1 / 2 : ℝ) • V i = Cut.planeComplex (S.X i - (1 / 2 : ℝ) • S.V i) := by
        simp only [X, V, map_sub, map_smul]
      rw [hid, Cut.planeComplex_norm]
      have hh := norm_sub_le (S.X i) ((1 / 2 : ℝ) • S.V i)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
      linarith [hi.1, hi.2.1]
  have hgeometry (z : Ω × Fin NG) (hz : 0 < q z) :
      Submission.Lib.BR3Transport.InRectangle (V (atom z.1)) (zG z.2) (r z.2)
        (2 * S.ε ^ b) (2 * S.ε ^ a) ∧
      Submission.Lib.BR3Transport.InRectangle
        (X (atom z.1) - (1 / 2 : ℝ) • V (atom z.1) + rtime z.2 • V (atom z.1))
        (wG z.2) (r z.2) (2 * S.ε ^ (b + t')) (2 * S.ε ^ (a + t')) := by
    obtain ⟨-, hv, hx⟩ := hfaith z hz
    have hv' := (hframe z.2 _ _ _ _).mp hv
    have hx' := (hframe z.2 _ _ _ _).mp hx
    have hline : Cut.planeComplex (S.X (atom z.1) +
        (S.boxCenter (decode z.2).1 - (1 / 2 : ℝ)) • S.V (atom z.1)) =
        X (atom z.1) - (1 / 2 : ℝ) • V (atom z.1) + rtime z.2 • V (atom z.1) := by
      dsimp only [X, V, rtime]
      rw [map_add, map_smul]
      module
    rw [hline] at hx'
    exact ⟨hv', by simpa only [t', rpow_add_lineTransportDuration hS.1 hS.2.1] using hx'⟩
  have hclass := hclassical S.ε hS.1 hsmallT t' L hτ htL hLK S.n NG
    q (fun z => atom z.1) Prod.snd clockG time hq hqsum htimeInj V X
    (fun _ => b) (fun _ => a) rtime r zG wG cls (g + 2 * δ) (1 / 2)
    hclocktime (by constructor <;> norm_num) hdomain
    (fun j => ⟨hb, hba, le_rfl, htimeMem j, hr j⟩)
    (fun j k hne => lineTransportDuration_separated hS.1 hS.2.1 ht
      (fun hh => hne (congrArg S.boxCenter hh))) hqsource hgeometry
    (fun b₀ a₀ hb₀ hba₀ ha₀ r₀ z₀ w₀ hr₀ => by
      have hh := hclip (Cut.complexRealFrame r₀ hr₀) (Cut.planeComplex.symm z₀)
        (Cut.planeComplex.symm w₀) hb₀ hba₀ (ha₀.trans hLH)
      rw [← activeRootCap_complex_eq S b₀ a₀ r₀ z₀ w₀ hr₀] at hh
      simpa only [cls, Finset.mem_filter, Finset.mem_univ, true_and, V, X,
        apWeight, Submission.Lib.BR3Transport.apertureWeight] using hh)
  have hclass' : apWeight γ b a + (conditional (tableMeasure q) (fun z => atom z.1) Prod.snd +
      2 * conditional (tableMeasure q) (fun z => clockG z.2) (fun z => atom z.1)) / S.ℓ ≤
      (g + 2 * δ) + γ * t' + η / 4 := by
    simpa only [← Finset.sum_mul, hqsum, one_mul, apWeight,
      Submission.Lib.BR3Transport.apertureWeight,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ℓ] using hclass
  refine ⟨clockG, hclock, hclass'.trans ?_⟩
  have hγδ := mul_le_mul_of_nonneg_right hγ1.le hδ
  rw [ht']
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
