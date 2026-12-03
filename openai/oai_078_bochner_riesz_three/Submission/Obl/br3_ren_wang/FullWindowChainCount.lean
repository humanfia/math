import Submission.Obl.br3_ren_wang.ControlledWindowCount
import Submission.Obl.br3_ren_wang.WeightedChart.FullOrdinaryInformation

/-! Actual three-window chain count with an independent middle pencil. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI

/-- The S2 full-rate chain is realized on the ORIGINAL source. Only the
middle pencil's genuine original prefix certificate is supplied; the
ordinary head and tail use certificates constructed from original NC.
All actual information estimates and the final count are internal. -/
theorem uniform_full_window_chain_count {γ s α E : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hE : 0 < E) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Supercritical.RegularSource ρ η s d₀ N n P m T →
        ∀ a b r : ℕ, a ≤ b → b ≤ r → r ≤ n → ρ ≤ mesh N r →
          (∀ x ∈ P, ∀ j ≤ b - a,
            (((T x).image (blockGrid N 0)).card : ℝ) ≤
              ρ ^ (-η) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card) →
          Real.log (m : ℝ) + WeightedChart.fullOriginalWindowProfile N P s γ 0 a +
            WeightedChart.fullOriginalWindowProfile N P α γ a (b - a) +
            WeightedChart.fullOriginalWindowProfile N P s γ b (r - b) - E * Real.log (1 / ρ) ≤
              Real.log ((P.biUnion T).card : ℝ) := by
  have hE4 : 0 < E / 4 := by positivity
  obtain ⟨ηR, ζR, hηR, hζR, hRinfo⟩ :=
    WeightedChart.uniform_full_original_window_information hγ hs hs1.le hbase hend hE4
  obtain ⟨ηA, ζA, hηA, hζA, hAinfo⟩ :=
    WeightedChart.uniform_full_original_window_information hγ hα hα1 hbase hend hE4
  obtain ⟨Dprefix, hDprefix, hprefix⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ηR / 2 by positivity) (show (0 : ℝ) < 18 by norm_num)
  let η := min (ηR / 2) ηA
  have hη : 0 < η := lt_min (by positivity) hηA
  have hηRhalf : η ≤ ηR / 2 := min_le_left _ _
  have hηR' : η ≤ ηR := hηRhalf.trans (by linarith only [hηR])
  have hηA' : η ≤ ηA := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨DR, hDR, hr⟩ := hRinfo N hN
  obtain ⟨DA, hDA, ha⟩ := hAinfo N hN
  refine ⟨min (min DR DA) Dprefix, lt_min (lt_min hDR hDA) hDprefix, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale d₀ P m T src a b r hab hbr hrn hρr hmidprefix
  have hρDR := hρΔ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρDA := hρΔ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρprefix := hρΔ.trans_le (min_le_right _ _)
  have srcR := src.mono_eta hρ hρ1.le hηR'
  have srcA := src.mono_eta hρ hρ1.le hηA'
  have hP := src.cfg.1
  have hm := src.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  haveI := incΩ_nonempty hP hm hT
  haveI := incLaw_prob hP hm hT
  have hdom (ζ : ℝ) (hζ : 0 < ζ) : ∀ ω : IΩ P T, unif P m ≤ ρ ^ (-ζ) * unif P m := by
    intro ω
    exact le_mul_of_one_le_left (unif_pos hP hm).le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith only [hζ]))
  have hpref (j : ℕ) (hj : j ≤ r) : ∀ x ∈ P,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηR) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card := by
    intro x hx
    exact src.original_pencil_prefix_allowance hρ hρ1 hη.le hs.le hs1.le hηRhalf
      (hprefix ρ hρ hρprefix) x hx j (hρr.trans (mesh_mono N hj))
  have hmidprefixA : ∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηA) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    have hpow : ρ ^ (-η) ≤ ρ ^ (-ηA) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hηA'])
    exact (hmidprefix x hx j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (mesh_pos N j).le α)) (Nat.cast_nonneg _))
  have hhead := hr ρ hρ hρDR hρ1 n hscale s d₀ P m T hs.le hs1.le srcR inferInstance
    (fun _ => unif P m) (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT) (hdom ζR hζR)
    0 a (by omega) (by simpa only [zero_add] using hρr.trans (mesh_mono N (hab.trans hbr)))
    (fun x hx j hj => hpref j (hj.trans (hab.trans hbr)) x hx)
  have hmid := ha ρ hρ hρDA hρ1 n hscale s d₀ P m T hs.le hs1.le srcA inferInstance
    (fun _ => unif P m) (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT) (hdom ζA hζA)
    a (b - a) (by omega) (by simpa only [Nat.add_sub_of_le hab] using hρr.trans (mesh_mono N hbr))
    hmidprefixA
  have htail := hr ρ hρ hρDR hρ1 n hscale s d₀ P m T hs.le hs1.le srcR inferInstance
    (fun _ => unif P m) (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT) (hdom ζR hζR)
    b (r - b) (by omega) (by simpa only [Nat.add_sub_of_le hbr] using hρr)
    (fun x hx j hj => hpref j (by omega) x hx)
  simp only [zero_add] at hhead
  simp only [Nat.add_sub_of_le hab] at hmid
  simp only [Nat.add_sub_of_le hbr] at htail
  change WeightedChart.fullOriginalWindowProfile N P s γ 0 a - E / 4 * Real.log (1 / ρ) ≤
    information (incLaw P T m) (gLab N 0 a P T) (cLab N a P T) (cLab N 0 P T) at hhead
  change WeightedChart.fullOriginalWindowProfile N P α γ a (b - a) - E / 4 * Real.log (1 / ρ) ≤
    information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T) at hmid
  change WeightedChart.fullOriginalWindowProfile N P s γ b (r - b) - E / 4 * Real.log (1 / ρ) ≤
    information (incLaw P T m) (gLab N b r P T) (cLab N r P T) (cLab N b P T) at htail
  have hchain := three_window_information_le_full (N := N) hab hbr P T (incLaw P T m)
  have hline := entropy_line_le (P := P) (T := T) (m := m)
  rw [entropy_eq_conditional_add_mutual (incLaw P T m) (lineLab P T) (pointLab P T),
    conditional_line_point hP hm hT] at hline
  have hlogρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
  nlinarith only [hhead, hmid, htail, hchain, hline, mul_nonneg hE.le hlogρ]

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
