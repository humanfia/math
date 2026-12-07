import Submission.Obl.br3_ren_wang.ControlledWindowInformation
import Submission.Obl.br3_ren_wang.WeightedChart.NativeProfileInformation

/-! Actual ordinary head, controlled B window and ordinary tail count. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI
open scoped Classical

/-- Three actual ordinary windows contribute to the same original
point--line information, with no independence assumption. -/
theorem three_window_information_le_full {N a b r : ℕ} (hab : a ≤ b) (hbr : b ≤ r)
    (P : Finset Plane) (T : Plane → Finset Plane) [Nonempty (IΩ P T)]
    (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ] :
    information μ (gLab N 0 a P T) (cLab N a P T) (cLab N 0 P T) +
      information μ (gLab N a b P T) (cLab N b P T) (cLab N a P T) +
      information μ (gLab N b r P T) (cLab N r P T) (cLab N b P T) ≤
      mutualInformation μ (lineLab P T) (pointLab P T) := by
  let lev := fun i : ℕ => if i = 0 then 0 else if i = 1 then a else if i = 2 then b else r
  let W := fun i : ℕ => information μ (gLab N (lev i) (lev (i + 1)) P T)
    (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)
  have hmono : ∀ i < 3, lev i ≤ lev (i + 1) := by
    intro i hi
    interval_cases i <;> simp only [lev] <;> norm_num <;> assumption
  have hh := Supercritical.prefix_chain_information_ge μ 3 lev hmono W (fun _ _ => le_rfl)
  simpa [W, lev, sum_range_succ, add_assoc] using hh


/-- A concrete B-window count from the actual source. All three window
information estimates and both ordinary pencil certificates are built
internally, and the conclusion counts the ORIGINAL line union. -/
theorem uniform_controlled_B_window_count
    {γ s lo hi ψ ηB DB cB : ℝ} (rate : ℝ → ℝ)
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 2)
    (hψ : 0 < ψ) (hηB : 0 < ηB) (hDB : 0 < DB) (hcB : 0 < cB)
    (hrate0 : ∀ v ∈ Set.Icc lo hi, 0 ≤ rate v)
    (hrate2 : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2)
    (hB : ∀ v ∈ Set.Icc lo hi, ∀ δ : ℝ, 0 < δ → δ < DB → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg δ ηB s v P m T → BinaryPrefixes δ ψ v P →
        cB * δ ^ (-rate v) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ E : ℝ, 0 < ℓ → 0 < E →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n : ℕ, mesh N n ≤ ρ / 4 →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Supercritical.RegularSource ρ η s d₀ N n P m T →
          ∀ a b r : ℕ, a < b → b ≤ r → r ≤ n → ρ ≤ mesh N r → wmesh N a b ≤ ρ ^ ℓ →
            ChordControlled (gridLogProfile N P) ε a b →
            chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi →
            Real.log (m : ℝ) + WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a +
              rate (chordSlope (gridLogProfile N P) a b) *
                (((N : ℝ) * Real.log 2) * ((b : ℝ) - a)) +
              WeightedChart.originalWindowProfile N P (s / 2 - γ) b (r - b) - E * Real.log (1 / ρ) ≤
                Real.log ((P.biUnion T).card : ℝ) := by
  obtain ⟨ε, hε, hBfamily⟩ := uniform_window_information_family_of_controlled_bound
    rate hs.le hs1.le hlo hhi hψ hηB hDB hcB hrate2 hB
  refine ⟨ε, hε, ?_⟩
  intro ℓ E hℓ hE
  have hE8 : 0 < E / 8 := by positivity
  obtain ⟨ηW, hηW, hBinfo⟩ := hBfamily ℓ (E / 8) hℓ hE8
  obtain ⟨ηR, ζ, hηR, hζ, hRinfo⟩ :=
    WeightedChart.uniform_original_window_information hγ hs hs1 hbase hend hE8
  obtain ⟨Dprefix, hDprefix, hprefix⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (show 0 < ηR / 2 by positivity) (show (0 : ℝ) < 18 by norm_num)
  let C := 1 + (E / 8) * Real.log 4
  have hC : 0 < C := by dsimp only [C]; positivity
  let η := min ηW (ηR / 2)
  have hη : 0 < η := lt_min hηW (by positivity)
  have hηW' : η ≤ ηW := min_le_left _ _
  have hηRhalf : η ≤ ηR / 2 := min_le_right _ _
  have hηR' : η ≤ ηR := hηRhalf.trans (by linarith only [hηR])
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨DW, hDW, hw⟩ := hBinfo N hN
  obtain ⟨DR, hDR, hr⟩ := hRinfo N hN
  refine ⟨min (min DW DR) (min Dprefix (Real.exp (-(8 * (C + 1)) / E))),
    lt_min (lt_min hDW hDR) (lt_min hDprefix (Real.exp_pos _)), ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale d₀ P m T src a b r hab hbr hrn hρr hwindow hchord hv
  have hρDW := hρΔ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρDR := hρΔ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρprefix := hρΔ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have srcR := src.mono_eta hρ hρ1.le hηR'
  have srcW := src.mono_eta hρ hρ1.le hηW'
  have hP := src.cfg.1
  have hm := src.cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  haveI := incΩ_nonempty hP hm hT
  haveI := incLaw_prob hP hm hT
  have hqdom : ∀ ω : IΩ P T, unif P m ≤ ρ ^ (-ζ) * unif P m := by
    intro ω
    exact le_mul_of_one_le_left (unif_pos hP hm).le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith only [hζ]))
  have hpref (j : ℕ) (hj : j ≤ r) : ∀ x ∈ P,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηR) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card := by
    intro x hx
    exact src.original_pencil_prefix_allowance hρ hρ1 hη.le hs.le hs1.le hηRhalf
      (hprefix ρ hρ hρprefix) x hx j (hρr.trans (mesh_mono N hj))
  have hhead := hr ρ hρ hρDR hρ1 n hscale s d₀ P m T hs.le hs1.le srcR inferInstance
    (fun _ => unif P m) (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT) hqdom
    0 a (by omega) (by simpa only [zero_add] using hρr.trans (mesh_mono N (hab.le.trans hbr)))
    (fun x hx j hj => hpref j (hj.trans (hab.le.trans hbr)) x hx)
  have htail := hr ρ hρ hρDR hρ1 n hscale s d₀ P m T hs.le hs1.le srcR inferInstance
    (fun _ => unif P m) (fun _ => (unif_pos hP hm).le) (sum_unif hP hm hT) hqdom
    b (r - b) (by omega) (by simpa only [Nat.add_sub_of_le hbr] using hρr)
    (fun x hx j hj => hpref j (by omega) x hx)
  simp only [zero_add] at hhead
  simp only [Nat.add_sub_of_le hbr] at htail
  change WeightedChart.originalWindowProfile N P (s / 2 - γ) 0 a - E / 8 * Real.log (1 / ρ) ≤
    information (incLaw P T m) (gLab N 0 a P T) (cLab N a P T) (cLab N 0 P T) at hhead
  change WeightedChart.originalWindowProfile N P (s / 2 - γ) b (r - b) - E / 8 * Real.log (1 / ρ) ≤
    information (incLaw P T m) (gLab N b r P T) (cLab N r P T) (cLab N b P T) at htail
  obtain ⟨hp⟩ := exact_profile_of_frozen_regularity hρ hscale srcW.cfg (blockGrid N)
    (fun _ _ _ => rfl) srcW.point_regular
  have hmid := hw ρ hρ hρDW hρ1 n 9 a b hab (hbr.trans hrn)
    (hρr.trans (mesh_mono N hbr)) hwindow d₀ P m T (cfg_of_cfrozen srcW.cfg) hp hchord hv inferInstance
  let v := chordSlope (gridLogProfile N P) a b
  let L := ((N : ℝ) * Real.log 2) * ((b : ℝ) - a)
  have hlog : Real.log (1 / wmesh N a b) = L + Real.log 4 := by
    rw [log_inv_wmesh, Nat.cast_sub hab.le]
  have hlength : L ≤ Real.log (1 / ρ) := by
    have hh := Real.log_le_log hρ (hρr.trans (mesh_mono N hbr))
    rw [log_mesh] at hh
    have hNlog : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
    have ha' := mul_nonneg hNlog (Nat.cast_nonneg (α := ℝ) a)
    dsimp only [L]
    simp only [one_div, Real.log_inv]
    nlinarith only [hh, ha']
  have hmid' : rate v * L - E / 8 * Real.log (1 / ρ) - C ≤
      information (incLaw P T m) (gLab N a b P T) (cLab N b P T) (cLab N a P T) := by
    rw [hlog] at hmid
    have herr := mul_le_mul_of_nonneg_left hlength hE8.le
    have hpositive := mul_nonneg (hrate0 v hv) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    dsimp only [C]
    nlinarith only [hmid, herr, hpositive]
  have hconst : C ≤ E / 4 * Real.log (1 / ρ) := by
    have hh := Real.log_lt_log hρ
      (hρΔ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.log_exp] at hh
    have hh' := mul_lt_mul_of_pos_right hh hE
    rw [div_mul_cancel₀ _ hE.ne'] at hh'
    simp only [one_div, Real.log_inv]
    nlinarith only [hh', hC]
  have hchain := three_window_information_le_full (N := N) hab.le hbr P T (incLaw P T m)
  have hline := entropy_line_le (P := P) (T := T) (m := m)
  rw [entropy_eq_conditional_add_mutual (incLaw P T m) (lineLab P T) (pointLab P T),
    conditional_line_point hP hm hT] at hline
  have hlogρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
  change _ + rate v * L + _ - _ ≤ _
  nlinarith only [hhead, htail, hmid', hconst, hchain, hline, mul_nonneg hE.le hlogρ]

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
