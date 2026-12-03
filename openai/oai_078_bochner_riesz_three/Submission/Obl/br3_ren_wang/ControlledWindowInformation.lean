import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.UniformGeometry
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Active
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.InteriorAux

/-!
A controlled incidence bound on a compact dimension interval gives the
actual mutual information of an ordinary point window. The chord error
precedes the window length, and the original tolerance precedes N.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ControlledWindowInformation

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (ExactProfile mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI
open scoped Classical

/-- The controlled B estimate becomes a genuine original window
information bound, with no cap, point lower law or pencil lower law.
The conditional law and the hereditary binary control are constructed
from the actual original point profile. -/
theorem uniform_window_information_family_of_controlled_bound
    {s lo hi ψ ηB DB cB : ℝ} (rate : ℝ → ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hlo : 0 ≤ lo) (hhi : hi ≤ 2)
    (hψ : 0 < ψ) (hηB : 0 < ηB) (hDB : 0 < DB) (hcB : 0 < cB)
    (hrate : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2)
    (hB : ∀ v ∈ Set.Icc lo hi, ∀ δ : ℝ, 0 < δ → δ < DB → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg δ ηB s v P m T → BinaryPrefixes δ ψ v P →
        cB * δ ^ (-rate v) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ εI : ℝ, 0 < ℓ → 0 < εI →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Cfg ρ η s d₀ P m T →
          ∀ hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
            ChordControlled (gridLogProfile N P) ε a b →
            chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi →
            ∀ (_ : Nonempty (IΩ P T)),
              (rate (chordSlope (gridLogProfile N P) a b) - εI) *
                Real.log (1 / wmesh N a b) - 1 ≤
                information (incLaw P T m) (gLab N a b P T)
                  (cLab N b P T) (cLab N a P T) := by
  obtain ⟨ε, hε, hgeometry⟩ := exists_uniform_thick_chord_window_data_fixed_error
    (show 0 < ηB / 8 by positivity) hψ
  refine ⟨ε, hε, ?_⟩
  intro ℓ εI hℓ hεI
  let μ := min (εI / 8) (ηB / 16)
  have hμ : 0 < μ := lt_min (by positivity) (by positivity)
  have hμε : μ ≤ εI / 8 := min_le_left _ _
  have hμη : μ ≤ ηB / 16 := min_le_right _ _
  obtain ⟨σpar, hσpar, _hσpar8, hpar⟩ := window_params_small_uniform
    (α := 0) (α' := εI / 2) (μ := μ) (η' := ηB / 2)
    (C := cB / 17 ^ 2) (ν := ηB / 8) (β := εI / 8)
    le_rfl hμ (by linarith only [hμε, hεI]) (by positivity)
    (by linarith only [hμη, hηB]) (by positivity)
  obtain ⟨σthin, hσthin, hthin⟩ := exists_thin_loss hηB
  let σ₀ := min (min (σpar / 2) (σthin / 2)) (min (DB / 16) (1 / 16))
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ₀par : σ₀ < σpar := lt_of_le_of_lt
    ((min_le_left _ _).trans (min_le_left _ _)) (by linarith only [hσpar])
  have hσ₀thin : σ₀ < σthin := lt_of_le_of_lt
    ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [hσthin])
  have hσ₀DB : σ₀ ≤ DB / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ₀16 : σ₀ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, hη, hgeometry⟩ := hgeometry ℓ hℓ
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Dgeo, hDgeo, hgeo⟩ := hgeometry N hN
  refine ⟨min Dgeo (σ₀ ^ ℓ⁻¹), lt_min hDgeo (by positivity), ?_⟩
  intro ρ hρ hρΔ hρ1 n R a b hab hbn hρb hwindow d₀ P m T cfg hp hchord hv hΩ
  haveI := hΩ
  have hP := cfg.1
  have hm := cfg.2.2.2.2.1
  have hT : ∀ x ∈ P, (T x).card = m := fun x hx => (cfg.2.2.2.2.2 x hx).1
  haveI := incLaw_prob hP hm hT
  let σ := wmesh N a b
  let v := chordSlope (gridLogProfile N P) a b
  have hσ : 0 < σ := wmesh_pos _ _ _
  have hσsmall : σ < σ₀ := by
    have hh := Real.rpow_lt_rpow hρ.le (hρΔ.trans_le (min_le_right _ _)) hℓ
    have heq : (σ₀ ^ ℓ⁻¹) ^ ℓ = σ₀ := by
      rw [← Real.rpow_mul hσ₀.le, inv_mul_cancel₀ hℓ.ne', Real.rpow_one]
    rw [heq] at hh
    exact hwindow.trans_lt hh
  have hσ1 : σ < 1 := by linarith only [hσsmall, hσ₀16]
  have h8σ1 : 8 * σ < 1 := by linarith only [hσsmall, hσ₀16]
  have h8σDB : 8 * σ < DB := by linarith only [hσsmall, hσ₀DB, hDB]
  have hlog : 0 ≤ Real.log (1 / σ) := Real.log_nonneg
    (by rw [one_le_div hσ]; exact hσ1.le)
  by_cases hlow : rate v ≤ εI
  · have hn := information_nonneg (incLaw P T m) (X := gLab N a b P T)
      (Y := cLab N b P T) (Z := cLab N a P T)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlow) hlog
    exact (by linarith only [hh] : (rate v - εI) * Real.log (1 / σ) - 1 ≤ 0).trans hn
  have hb : εI < rate v := lt_of_not_ge hlow
  have hLr : 0 ≤ (rate v - εI / 2) * Real.log (1 / σ) :=
    mul_nonneg (by linarith only [hb, hεI]) hlog
  have hpardata := hpar σ hσ (hσsmall.trans hσ₀par).le
  have hbad : ∀ x₀ ∈ P, ∑ y ∈ wY N a b P x₀,
      ∑ L ∈ (wSp N a b P T x₀ y).filter (fun L =>
        Real.exp (-((rate v - εI / 2) * Real.log (1 / σ))) * wν N a b P T m x₀ y L <
          νbar (wY N a b P x₀) (wSp N a b P T x₀) (wν N a b P T m x₀) L),
        wν N a b P T m x₀ y L ≤ badMass μ σ * (wY N a b P x₀).card := by
    intro x₀ hx₀
    obtain ⟨hwcfg, hprefix⟩ := hgeo ρ hρ (hρΔ.trans_le (min_le_left _ _)) hρ1
      n R a b hab hbn hρb hwindow s d₀ P m T hs hs1 cfg hp hchord
      (hlo.trans hv.1) (hv.2.trans hhi) x₀ hx₀
    have hbound : ∀ (P' : Finset Plane) (m' : ℕ) (T' : Plane → Finset Plane),
        Adm σ (ηB / 2) 8 s v P' m' T' → BinaryPrefixes (8 * σ) ψ v P' →
        cB / 17 ^ 2 * (8 * σ) ^ (-rate v) * m' ≤ ((P'.biUnion T').card : ℝ) := by
      intro P' m' T' hadm hpre
      have hh := window_bound_of_controlledB (b := rate v) (ζ := 0)
        (fun δ hδ hδDB hδ1 Q mQ U hc hpre => by
          simpa only [add_zero] using hB v hv δ hδ hδDB hδ1 Q mQ U hc hpre)
        hcB.le hσ h8σDB h8σ1 (hthin σ hσ (hσsmall.trans hσ₀thin)) P' m' T' hadm hpre
      simpa only [add_zero] using (by convert hh using 1 <;> ring :
        cB / 17 ^ 2 * (8 * σ) ^ (-rate v) * m' ≤ ((P'.biUnion T').card : ℝ))
    have hexp : Real.exp (-((rate v - εI / 2) * Real.log (1 / σ))) =
        σ ^ (rate v - εI / 2) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.rpow_def_of_pos hσ, mul_comm]
    rw [hexp]
    have hh := bad_mass_le hσ hσ1.le (Real.rpow_pos_of_pos hσ _)
      (Real.rpow_pos_of_pos hσ μ) (BinaryPrefixes (8 * σ) ψ v)
      (fun A B hAB hB' => binaryPrefixes_mono hAB hB')
      hbound hwcfg (hprefix _ (Finset.Subset.refl _)) hpardata.2.1
      (by have hc := hpardata.1 (rate v) (hrate v hv)
          simpa only [add_zero] using hc) (levels σ)
    simpa only [badMass] using hh
  have hinfo := window_information_ge hab.le hP hm hT (regAt_of_exact_profile hp hbn) hLr hbad
  have hfactor : rate v - εI ≤ (rate v - εI / 2) * (1 - badMass μ σ) := by
    have hbadle := hpardata.2.2
    change badMass μ σ ≤ εI / 8 at hbadle
    have hnonneg : 0 ≤ rate v - εI / 2 := by linarith only [hb, hεI]
    have hrate2 : rate v - εI / 2 ≤ 2 := by linarith only [hrate v hv, hεI]
    have hh := mul_le_mul_of_nonneg_left hbadle hnonneg
    have hh' := mul_le_mul_of_nonneg_right hrate2 (show 0 ≤ εI / 8 by positivity)
    nlinarith only [hh, hh', hεI]
  have hfinal := mul_le_mul_of_nonneg_right hfactor hlog
  nlinarith only [hinfo, hfinal]

/-- Fixed-output-loss specialization of the uniform information family. -/
theorem uniform_window_information_of_controlled_bound
    {s lo hi ψ ηB DB cB εI : ℝ} (rate : ℝ → ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hlo : 0 ≤ lo) (hhi : hi ≤ 2)
    (hψ : 0 < ψ) (hηB : 0 < ηB) (hDB : 0 < DB) (hcB : 0 < cB)
    (hεI : 0 < εI)
    (hrate : ∀ v ∈ Set.Icc lo hi, rate v ≤ 2)
    (hB : ∀ v ∈ Set.Icc lo hi, ∀ δ : ℝ, 0 < δ → δ < DB → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg δ ηB s v P m T → BinaryPrefixes δ ψ v P →
        cB * δ ^ (-rate v) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ℓ : ℝ, 0 < ℓ →
      ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
        ∀ n R a b : ℕ, a < b → b ≤ n → ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
        ∀ d₀ : ℝ, ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          Cfg ρ η s d₀ P m T →
          ∀ hp : ExactProfile n (2 ^ (2 * N)) R P (blockGrid N),
            ChordControlled (gridLogProfile N P) ε a b →
            chordSlope (gridLogProfile N P) a b ∈ Set.Icc lo hi →
            ∀ (_ : Nonempty (IΩ P T)),
              (rate (chordSlope (gridLogProfile N P) a b) - εI) *
                Real.log (1 / wmesh N a b) - 1 ≤
                information (incLaw P T m) (gLab N a b P T)
                  (cLab N b P T) (cLab N a P T) := by
  obtain ⟨ε, hε, hfamily⟩ := uniform_window_information_family_of_controlled_bound
    rate hs hs1 hlo hhi hψ hηB hDB hcB hrate hB
  exact ⟨ε, hε, fun ℓ hℓ => hfamily ℓ εI hℓ hεI⟩

end Submission.Obl.br3_ren_wang.ControlledWindowInformation
