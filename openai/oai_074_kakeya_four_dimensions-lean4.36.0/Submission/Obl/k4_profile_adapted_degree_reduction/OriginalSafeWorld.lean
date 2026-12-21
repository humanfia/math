import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeCores
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkedFloors

/-! One preclass world cut supplies the actual safe root menu of every
contacted original packet, with a full original prior floor. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeWorld

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeCores
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkedFloors

noncomputable section
set_option autoImplicit false

theorem exists_world_safe_core_constants :
    ∃ Ccoef Ccore : ℝ, 0 < Ccoef ∧ 0 < Ccore ∧
    ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m Mp Dp : ℕ}
      {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
      {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
      {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
      (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
      {loss τ : ℝ}, 0 < loss →
      ∀ (Good : Fin (d.W k) → Set Incidence), (∀ w, MeasurableSet (Good w)) →
      (∀ w z, z ∈ Good w →
        ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
          d.g k w t (observation (d.B k w) (delta (d.N k) t) z) ≤
            ENNReal.ofReal (d.N k ^ (-d.f t+τ))) →
      ∀ θ : ENNReal, ∀ v r : ℝ, 0 < v → v ≤ 1 →
      ENNReal.ofReal v*unitPacketBaseFactor (d.N k) loss τ p.κ ≤ θ →
      0 < r → r ≤ 1/32 →
      18*Ccore*(Ccoef*(96/v)^6*(3*p.κ^2))*r < 1/(2*p.κ^2) →
      ∃ bad : Fin (d.W k) → Set Incidence, (∀ w, MeasurableSet (bad w)) ∧
        (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (bad w)) ≤
          θ*(ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ)) ∧
        ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
          p.r (p.lev b.1) ≤ d.L → originalReference p (d.ω k) (d.ν k) b.1 ≠ 0 →
          (∃ z ∈ Good (p.world b.1) ∩ p.counted b.1, z ∉ bad (p.world b.1)) →
          |Submission.Obl.k4_quadratic_atlas_normalization.curvature (p.test b.1) 3| ≤
            d.B k (p.world b.1)^2/(8*p.κ^3*delta (d.N k) (p.r (p.lev b.1))) →
          ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
            (zero_lt_one.trans_le hp.one_le_slack) z) ∈
              nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r := by
  obtain ⟨Ccoef,Ccore,hCcoef,hCcore,hsafe⟩ := exists_original_safe_core_constants
  refine ⟨Ccoef,Ccore,hCcoef,hCcore,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σ s hp a Ξ Mf Df q α e H ha loss τ hloss Good hGood hpure
    θ v r hv hv1 hbudget hr hr1 hsmall
  classical
  let marks := fun (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) (_ : Fin 1) =>
    if p.r (p.lev b.1) ≤ d.L then Good (p.world b.1) ∩ p.counted b.1 else ∅
  have hm b i : MeasurableSet (marks b i) := by
    dsimp only [marks]
    split_ifs
    · exact (hGood _).inter (hp.counted_measurable _)
    · exact MeasurableSet.empty
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨bad,hbad,hcost,hfloor⟩ := preclass_floor_world_cut hp ha (by linarith only [hd.1 k])
    (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 marks hm θ
  refine ⟨bad,hbad,by simpa only [Fintype.card_fin,Nat.cast_one,one_mul] using hcost,?_⟩
  intro b hrL href hcontact hcurv
  obtain ⟨z,hz,hnot⟩ := hcontact
  have hzmark : z ∈ marks b 0 := by dsimp only [marks]; rw [if_pos hrL]; exact hz
  have hf := hfloor b 0 z hzmark hnot
  let μ := (ENNReal.ofReal (d.ω k (p.world b.1)) • d.incidenceMeasure k (p.world b.1)).restrict
    (Good (p.world b.1) ∩ p.counted b.1)
  have hdom : μ ≤ ENNReal.ofReal (d.ω k (p.world b.1)) • d.incidenceMeasure k (p.world b.1) :=
    Measure.restrict_le_self
  have hsup : ∀ᵐ z ∂μ, z ∈ Good (p.world b.1) ∩ p.counted b.1 :=
    ae_restrict_mem ((hGood _).inter (hp.counted_measurable _))
  have hpure' : ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂μ, d.g k (p.world b.1) t
        (observation (d.B k (p.world b.1)) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t+τ)) := by
    intro t ht
    filter_upwards [hsup] with z hz
    exact hpure _ z hz.1 t ht
  have hf' : θ*originalReference p (d.ω k) (d.ν k) b.1 ≤ μ univ := by
    simpa only [marks,if_pos hrL,μ,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] using hf
  exact hsafe hd hp b.1 hrL μ hdom (hsup.mono (fun _ hz => hz.2)) loss τ hloss hpure'
    θ hf' href v r hv hv1 hbudget hr hr1 hsmall hcurv

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeWorld
