-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/NativeFamilyCount.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.CanonicalProfileInformation
import Submission.Obl.br3_ren_wang.WeightedChart.MixtureInformation
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalTubeCount

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain (originalObservationLogRatio)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- A retained ORIGINAL incidence fraction converts its uniform-law
bound to domination by the original source law. -/
theorem selected_incidence_domination
    {P : Finset Plane} {T : Plane → Finset Plane} {m : ℕ}
    (hP : P.Nonempty) (hm : 0 < m) (R : Finset (IΩ P T)) (hR : R.Nonempty)
    {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ)
    (hret : θ * ((P.card : ℝ) * m) ≤ R.card)
    (q : IΩ P T → ℝ) (hdom : ∀ ω, q ω ≤ A * atomLaw R ω) :
    ∀ ω, q ω ≤ (A / θ) * unif P m := by
  have hD : (0 : ℝ) < (P.card : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr hP.card_pos) (Nat.cast_pos.mpr hm)
  have hratio : 1 / (R.card : ℝ) ≤ 1 / (θ * ((P.card : ℝ) * m)) :=
    one_div_le_one_div_of_le (mul_pos hθ hD) hret
  intro ω
  have hh := hdom ω
  by_cases hω : ω ∈ R
  · rw [atomLaw, if_pos hω] at hh
    have hle := hh.trans (mul_le_mul_of_nonneg_left hratio hA)
    simpa only [unif, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hle
  · rw [atomLaw, if_neg hω, mul_zero] at hh
    exact hh.trans (mul_nonneg (div_nonneg hA hθ.le) (unif_pos hP hm).le)

/-- Actual regular native chart families, with their inherited point
and pencil prefix certificates, imply a bound for the ORIGINAL union.
All analytic constants precede both block sizes. The original poverty
class cancels once; no information lower bound is an input. -/
theorem uniform_native_family_count {γ α β ε₀ ε₁ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    ∃ η₀ ζ₀ η₁ : ℝ, 0 < η₀ ∧ 0 < ζ₀ ∧ 0 < η₁ ∧
      ∀ N J : ℕ, 0 < N → 0 < J → ∃ Δ₀ Δ₁ : ℝ, 0 < Δ₀ ∧ 0 < Δ₁ ∧
      ∀ ρ σ : ℝ, 0 < ρ → ρ < Δ₀ → ρ < 1 →
        0 < 8 * σ → 8 * σ < Δ₁ → 8 * σ < 1 →
      ∀ n v : ℕ, mesh N n ≤ ρ / 4 → mesh J v ≤ (8 * σ) / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η₀ s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a₀ k qL t : ℕ),
      a₀ ≤ n → ρ ≤ mesh N a₀ → t ≤ v → 8 * σ ≤ mesh J t →
      (∀ x ∈ P, ∀ j ≤ a₀,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η₀) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card) →
      ∀ (R : Finset (IΩ P T)) (A θ I w E : ℝ), R.Nonempty → 0 < A → 0 < θ →
      θ * ((P.card : ℝ) * m) ≤ R.card → A / θ ≤ ρ ^ (-ζ₀) →
      (∀ ω ∈ R, I - w ≤ originalObservationLogRatio
        (fun _ : IΩ P T => unif P m) (tubeObservation N a₀ k P T)
        (cLab N qL P T) (cLab N a₀ P T) ω ∧
        originalObservationLogRatio (fun _ : IΩ P T => unif P m)
          (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) →
      ∀ (H : ℕ → ℝ) (Q : IΩ P T → Finset Plane) (m₁ : IΩ P T → ℕ)
        (W : IΩ P T → Plane → Finset Plane) (qb : IΩ P T → IΩ P T → ℝ),
      (∀ b ∈ R.image (tubeObservation N a₀ k P T),
        Supercritical.RegularSource (8 * σ) η₁ 0 0 J v (Q b) (m₁ b) (W b)) →
      (∀ b ∈ R.image (tubeObservation N a₀ k P T), ∀ y ∈ Q b, ∀ j ≤ t,
        ((((W b) y).image (blockGrid J 0)).card : ℝ) ≤
          (8 * σ) ^ (-η₁) * (mesh J j) ^ β * (((W b) y).image (blockGrid J j)).card) →
      (∀ b ∈ R.image (tubeObservation N a₀ k P T), ∀ j ≤ t,
        H j - I - E ≤ Real.log (((Q b).image (blockGrid J j)).card : ℝ)) →
      (∀ b ∈ R.image (tubeObservation N a₀ k P T), ∀ ω, 0 ≤ qb b ω) →
      (∀ b ∈ R.image (tubeObservation N a₀ k P T), ∑ ω, qb b ω = 1) →
      (∀ b ∈ R.image (tubeObservation N a₀ k P T), ∀ ω,
        qb b ω ≤ A * atomLaw (R.filter (fun z => tubeObservation N a₀ k P T z = b)) ω) →
      (∀ b ∈ R.image (tubeObservation N a₀ k P T), ∀ y l : Plane,
        fiberMass (qb b)
          (fun ω : IΩ P T => (chartPt N a₀ k σ P ω.1.1 ω.1.2,
            chartLn N a₀ k σ P ω.1.1 ω.1.2)) (y, l) =
          if y ∈ Q b ∧ l ∈ W b y then 1 / ((m₁ b : ℝ) * (Q b).card) else 0) →
      Real.log (m : ℝ) + originalWindowProfile N P (α / 2 - γ) 0 a₀ +
        inheritedWindowProfile J H (β / 2 - γ) 0 t -
        (ε₀ * Real.log (1 / ρ) + E + Real.log 16 + ε₁ * Real.log (1 / (8 * σ))) -
        w - 2 * Real.log (A / θ) ≤ Real.log ((P.biUnion T).card : ℝ) := by
  obtain ⟨η₀, ζ₀, hη₀, hζ₀, hheadFamily⟩ :=
    uniform_original_head_information hγ hα hα1 hbase hend hε₀
  obtain ⟨η₁, hη₁, hfineFamily⟩ :=
    uniform_canonical_inherited_profile_information hγ hβ hβ1 hbase hend hε₁
  refine ⟨η₀, ζ₀, η₁, hη₀, hζ₀, hη₁, ?_⟩
  intro N J hN hJ
  obtain ⟨Δ₀, hΔ₀, hhead⟩ := hheadFamily N hN
  obtain ⟨Δ₁, hΔ₁, hfine⟩ := hfineFamily J hJ
  refine ⟨Δ₀, Δ₁, hΔ₀, hΔ₁, ?_⟩
  intro ρ σ hρ hρΔ hρ1 hδ hδΔ hδ1 n v hscale₀ hscale₁ s₀ d P m T hs₀ hs₀1 src
    hΩ a₀ k qL t ha₀ hρa₀ ht hδt hprefix₀ R A θ I w E hR hA hθ hret hbudget hclass
    H Q m₁ W qb hsrc₁ hprefix₁ hlower hqb hqb1 hqbdom hqbpush
  haveI := hΩ
  let g := tubeObservation N a₀ k P T
  let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
  let ln := fun ω : IΩ P T => chartLn N a₀ k σ P ω.1.1 ω.1.2
  let C := inheritedWindowProfile J H (β / 2 - γ) 0 t
  let E₁ := E + Real.log 16 + ε₁ * Real.log (1 / (8 * σ))
  have hlocal (b : IΩ P T) (hb : b ∈ R.image g) :
      C - I - E₁ ≤ mutualInformation (tableMeasure (qb b)) (lab pt) (lab ln) := by
    have src₁ := hsrc₁ b hb
    haveI := incΩ_nonempty src₁.cfg.1 src₁.cfg.2.2.2.2.1
      (fun y hy => (src₁.cfg.2.2.2.2.2 y hy).1)
    have hh := hfine (8 * σ) hδ hδΔ hδ1 v hscale₁ 0 0 (Q b) (m₁ b) (W b)
      (le_refl 0) (by norm_num) src₁ inferInstance t ht hδt (hprefix₁ b hb)
      H I E (hlower b hb) (qb b) (hqb b hb) (hqb1 b hb) pt ln (hqbpush b hb)
    dsimp only [C, E₁]
    linarith only [hh]
  obtain ⟨q, hq, hq1, hqdom, hsupport, _, hinfo⟩ :=
    assemble_fiber_information R hR g (lab pt) (lab ln) qb hA.le
      (by intro b hb; exact hqb b (by simpa only [mem_image] using hb))
      (by intro b hb; exact hqb1 b (by simpa only [mem_image] using hb))
      (by
        intro b hb ω
        have hh := hqbdom b (by simpa only [mem_image] using hb) ω
        convert hh using 1 <;> congr 2 <;> ext z <;> simp only [mem_filter, g])
      (by intro b hb; exact hlocal b (by simpa only [mem_image] using hb))
  have hdom := selected_incidence_domination src.cfg.1 src.cfg.2.2.2.2.1 R hR hA.le hθ hret q hqdom
  have hheadInfo := hhead ρ hρ hρΔ hρ1 n hscale₀ s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1
    (fun ω => (hdom ω).trans (mul_le_mul_of_nonneg_right hbudget (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le))
    a₀ ha₀ hρa₀ hprefix₀
  have hcount := original_tube_count_of_class (N := N) (a₀ := a₀) (k := k) (qL := qL)
    σ P T src.cfg.1 src.cfg.2.2.2.2.1 (fun x hx => (src.cfg.2.2.2.2.2 x hx).1)
    q hq hq1 (div_pos hA hθ) hdom
    (fun ω hpos => hclass ω (hsupport ω hpos)) hheadInfo hinfo
  dsimp only [C, E₁] at hcount
  linarith only [hcount]

end Submission.Obl.br3_ren_wang.WeightedChart
