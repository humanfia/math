import Submission.Obl.k4_profile_adapted_degree_reduction.HeavyRestorationReturn
import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailPacketData
import Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentStep

/-!
# The two open inputs of the incoherent step, as contracts (x1100, prototype)

`IncoherentStep` follows from A (x1055's `large_tail_coarse_original_preparation_with_packet_data`,
proved), the C lemmas of this branch (proved) and two contracts:

* `EnginePart` (B: x1055/x1057): on every heavy original source returned by A, a quadratic test
  restored on a retained part of the source (`RestorationOutput`), with loss
  `Cr ≤ N^{CB(q) · step · gain · L}` and coefficient format `N^{MB}` fixed before `α`.
* `GeometryPart` (G: x1099): a ceiling `lamG` for the pure-density tolerance and grid (chosen after
  the pb data); then, before A's census, one level-indexed world exception of cost `N^{-800α}`
  and, for every deep level, chart and class width, a `MarkGeometry` whose exception lies in it,
  whose classes contain the class-fitted chart incidences, and whose constants stay within the
  budget `N^{(1-d₁) ρ gain L/64}`.

The quantifiers follow the order of `IncoherentStep`: degrees after `q`; the step after `J`; the
slack `α` last; the eventual index before the path.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_physical_parent_potential_candidates (RestorationOutput)

noncomputable section
set_option autoImplicit false

/-- **B: the analytic engine on A's heavy sources.** Under the multilinear Kakeya hypothesis, the
engine fixes its constants after `q`, its format after the pb data and the path formats, a mesh
ceiling before the census, and restores every heavy source built at a mesh below that ceiling,
at the query depths A produces. -/
def EnginePart : Prop :=
  mk → ∀ q : ℕ, 3 ≤ q → ∃ CB cB : ℝ, 0 ≤ CB ∧ 0 < cB ∧
  ∀ (κ₁ S η ρ e step : ℝ), 0 < κ₁ → κ₁ ≤ 1 → 0 < S → 0 < η → 0 < e → e ≤ 1/8 →
    0 < step → step ≤ cB →
  ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ), Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ cB*e*κ₁^3 →
  ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
  ∀ (Mp Dp Mf Df : ℕ), ∃ MB : ℕ,
  ∀ α : ℝ, 0 < α → 2*α ≤ cB*(step*(gain*L)) → ∃ kB : ℕ, ∀ k, kB ≤ k →
  ∀ r T nw κ C lev par γ j c u Q R A F lst σ, σ ≤ 2*α →
    Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst →
  ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
  ∀ atl : AtlasData (W k) C,
    atl.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q (2*α) e
      C lev γ j R A F H →
    κ₁*L/8 ≤ Real.log ((2 : ℝ)^T atl.i)/Real.log (N k) →
    (∀ b, (atl.F₂ b).Nonempty →
      δ (N k) (r atl.i+(e/2)*(Real.log ((2 : ℝ)^T atl.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*(2*α))*atl.higherMass T j b) →
  ∃ meshCeiling : ℝ, 0 < meshCeiling ∧
  ∀ (bad : Fin (W k) → Set Ev) (mesh width thr dens capRatio queryDepth : ℝ),
    0 < mesh → mesh ≤ meshCeiling →
    gain*L ≤ queryDepth-r atl.i → queryDepth-r atl.i ≤ 100*gain*L/κ₁^2 → queryDepth ≤ L →
    δ (N k) queryDepth ≤ width → width ≤ 2*δ (N k) queryDepth →
    atl.HeavyOriginalSource (N k) (2*α) e (step*(gain*L)) q r T j γ R H (B k) (ν k) (E k)
      (δ (N k) L) mesh width thr dens capRatio bad →
  ∃ (a : Fin atl.C₂) (code : ℤ) (Source : Set Ev) (LinesH : Set Ln) (Cr Mcoef : ℝ),
    MeasurableSet Source ∧ Source ⊆ atl.F₂ a ∩ H (γ (atl.Χ a)) ∧
    ENNReal.ofReal (thr*(dens*(((2 : ℝ)^T atl.i)⁻¹*|Matrix.det (atl.Q₂ a)|))) ≤
      originalLaw (ν k) (E k) (γ (atl.Χ a)) Source ∧
    (∀ z ∈ Source, z ∉ bad (γ (atl.Χ a))) ∧
    (∀ z ∈ Source, |eval (xp z.1 z.2) (R (atl.Χ a)) -
      eval (fun i : Fin 3 => xp z.1 z.2 i.castSucc) (atl.P₂ a) - (code : ℝ)*width| ≤
        atl.originalFitError (N k) r T (2*α) e + width) ∧
    0 < Cr ∧ Cr ≤ (N k)^(CB*(step*(gain*L))) ∧ Mcoef ≤ (N k)^MB ∧
    RestorationOutput ((ν k (γ (atl.Χ a))).prod volume) Mcoef Cr (B k (γ (atl.Χ a))) width 1
      (T atl.i) (j (atl.Χ a)) LinesH Source

/-- **G: the original core geometry, prepared before the census.** -/
def GeometryPart : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ d₁ κ₁ S η ρ e : ℝ, 0 ≤ d₁ → d₁ < 1 → 0 < κ₁ → κ₁ ≤ 1 → 0 < S →
    0 < η → 0 < ρ → d₁+ρ < 1 → 0 < e → e ≤ 1/8 →
  ∃ DcG : ℕ, ∀ D : ℕ, DcG ≤ D → ∀ J : ℕ, 1 ≤ J → Α D J →
  ∀ step : ℝ, 0 < step → step ≤ 1 → ∃ e0G : ℝ, 0 < e0G ∧
  ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ), Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0G →
  ∀ N K L dd W ω ν E P B f g G, pb N K L dd S η W ω ν E P B f g G →
    (∀ r : ℝ, 0 ≤ r → r ≤ L → |f r-f 0-d₁*r| ≤ δ₀*L) →
  ∀ (Mp Dp Mf Df : ℕ), ∃ lamG : ℝ, 0 < lamG ∧
  ∀ (τ loss : ℝ), 0 < τ → τ ≤ lamG → 0 < loss → loss ≤ lamG →
  ∃ αG : ℝ, 0 < αG ∧ ∀ α : ℝ, 0 < α → α ≤ αG → ∃ kG : ℕ, ∀ k, kG ≤ k →
  ∀ r T nw κ C lev par γ j c u Q R A F lst σ, σ ≤ 2*α →
    Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst →
  ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    (∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b}) →
  ∀ atl : AtlasData (W k) C,
    atl.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q (2*α) e
      C lev γ j R A F H →
  ∃ extraG : Fin m → Fin (W k) → Set Ev, (∀ i w, MeasurableSet (extraG i w)) ∧
    (∀ i, (∑ w, ENNReal.ofReal (ω k w)*originalLaw (ν k) (E k) w (extraG i w)) ≤
      ENNReal.ofReal ((N k)^(-800*α))) ∧
  ∀ iFine : Fin m, atl.i < iFine →
    4*gain/κ₁ ≤ s iFine-s atl.i → s iFine-s atl.i ≤ 5*gain/κ₁ →
    (2 : ℝ)^T atl.i*(N k)^(atl.β*L+|nw atl.i|+4*(2*α)) ≤ (2 : ℝ)^T iFine →
    r iFine ≤ L →
  ∀ (a : Fin atl.C₂), 0 < ω k (γ (atl.Χ a)) →
  ∀ (ag width Ufit : ℝ), gain ≤ ag → ag ≤ 1/8 → r iFine+2*ag*L ≤ L →
    δ (N k) (r iFine+ag*L) ≤ width → width ≤ 2*δ (N k) (r iFine+ag*L) →
    0 ≤ Ufit → Ufit ≤ 2+2*(N k)^(2*α) →
    atl.originalFitError (N k) r T (2*α) e+width ≤ Ufit*δ (N k) (r iFine+ag*L) →
  ∀ (hp1 : ∀ b : Fin C, (Q b).det ≠ 0) (hκ : 0 < κ),
  ∃ (θ : ℝ) (MG : MarkGeometry (d := OriginalDataBridge.problem N K L dd W ω ν E P B f g G)
      (k := k) (OriginalPathBridge.path r T nw κ lev j par γ c u Q R A F lst) hp1 hκ
      (γ (atl.Χ a)) iFine loss τ (ρ*gain*L) θ),
    MG.extraG ⊆ extraG iFine (γ (atl.Χ a)) ∧
    (∀ (code : ℤ) (z : Ev), z ∈ atl.F₂ a →
      |eval (xp z.1 z.2) (R (atl.Χ a)) -
        eval (fun i : Fin 3 => xp z.1 z.2 i.castSucc) (atl.P₂ a) - (code : ℝ)*width| ≤
          atl.originalFitError (N k) r T (2*α) e + width → MG.classPt code z) ∧
    (N k)^(-((1-d₁)*(ρ*gain*L)/64)) ≤ θ ∧
    (@Fintype.card MG.I MG.fintypeI : ℝ) ≤ (N k)^((1-d₁)*(ρ*gain*L)/64) ∧
    PolynomialCoreBand.polynomialSlabConstant MG.Dsignal κ MG.Uhidden MG.E₀
      (MG.A*(N k)^MG.base) MG.mhidden ≤ (N k)^((1-d₁)*(ρ*gain*L)/64)

end

end Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly
