-- Adapted from this LOT tree, o209/x0826, commit 74a56657b5b1306f291befe5ae606dfb3b5df86c.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/OrdinaryChain.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Supercritical.FiniteWindowFamily
import Submission.Obl.br3_ren_wang.Supercritical.EntropyRestriction

/-!
Ordinary window bounds add on the actual original incidence space,
including after a small loss of original edge mass. No regularity of
the retained rows is assumed. A chart bound can be inserted in the
same chain by `retained_prefix_chain_ge`.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

section Incidence

variable {N : ℕ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
  [Nonempty (IΩ P T)]

local instance ordinaryChainPairMSC : MeasurableSingletonClass (IΩ P T × IΩ P T) :=
  Prod.instMeasurableSingletonClass

/-- The actual window line observation is a function of the original
line and the parent point cell, under any probability law. -/
theorem window_information_le_original (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ]
    (a b : ℕ) :
    information μ (gLab N a b P T) (cLab N b P T) (cLab N a P T) ≤
      information μ (lineLab P T) (cLab N b P T) (cLab N a P T) := by
  exact information_comp_le μ Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete
    (fun p => Function.invFun (fun ω : IΩ P T =>
      (blockGrid N a ω.1.1, wline N a b ω.1.1 ω.1.2))
      (blockGrid N a p.2.1.1, wline N a b p.2.1.1 p.1.1.2))
    (gLab_eq a b)

/-- Lower bounds on arbitrary original point-prefix windows, including
a window containing an actual tube chart, add on one retained law. -/
theorem retained_prefix_chain_ge (hP : P.Nonempty) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m) (q : IΩ P T → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m)
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (W : ℕ → ℝ)
    (hW : ∀ i < J, W i ≤ information (tableMeasure q) (lineLab P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) :
    Real.log (m : ℝ) - Real.log K + ∑ i ∈ range J, W i ≤
      Real.log ((P.biUnion T).card : ℝ) := by
  exact retained_log_union_ge hP hm hT q hq hq1 hK hdom
    (fun i => cLab N (lev i) P T) J (fun i => cLab N (lev i) P T)
    (fun i hi => cLab_nested (hmono i hi))
    (cLab N (lev J) P T) (cLab_of_point _) W hW

/-- Original ordinary-window information survives a small edge-mass
loss and adds along the canonical point-prefix chain. -/
theorem Source.retained_ordinary_chain_ge {ρ η s d : ℝ} {n : ℕ}
    (hsrc : Source ρ η s d N n P m T) (hρ : 0 < ρ)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hdom : ∀ ω, (1 - δ) * q ω ≤ unif P m)
    (J : ℕ) (lev : ℕ → ℕ) (hmono : ∀ i < J, lev i ≤ lev (i + 1))
    (W : ℕ → ℝ)
    (hW : ∀ i < J, W i ≤ information (incLaw P T m)
      (gLab N (lev i) (lev (i + 1)) P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T)) :
    Real.log (m : ℝ) - Real.log (1 / (1 - δ)) + ∑ i ∈ range J, W i -
        (J : ℝ) * (4 * δ * (d + s + 2 * η) * Real.log (1 / ρ) + 2 * Real.log 2) ≤
      Real.log ((P.biUnion T).card : ℝ) := by
  have hp : 0 < 1 - δ := by linarith
  have hdom' : ∀ ω, q ω ≤ (1 / (1 - δ)) * unif P m := by
    intro ω
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hdom ω)
  have := tableMeasure_probability q hq hq1
  let E := 4 * δ * (d + s + 2 * η) * Real.log (1 / ρ) + 2 * Real.log 2
  have hret : ∀ i < J, W i - E ≤ information (tableMeasure q) (lineLab P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T) := by
    intro i hi
    have he := hsrc.retained_information_ge hρ q hq hq1 hδ hδ1 hdom
      (gLab N (lev i) (lev (i + 1)) P T)
      (cLab N (lev (i + 1)) P T) (cLab N (lev i) P T) (hW i hi)
    have hd := window_information_le_original (N := N) (P := P) (T := T)
      (tableMeasure q) (lev i) (lev (i + 1))
    dsimp only [E]
    linarith only [he, hd]
  have hc := retained_prefix_chain_ge hsrc.cfg.1 hsrc.cfg.2.2.2.2.1
    (fun x hx => (hsrc.cfg.2.2.2.2.2 x hx).1) q hq hq1
    (one_div_pos.mpr hp) hdom' J lev hmono (fun i => W i - E) hret
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, E] at hc
  linarith only [hc]

end Incidence

/-- One common pre-block-size tolerance supplies the actual full
ordinary-window chain for any selection from a finite dimension grid.
The retained law and the chain may be chosen after seeing the source. -/
theorem uniform_finite_retained_chains
    (K : ℕ) (σ v r : ℕ → ℝ)
    (hσ : ∀ i < K, 0 ≤ σ i) (hσ1 : ∀ i < K, σ i ≤ 1)
    (hv : ∀ i < K, 0 ≤ v i) (hv2 : ∀ i < K, v i ≤ 2)
    (hr : ∀ i < K, 0 ≤ r i) (hr2 : ∀ i < K, r i ≤ 2)
    (hR : ∀ i < K, RFrozen (σ i) (v i) (r i))
    {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 ≤ s → s ≤ 1 → Source ρ η s d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
        (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → (∀ ω, (1 - δ) * q ω ≤ unif P m) →
      ∀ (J : ℕ) (lev χ : ℕ → ℕ),
        (∀ i < J, χ i < K) → (∀ i < J, lev i ≤ lev (i + 1)) →
        (∀ i < J, lev (i + 1) ≤ n) →
        (∀ i < J, ρ ≤ mesh N (lev (i + 1))) →
        (∀ i < J, wmesh N (lev i) (lev (i + 1)) ≤ ρ ^ ℓ) →
        (∀ i < J, ∀ j : ℕ, lev i ≤ j → j ≤ lev (i + 1) →
          v (χ i) * ((j : ℝ) - lev i) ≤
            gridLogProfile N P j - gridLogProfile N P (lev i)) →
        (∀ i < J, ∀ x ∈ P, ∀ j ≤ lev (i + 1) - lev i,
          (((T x).image (blockGrid N 0)).card : ℝ) ≤
            ρ ^ (-η) * (mesh N j) ^ (σ (χ i)) * ((T x).image (blockGrid N j)).card) →
        Real.log (m : ℝ) - Real.log (1 / (1 - δ)) +
            (∑ i ∈ range J, (r (χ i) - ε) *
              Real.log (1 / wmesh N (lev i) (lev (i + 1)))) -
            (J : ℝ) * (1 + 4 * δ * (d + s + 2 * η) * Real.log (1 / ρ) +
              2 * Real.log 2) ≤ Real.log ((P.biUnion T).card : ℝ) := by
  obtain ⟨η, hη, hfamily⟩ :=
    uniform_finite_window_rates K σ v r hσ hσ1 hv hv2 hr hr2 hR hℓ hε
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨D, hD, hw⟩ := hfamily N hN
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale s d P m T hs hs1 hsrc hΩ q hq hq1 δ hδ hδ1
    hdom J lev χ hχ hmono hlev hmesh hlong hlower hprefix
  let _ := hΩ
  have hW (i : ℕ) (hi : i < J) := hw (χ i) (hχ i hi)
    ρ hρ hρD hρ1 n (lev i) (lev (i + 1)) (hmono i hi) (hlev i hi)
    hscale (hmesh i hi) (hlong i hi) s d P m T hs hs1 hsrc.regular (hlower i hi) (hprefix i hi) hΩ
  have hc := hsrc.retained_ordinary_chain_ge hρ q hq hq1 hδ hδ1 hdom J lev hmono
    (fun i => (r (χ i) - ε) * Real.log (1 / wmesh N (lev i) (lev (i + 1))) - 1)
    (fun i hi => hW i hi)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  convert hc using 1; ring

end Submission.Obl.br3_ren_wang.Supercritical
