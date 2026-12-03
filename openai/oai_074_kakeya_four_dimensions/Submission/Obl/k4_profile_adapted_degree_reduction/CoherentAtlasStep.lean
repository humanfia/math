import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasUpgradeBridge
import Submission.Obl.k4_profile_adapted_degree_reduction.CoherentSource

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialAtlasUpgrade
open Submission.Lib.K4PotentialStripAtlas
open scoped RealInnerProductSpace

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- The accepted coherent-strip upgrade gives a literal frozen atlas at any
advertised larger beta. It preserves the original parent and physical
potential, the original level, and the whole original own-intercept fit. -/
theorem AtlasData.Valid.upgrade_of_coherent_source
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hL : 0 < L) (hB : ∀ w, 0 ≤ B w)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hκ : κ ≤ Nk^α) (hκ4 : 4 ≤ Nk^α)
    {β radius : ℝ} (hβ : d.β ≤ β) (hβgain : β ≤ gain)
    (hH : ∀ w, MeasurableSet (H w))
    (hsource : d.CoherentSource Nk (4*α) κ radius T j γ H ω ν)
    (hradius : radius ≤ Nk^(-(β-d.β)*L)/(2*Nk^α)) :
    ∃ d' : AtlasData W C, d'.i = d.i ∧ d'.β = β ∧
      d'.Valid Nk L W ω ν E B m s r T nw gain κ
        (CoherentStripAtlas.outputExponent Mf (⌈gain*L⌉₊+2)) (max Df 1) q (4*α) e
          C lev γ j R A F H ∧
      ∃ old : Fin d'.C₂ → Fin d.C₂,
        (∀ i, d'.Χ i = d.Χ (old i)) ∧ (∀ i, d'.P₂ i = d.P₂ (old i)) ∧
        (∀ i, d'.A₂ i ⊆ d.A₂ (old i)) ∧ (∀ i, d'.F₂ i ⊆ d.F₂ (old i)) := by
  let p := UpgradeBridge.path r T nw κ lev j par γ c u Q R A F lst
  have hp : p.Geometry Nk Mp Dp B E := UpgradeBridge.geometry hpath
  let a := UpgradeBridge.atlas p rfl d
  have ha : a.Valid Nk L ω ν E B m s gain Mf Df q α e H :=
    UpgradeBridge.valid_to_library hd
  obtain ⟨V,normal,offset,hVm,hVF,hnorm,hstrip,hmass⟩ := hsource
  have hs : ∀ b x, x ∈ V b →
      Narrowing.packetVelocity (((2 : ℝ)^T d.i)⁻¹) (d.Q₂ b) (d.u₂ b) x.1 ∈
        Submission.Lib.K4VelocityStrips.affineStrip (normal b) (offset b)
          (Nk^(-(β-d.β)*L)/(2*Nk^α)) := by
    intro b x hx
    change |inner ℝ (Narrowing.packetVelocity (((2 : ℝ)^T d.i)⁻¹)
      (d.Q₂ b) (d.u₂ b) x.1) (normal b)-offset b| ≤ _
    have hh := (hstrip b x hx).trans hradius
    simpa only [CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity, AtlasData.frameOf] using hh
  obtain ⟨a',hi,hgain,hvalid,old,hold,hpot,hA,hF⟩ :=
    CoherentAtlasUpgrade.upgrade_of_coherent_source hp ha hN hL hB hα hα1 hκ hκ4
      β hβ hβgain normal offset hnorm hH V hVF hs hmass
  refine ⟨UpgradeBridge.fromAtlas a',hi,hgain,UpgradeBridge.valid_from_library hvalid,
    old,hold,hpot,hA,hF⟩

/-- Refinement uses a slightly enlarged input slack to absorb the finite
menu mass price. The next atlas has exactly32 times the old slack. -/
theorem AtlasData.Valid.small_step_upgrade
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hL : 0 < L) (hB : ∀ w, 0 ≤ B w)
    (hα : 0 ≤ α) (hα1 : 8*α ≤ 1) (hκ : κ ≤ Nk^α) (hκ4 : 4 ≤ Nk^(8*α))
    {β radius : ℝ} (hβ : d.β ≤ β) (hβgain : β ≤ gain)
    (hH : ∀ w, MeasurableSet (H w))
    (hsource : d.CoherentSource Nk (32*α) κ radius T j γ H ω ν)
    (hradius : radius ≤ Nk^(-(β-d.β)*L)/(2*Nk^(8*α))) :
    ∃ d' : AtlasData W C, d'.i = d.i ∧ d'.β = β ∧
      d'.Valid Nk L W ω ν E B m s r T nw gain κ
        (CoherentStripAtlas.outputExponent Mf (⌈gain*L⌉₊+2)) (max Df 1) q (32*α) e
          C lev γ j R A F H ∧
      ∃ old : Fin d'.C₂ → Fin d.C₂,
        (∀ i, d'.Χ i = d.Χ (old i)) ∧ (∀ i, d'.P₂ i = d.P₂ (old i)) ∧
        (∀ i, d'.A₂ i ⊆ d.A₂ (old i)) ∧ (∀ i, d'.F₂ i ⊆ d.F₂ (old i)) := by
  have hN1 : 1 ≤ Nk := by linarith
  have ha : α ≤ 8*α := by linarith
  have hd' := hd.mono_slack hN1 (by linarith [hpath.1]) hB ha
  have hκ' := hκ.trans (Real.rpow_le_rpow_of_exponent_le hN1 ha)
  have heq : 4*(8*α) = 32*α := by ring
  simpa only [heq] using hd'.upgrade_of_coherent_source hpath hN hL hB
    (by linarith : 0 ≤ 8*α) hα1 hκ' hκ4 hβ hβgain hH
    (by simpa only [heq] using hsource) hradius

end
end Submission.Obl.k4_profile_adapted_degree_reduction
