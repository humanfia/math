import Submission.Obl.k4_profile_adapted_degree_reduction.NativeStateGeometry

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
open Submission.Lib.K4PotentialStripAtlas.NarrowStateCertificates

noncomputable section

def narrowCertificateConstant (q : ℕ) (hq : 2 ≤ q) : ℝ :=
  Classical.choose (two_gauge_finite_palette_covers_state.{0} q hq)

theorem narrowCertificateConstant_pos (q : ℕ) (hq : 2 ≤ q) :
    0 < narrowCertificateConstant q hq :=
  (Classical.choose_spec (two_gauge_finite_palette_covers_state.{0} q hq)).1

def AtlasData.nativePotential {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) (i : Fin 2) : MvPolynomial (Fin 3) ℝ :=
  NormalizedPotentialTests.normPotential (gaugeFrame (d.frameOf T j b) i) (d.P₂ b)

def AtlasData.higherMass {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) : ℝ :=
  coeffL1 (PlaneTailTransport.higherPart
    (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b)))

theorem AtlasData.higherMass_gauge {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) (i : Fin 2) :
    coeffL1 (PlaneTailTransport.higherPart (d.nativePotential T j b i)) =
      d.higherMass T j b := by
  unfold AtlasData.nativePotential gaugeFrame
  split_ifs
  · rfl
  · exact higher_mass_swapFrame _ _

def AtlasData.originalFitError {W C : ℕ} (d : AtlasData W C) (Nk : ℝ)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (α e : ℝ) : ℝ :=
  Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))

/-- The certificate error uses only the nonquadratic potential mass. -/
def AtlasData.narrowError {W C : ℕ} (d : AtlasData W C) (q : ℕ) (hq : 2 ≤ q)
    (Nk α e : ℝ) (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (Krow baseMesh stripWidth : ℝ) (n : ℕ) (b : Fin d.C₂) : ℝ :=
  narrowCertificateConstant q hq * Krow ^ (3 * q) *
    (d.originalFitError Nk r T α e +
      2 * d.higherMass T j b * (1 + 4 * Nk^α)^q *
        (baseMesh + 4 * stripWidth + 4 * Nk^α * (n : ℝ)⁻¹))

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 800000 in
/-- An actual heavy narrow state, with ball caps from the original angular
law, supplies a finite whole-trajectory template certificate for every point.
The own fits and both gauges' base/velocity geometry are derived from Δ. -/
theorem AtlasData.Valid.narrow_state_certificate
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 ≤ B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (b : Fin d.C₂)
    (V : Set Ev) (hV : V ⊆ d.F₂ b)
    {baseMesh stripWidth sep Krow Kround : ℝ} {n : ℕ}
    (hmesh : 0 < baseMesh) (hstrip : 0 ≤ stripWidth) (hn : 0 < n)
    (hKrow : 1 ≤ Krow) (hKround : 1 ≤ Kround) (hrow : 4 * Nk^α ≤ Krow)
    (hsmall : 2 * (baseMesh + 4 * stripWidth + 4 * Nk^α * (n : ℝ)⁻¹) ≤ 1)
    (hsep : Krow⁻¹ ≤ sep)
    (hstate : ∀ p ∈ V, ∀ p' ∈ V,
      d.nativeCell T j γ B (δ Nk L) baseMesh b p =
        d.nativeCell T j γ B (δ Nk L) baseMesh b p')
    (cap : ENNReal)
    (hball : ∀ i : Fin 2, ∀ center : P2,
      originalLaw ν E (γ (d.Χ b))
        (V ∩ {p | dist (CoarsePlaneAssignments.nativeVelocity
          (gaugeFrame (d.frameOf T j b) i) p.1) center ≤ 2 * stripWidth + 2 * sep}) ≤ cap)
    (hmass : ((q + 1 : ℕ) : ENNReal) * cap < originalLaw ν E (γ (d.Χ b)) V)
    (normal : P2) (offset : ℝ) (hnormal : ‖normal‖ = 1)
    (hvelstrip : ∀ p ∈ V, CoarsePlaneAssignments.nativeVelocity (d.frameOf T j b) p.1 ∈
      Submission.Lib.K4VelocityStrips.affineStrip normal offset stripWidth) :
    ∃ i : Fin 2, ∀ p ∈ V, ∃ c ∈ FiniteSlopePalette.codeRange Kround (2 * Nk^α),
      p.1 ∈ CoarsePlaneAssignments.assignment (gaugeFrame (d.frameOf T j b) i)
        (d.nativePotential T j b i) q (FiniteSlopePalette.slope n)
        (d.narrowError q hq Nk α e r T j Krow baseMesh stripWidth n b) Kround c := by
  let Pn := d.nativePotential T j b
  let Qn := fun i => PlaneTailTransport.lowQuadraticPart (Pn i)
  let Gn := fun i => PlaneTailTransport.higherPart (Pn i)
  have hb := hd.2.2.2.2.2.2.2.2.1 b
  have hP : (d.P₂ b).totalDegree ≤ q := hb.2.2.2.2.2.2.1
  have hPn (i : Fin 2) : (Pn i).totalDegree ≤ q :=
    (NormalizedPotentialTests.normPotential_degree _ _).trans hP
  have hQn (i : Fin 2) : (Qn i).totalDegree ≤ 2 :=
    PlaneTailTransport.lowQuadraticPart_degree _
  have hGn (i : Fin 2) : (Gn i).totalDegree ≤ q :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hPn i) ((hQn i).trans hq))
  have hdecomp (i : Fin 2) : Pn i = Qn i + Gn i := by
    dsimp [Qn, Gn, PlaneTailTransport.higherPart]
    ring
  have hgeom := hd.native_state_geometry hN hB hα hj b hmesh V hV hstate
  have hE : 0 ≤ d.originalFitError Nk r T α e :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (zpow_nonneg (by norm_num) _)
  have hfit (p : Ev) (hp : p ∈ V) (t : ℝ)
      (ht : t ∈ Icc (d.frameOf T j b).t₀ ((d.frameOf T j b).t₀ + (d.frameOf T j b).q)) :
      |eval (xp p.1 t) (R (d.Χ b)) -
        eval (fun a : Fin 3 => xp p.1 t a.castSucc) (d.P₂ b) -
          (eval (xp p.1 (d.frameOf T j b).t₀) (R (d.Χ b)) -
            eval (fun a : Fin 3 => xp p.1 (d.frameOf T j b).t₀ a.castSucc) (d.P₂ b))| ≤
        d.originalFitError Nk r T α e := by
    have hline : p.1 ∈ d.A₂ b :=
      (hb.2.1.2.2.2.2.2.2.2.2.2.2.1 p (hV hp)).2.1
    have hend : (d.frameOf T j b).t₀ + (d.frameOf T j b).q =
        ((j (d.Χ b) : ℝ) + 1) / (2 : ℝ)^T d.i := by
      dsimp only [AtlasData.frameOf]
      ring
    rw [hend] at ht
    exact hb.2.2.2.2.2.2.2.2 p.1 hline t ht
  have hc := (Classical.choose_spec (two_gauge_finite_palette_covers_state.{0} q hq)).2 (Ω := Ev)
  have hcert := hc (originalLaw ν E (γ (d.Χ b))) V (d.frameOf T j b)
    (by dsimp [AtlasData.frameOf]; positivity) (isUnit_iff_ne_zero.mpr hb.2.1.1)
    (R (d.Χ b)) (d.P₂ b) Qn Gn hb.2.1.2.2.2.2.1 hP hdecomp
    (fun i => ⟨hQn i, hGn i⟩) Prod.fst (d.nativeTime T j b)
    (fun p => eval (xp p.1 (d.frameOf T j b).t₀) (R (d.Χ b)) -
      eval (fun a : Fin 3 => xp p.1 (d.frameOf T j b).t₀ a.castSucc) (d.P₂ b))
    n hn Krow Kround (2 * Nk^α) baseMesh stripWidth sep
    (d.originalFitError Nk r T α e) (fun _ => d.higherMass T j b) cap
    hKrow hKround (by have hh := Real.one_le_rpow hN hα; linarith) (by nlinarith)
    (fun i => ⟨coeffL1_nonneg _, by rw [show Gn i = PlaneTailTransport.higherPart
      (d.nativePotential T j b i) from rfl, d.higherMass_gauge]⟩)
    hmesh.le hstrip (by nlinarith [hsmall]) hE hsep hgeom.1 hgeom.2.1 hgeom.2.2.1
    hgeom.2.2.2 hball hmass hfit normal offset hnormal hvelstrip
  simpa only [AtlasData.narrowError, narrowCertificateConstant, AtlasData.nativePotential,
    show 2 * (2 * Nk^α) = 4 * Nk^α by ring] using hcert

end
end Submission.Obl.k4_profile_adapted_degree_reduction
