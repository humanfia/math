import Submission.Obl.k4_profile_adapted_degree_reduction.VelocityPolynomial

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4CubicTests Submission.Lib.K4PotentialStripAtlas

noncomputable section

def velocityNormConstant (q : ℕ) : ℝ :=
  Classical.choose (exists_normalized_velocity_polynomial q)

theorem velocityNormConstant_one_le (q : ℕ) : 1 ≤ velocityNormConstant q :=
  (Classical.choose_spec (exists_normalized_velocity_polynomial q)).1

theorem higherPart_smul (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    PlaneTailTransport.higherPart (c • P) = c • PlaneTailTransport.higherPart P := by
  ext m
  simp only [PlaneTailTransport.higherPart_coeff,coeff_smul,smul_eq_mul]
  split_ifs <;> simp

theorem coeffL1_smul_eq (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (c • P) = |c| * coeffL1 P := by
  by_cases hc : c = 0
  · simp [hc,coeffL1_zero]
  apply le_antisymm (coeffL1_smul c P)
  have hh := coeffL1_smul c⁻¹ (c • P)
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul,abs_inv,inv_mul_eq_div] at hh
  have h := (le_div_iff₀ (abs_pos.mpr hc)).mp hh
  simpa only [mul_comm] using h

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

theorem AtlasData.normalized_higherMass (hN : 0 < Nk) (a : Fin d.C₂) :
    let delta := δ Nk (r d.i)
    let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential (d.frameOf T j a) (d.P₂ a)
    coeffL1 (PlaneTailTransport.higherPart Pn) = d.higherMass T j a/delta := by
  intro delta Pn
  have hd0 : 0 < delta := by dsimp [delta,δ]; positivity
  dsimp only [Pn]
  rw [higherPart_smul,coeffL1_smul_eq,abs_of_pos (inv_pos.mpr hd0)]
  dsimp only [AtlasData.higherMass]
  ring

set_option maxHeartbeats 800000 in
/-- One actual normalized nonquadratic chart supplies a single velocity
polynomial, valid on EVERY counted chart event. All orders are tested on
actual old-parent lines; no top-degree lower bound is assumed. -/
theorem AtlasData.Valid.native_velocity_polynomial
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (gapScale : ℝ)
    (hgapScale : 1 ≤ gapScale) (hMass : 0 < d.higherMass T j a) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ q ∧ ∃ Pk : MvPolynomial (Fin 3) ℝ,
      Pk.totalDegree ≤ q ∧ (∀ m, |Pk.coeff m| ≤ velocityNormConstant q) ∧
      (∃ omega : Fin 3 → ℝ, omega 0 = 1 ∧ |omega 1| ≤ 1 ∧ |omega 2| ≤ 1 ∧
        1 ≤ |eval omega Pk|) ∧
      ∀ p ∈ d.F₂ a,
        |eval (fun i => d.nativeDirection T j a p i) Pk| ≤
          velocityNormConstant q*((q : ℝ)+1)^3*
            (gapScale^q*(pureJetConstant q hq k*d.originalFitError Nk r T α e)/d.higherMass T j a+
              (1+2*Nk^α)^q*(1+4*Nk^α)^q/gapScale) := by
  let Fr := d.frameOf T j a
  let delta := δ Nk (r d.i)
  let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hd0 : 0 < delta := by dsimp [delta,δ]; positivity
  have hPn : Pn.totalDegree ≤ q :=
    (totalDegree_smul_le _ _).trans ((NormalizedPotentialTests.normPotential_degree _ _).trans
      (hd.2.2.2.2.2.2.2.2.1 a).2.2.2.2.2.2.1)
  have hMassEq : coeffL1 (PlaneTailTransport.higherPart Pn) = d.higherMass T j a/delta :=
    d.normalized_higherMass hN0 a
  obtain ⟨k,hk3,hkq,Pk,hPkDeg,hPkCoeff,hPkLarge,hPk⟩ :=
    (Classical.choose_spec (exists_normalized_velocity_polynomial q)).2 Pn hPn
      gapScale hgapScale (by rw [hMassEq]; positivity)
  refine ⟨k,hk3,hkq,Pk,hPkDeg,hPkCoeff,hPkLarge,?_⟩
  intro p hp
  have hgeom := hd.native_event_bounds hN (fun w => (hB w).le) hα hj a p hp
  have hinc := (hd.2.2.2.2.2.2.2.2.1 a).2.1.2.2.2.2.2.2.2.2.2.2.1 p hp
  let dir := TrajectoryPlaneTemplates.nativeDirection Fr p.1
  let base := TrajectoryPlaneTemplates.nativeBase Fr p.1 (d.nativeTime T j a p)
  have hDir : ∀ i, |dir i| ≤ 1+4*Nk^α := by
    intro i
    fin_cases i
    · change |(1 : ℝ)| ≤ _
      rw [abs_one]
      linarith [Real.rpow_nonneg hN0.le α]
    · exact hgeom.2.1.trans (by linarith [Real.rpow_nonneg hN0.le α])
    · exact hgeom.2.2.1.trans (by linarith [Real.rpow_nonneg hN0.le α])
  have hE : 0 ≤ pureJetConstant q hq k*d.originalFitError Nk r T α e/delta := by
    have hjet0 := pureJetConstant_pos q hq k
    dsimp [AtlasData.originalFitError,δ,delta]
    positivity
  have hFormal := hd.native_formal_jet hq hN k hk3 a p.1 hinc.2.1 _ hgeom.1
  have hJet := (abs_eval_jet_le_formal Pn base dir k).trans hFormal
  have hh := hPk base dir (2*Nk^α) (1+4*Nk^α)
    (pureJetConstant q hq k*d.originalFitError Nk r T α e/delta)
    (by positivity) (by linarith [Real.rpow_nonneg hN0.le α]) hE hgeom.2.2.2 hDir hJet
  rw [hMassEq] at hh
  have heq : gapScale^q*(pureJetConstant q hq k*d.originalFitError Nk r T α e/delta)/
      (d.higherMass T j a/delta) =
      gapScale^q*(pureJetConstant q hq k*d.originalFitError Nk r T α e)/d.higherMass T j a := by
    field_simp [hd0.ne',hMass.ne']
  rw [heq] at hh
  exact hh

end
end Submission.Obl.k4_profile_adapted_degree_reduction
