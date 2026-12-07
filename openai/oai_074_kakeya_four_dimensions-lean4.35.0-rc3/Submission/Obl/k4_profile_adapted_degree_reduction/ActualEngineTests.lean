import Submission.Obl.k4_profile_adapted_degree_reduction.EngineInput
import Submission.Obl.k4_profile_adapted_degree_reduction.FineCenterWindow
import Submission.Obl.k4_profile_adapted_degree_reduction.ActualEngineFormat

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section

def engineLinePoint (Fr : Frame) (delta B K : ℝ) (l : Ln) (τ : ℝ) : Fin 4 → ℝ :=
  Fin.snoc (fun i => nb_lineBase Fr K l i+τ*nb_lineDir Fr K l i)
    (nb_lineX₀ Fr delta B l+τ*nb_lineX₁ Fr delta B l)

/-- The two global tests on an actual source, retaining a separate regular
time for every source incidence. -/
def SourceTestPair (Fr : Frame) (delta B K Ceng Aeng Kc root ratio : ℝ)
    (Source : Set Ev) (time : Ev → ℝ) : Prop :=
  ∃ T₁ T₂ : Po, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
    (∀ d, |T₁.coeff d| ≤ Ceng*(Aeng*Kc)^Ceng) ∧
    (∀ d, |T₂.coeff d| ≤ Ceng*(Aeng*Kc)^Ceng) ∧
    ∀ p ∈ Source, ∃ Test ∈ ({T₁,T₂} : Set Po),
      (∀ τ ∈ Icc (0 : ℝ) 1,
        |eval (engineLinePoint Fr delta B K p.1 τ) Test| ≤ Ceng*Aeng^Ceng*(root+9*ratio) ∧
        |eval (engineLinePoint Fr delta B K p.1 τ) (pderiv (Fin.last 3) Test)| ≤ Ceng*Aeng^Ceng ∧
        |eval (engineLinePoint Fr delta B K p.1 τ)
          (pderiv (Fin.last 3) (pderiv (Fin.last 3) Test))| ≤ Ceng*Aeng^Ceng) ∧
      (2*Aeng)⁻¹ ≤ |eval (engineLinePoint Fr delta B K p.1 (time p))
        (pderiv (Fin.last 3) Test)|

end
end ConicEngine

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open ConicEngine

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1600000 in
/-- The actual discovery bundle and one fine-centre contact restore the
entire coarse source. All line data and all regular times come from the
original atlas; the fine source is used only for discovery. -/
theorem AtlasData.Valid.actual_source_test_pair
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 3 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i)
    (a : Fin d.C₂) (Source : Set Ev) (Lines : Set Ln)
    (hSource : Source ⊆ d.F₂ a) (hLines : Lines ⊆ d.A₂ a)
    (hSourceLines : Source ⊆ Prod.fst ⁻¹' Lines)
    (width coarse fine Aeng eta Kc : ℝ)
    (hCoarse : ∀ l ∈ Lines, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
        (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |eval (graphPoint l t) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint l t i.castSucc) (d.P₂ a)-coarse| ≤
          d.originalFitError Nk r T α e+width)
    (hContact : ∃ p ∈ Source, |eval (graphPoint p.1 p.2) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-fine| ≤
        5*d.originalFitError Nk r T α e)
    (hNorm : 1+4*Nk^α ≤ Aeng)
    (hFit : d.originalFitError Nk r T α e/δ Nk (r d.i) ≤ eta)
    (hRatio : eta ≤ width/δ Nk (r d.i))
    (hwidth : 0 ≤ width)
    (hKc : 1 ≤ Kc)
    (hHeight : (B (γ (d.Χ a))/δ Nk (r d.i))*(2*Nk^Mf) ≤ Kc)
    (input : BoxEngineInput q
      (HiddenNative.quadA (HiddenNative.test (d.frameOf T j a) (δ Nk (r d.i))
        (B (γ (d.Χ a))) (R (d.Χ a))))
      (toBox (4*Nk^α) (HiddenNative.quadB (HiddenNative.test (d.frameOf T j a) (δ Nk (r d.i))
        (B (γ (d.Χ a))) (R (d.Χ a)))))
      (toBox (4*Nk^α) (HiddenNative.quadC (HiddenNative.test (d.frameOf T j a) (δ Nk (r d.i))
        (B (γ (d.Χ a))) (R (d.Χ a)))))
      (toBox (4*Nk^α) ((δ Nk (r d.i))⁻¹ •
        NormalizedPotentialTests.normPotential (d.frameOf T j a) (d.P₂ a))+
        MvPolynomial.C (fine/δ Nk (r d.i))) Aeng eta)
    (hInputHeight : input.heightCap ≤ Kc)
    (hbc : ∀ b, |(toBox (4*Nk^α) (HiddenNative.quadB
      (HiddenNative.test (d.frameOf T j a) (δ Nk (r d.i))
        (B (γ (d.Χ a))) (R (d.Χ a))))).coeff b| ≤ Kc)
    (hQc : ∀ b, |(toBox (4*Nk^α) (HiddenNative.quadC
      (HiddenNative.test (d.frameOf T j a) (δ Nk (r d.i))
        (B (γ (d.Χ a))) (R (d.Χ a))))).coeff b| ≤ Kc)
    (hPc : ∀ b, |(toBox (4*Nk^α) ((δ Nk (r d.i))⁻¹ •
      NormalizedPotentialTests.normPotential (d.frameOf T j a) (d.P₂ a))+
        MvPolynomial.C (fine/δ Nk (r d.i))).coeff b| ≤ Kc)
    (hSmall : engineConstant q hq*Aeng^(engineConstant q hq)*
      (eta^(1/engineConstant q hq)+9*(width/δ Nk (r d.i))) ≤ 1) :
    SourceTestPair (d.frameOf T j a) (δ Nk (r d.i)) (B (γ (d.Χ a))) (4*Nk^α)
      (engineConstant q hq) Aeng Kc (eta^(1/engineConstant q hq))
      (width/δ Nk (r d.i)) Source (d.nativeTime T j a) := by
  let Fr := d.frameOf T j a
  let delta := δ Nk (r d.i)
  let Kbox := 4*Nk^α
  let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
  let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  let bb := toBox Kbox (HiddenNative.quadB Qn)
  let gb := toBox Kbox (HiddenNative.quadC Qn)-(toBox Kbox Pn+MvPolynomial.C (fine/delta))
  let center := fun l => delta⁻¹*(eval (graphPoint l Fr.t₀) (R (d.Χ a))-
    eval (fun i : Fin 3 => graphPoint l Fr.t₀ i.castSucc) (d.P₂ a)-fine)
  have hdelta : 0 < delta := by dsimp [delta,δ]; positivity
  have hqFr : 0 < Fr.q := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hkap : 0 < Nk^α := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  have hkapA : Nk^α ≤ Aeng := by linarith
  have hstart : Fr.t₀ ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
    change _ ≤ Fr.t₀ ∧ Fr.t₀ ≤ _
    constructor
    · rfl
    · change (j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i ≤ _
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hContact' : ∃ l ∈ Lines, ∃ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |(eval (graphPoint l t) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint l t i.castSucc) (d.P₂ a))-fine| ≤
          5*d.originalFitError Nk r T α e := by
    obtain ⟨p,hp,hFitp⟩ := hContact
    have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
    have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p (hSource hp)
    exact ⟨p.1,hSourceLines hp,p.2,hinc.2.2.1,hFitp⟩
  have hCenters := coarse_fine_window_center_bound
    (fun l t => eval (graphPoint l t) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint l t i.castSucc) (d.P₂ a))
    Lines _ Fr.t₀ hstart (d.originalFitError Nk r T α e) width coarse fine delta hdelta
    hCoarse hContact'
  have hCenterBound (l : Ln) (hl : l ∈ Lines) : |center l| ≤ 9*(width/delta) :=
    (hCenters l hl).trans (normalized_center_bound_by_width hdelta (hFit.trans hRatio))
  obtain ⟨hLine,hEv,hDir⟩ := hd.native_engine_line_data hN hB hα hj a fine
  have hHidden := hd.native_hidden_line_bounds (fun w => (hB w).le) hj a
  have hInv : Aeng⁻¹ ≤ (Nk^α)⁻¹ := (inv_le_inv₀ (by linarith [input.hA]) hkap).mpr hkapA
  let z₀ := fun p : {p : Ev // p ∈ Source} => nb_lineBase Fr Kbox p.1.1
  let dir := fun p : {p : Ev // p ∈ Source} => nb_lineDir Fr Kbox p.1.1
  let x₀ := fun p : {p : Ev // p ∈ Source} => nb_lineX₀ Fr delta (B (γ (d.Χ a))) p.1.1
  let x₁ := fun p : {p : Ev // p ∈ Source} => nb_lineX₁ Fr delta (B (γ (d.Χ a))) p.1.1
  obtain ⟨T₁,T₂,hT₁,hT₂,hc₁,hc₂,hTests⟩ := input.restore hq z₀ dir x₀ x₁
    (fun p => center p.1.1) (fun p => d.nativeTime T j a p.1)
    (9*(width/delta)) Kc (by positivity)
    (fun p τ hτ => (hLine p.1.1 (hLines (hSourceLines p.2)) τ hτ).1)
    (fun p i => (hDir p.1.1 (hLines (hSourceLines p.2)) i).trans hNorm)
    (fun p τ hτ => (hLine p.1.1 (hLines (hSourceLines p.2)) τ hτ).2.1.trans hFit)
    (fun p => hCenterBound p.1.1 (hSourceLines p.2))
    (fun p τ hτ => (hLine p.1.1 (hLines (hSourceLines p.2)) τ hτ).2.2.trans hkapA)
    (fun p => ⟨(hEv p.1 (hSource p.2)).1,hInv.trans (hEv p.1 (hSource p.2)).2⟩)
    hKc hbc hQc hPc hInputHeight
    (fun p τ hτ => (hHidden p.1.1 (hLines (hSourceLines p.2)) τ hτ).trans hHeight) hSmall
  refine ⟨T₁,T₂,hT₁,hT₂,hc₁,hc₂,?_⟩
  intro p hp
  exact hTests ⟨p,hp⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
