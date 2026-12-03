import Submission.Obl.k4_profile_adapted_degree_reduction.NativeSourceRestoration
import Submission.Obl.k4_profile_adapted_degree_reduction.PhysicalEngineFormat
import Submission.Obl.k4_profile_adapted_degree_reduction.TwoTestRestoration

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Obl.k4_physical_parent_potential_candidates (RestorationOutput)

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The two tests cover the original incidences at their own regular
times. Lifting and a measurable two-way mass choice give literal restoration. -/
theorem SourceTestPair.restoration {Fr : Frame} {delta B K Ceng Aeng Kc root width : ℝ}
    {Source : Set Ev} {time : Ev → ℝ} (ν : Measure Ln) [IsFiniteMeasure ν]
    (pair : SourceTestPair Fr delta B K Ceng Aeng Kc root (width/delta) Source time)
    (Mcoef : ℝ)
    (hLift : ∀ Test : Po, Test.totalDegree ≤ 2 →
      (∀ d, |Test.coeff d| ≤ Ceng*(Aeng*Kc)^Ceng) →
      ∀ d, |(liftOrig Fr delta B K Test).coeff d| ≤ Mcoef)
    (hdelta : 0 < delta) (hB : 0 < B) (hC : 1 ≤ Ceng) (hA : 2 ≤ Aeng)
    (hw : 0 < width) (hroot : root ≤ width/delta) (hratio : width/delta ≤ 1)
    (T j : ℕ) (hstart : Fr.t₀=(j : ℝ)/(2 : ℝ)^T) (hlen : Fr.q=((2 : ℝ)^T)⁻¹)
    (Lines : Set Ln) (hSm : MeasurableSet Source)
    (hSource : ∀ p ∈ Source, p.1 ∈ Lines ∧
      p.2 ∈ Icc ((j : ℝ)/(2 : ℝ)^T) (((j : ℝ)+1)/(2 : ℝ)^T))
    (htime : ∀ p ∈ Source, time p=(p.2-Fr.t₀)/Fr.q) :
    RestorationOutput (ν.prod volume) Mcoef
      (1280*Ceng*Aeng^Ceng) B width 1 T j Lines Source := by
  obtain ⟨T₁,T₂,hT₁,hT₂,hc₁,hc₂,hpoint⟩ := pair
  let Cv := 10*Ceng*Aeng^Ceng
  have hA1 : 1 ≤ Aeng := by linarith
  have hA0 : 0 < Aeng := by linarith
  have hC0 : 0 < Ceng := by linarith
  have hAC0 : 0 < Ceng*Aeng^Ceng := by positivity
  have hApow : Aeng ≤ Aeng^Ceng := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA1 hC
  have hCA : Aeng ≤ Ceng*Aeng^Ceng := hApow.trans
    (le_mul_of_one_le_left (by positivity) hC)
  have hCv : 1 ≤ Cv := by dsimp only [Cv]; nlinarith only [hCA,hA]
  have hCvAC : Ceng*Aeng^Ceng ≤ Cv := by dsimp only [Cv]; linarith only [hAC0]
  have h2ACv : 2*Aeng ≤ Cv := by dsimp only [Cv]; nlinarith only [hCA,hA]
  have hq : 0 < Fr.q := by rw [hlen]; positivity
  have hend : Fr.t₀+Fr.q=((j : ℝ)+1)/(2 : ℝ)^T := by rw [hstart,hlen]; ring
  have hwδ : width ≤ delta := (div_le_one hdelta).mp hratio
  have hvalue : delta*(Ceng*Aeng^Ceng*(root+9*(width/delta))) ≤ Cv*width := by
    calc
      _ ≤ delta*(Ceng*Aeng^Ceng*(10*(width/delta))) := by gcongr; linarith only [hroot]
      _ = _ := by dsimp only [Cv]; field_simp
  have hcurv : (B^2/delta)*(Ceng*Aeng^Ceng) ≤ Cv*B^2/width := by
    calc
      _ = (Ceng*Aeng^Ceng*B^2)/delta := by ring
      _ ≤ (Ceng*Aeng^Ceng*B^2)/width :=
        div_le_div_of_nonneg_left (by positivity) hw hwδ
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCvAC (sq_nonneg B)) hw.le
  have hcoef (Test : Po) (hTest : Test.totalDegree ≤ 2)
      (hc : ∀ d, |Test.coeff d| ≤ Ceng*(Aeng*Kc)^Ceng) (d : Fin 4 →₀ ℕ) :
      |(liftOrig Fr delta B K Test).coeff d| ≤ Mcoef := by
    exact hLift Test hTest hc d
  have hcover (p : Ev) (hp : p ∈ Source) :
      (p.1 ∈ physicalWholeFit (liftOrig Fr delta B K T₁) Cv B width T j ∧
        B/Cv ≤ |eval (xp p.1 p.2) (pderiv 3 (liftOrig Fr delta B K T₁))|) ∨
      (p.1 ∈ physicalWholeFit (liftOrig Fr delta B K T₂) Cv B width T j ∧
        B/Cv ≤ |eval (xp p.1 p.2) (pderiv 3 (liftOrig Fr delta B K T₂))|) := by
    obtain ⟨Test,hTest,hwhole,hreg⟩ := hpoint p hp
    have hphysicalWhole : p.1 ∈ physicalWholeFit (liftOrig Fr delta B K Test) Cv B width T j := by
      intro t ht
      let τ := (t-Fr.t₀)/Fr.q
      have hτ : τ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by rw [hstart]; linarith only [ht.1]) hq.le
        · apply (div_le_one hq).mpr
          rw [← hend] at ht
          linarith only [ht.2]
      have hclock : Fr.t₀+Fr.q*τ=t := by dsimp only [τ]; field_simp; ring
      have hb := hwhole τ hτ
      change |eval (graphPoint p.1 t) (liftOrig Fr delta B K Test)| ≤ _ ∧
        |eval (graphPoint p.1 t) (pderiv 3 (liftOrig Fr delta B K Test))| ≤ _ ∧
        |eval (graphPoint p.1 t) (pderiv 3 (pderiv 3 (liftOrig Fr delta B K Test)))| ≤ _
      rw [← hclock,eval_liftOrig_line Fr hq.ne',eval_pderiv_liftOrig_line Fr hq.ne' hdelta.ne',
        eval_pderiv_pderiv_liftOrig_line Fr hq.ne' hdelta.ne',abs_mul,abs_mul,abs_mul,
        abs_of_pos hdelta,abs_of_pos hB,abs_of_pos (div_pos (sq_pos_of_pos hB) hdelta)]
      refine ⟨?_,?_,?_⟩
      · exact (mul_le_mul_of_nonneg_left hb.1 hdelta.le).trans hvalue
      · exact (mul_le_mul_of_nonneg_left hb.2.1 hB.le).trans (by nlinarith only [hCvAC,hB])
      · exact (mul_le_mul_of_nonneg_left hb.2.2 (by positivity)).trans hcurv
    have hphysicalReg : B/Cv ≤ |eval (xp p.1 p.2) (pderiv 3 (liftOrig Fr delta B K Test))| := by
      have hclock : Fr.t₀+Fr.q*time p=p.2 := by rw [htime p hp]; field_simp; ring
      have heq := eval_pderiv_liftOrig_line Fr hq.ne' hdelta.ne' B K Test p.1 (time p)
      rw [hclock] at heq
      change eval (xp p.1 p.2) (pderiv 3 (liftOrig Fr delta B K Test)) =
        B*eval (engineLinePoint Fr delta B K p.1 (time p)) (pderiv (Fin.last 3) Test) at heq
      rw [heq,abs_mul,abs_of_pos hB]
      calc
        _ ≤ B/(2*Aeng) := div_le_div_of_nonneg_left hB.le (by positivity) h2ACv
        _ = B*(2*Aeng)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left hreg hB.le
    rcases hTest with h | h
    · subst Test
      exact Or.inl ⟨hphysicalWhole,hphysicalReg⟩
    · rw [Set.mem_singleton_iff] at h
      subst Test
      exact Or.inr ⟨hphysicalWhole,hphysicalReg⟩
  have hresult := restoration_of_two_physical_tests ν
    (liftOrig Fr delta B K T₁) (liftOrig Fr delta B K T₂) T j Lines Source
    ((totalDegree_liftOrig _ _ _ _ _).trans hT₁) ((totalDegree_liftOrig _ _ _ _ _).trans hT₂)
    (hcoef T₁ hT₁ hc₁) (hcoef T₂ hT₂ hc₂) hCv hB hw hSm hSource hcover
  have hCr : 128*Cv=1280*Ceng*Aeng^Ceng := by dsimp only [Cv]; ring
  rwa [hCr] at hresult

/-- The final generic restoration contract is fulfilled by the actual
coordinate lift and measurable two-test mass selection. -/
theorem native_source_restoration : NativeSourceRestoration := by
  intro ν inst Fr delta B K Ceng Aeng Kc root width Mcoef T j Lines Source
    hlen hstart hdelta hB hw hratio hC hA hroot hSm hSource pair hLift
  exact pair.restoration ν Mcoef hLift hdelta hB hC hA hw hroot hratio T j hstart hlen
    Lines hSm hSource (fun _ _ => rfl)

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine
