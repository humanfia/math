/-
Adapted from: here:o062
Original proof: o062/x0511, 7c346a9d,
Submission/Obl/k4_scalar_mesh_projection/CellJitterCurl.lean.
Uses the original finite-reference curl theorem of o062/x0212, commit179370d,
now in CoreTools.Simulation.RelativeMassCurl.
-/

import Submission.Lib.K4ScalarCoreAssembly.CellJitter
import Submission.Lib.K4ScalarCoreTools.Simulation.RelativeMassCurl

namespace Submission.Lib.K4ScalarCoreAssembly

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ScalarCoreTools.Simulation
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarSwitching.Switching

/-- The relative curl estimate needs only original discrete base-cell caps once
the endpoint certificate is stable under one cell of base perturbation. The
original finite reference mass cancels exactly as in the continuous version. -/
theorem exists_discrete_reference_curl_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : MvPolynomial (Fin 2) ℝ),
      A.totalDegree ≤ D → B.totalDegree ≤ D →
      ∀ K L M p area ε ξ : ℝ, 1 ≤ K → 1 ≤ L → 1 ≤ M →
        0 < p → p ≤ 1 → 0 ≤ area → 0 ≤ ε → 0 < ξ → ξ ≤ 1/2 →
        ∀ (Θ : Type*) [MeasurableSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν] [NeZero ν]
          (μ : Measure (Θ × (Fin 4 → ℝ))) [IsFiniteMeasure μ]
          (S : Set (Θ × (Fin 4 → ℝ)))
          (x : Θ → Fin 2 → ℝ) (v : Θ → Fin 4 → ℝ) (X₀ : Θ → ℝ)
          (ι : Type*) (F : Finset ι) (E : Θ → ι → Set (Fin 2 → ℝ)) (c : Θ → ι → ℝ),
          Measurable x → MeasurableSet S →
          (∀ q : Fin 2 → ℤ, ν {θ | jitterCellCode ξ (x θ) = q} ≤
            ENNReal.ofReal (M * (ν univ).toReal) * ENNReal.ofReal (ξ ^ 2)) →
          μ ≤ ENNReal.ofReal L • (ν.prod volume) →
          ENNReal.ofReal (p * (ν univ).toReal) ≤ μ S →
          (∀ z ∈ S, z.2 ∈ Icc (-1 : Fin 4 → ℝ) 1) →
          (∀ z ∈ S, x z.1 ∈ Icc (fun _ => -(1/2) : Fin 2 → ℝ) (fun _ => 1/2) ∧
            (∀ i, |v z.1 i| ≤ K) ∧ 1 / K ≤ |v z.1 1 - v z.1 0| ∧
              1 / K ≤ |v z.1 3 - v z.1 2|) →
          (∀ θ, ∀ i ∈ F, MeasurableSet (E θ i)) →
          (∀ θ, (∑ i ∈ F, volume (E θ i)) ≤ ENNReal.ofReal area) →
          (∀ z ∈ S, ∀ b : Fin 2 → ℝ, (∀ i, |b i - x z.1 i| ≤ ξ) →
            ∃ i ∈ F, switchedBaseEndpoint b (v z.1) z.2 ∈ E z.1 i ∧
              |X₀ z.1 + eval z.2 (brokenHeight A B b (v z.1)) - c z.1 i| ≤ ε) →
          ∀ e : Fin 2 →₀ ℕ, |(pderiv 0 B - pderiv 1 A).coeff e| ≤
            C * K ^ 4 * L ^ (6 * D + 1) * M ^ (2 * D) * area * ε / p ^ (6 * D + 1) := by
  obtain ⟨C,hC,hcurl⟩ := exists_original_relative_mass_curl_constant D
  refine ⟨C,hC,?_⟩
  intro A B hA hB K L M p area ε ξ hK hL hM hp hp1 harea hε hξ hξ1
    Θ _ ν _ _ μ _ S x v X₀ ι F E c hx hS hcap hdom hmass hbox hdata hE hareaSum hstable e
  let νj := jitterReference ν x ξ
  let μj := jitterPath (μ.restrict S) x ξ
  let forget : ((Θ × (Fin 2 → ℝ)) × (Fin 4 → ℝ)) → Θ × (Fin 4 → ℝ) :=
    fun z => (z.1.1,z.2)
  have hforget : Measurable forget := by fun_prop
  let R : Set ((Θ × (Fin 2 → ℝ)) × (Fin 4 → ℝ)) :=
    forget ⁻¹' S ∩ {z | ∀ i, |z.1.2 i-x z.1.1 i| ≤ ξ}
  have hdistMeas : MeasurableSet {z : (Θ × (Fin 2 → ℝ)) × (Fin 4 → ℝ) |
      ∀ i, |z.1.2 i-x z.1.1 i| ≤ ξ} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  have hR : MeasurableSet R := (hS.preimage hforget).inter hdistMeas
  let : IsFiniteMeasure νj := jitterReference_isFiniteMeasure ν x hx hξ
  let : NeZero νj := ⟨by
    intro hzero
    apply NeZero.ne ν
    rw [← jitterReference_map_fst ν x hx hξ]
    change νj.map Prod.fst = 0
    rw [hzero, Measure.map_zero]⟩
  have hνj : νj univ = ν univ := jitterReference_univ ν x hx hξ
  have hμj : μj univ = μ S := by
    rw [jitterPath_univ (μ.restrict S) x hx hξ, Measure.restrict_apply_univ]
  have hold : μj.map forget = μ.restrict S :=
    jitterPath_original_law (μ.restrict S) x hx hξ
  have hsource : ∀ᵐ z ∂μj, forget z ∈ S := by
    apply ae_of_ae_map hforget.aemeasurable
    rw [hold]
    exact ae_restrict_mem hS
  have hdist : ∀ᵐ z ∂μj, ∀ i, |z.1.2 i-x z.1.1 i| ≤ ξ :=
    jitterPath_ae_distance (μ.restrict S) x hx hξ
  have hRae : ∀ᵐ z ∂μj, z ∈ R := hsource.and hdist
  have hRmass : μj R = μ S := by
    calc
      _ = μj univ := measure_congr (by filter_upwards [hRae] with z hz; simp [hz])
      _ = _ := hμj
  have hjbase : νj.map Prod.snd ≤ ENNReal.ofReal (M * (νj univ).toReal) • volume := by
    rw [hνj]
    exact jitterReference_base_domination ν x hx hξ _ hcap
  have hjdom : μj ≤ ENNReal.ofReal L • νj.prod volume :=
    jitterPath_domination ν volume (μ.restrict S) x hξ _
      (Measure.restrict_le_self.trans hdom)
  have hjmass : ENNReal.ofReal (p * (νj univ).toReal) ≤ μj R := by
    rw [hνj,hRmass]
    exact hmass
  apply hcurl A B hA hB K L M p area ε hK hL hM hp hp1 harea hε
    (Θ × (Fin 2 → ℝ)) νj μj R Prod.snd (fun θ => v θ.1) (fun θ => X₀ θ.1)
    ι F (fun θ => E θ.1) (fun θ => c θ.1) measurable_snd hR hjbase hjdom hjmass
  · intro z hz
    exact hbox (forget z) hz.1
  · intro z hz
    have hzold := hdata (forget z) hz.1
    refine ⟨?_, hzold.2⟩
    constructor <;> intro i
    · have hx₀ := hzold.1.1 i
      have hd₀ := (abs_le.mp (hz.2 i)).1
      change -1 ≤ z.1.2 i
      change -(1/2 : ℝ) ≤ x z.1.1 i at hx₀
      linarith
    · have hx₀ := hzold.1.2 i
      have hd₀ := (abs_le.mp (hz.2 i)).2
      change z.1.2 i ≤ 1
      change x z.1.1 i ≤ (1/2 : ℝ) at hx₀
      linarith
  · intro θ i hi
    exact hE θ.1 i hi
  · intro θ
    exact hareaSum θ.1
  · intro z hz
    exact hstable (forget z) hz.1 z.1.2 hz.2

end Submission.Lib.K4ScalarCoreAssembly
