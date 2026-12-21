/- Adapted from: here:o250
Session x0877. -/
import Submission.Lib.K4CommonFieldCore.FieldPrinciple
import Submission.Lib.K4CommonFieldCore.FieldAsymptotics
import Submission.Lib.K4CommonFieldCore.FieldNormalization
import Submission.Lib.K4CommonFieldCore.CommonAffineAt

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped ENNReal

set_option maxRecDepth 4096 in
/-- The original measurable conditional palettes give a common affine
coefficient field at a fine depth fixed before the coarse chart scales. -/
theorem conditionalField_of_floor_bin_identity
    (hfloor : ∀ δ : ℝ, 0 < δ → ∀ j : ℤ,
      {w : ℝ | ⌊w/δ⌋=j}=Ico ((j:ℝ)*δ) (((j:ℝ)+1)*δ)) : ConditionalField := by
  intro S hS
  refine ⟨1000,by norm_num,?_⟩
  intro A θ hA hθ ε hε
  obtain ⟨η,hη,hηε,N₀,hN₀,hscales⟩ := FieldPower.exists_asymptotic_scales hS hA hθ hε
  refine ⟨η,hη,hηε,N₀,hN₀,?_⟩
  intro N hNN α inst ν μ π b v v₀ χb χv f menu
  dsimp only
  intro hb hv hf hν hπ hχb hχb1 hχv hχv1 hraw hdom htime hlower hfbound
    hposition hFrost hpalette hmenuCard hmenuBound hfit
  let := hν
  let := hπ
  let p := FieldPower.powerScales S A θ η N χb χv
  obtain ⟨hp,hdirlo,hdirhi,hdir,hfarlo,hfarhi,hfar,hcoef,herror,hsecond,hrestore⟩ :=
    hscales N hNN χb χv hχb hχv
  have hN : 2 ≤ N := hN₀.trans hNN
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  let K := N^η
  have hK : 0 < K := by dsimp [K]; positivity
  have hKH : K ≤ p.H := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hη])
  have hKsq : K^2=p.H := by
    change (N^η)^2=N^(2*η)
    rw [← Real.rpow_mul_natCast hN0.le η 2]
    congr 1
    ring
  have hlower' : ENNReal.ofReal K⁻¹ ≤ μ univ := by
    simpa only [K,Real.rpow_neg hN0.le] using hlower
  obtain ⟨hupper,hprob,hnorm,hdom'⟩ := field_normalization ν μ hK hdom htime hlower'
  let ρ := (μ univ)⁻¹ • μ
  let : IsProbabilityMeasure ρ := hprob
  have hρdom : ρ ≤ ENNReal.ofReal p.H • (ν.prod volume) := by simpa only [hKsq] using hdom'
  have hρtime : ∀ᵐ z ∂ρ, z.2 ∈ Icc (0:ℝ) 1 := by
    have ht : ∀ᵐ z ∂μ, z ∈ univ ×ˢ Icc (0:ℝ) 1 := by rw [ae_iff]; exact htime
    exact (Measure.ae_smul_measure ht (μ univ)⁻¹).mono (fun z hz => hz.2)
  have hρbound : ∀ᵐ z ∂ρ, ∀ i, |f z i| ≤ p.H := by
    exact (Measure.ae_smul_measure hfbound (μ univ)⁻¹).mono (fun z hz i => (hz i).trans hKH)
  have hρfit : ∀ᵐ z ∂ρ, ∃ a ∈ menu (⌊b z.1/p.χb⌋,⌊v z.1/p.χv⌋),
      |f z 0-a 0-a 1*z.2| ≤ p.H*p.e ∧ |f z 1-a 2| ≤ p.H*p.e := by
    filter_upwards [Measure.ae_smul_measure hfit (μ univ)⁻¹] with z hz
    obtain ⟨a,ha,h₀,h₁⟩ := hz
    exact ⟨a,ha,h₀.trans (mul_le_mul_of_nonneg_right hKH hp.error_pos.le),
      h₁.trans (mul_le_mul_of_nonneg_right hKH hp.error_pos.le)⟩
  have hρposition (q : Fin 2 → ℤ) :
      ρ {z | (![⌊z.2/p.δ⌋,⌊(b z.1+z.2*(v z.1-v₀))/p.δ⌋] : Fin 2 → ℤ)=q} ≤
        ENNReal.ofReal (p.H*p.δ^2) := by
    let E : Set (α × ℝ) := {z | (![⌊z.2/p.δ⌋,⌊(b z.1+z.2*(v z.1-v₀))/p.δ⌋] : Fin 2 → ℤ)=q}
    have hE : μ E ≤ ENNReal.ofReal (K*p.δ^2) := by
      convert hposition q using 2
      ext z
      change (![⌊z.2/p.δ⌋,⌊(b z.1+z.2*(v z.1-v₀))/p.δ⌋] : Fin 2 → ℤ)=q ↔
        (fun i => ⌊(![z.2,b z.1+z.2*(v z.1-v₀)] : Fin 2 → ℝ) i/p.δ⌋)=q
      have hc : (![⌊z.2/p.δ⌋,⌊(b z.1+z.2*(v z.1-v₀))/p.δ⌋] : Fin 2 → ℤ)=
          (fun i => ⌊(![z.2,b z.1+z.2*(v z.1-v₀)] : Fin 2 → ℝ) i/p.δ⌋) := by
        funext i
        fin_cases i <;> rfl
      rw [hc]
      rfl
    calc ρ E ≤ ENNReal.ofReal K*μ E := hnorm E
      _ ≤ ENNReal.ofReal K*ENNReal.ofReal (K*p.δ^2) := mul_le_mul' le_rfl hE
      _ = ENNReal.ofReal (p.H*p.δ^2) := by
        rw [← ENNReal.ofReal_mul hK.le]
        congr 1
        rw [← hKsq]
        ring
  have hpalette0 (q : Fin 4 → ℤ) (j : ℤ) :
      μ {z | fieldStateCode b v v₀ p.δ p.e f z=q ∧ ⌊v z.1/p.δ⌋=j} ≤
        ENNReal.ofReal K*μ {z | fieldStateCode b v v₀ p.δ p.e f z=q}*
          π (Ico ((j:ℝ)*p.δ) (((j:ℝ)+1)*p.δ)) := hpalette q j
  have hρpalette (q : Fin 4 → ℤ) (j : ℤ) :
      ρ {z | fieldStateCode b v v₀ p.δ p.e f z=q ∧ ⌊v z.1/p.δ⌋=j} ≤
        ENNReal.ofReal p.H*ρ {z | fieldStateCode b v v₀ p.δ p.e f z=q}*
          π {w | ⌊w/p.δ⌋=j} := by
    have ht := palette_bound_smul μ (fieldStateCode b v v₀ p.δ p.e f)
      (fun z => ⌊v z.1/p.δ⌋) (fun j => π (Ico ((j:ℝ)*p.δ) (((j:ℝ)+1)*p.δ)))
      (ENNReal.ofReal K) (μ univ)⁻¹ hpalette0 q j
    rw [← hfloor p.δ hp.delta_pos j] at ht
    exact ht.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hKH) le_rfl) le_rfl)
  have hthinDir (x : ℝ) : π (Icc (x-(p.γ+p.δ)) (x+(p.γ+p.δ))) ≤ ENNReal.ofReal p.bdir := by
    exact (hFrost x (p.γ+p.δ) hdirlo hdirhi).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hKH (Real.rpow_nonneg
        (by linarith only [hp.direction_gap_pos,hp.delta_pos]) _)).trans hdir))
  have hthinFar (x : ℝ) : π (Icc (x-(p.r+2*p.δ)) (x+(p.r+2*p.δ))) ≤ ENNReal.ofReal p.bfar := by
    exact (hFrost x (p.r+2*p.δ) hfarlo hfarhi).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hKH (Real.rpow_nonneg
        (by linarith only [hp.far_radius_pos,hp.delta_pos]) _)).trans hfar))
  obtain ⟨C,hC,hmass⟩ := common_affine_at_of_valid p hp ν ρ π b v v₀ f hb hv hf menu
    (fun l => (hraw l).trans hKH) hρdom hρtime hρbound
    (fun c => (hmenuCard c).trans hKH) (fun c a ha i => (hmenuBound c a ha i).trans hKH)
    hρfit hρposition hρpalette hthinDir hthinFar
  refine ⟨C,(fun i => (hC i).trans hcoef),?_⟩
  let E : Set (α × ℝ) := {z |
    |f z 0-C 0-C 1*z.2-C 2*(b z.1+z.2*(v z.1-v₀))| ≤ N^ε*p.e ∧
      |f z 1-C 3| ≤ N^ε*p.e}
  have hmassE : ENNReal.ofReal (p.m/2) ≤ ρ E := by
    apply hmass.trans (measure_mono ?_)
    intro z hz
    refine ⟨?_,hz.2.trans hsecond⟩
    calc _ = |f z 0-(C 0+C 1*z.2+C 2*(b z.1+z.2*(v z.1-v₀)))| := by congr 1; ring
      _ ≤ p.finalError := hz.1
      _ ≤ N^ε*p.e := herror
  have hcancel : N^(-η)*K=1 := by
    dsimp [K]
    rw [← Real.rpow_add hN0,neg_add_cancel,Real.rpow_zero]
  calc ENNReal.ofReal (N^(-ε)) ≤ ENNReal.ofReal (N^(-η)*(p.m/2)) := ENNReal.ofReal_le_ofReal hrestore
    _ = ENNReal.ofReal (N^(-η))*ENNReal.ofReal (p.m/2) := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (N^(-η))*(ENNReal.ofReal K*μ E) :=
      mul_le_mul' le_rfl (hmassE.trans (hnorm E))
    _ = μ E := by rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),hcancel,ENNReal.ofReal_one,one_mul]

end Submission.Lib.K4CommonFieldCore
