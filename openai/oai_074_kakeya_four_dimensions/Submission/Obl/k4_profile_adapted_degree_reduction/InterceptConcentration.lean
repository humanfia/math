import Submission.Obl.k4_profile_adapted_degree_reduction.RatioRigidity

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4QuadraticSheetCore

noncomputable section

set_option maxHeartbeats 1000000

/-- A small base-volume exception costs at most half of the original source
under its normalized density cap. -/
theorem retain_half_of_normalized_base_cap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) (hS : MeasurableSet S)
    (z : Ω → (Fin 3 → ℝ)) (hz : Measurable z) {Λ η : ℝ}
    (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hsmall : Λ*η ≤ 1/2)
    (hcap : (μ.restrict S).map z ≤ (ENNReal.ofReal Λ*μ S) • volume)
    (Bad : Set (Fin 3 → ℝ)) (hBad : MeasurableSet Bad)
    (hvol : volume Bad ≤ ENNReal.ofReal η) :
    ENNReal.ofReal (1/2 : ℝ)*μ S ≤ μ (S \ z ⁻¹' Bad) := by
  have hpre : MeasurableSet (z ⁻¹' Bad) := hz hBad
  have hbad : μ (S ∩ z ⁻¹' Bad) ≤ ENNReal.ofReal (1/2 : ℝ)*μ S := by
    have hh := hcap Bad
    rw [Measure.map_apply hz hBad, Measure.restrict_apply hpre, inter_comm] at hh
    simp only [Measure.smul_apply, smul_eq_mul] at hh
    calc
      _ ≤ (ENNReal.ofReal Λ*μ S)*volume Bad := hh
      _ ≤ (ENNReal.ofReal Λ*μ S)*ENNReal.ofReal η := mul_le_mul' le_rfl hvol
      _ = ENNReal.ofReal (Λ*η)*μ S := by rw [ENNReal.ofReal_mul hΛ]; ring
      _ ≤ ENNReal.ofReal (1/2 : ℝ)*μ S :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hsmall) le_rfl
  have hbadReal := ENNReal.toReal_mono (by finiteness) hbad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hbadReal
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := S) hpre
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top μ _)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  change (1/2 : ℝ)*μ.real S ≤ μ.real (S \ z ⁻¹' Bad)
  change μ.real (S ∩ z ⁻¹' Bad) ≤ (1/2 : ℝ)*μ.real S at hbadReal
  linarith

/-- Pointwise recovery of an event's intercept from one global residual. -/
theorem abs_intercept_sub_le {F G c c₀ ε E γ : ℝ}
    (hε : 0 ≤ ε) (hE : 0 ≤ E) (hγ : 0 < γ)
    (hfit : |F-c*G| ≤ ε) (hglobal : |F-c₀*G| ≤ E) (hG : γ ≤ |G|) :
    |c-c₀| ≤ (ε+E)/γ := by
  apply (le_div_iff₀ hγ).mpr
  calc
    _ ≤ |c-c₀| * |G| := mul_le_mul_of_nonneg_left hG (abs_nonneg _)
    _ = |(F-c₀*G)-(F-c*G)| := by rw [← abs_mul]; congr 1; ring
    _ ≤ |F-c₀*G|+|F-c*G| := abs_sub _ _
    _ ≤ E+ε := add_le_add hglobal hfit
    _ = _ := by ring

/-- Combine the global polynomial ratio with an original density cap.
The actual affine residual may use a DIFFERENT intercept at every event.
The resulting set retains at least half of the original source. -/
theorem exists_polynomial_intercept_concentration_at_anchor_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Set Ω) (hS : MeasurableSet S) (z : Ω → (Fin 3 → ℝ)) (hz : Measurable z)
    (c : Ω → ℝ) (F G : MvPolynomial (Fin 3) ℝ)
    (hF : F.totalDegree ≤ D) (hG : G.totalDegree ≤ D) (hg : 0 < coeffL1 G)
    {ε₀ ε₁ Λ η V : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hΛ : 0 ≤ Λ) (hη : 0 < η) (hη1 : η ≤ 1) (hsmall : Λ*η ≤ 1/2)
    (hV : 0 < V) (x : Fin 3 → ℝ) (hx : x ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hanchor : V ≤ |eval x G|)
    (hcap : (μ.restrict S).map z ≤ (ENNReal.ofReal Λ*μ S) • volume)
    (hbox : ∀ ω ∈ S, z ω ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hfit : ∀ ω ∈ S, |eval (z ω) F-c ω*eval (z ω) G| ≤ ε₀)
    (hW : ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
      |eval y (polynomialWronskian F G i)| ≤ ε₁),
    ∃ c₀ : ℝ, |c₀| ≤ C*coeffL1 F/coeffL1 G ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ S ∧
        ENNReal.ofReal (1/2 : ℝ)*μ S ≤ μ R ∧
        ∀ ω ∈ R, |c ω-c₀| ≤
          (ε₀+C*ε₁/coeffL1 G)/((V/2)*(η/(32*((D : ℝ)+1)))^(3*D)) := by
  obtain ⟨C, hC, hRatio⟩ := exists_polynomial_ratio_rigidity_constant D
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ S hS z hz c F G hF hG hg ε₀ ε₁ Λ η V hε₀ hε₁ hΛ hη hη1 hsmall
    hV x hx hanchor hcap hbox hfit hW
  obtain ⟨c₀, hc₀, hresidual⟩ := hRatio F G hF hG hg ε₁ hε₁ hW
  let γ := (V/2)*(η/(32*((D : ℝ)+1)))^(3*D)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let Bad := Icc (0 : Fin 3 → ℝ) 1 ∩ {y | |eval y G| ≤ γ}
  have hBad : MeasurableSet Bad := measurableSet_Icc.inter
    (measurableSet_le G.continuous_eval.abs.measurable measurable_const)
  have hBadvol : volume Bad ≤ ENNReal.ofReal η :=
    (Submission.Lib.K4PolynomialRemezThree.volume_sublevel_lt_from_real_anchor D G hG
      hη hη1 hV hx hanchor).le
  let R := S \ z ⁻¹' Bad
  have hRm : MeasurableSet R := hS.diff (hz hBad)
  have hRmass := retain_half_of_normalized_base_cap μ S hS z hz hΛ hη.le hsmall hcap
    Bad hBad hBadvol
  refine ⟨c₀, hc₀, R, hRm, sdiff_subset, hRmass, ?_⟩
  intro ω hω
  have hGω : γ ≤ |eval (z ω) G| := by
    by_contra! hnot
    exact hω.2 ⟨hbox ω hω.1, hnot.le⟩
  have hresω : |eval (z ω) F-c₀*eval (z ω) G| ≤ C*ε₁/coeffL1 G := by
    have hh := abs_eval_le_coeffL1 (F-MvPolynomial.C c₀*G) (z ω)
      (abs_le_one_of_mem_cube (hbox ω hω.1))
    simpa only [map_sub, map_mul, eval_C] using hh.trans hresidual
  exact abs_intercept_sub_le hε₀ (by positivity) hγ (hfit ω hω.1) hresω hGω

/-- All numerical conditioning losses in intercept concentration are fixed
powers of the ACTUAL normalized base cap.  No single-group mass hypothesis
and no intercept palette size occur. -/
theorem exists_polynomial_intercept_concentration_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Set Ω) (hS : MeasurableSet S) (z : Ω → (Fin 3 → ℝ)) (hz : Measurable z)
    (c : Ω → ℝ) (F G : MvPolynomial (Fin 3) ℝ)
    (hF : F.totalDegree ≤ D) (hG : G.totalDegree ≤ D) (hg : 0 < coeffL1 G)
    {ε₀ ε₁ Λ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) (hΛ : 1 ≤ Λ)
    (hcap : (μ.restrict S).map z ≤ (ENNReal.ofReal Λ*μ S) • volume)
    (hbox : ∀ ω ∈ S, z ω ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hfit : ∀ ω ∈ S, |eval (z ω) F-c ω*eval (z ω) G| ≤ ε₀)
    (hW : ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
      |eval y (polynomialWronskian F G i)| ≤ ε₁),
    ∃ c₀ : ℝ, |c₀| ≤ C*coeffL1 F/coeffL1 G ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ S ∧
        ENNReal.ofReal (1/2 : ℝ)*μ S ≤ μ R ∧
        ∀ ω ∈ R, |c ω-c₀| ≤
          C*(64*((D : ℝ)+1)*Λ)^(3*D)*(ε₀/coeffL1 G+ε₁/(coeffL1 G)^2) := by
  obtain ⟨Cr, hCr, hConcentrate⟩ :=
    exists_polynomial_intercept_concentration_at_anchor_constant D
  obtain ⟨Cn, hCn, hNorm⟩ := exists_coeffL1_bound_on_unit_cube (n := 3) D
  let Ct := Cr+4*Cn*(Cr+1)
  have hCt : 0 < Ct := by dsimp only [Ct]; positivity
  have hCrCt : Cr ≤ Ct := by dsimp only [Ct]; nlinarith
  have h4Ct : 4*Cn ≤ Ct := by dsimp only [Ct]; nlinarith
  have h4CrCt : 4*Cn*Cr ≤ Ct := by dsimp only [Ct]; nlinarith
  refine ⟨Ct, hCt, ?_⟩
  intro Ω _ μ _ S hS z hz c F G hF hG hg ε₀ ε₁ Λ hε₀ hε₁ hΛ hcap hbox hfit hW
  let g := coeffL1 G
  have hg0 : 0 < g := hg
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  let η := 1/(2*Λ)
  let V := g/(2*Cn)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    apply (div_le_one (by positivity)).mpr
    linarith
  have hV : 0 < V := by dsimp only [V]; positivity
  have hsmall : Λ*η ≤ 1/2 := by
    dsimp only [η]
    have heq : Λ*(1/(2*Λ)) = (1/2 : ℝ) := by field_simp
    exact heq.le
  obtain ⟨x, hx, hanchor⟩ : ∃ x ∈ Icc (0 : Fin 3 → ℝ) 1, V ≤ |eval x G| := by
    by_contra! hnot
    have hh := hNorm G hG V hV.le (fun x hx => (hnot x hx).le)
    have heq : Cn*V = g/2 := by dsimp only [V]; field_simp
    rw [heq] at hh
    change g ≤ g/2 at hh
    linarith
  obtain ⟨c₀, hc₀, R, hRm, hRS, hmass, hclose⟩ :=
    hConcentrate μ S hS z hz c F G hF hG hg hε₀ hε₁ hΛ0.le hη hη1 hsmall
      hV x hx hanchor hcap hbox hfit hW
  refine ⟨c₀, hc₀.trans ?_, R, hRm, hRS, hmass, ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCrCt (coeffL1_nonneg F)) hg0.le
  intro ω hω
  let H := 64*((D : ℝ)+1)*Λ
  have hH : 0 < H := by dsimp only [H]; positivity
  have hθ : (V/2)*(η/(32*((D : ℝ)+1)))^(3*D) = g/(4*Cn*H^(3*D)) := by
    have heq : η/(32*((D : ℝ)+1)) = 1/H := by
      dsimp only [η, H]
      field_simp <;> ring
    rw [heq, one_div_pow]
    dsimp only [V]
    field_simp <;> norm_num
  have hscale : (ε₀+Cr*ε₁/g)/(g/(4*Cn*H^(3*D))) =
      H^(3*D)*(4*Cn*(ε₀/g+Cr*(ε₁/g^2))) := by
    field_simp <;> ring
  have hscaleBound : 4*Cn*(ε₀/g+Cr*(ε₁/g^2)) ≤ Ct*(ε₀/g+ε₁/g^2) := calc
    _ = 4*Cn*(ε₀/g)+(4*Cn*Cr)*(ε₁/g^2) := by ring
    _ ≤ Ct*(ε₀/g)+Ct*(ε₁/g^2) := add_le_add
      (mul_le_mul_of_nonneg_right h4Ct (by positivity))
      (mul_le_mul_of_nonneg_right h4CrCt (by positivity))
    _ = _ := by ring
  have hh := hclose ω hω
  rw [hθ] at hh
  change |c ω-c₀| ≤ (ε₀+Cr*ε₁/g)/(g/(4*Cn*H^(3*D))) at hh
  rw [hscale] at hh
  calc
    _ ≤ H^(3*D)*(4*Cn*(ε₀/g+Cr*(ε₁/g^2))) := hh
    _ ≤ H^(3*D)*(Ct*(ε₀/g+ε₁/g^2)) := mul_le_mul_of_nonneg_left hscaleBound (by positivity)
    _ = _ := by dsimp only [H, g]; ring

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
