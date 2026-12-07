import Submission.P2M.Context_7f666a6692bb48d996aa6d8ba81583a9
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_norm_iteratedFDeriv_sub_le_of_closedBall
import Submission.Theorems.Thm_Geometry_Equichordal_hasSum_iteratedFDeriv_of_analyticOn_closedBall
                                         
                                                   
                                                         
                                       
                                            
                                                 
                     
                                                                                 
                                                                                       

open Topology Filter Metric Set

namespace Geometry.Equichordal

private theorem succ_pow_div_factorial_le (n : ℕ) :
    (n + 1 : ℝ) ^ n / n.factorial ≤ (2 * Real.exp 1) ^ n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · norm_num
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : (1 : ℝ) ≤ √(2 * Real.pi * n) := by
    rw [Real.one_le_sqrt]
    nlinarith [Real.two_le_pi]
  have hbase : (0 : ℝ) ≤ (n / Real.exp 1) ^ n := by positivity
  have hfact : (n / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    exact (le_mul_of_one_le_left hbase hsqrt).trans
      (Stirling.le_factorial_stirling n)
  have hnum : (n + 1 : ℝ) ^ n ≤ (2 * n) ^ n := by
    apply pow_le_pow_left₀ (by positivity) _ n
    linarith
  calc
    (n + 1 : ℝ) ^ n / n.factorial ≤
        (2 * n) ^ n / n.factorial :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * n) ^ n / (n / Real.exp 1) ^ n :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
    _ = (2 * Real.exp 1) ^ n := by
      rw [div_pow, div_div_eq_mul_div, mul_pow, mul_pow]
      field_simp

private theorem normalized_iterated_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (A : G) (n : ℕ)
    (hA : ‖A‖ ≤ M * (n + 1 : ℝ) ^ n / R ^ n) :
    ‖(n.factorial : ℂ)⁻¹ • A‖ * (R / (4 * Real.exp 1)) ^ n ≤
      M * (1 / 2 : ℝ) ^ n := by
  have hfacpos : (0 : ℝ) < n.factorial := by positivity
  have hcoef : ‖(n.factorial : ℂ)⁻¹ • A‖ ≤
      (n.factorial : ℝ)⁻¹ * (M * (n + 1 : ℝ) ^ n / R ^ n) := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hfacpos.le)
  calc
    ‖(n.factorial : ℂ)⁻¹ • A‖ * (R / (4 * Real.exp 1)) ^ n ≤
        ((n.factorial : ℝ)⁻¹ * (M * (n + 1 : ℝ) ^ n / R ^ n)) *
          (R / (4 * Real.exp 1)) ^ n := by
      gcongr
    _ = M * ((n + 1 : ℝ) ^ n / n.factorial) *
          (1 / (4 * Real.exp 1)) ^ n := by
      rw [div_pow]
      field_simp
      rw [mul_assoc, ← mul_pow]
      field_simp
      simp
    _ ≤ M * (2 * Real.exp 1) ^ n *
          (1 / (4 * Real.exp 1)) ^ n := by
      gcongr
      exact succ_pow_div_factorial_le n
    _ = M * (1 / 2 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]
      congr 1
      field_simp
      norm_num

private structure UniformAnalyticSeriesData
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℕ → E → F) (x : E) (R : ℝ) where
  series : FormalMultilinearSeries ℂ E F
  radius : NNReal
  radius_pos : 0 < radius
  two_radius_le : 2 * (radius : ℝ) ≤ R
  radius_le : (radius : ENNReal) ≤ series.radius
  coefficient_tendsto : ∀ k : ℕ,
    Tendsto (fun n ↦ (k.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ k (f n) x) atTop (𝓝 (series k))
  majorant : ℝ
  majorant_nonnegative : 0 ≤ majorant
  coefficient_bound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    ‖(k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f n) x‖ *
      (radius : ℝ) ^ k ≤ majorant * (1 / 2 : ℝ) ^ k

private theorem uniformAnalyticSeriesData_of_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℕ → E → F} {g : E → F} {x : E} {R : ℝ}
    (hR : 0 < R)
    (hf : ∀ n : ℕ, AnalyticOnNhd ℂ (f n) (Metric.closedBall x R))
    (hfg : TendstoUniformlyOn f g atTop (Metric.closedBall x R)) :
    Nonempty (UniformAnalyticSeriesData f x R) := by
  have hUC : UniformCauchySeqOn f atTop (Metric.closedBall x R) :=
    hfg.uniformCauchySeqOn
  have hderivCauchy : ∀ k : ℕ,
      CauchySeq (fun n ↦ iteratedFDeriv ℂ k (f n) x) := by
    intro k
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := R / (k + 1)
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    let C : ℝ := ε * δ ^ k / 2
    have hC : 0 < C := by
      dsimp [C]
      positivity
    obtain ⟨N, hN⟩ :=
      (Metric.uniformCauchySeqOn_iff.mp hUC) C hC
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hk : (k : ℝ) * δ ≤ R := by
      dsimp [δ]
      have hk' : (k : ℝ) ≤ k + 1 := by exact_mod_cast Nat.le_succ k
      calc
        (k : ℝ) * (R / (k + 1)) = R * ((k : ℝ) / (k + 1)) := by ring
        _ ≤ R * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 hk'
        _ = R := mul_one R
    have hxsmall : x ∈ Metric.closedBall x (R - (k : ℝ) * δ) := by
      rw [Metric.mem_closedBall, dist_self]
      have : 0 ≤ R - (k : ℝ) * δ := sub_nonneg.mpr hk
      exact this
    have hbound := norm_iteratedFDeriv_sub_le_of_closedBall hδ
      (hf m) (hf n)
      (fun w hw ↦ by
        have hmn := hN m hm n hn w hw
        simpa only [dist_eq_norm] using hmn.le)
      hC.le k hk x hxsmall
    calc
      ‖iteratedFDeriv ℂ k (f m) x -
          iteratedFDeriv ℂ k (f n) x‖ ≤ C / δ ^ k := hbound
      _ = ε / 2 := by
        dsimp [C]
        field_simp
      _ < ε := by linarith
  let a : ∀ k : ℕ, E [×k]→L[ℂ] F := fun k ↦
    atTop.limUnder (fun n ↦ iteratedFDeriv ℂ k (f n) x)
  have ha : ∀ k : ℕ,
      Tendsto (fun n ↦ iteratedFDeriv ℂ k (f n) x) atTop
        (𝓝 (a k)) := fun k ↦ (hderivCauchy k).tendsto_limUnder
  let p : FormalMultilinearSeries ℂ E F := fun k ↦
    (k.factorial : ℂ)⁻¹ • a k
  have hpTendsto : ∀ k : ℕ,
      Tendsto (fun n ↦ (k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ k (f n) x) atTop (𝓝 (p k)) := by
    intro k
    exact (tendsto_const_nhds.smul (ha k))
  obtain ⟨N, hN⟩ :=
    (Metric.uniformCauchySeqOn_iff.mp hUC) 1 zero_lt_one
  have himageBounded : Bornology.IsBounded
      (f N '' Metric.closedBall x R) :=
    ((isCompact_closedBall x R).image_of_continuousOn
      (hf N).continuousOn).isBounded
  obtain ⟨B, hB, hBbound⟩ :=
    Bornology.IsBounded.exists_pos_norm_le (E := F)
      (s := f N '' Metric.closedBall x R) himageBounded
  let M : ℝ := B + 1
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hvalueBound : ∀ m ≥ N, ∀ w ∈ Metric.closedBall x R,
      ‖f m w‖ ≤ M := by
    intro m hm w hw
    have hdist := hN m hm N le_rfl w hw
    have href : ‖f N w‖ ≤ B :=
      hBbound _ ⟨w, hw, rfl⟩
    calc
      ‖f m w‖ ≤ ‖f m w - f N w‖ + ‖f N w‖ := by
        simpa using norm_add_le (f m w - f N w) (f N w)
      _ ≤ 1 + B := (add_lt_add_of_lt_of_le
        (by simpa only [dist_eq_norm] using hdist) href).le
      _ = M := by dsimp [M]; ring
      _ ≤ M := le_rfl
  have hiteratedBound : ∀ m ≥ N, ∀ k : ℕ,
      ‖iteratedFDeriv ℂ k (f m) x‖ ≤
        M * (k + 1 : ℝ) ^ k / R ^ k := by
    intro m hm k
    let δ : ℝ := R / (k + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hk : (k : ℝ) * δ ≤ R := by
      dsimp [δ]
      have hk' : (k : ℝ) ≤ k + 1 := by exact_mod_cast Nat.le_succ k
      calc
        (k : ℝ) * (R / (k + 1)) = R * ((k : ℝ) / (k + 1)) := by ring
        _ ≤ R * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 hk'
        _ = R := mul_one R
    have hxsmall : x ∈ Metric.closedBall x (R - (k : ℝ) * δ) := by
      rw [Metric.mem_closedBall, dist_self]
      exact sub_nonneg.mpr hk
    have hzero : AnalyticOnNhd ℂ (fun _ : E ↦ (0 : F))
        (Metric.closedBall x R) := analyticOnNhd_const
    have hbound := norm_iteratedFDeriv_sub_le_of_closedBall hδ
      (hf m) hzero
      (fun w hw ↦ by simpa using hvalueBound m hm w hw)
      hM k hk x hxsmall
    have hzeroDeriv : iteratedFDeriv ℂ k (fun _ : E ↦ (0 : F)) x = 0 := by
      cases k with
      | zero => simp
      | succ k =>
          exact congrFun
            (iteratedFDeriv_succ_const (𝕜 := ℂ) (E := E) k (0 : F)) x
    rw [hzeroDeriv, sub_zero] at hbound
    calc
      ‖iteratedFDeriv ℂ k (f m) x‖ ≤ M / δ ^ k := hbound
      _ = M * (k + 1 : ℝ) ^ k / R ^ k := by
        dsimp [δ]
        rw [div_pow]
        field_simp
  let r : NNReal := ⟨R / (4 * Real.exp 1), by positivity⟩
  have hrpos : 0 < r := by
    change 0 < R / (4 * Real.exp 1)
    positivity
  have htwoRadius : 2 * (r : ℝ) ≤ R := by
    change 2 * (R / (4 * Real.exp 1)) ≤ R
    have hexp : 1 ≤ Real.exp 1 := by
      exact Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    have hdenom : 2 ≤ 4 * Real.exp 1 := by nlinarith
    have hdenpos : 0 < 4 * Real.exp 1 := by positivity
    calc
      2 * (R / (4 * Real.exp 1)) = R * (2 / (4 * Real.exp 1)) := by ring
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hdenpos).2 hdenom) hR.le
      _ = R := mul_one R
  have hcoeffBound : ∀ᶠ m : ℕ in atTop, ∀ k : ℕ,
      ‖(k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f m) x‖ *
        (r : ℝ) ^ k ≤ M * (1 / 2 : ℝ) ^ k := by
    filter_upwards [eventually_atTop.2 ⟨N, fun _ hm ↦ hm⟩] with m hm
    intro k
    exact normalized_iterated_bound M R hM hR _ k
      (hiteratedBound m hm k)
  have halimitBound : ∀ k : ℕ,
      ‖a k‖ ≤ M * (k + 1 : ℝ) ^ k / R ^ k := by
    intro k
    exact le_of_tendsto (tendsto_norm.comp (ha k))
      (eventually_atTop.2 ⟨N, fun m hm ↦ hiteratedBound m hm k⟩)
  have hradius : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound M
    intro k
    have hkbound := normalized_iterated_bound M R hM hR (a k) k
      (halimitBound k)
    change ‖(k.factorial : ℂ)⁻¹ • a k‖ * (r : ℝ) ^ k ≤ M
    exact hkbound.trans (mul_le_of_le_one_right hM
      (pow_le_one₀ (by norm_num) (by norm_num)))
  exact ⟨{
    series := p
    radius := r
    radius_pos := hrpos
    two_radius_le := htwoRadius
    radius_le := hradius
    coefficient_tendsto := hpTendsto
    majorant := M
    majorant_nonnegative := hM
    coefficient_bound := hcoeffBound }⟩

end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_fb3314857977449b912487ff9b69ccfe.solution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℕ → E → F} {g : E → F} {x : E} {R : ℝ}
    (hR : 0 < R)
    (hf : ∀ n : ℕ, AnalyticOnNhd ℂ (f n) (Metric.closedBall x R))
    (hfg : TendstoUniformlyOn f g atTop (Metric.closedBall x R)) :
    AnalyticAt ℂ g x := by
  obtain ⟨A⟩ := uniformAnalyticSeriesData_of_closedBall hR hf hfg
  refine ⟨A.series, A.radius, {
    r_le := A.radius_le
    r_pos := ENNReal.coe_pos.mpr A.radius_pos
    hasSum := ?_ }⟩
  intro y hy
  have hyr : ‖y‖ < (A.radius : ℝ) := by
    simpa [Metric.mem_eball, edist_dist] using hy
  have htwoNorm : 2 * ‖y‖ ≤ R := by
    calc
      2 * ‖y‖ ≤ 2 * (A.radius : ℝ) :=
        mul_le_mul_of_nonneg_left hyr.le (by norm_num)
      _ ≤ R := A.two_radius_le
  let term : ℕ → ℕ → F := fun n k ↦
    ((k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f n) x)
      (fun _ ↦ y)
  let limitTerm : ℕ → F := fun k ↦ A.series k (fun _ ↦ y)
  have htermTendsto : ∀ k : ℕ,
      Tendsto (fun n ↦ term n k) atTop (𝓝 (limitTerm k)) := by
    intro k
    let ev : (E [×k]→L[ℂ] F) →L[ℂ] F :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E) F (fun _ ↦ y)
    change Tendsto
      (fun n ↦ ev ((k.factorial : ℂ)⁻¹ •
        iteratedFDeriv ℂ k (f n) x)) atTop
      (𝓝 (ev (A.series k)))
    exact ev.continuous.continuousAt.tendsto.comp (A.coefficient_tendsto k)
  have htermBound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖term n k‖ ≤ A.majorant * (1 / 2 : ℝ) ^ k := by
    filter_upwards [A.coefficient_bound] with n hn
    intro k
    calc
      ‖term n k‖ ≤
          ‖(k.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ k (f n) x‖ *
            ∏ _i : Fin k, ‖y‖ := by
        exact ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖(k.factorial : ℂ)⁻¹ •
          iteratedFDeriv ℂ k (f n) x‖ * ‖y‖ ^ k := by simp
      _ ≤ ‖(k.factorial : ℂ)⁻¹ •
          iteratedFDeriv ℂ k (f n) x‖ * (A.radius : ℝ) ^ k := by
        gcongr
      _ ≤ A.majorant * (1 / 2 : ℝ) ^ k := hn k
  have hmajorantSummable :
      Summable (fun k : ℕ ↦ A.majorant * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left A.majorant
  have htsum := tendsto_tsum_of_dominated_convergence
    hmajorantSummable htermTendsto htermBound
  have htaylor : ∀ n : ℕ, HasSum (term n) (f n (x + y)) := by
    intro n
    simpa only [term, smul_apply] using
      hasSum_iteratedFDeriv_of_analyticOn_closedBall hR (hf n) htwoNorm
  have hxy : x + y ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [add_sub_cancel_left]
    exact (hyr.le.trans
      (le_mul_of_one_le_left A.radius.coe_nonneg (by norm_num))).trans
        A.two_radius_le
  have htsumValue : Tendsto (fun n ↦ ∑' k, term n k) atTop
      (𝓝 (g (x + y))) := by
    exact (hfg.tendsto_at hxy).congr'
      (Filter.Eventually.of_forall fun n ↦ (htaylor n).tsum_eq.symm)
  have hsumEq : (∑' k, limitTerm k) = g (x + y) :=
    tendsto_nhds_unique htsum htsumValue
  have hlimitBound : ∀ k : ℕ,
      ‖limitTerm k‖ ≤ A.majorant * (1 / 2 : ℝ) ^ k := by
    intro k
    exact le_of_tendsto (tendsto_norm.comp (htermTendsto k))
      (htermBound.mono fun _ hn ↦ hn k)
  have hlimitSummable : Summable limitTerm :=
    hmajorantSummable.of_norm_bounded hlimitBound
  have hlimitHasSum : HasSum limitTerm (g (x + y)) := by
    simpa only [hsumEq] using hlimitSummable.hasSum
  simpa only [limitTerm] using hlimitHasSum

