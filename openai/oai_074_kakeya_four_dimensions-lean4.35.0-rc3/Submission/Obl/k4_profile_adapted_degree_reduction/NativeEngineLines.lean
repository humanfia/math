import Submission.Obl.k4_profile_adapted_degree_reduction.BoxDiscoveryTransfer

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

/-- The engine residual on an actual old line has exactly the old
physical-thickness normalization, including the later fine center. -/
theorem native_box_line_residual (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    (delta B K : ℝ) (hd : delta ≠ 0) (hB : B ≠ 0) (hK : K ≠ 0)
    (R : Po) (hR : R.totalDegree ≤ 2) (P : MvPolynomial (Fin 3) ℝ)
    (center : ℝ) (l : Ln) (τ : ℝ) :
    let Qn := HiddenNative.test Fr delta B R
    let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr P
    let Pb := toBox K Pn+C (center/delta)
    lineResidual (HiddenNative.quadA Qn) (toBox K (HiddenNative.quadB Qn))
      (toBox K (HiddenNative.quadC Qn)-Pb)
      (nb_lineBase Fr K l) (nb_lineDir Fr K l) (nb_lineX₀ Fr delta B l) (nb_lineX₁ Fr delta B l) τ =
        delta⁻¹*(eval (graphPoint l (Fr.t₀+Fr.q*τ)) R-
          eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*τ) i.castSucc) P-center) := by
  intro Qn Pn Pb
  have hh := HiddenNative.eval_base_equation Fr hq hD hd hB R hR P center l τ
  dsimp only [lineResidual]
  rw [nb_line_point,nb_line_hidden,eval_sub,eval_add,eval_C,
    eval_toBox K hK,eval_toBox K hK,eval_toBox K hK]
  dsimp only at hh
  simp only [HiddenNative.base,map_sub,eval_C] at hh
  dsimp only [Qn,Pn,nb_hidden]
  convert hh using 1 <;> ring

/-- The engine slope remains the ORIGINAL hidden derivative divided by B. -/
theorem native_box_line_slope (Fr : Frame) (hq : Fr.q ≠ 0) (hD : IsUnit Fr.D.det)
    (delta B K : ℝ) (hd : delta ≠ 0) (hB : B ≠ 0) (hK : K ≠ 0)
    (R : Po) (hR : R.totalDegree ≤ 2) (l : Ln) (τ : ℝ) :
    let Qn := HiddenNative.test Fr delta B R
    lineSlope (HiddenNative.quadA Qn) (toBox K (HiddenNative.quadB Qn))
      (nb_lineBase Fr K l) (nb_lineDir Fr K l) (nb_lineX₀ Fr delta B l) (nb_lineX₁ Fr delta B l) τ =
        B⁻¹*eval (graphPoint l (Fr.t₀+Fr.q*τ)) (pderiv (3 : Fin 4) R) := by
  intro Qn
  have hQ : Qn.totalDegree ≤ 2 := (HiddenNative.test_degree Fr delta B R).trans hR
  have hh := HiddenNative.eval_quad_hidden Qn hQ (TrajectoryPlaneTemplates.nativeBase Fr l τ)
    ((B/delta)*nb_hidden Fr l τ)
  have hp : Fin.snoc (TrajectoryPlaneTemplates.nativeBase Fr l τ) ((B/delta)*nb_hidden Fr l τ) =
      HiddenNative.point Fr delta B l τ := (HiddenNative.point_snoc Fr delta B l τ).symm
  rw [hp,HiddenNative.eval_test_hidden Fr hq hD hd hB] at hh
  dsimp only [lineSlope]
  rw [nb_line_point,nb_line_hidden,eval_toBox K hK]
  linear_combination -hh

end
end ConicEngine

noncomputable section

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open ConicEngine

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Every counted event gives an engine line with its OWN regular time.
The test fit and derivative bounds hold on the ENTIRE old time block. -/
theorem AtlasData.Valid.native_engine_line_data
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (center : ℝ) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    let Kbox := 4*Nk^α
    let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
    let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
    let bb := toBox Kbox (HiddenNative.quadB Qn)
    let gb := toBox Kbox (HiddenNative.quadC Qn)-(toBox Kbox Pn+MvPolynomial.C (center/delta))
    let lineCenter l := delta⁻¹*(eval (graphPoint l Fr.t₀) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint l Fr.t₀ i.castSucc) (d.P₂ a)-center)
    (∀ l ∈ d.A₂ a, ∀ τ ∈ Icc (0 : ℝ) 1,
      (fun i => nb_lineBase Fr Kbox l i+τ*nb_lineDir Fr Kbox l i) ∈ Icc (0 : Fin 3 → ℝ) 1 ∧
      |lineResidual (HiddenNative.quadA Qn) bb gb
        (nb_lineBase Fr Kbox l) (nb_lineDir Fr Kbox l)
        (nb_lineX₀ Fr delta (B (γ (d.Χ a))) l) (nb_lineX₁ Fr delta (B (γ (d.Χ a))) l) τ-
        lineCenter l| ≤ d.originalFitError Nk r T α e/delta ∧
      |lineSlope (HiddenNative.quadA Qn) bb
        (nb_lineBase Fr Kbox l) (nb_lineDir Fr Kbox l)
        (nb_lineX₀ Fr delta (B (γ (d.Χ a))) l) (nb_lineX₁ Fr delta (B (γ (d.Χ a))) l) τ| ≤ Nk^α) ∧
    (∀ p ∈ d.F₂ a, d.nativeTime T j a p ∈ Icc (0 : ℝ) 1 ∧
      (Nk^α)⁻¹ ≤ |lineSlope (HiddenNative.quadA Qn) bb
        (nb_lineBase Fr Kbox p.1) (nb_lineDir Fr Kbox p.1)
        (nb_lineX₀ Fr delta (B (γ (d.Χ a))) p.1) (nb_lineX₁ Fr delta (B (γ (d.Χ a))) p.1)
        (d.nativeTime T j a p)|) ∧
    (∀ l ∈ d.A₂ a, ∀ i, |nb_lineDir Fr Kbox l i| ≤ 1+4*Nk^α) := by
  intro Fr delta Kbox Qn Pn bb gb lineCenter
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hκ : 1 ≤ Nk^α := Real.one_le_rpow hN hα
  have hκ0 : 0 < Nk^α := Real.rpow_pos_of_pos hN0 _
  have hd0 : 0 < delta := by dsimp [delta,δ]; positivity
  have hK0 : 0 < Kbox := by dsimp [Kbox]; positivity
  have hBw : 0 < B (γ (d.Χ a)) := hB _
  have hq : 0 < Fr.q := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hD : IsUnit Fr.D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hR : (R (d.Χ a)).totalDegree ≤ 2 := hchart.2.2.2.2.1
  have htime τ (hτ : τ ∈ Icc (0 : ℝ) 1) :
      Fr.t₀+Fr.q*τ ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
        (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
    have hend : Fr.t₀+Fr.q = ((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i := by
      dsimp [Fr,AtlasData.frameOf]
      ring
    change Fr.t₀+Fr.q*τ ∈ Icc Fr.t₀ _
    rw [← hend]
    constructor <;> nlinarith [hτ.1,hτ.2]
  refine ⟨?_,?_,?_⟩
  · intro l hl τ hτ
    have hraw := (hchart.2.2.2.2.2.2.2.2.2.1 l hl).2.2 _ (htime τ hτ)
    have hbase := Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.chart_native_base_bounds
      (d.stripParent T γ j R hj a) (hd.stripParent hN (fun w => (hB w).le) hj a) hκ
      l hl (Fr.t₀+Fr.q*τ) (by
        rw [d.stripParent_end]
        exact htime τ hτ)
    have hclock : (Fr.t₀+Fr.q*τ-Fr.t₀)/Fr.q = τ := by field_simp; ring
    change ∀ i, |TrajectoryPlaneTemplates.nativeBase Fr l ((Fr.t₀+Fr.q*τ-Fr.t₀)/Fr.q) i| ≤ 2*Nk^α at hbase
    rw [hclock] at hbase
    refine ⟨(nb_line_mem Fr Kbox hK0 l τ hτ ⟨(hbase 1).trans (by dsimp [Kbox]; linarith),
      (hbase 2).trans (by dsimp [Kbox]; linarith)⟩).1,?_,?_⟩
    · have hfit := (hd.2.2.2.2.2.2.2.2.1 a).2.2.2.2.2.2.2.2 l hl _ (htime τ hτ)
      rw [native_box_line_residual Fr hq.ne' hD delta _ Kbox hd0.ne' hBw.ne' hK0.ne' _ hR]
      have heq : delta⁻¹*(eval (graphPoint l (Fr.t₀+Fr.q*τ)) (R (d.Χ a))-
          eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*τ) i.castSucc) (d.P₂ a)-center)-lineCenter l =
          delta⁻¹*((eval (graphPoint l (Fr.t₀+Fr.q*τ)) (R (d.Χ a))-
            eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*τ) i.castSucc) (d.P₂ a))-
            (eval (graphPoint l Fr.t₀) (R (d.Χ a))-
              eval (fun i : Fin 3 => graphPoint l Fr.t₀ i.castSucc) (d.P₂ a))) := by
        dsimp only [lineCenter]
        ring
      rw [heq,abs_mul,abs_of_pos (inv_pos.mpr hd0)]
      exact (mul_le_mul_of_nonneg_left hfit (by positivity)).trans_eq (by
        dsimp only [AtlasData.originalFitError]
        ring)
    · rw [native_box_line_slope Fr hq.ne' hD delta _ Kbox hd0.ne' hBw.ne' hK0.ne' _ hR,
        abs_mul,abs_of_pos (inv_pos.mpr hBw)]
      calc
        _ ≤ (B (γ (d.Χ a)))⁻¹*(Nk^α*B (γ (d.Χ a))) :=
          mul_le_mul_of_nonneg_left hraw.2.2.1 (by positivity)
        _ = _ := by field_simp
  · intro p hp
    have hgeom := hd.native_event_bounds hN (fun w => (hB w).le) hα hj a p hp
    have hinc := hchart.2.2.2.2.2.2.2.2.2.2.1 p hp
    refine ⟨hgeom.1,?_⟩
    rw [native_box_line_slope Fr hq.ne' hD delta _ Kbox hd0.ne' hBw.ne' hK0.ne' _ hR]
    have hclock : Fr.t₀+Fr.q*d.nativeTime T j a p = p.2 := by
      change Fr.t₀+Fr.q*((p.2-Fr.t₀)/Fr.q) = p.2
      field_simp
      <;> ring
    rw [hclock,abs_mul,abs_of_pos (inv_pos.mpr hBw)]
    calc
      _ = (B (γ (d.Χ a)))⁻¹*(B (γ (d.Χ a))/Nk^α) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hinc.2.2.2 (by positivity)
  · intro l hl i
    have hvel := Submission.Lib.K4PotentialStripAtlas.PlaneTemplateRefinement.chart_native_bounds
      (d.stripParent T γ j R hj a) (hd.stripParent hN (fun w => (hB w).le) hj a) hκ l hl
    have hDiv (x : ℝ) : |x/(6*Kbox)| ≤ |x| := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 6*Kbox)]
      exact div_le_self (abs_nonneg _) (by dsimp [Kbox]; linarith)
    fin_cases i
    · change |(1 : ℝ)/3| ≤ _
      norm_num
      linarith
    · exact (hDiv _).trans (hvel.1.trans (by linarith))
    · exact (hDiv _).trans (hvel.2.1.trans (by linarith))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
