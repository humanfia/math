import Submission.Obl.k4_profile_adapted_degree_reduction.HiddenNative
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupSources

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialGroupSources
open ConicEngine ConicEngine.HiddenNative

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 2000000 in
/-- Every genuine common-center whole-line fit gives cleared rows and
first directional jets in the unchanged original normalization. In
particular the actual fine component supplies its selected fine center. -/
theorem AtlasData.Valid.native_cleared_rows_of_common_fit
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (l : Ln) (hl : l ∈ d.A₂ a)
    (center error : ℝ)
    (hfit : ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |eval (graphPoint l t) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint l t i.castSucc) (d.P₂ a)-center| ≤ error) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    let Q := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
    let g := HiddenNative.base Fr delta (B (γ (d.Χ a))) (R (d.Χ a)) (d.P₂ a) center
    let dir := TrajectoryPlaneTemplates.nativeDirection Fr l
    let Err := rowBound (rowCm q) (Nk^α) (Nk^α) (error/delta) 0
    ∀ τ ∈ Icc (0 : ℝ) 1,
      |eval (TrajectoryPlaneTemplates.nativeBase Fr l τ) (clearedRow (quadA Q) (quadB Q) g dir)| ≤ Err ∧
      |eval (TrajectoryPlaneTemplates.nativeBase Fr l τ)
        (Submission.Lib.K4CubicTests.polynomialDirectionalDerivative dir
          (clearedRow (quadA Q) (quadB Q) g dir))| ≤ rowCj q*Err := by
  intro Fr delta Q g dir Err
  have hb := hd.2.2.2.2.2.2.2.2.1 a
  obtain ⟨hdet, hcent, hmat, hsize, hRd, hRc, hAm, hFm, hfmt, hline, hinc, hknown⟩ := hb.2.1
  have hqFr : 0 < Fr.q := by dsimp only [Fr, AtlasData.frameOf]; positivity
  have hD : IsUnit Fr.D.det := isUnit_iff_ne_zero.mpr hdet
  have hdelta : 0 < delta := by dsimp only [delta, δ]; positivity
  have hBw : 0 < B (γ (d.Χ a)) := hB _
  have hQ : Q.totalDegree ≤ 2 := (test_degree Fr delta _ _).trans hRd
  have hqb := quadB_degree Q hQ
  have hg : g.totalDegree ≤ q := base_degree Fr delta _ _ hRd _ hb.2.2.2.2.2.2.1 hq center
  have htime (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      Fr.t₀+Fr.q*τ ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
        (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
    have hend : ((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i = Fr.t₀+Fr.q := by
      dsimp only [Fr, AtlasData.frameOf]
      ring
    rw [hend]
    change Fr.t₀+Fr.q*τ ∈ Icc Fr.t₀ (Fr.t₀+Fr.q)
    constructor <;> nlinarith [hτ.1, hτ.2]
  let z₀ := TrajectoryPlaneTemplates.nativeBase Fr l 0
  let x₀ := (B (γ (d.Χ a))/delta)*(Fr.normTraj l).2 2
  let x₁ := (B (γ (d.Χ a))/delta)*(Fr.normTraj l).2 5
  have hz (τ : ℝ) : (fun i => z₀ i+τ*dir i) = TrajectoryPlaneTemplates.nativeBase Fr l τ := by
    simpa only [sub_zero] using (TrajectoryPlaneTemplates.nativeBase_row Fr l τ 0).symm
  have hx (τ : ℝ) : (B (γ (d.Χ a))/delta)*
      ((Fr.normTraj l).2 2+τ*(Fr.normTraj l).2 5) = x₀+τ*x₁ := by
    dsimp only [x₀, x₁]
    ring
  have hpnt (τ : ℝ) : Fin.snoc (fun i => z₀ i+τ*dir i) (x₀+τ*x₁) =
      HiddenNative.point Fr delta (B (γ (d.Χ a))) l τ := by
    rw [point_snoc, hz, hx]
  have hU (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      |eval (fun i => z₀ i+τ*dir i) (quadB Q)+2*quadA Q*(x₀+τ*x₁)| ≤ Nk^α := by
    have hh := eval_test_hidden Fr hqFr.ne' hD hdelta.ne' hBw.ne' (R (d.Χ a)) l τ
    rw [← hpnt τ, eval_quad_hidden Q hQ] at hh
    rw [hh, abs_mul, abs_of_pos (inv_pos.mpr hBw)]
    have hraw := ((hline l hl).2.2 _ (htime τ hτ)).2.2.1
    calc
      _ ≤ (B (γ (d.Χ a)))⁻¹*(Nk^α*B (γ (d.Χ a))) :=
        mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hBw.le)
      _ = Nk^α := by field_simp
  have ha : |quadA Q| ≤ Nk^α := by
    have hh := eval_test_hidden_twice Fr hqFr.ne' hD hdelta.ne' hBw.ne' (R (d.Χ a)) l 0
    rw [eval_quad_hidden_twice Q hQ] at hh
    have hraw := ((hline l hl).2.2 _ (htime 0 ⟨le_rfl, zero_le_one⟩)).2.2.2
    have h2 : |2*quadA Q| ≤ Nk^α := calc
      _ = |delta/(B (γ (d.Χ a)))^2*
          eval (graphPoint l (Fr.t₀+Fr.q*0)) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (R (d.Χ a))))| :=
        congrArg abs hh
      _ = delta/(B (γ (d.Χ a)))^2*|eval (graphPoint l (Fr.t₀+Fr.q*0))
          (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (R (d.Χ a))))| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ delta/(B (γ (d.Χ a)))^2*(Nk^α*(B (γ (d.Χ a)))^2/delta) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = Nk^α := by field_simp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith [abs_nonneg (quadA Q)]
  have hFit (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      |eval (fun i => z₀ i+τ*dir i) g+quadA Q*(x₀+τ*x₁)^2+
        eval (fun i => z₀ i+τ*dir i) (quadB Q)*(x₀+τ*x₁)-0| ≤
          error/delta := by
    have heq := eval_base_equation Fr hqFr.ne' hD hdelta.ne' hBw.ne' (R (d.Χ a)) hRd (d.P₂ a) center l τ
    dsimp only at heq
    rw [hx, ← hz] at heq
    have hraw := hfit (Fr.t₀+Fr.q*τ) (htime τ hτ)
    change |eval (graphPoint l (Fr.t₀+Fr.q*τ)) (R (d.Χ a))-
      eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*τ) i.castSucc) (d.P₂ a)-center| ≤
        error at hraw
    calc
      _ = |delta⁻¹*(eval (graphPoint l (Fr.t₀+Fr.q*τ)) (R (d.Χ a))-
          eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*τ) i.castSucc) (d.P₂ a)-center)| := by
        congr 1
        linear_combination heq
      _ = delta⁻¹*|eval (graphPoint l (Fr.t₀+Fr.q*τ)) (R (d.Χ a))-
          eval (fun i : Fin 3 => graphPoint l (Fr.t₀+Fr.q*τ) i.castSucc) (d.P₂ a)-center| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hdelta)]
      _ ≤ delta⁻¹*error := mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = _ := by ring
  have hε : 0 ≤ error/delta :=
    (abs_nonneg _).trans (hFit 0 ⟨le_rfl, zero_le_one⟩)
  have hKernel :=
    (Classical.choose_spec (Classical.choose_spec (exists_clearedRow_first_jet_bound (q+2)))).2.2
  have hdeg := residual_line_degree (quadA Q) (quadB Q) g hqb hg z₀ dir x₀ x₁
  intro τ hτ
  have hh := hKernel (quadA Q) (quadB Q) g hqb (hqb.trans (by omega)) (hg.trans (by omega))
    z₀ dir x₀ x₁ 0 (error/delta) 0 (Nk^α) (Nk^α)
    hdeg hε (by simp) ha hFit hU τ hτ
  simpa only [hz, Err, rowCm, rowCj] using hh


set_option maxHeartbeats 400000 in
/-- The own-intercept API follows from the common-center row bound with
its original whole-block fit error. -/
theorem AtlasData.Valid.native_cleared_rows
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) (l : Ln) (hl : l ∈ d.A₂ a) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    let Q := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
    let cl := OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) Fr.t₀ l
    let g := HiddenNative.base Fr delta (B (γ (d.Χ a))) (R (d.Χ a)) (d.P₂ a) cl
    let dir := TrajectoryPlaneTemplates.nativeDirection Fr l
    let Err := rowBound (rowCm q) (Nk^α) (Nk^α) (d.originalFitError Nk r T α e/delta) 0
    ∀ τ ∈ Icc (0 : ℝ) 1,
      |eval (TrajectoryPlaneTemplates.nativeBase Fr l τ) (clearedRow (quadA Q) (quadB Q) g dir)| ≤ Err ∧
      |eval (TrajectoryPlaneTemplates.nativeBase Fr l τ)
        (Submission.Lib.K4CubicTests.polynomialDirectionalDerivative dir
          (clearedRow (quadA Q) (quadB Q) g dir))| ≤ rowCj q*Err := by
  exact hd.native_cleared_rows_of_common_fit hq hN hB hj a l hl
    (OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) (d.frameOf T j a).t₀ l)
    (d.originalFitError Nk r T α e) (fun t ht =>
      hd.own_intercept_fit hj a l hl t (by
        rw [d.stripParent_end T γ j R hj a]
        exact ht))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
