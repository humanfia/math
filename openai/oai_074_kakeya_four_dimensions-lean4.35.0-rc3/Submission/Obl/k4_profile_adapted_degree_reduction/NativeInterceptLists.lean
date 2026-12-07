import Submission.Obl.k4_profile_adapted_degree_reduction.NativePolynomialEvents
import Submission.Obl.k4_profile_adapted_degree_reduction.BaseCellOscillation
import Submission.Obl.k4_profile_adapted_degree_reduction.JointInterceptLists
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeObservation
import Submission.Obl.k4_profile_adapted_degree_reduction.QuadraticSignalOscillation

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialGroupSources

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1000000 in
/-- Every actual original joint base/hidden-bin cell has a short coarse
own-intercept menu. Ambient coefficients determine only how fine to make
the ORIGINAL base grid; the list bound costs only the actual chart slack. -/
theorem AtlasData.Valid.exists_native_intercept_list_mesh
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂)
    {width : ℝ} (hw : 0 < width) (hwidth : width ≤ δ Nk (r d.i))
    (hfitWidth : d.originalFitError Nk r T α e ≤ width) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ coarseWidth : ℝ, width ≤ coarseWidth →
        ∃ lists : CompactGridCensus.Code → Finset ℤ,
          (∀ state, ((lists state).card : ℝ) ≤ 12*Nk^α+5) ∧
          ∀ p ∈ d.F₂ a,
            ⌊OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) (d.frameOf T j a).t₀ p.1/coarseWidth⌋ ∈
              lists (CompactGridCensus.code mesh
                (NativeObservation.transform (d.frameOf T j a)
                  (obs (B (γ (d.Χ a))) width p))) := by
  let Fr := d.frameOf T j a
  let Qn := Fr.normTest 1 (R (d.Χ a))
  let Pn := NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  let intercept : Ev → ℝ := fun p => OwnInterceptMenus.intercept (R (d.Χ a)) (d.P₂ a) Fr.t₀ p.1
  have hκ : 1 ≤ Nk^α := Real.one_le_rpow hN hα
  have hκ0 : 0 ≤ Nk^α := zero_le_one.trans hκ
  have hq : Fr.q ≠ 0 := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hD : IsUnit Fr.D.det := isUnit_iff_ne_zero.mpr hchart.1
  have hQdeg : Qn.totalDegree ≤ 2 :=
    (Fr.totalDegree_normTest_le 1 _).trans hchart.2.2.2.2.1
  have hQc : Continuous (fun zw : (Fin 3 → ℝ) × ℝ => eval (Fin.snoc zw.1 zw.2) Qn) :=
    Qn.continuous_eval.comp (Continuous.finSnoc (n := 3) (A := fun _ : Fin 4 => ℝ) continuous_fst continuous_snd)
  have hPc : Continuous (fun zw : (Fin 3 → ℝ) × ℝ => eval zw.1 Pn) := Pn.continuous_eval.comp continuous_fst
  obtain ⟨mQ,hmQ,hQosc⟩ := exists_mesh_for_base_oscillation _ hQc (2*Nk^α) (2*Nk^Mf) hw
  obtain ⟨mP,hmP,hPosc⟩ := exists_mesh_for_base_oscillation _ hPc (2*Nk^α) 0 hw
  have hbase p (hp : p ∈ d.F₂ a) : ∀ i, |NativeBaseLines.base Fr p i| ≤ 2*Nk^α := by
    have hh := (hd.native_event_bounds hN (fun w => (hB w).le) hα hj a p hp).2.2.2
    change ∀ i, |TrajectoryPlaneTemplates.nativeBase Fr p.1 ((p.2-Fr.t₀)/Fr.q) i| ≤ 2*Nk^α at hh
    rw [PacketBaseDiameter.nativeBase_eq_baseAt Fr hq p.1 p.2] at hh
    exact hh
  refine ⟨min mQ mP,lt_min hmQ hmP,?_⟩
  intro mesh hm hsmall coarseWidth hcoarse
  have hcoarse0 : 0 < coarseWidth := hw.trans_le hcoarse
  let state p := CompactGridCensus.code mesh (NativeObservation.transform Fr
    (obs (B (γ (d.Χ a))) width p))
  have hdiam p (hp : p ∈ d.F₂ a) p' (hp' : p' ∈ d.F₂ a) (heq : state p = state p') :
      |intercept p-intercept p'| ≤ (6*Nk^α)*coarseWidth := by
    change CompactGridCensus.code mesh (NativeObservation.transform Fr (obs (B (γ (d.Χ a))) width p)) =
      CompactGridCensus.code mesh (NativeObservation.transform Fr (obs (B (γ (d.Χ a))) width p')) at heq
    rw [NativeObservation.query_code_eq,NativeObservation.query_code_eq] at heq
    have hcell := congrArg (fun c : CompactGridCensus.Code => c.1) heq
    have hbin := congrArg (fun c : CompactGridCensus.Code => c.2) heq
    have hhidden : |graphPoint p.1 p.2 3-graphPoint p'.1 p'.2 3| ≤ width/B (γ (d.Χ a)) := by
      have hh := Int.abs_sub_lt_one_of_floor_eq_floor hbin
      rw [← sub_div,abs_div,abs_of_pos hw] at hh
      have hn := (div_le_one hw).mp hh.le
      rw [← mul_sub,abs_mul,abs_of_pos (hB _)] at hn
      exact (le_div_iff₀ (hB _)).mpr (by simpa only [mul_comm] using hn)
    have hbQ := hQosc mesh hm (hsmall.trans (min_le_left _ _))
      (fun i => NativeBaseLines.base Fr p i) (fun i => NativeBaseLines.base Fr p' i)
      (graphPoint p'.1 p'.2 3) (hbase p hp) (hbase p' hp')
      (hd.original_hidden_event_bound hj a p' hp') hcell
    have hbP := hPosc mesh hm (hsmall.trans (min_le_right _ _))
      (fun i => NativeBaseLines.base Fr p i) (fun i => NativeBaseLines.base Fr p' i)
      0 (hbase p hp) (hbase p' hp') (by simp) hcell
    have hn := hd.native_polynomial_event_bounds hj a p hp
    have hsignal := quadratic_signal_pair_bound Qn hQdeg
      (fun i => NativeBaseLines.base Fr p i) (fun i => NativeBaseLines.base Fr p' i)
      (graphPoint p.1 p.2 3) (graphPoint p'.1 p'.2 3)
      hκ0 (hB _) (by dsimp [δ]; positivity) hw.le hwidth hbQ hhidden hn.2.1 hn.2.2
    rw [NativeBaseLines.eval_native_test Fr hq hD,NativeBaseLines.eval_native_test Fr hq hD] at hsignal
    have hfit := hd.native_own_intercept_event_fit hj a p hp
    have hfit' := hd.native_own_intercept_event_fit hj a p' hp'
    have hinter : |intercept p-intercept p'| ≤ (2*Nk^α+4)*width := by
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp hsignal).1,(abs_le.mp hsignal).2,
        (abs_le.mp hbP).1,(abs_le.mp hbP).2,(abs_le.mp hfit).1,(abs_le.mp hfit).2,
        (abs_le.mp hfit').1,(abs_le.mp hfit').2,hfitWidth]
    calc
      _ ≤ (2*Nk^α+4)*width := hinter
      _ ≤ (6*Nk^α)*width := by nlinarith only [mul_nonneg (sub_nonneg.mpr hκ) hw.le]
      _ ≤ (6*Nk^α)*coarseWidth := mul_le_mul_of_nonneg_left hcoarse (by positivity)
  obtain ⟨lists,hlist,hknown⟩ :=
    Submission.Obl.k4_scalar_heavy_intercept_selection.intercept_bin_lists_of_diameter
      (d.F₂ a) state intercept hcoarse0 (by positivity : 0 ≤ 6*Nk^α) hdiam
  exact ⟨lists,fun state => by convert hlist state using 1 <;> ring,hknown⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
