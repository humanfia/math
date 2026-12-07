-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/EuclideanCoordinates.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/FiniteOrder.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Mixed.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/LinearEquiv.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Spacetime.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/SpacetimeRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import Submission.DG.Analysis.Sobolev.Manifold.Embedding.Iterated
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivativeProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Submission.DG.Analysis.Sobolev.Euclidean.WeakPartialTree

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/EuclideanCoordinates.lean ======
section


noncomputable section

open MeasureTheory

namespace EuclideanSpace

variable (d : ℕ)

def finSuccEquivProd : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + 1) => ℝ)).trans
    ((Fin.consEquivL ℝ (fun _ : Fin (d + 1) => ℝ)).symm.trans
      (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm))

theorem finSuccEquivProd_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    finSuccEquivProd d x = (x 0, WithLp.toLp 2 (fun i => x i.succ)) := rfl

theorem measurePreserving_finSuccEquivProd : MeasurePreserving (finSuccEquivProd d) := by
  have h₁ := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  convert h₃.comp (h₂.comp h₁) using 1
  · funext x
    simp [finSuccEquivProd_apply, Function.comp_def, MeasurableEquiv.piFinSuccAbove]
    rfl

theorem finSuccEquivProd_single_zero :
    finSuccEquivProd d (EuclideanSpace.single 0 1) = (1, 0) := by
  rw [finSuccEquivProd_apply]
  ext i <;> simp

theorem finSuccEquivProd_single_succ (i : Fin d) :
    finSuccEquivProd d (EuclideanSpace.single i.succ 1) =
      (0, EuclideanSpace.single i 1) := by
  rw [finSuccEquivProd_apply]
  ext j <;> simp

end EuclideanSpace

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/EuclideanCoordinates.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/FiniteOrder.lean ======
section


noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace EuclideanIteratedEmbedding

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem exists_cutoff_ball
    {x₀ : EuN} {R : ℝ} (hR : 0 < R) :
    ∃ χ : EuN → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      Set.range χ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.closedBall x₀ R, χ x = 1) ∧
      tsupport χ ⊆ Metric.closedBall x₀ (3 * R / 2) := by
  classical
  have hδ_pos : (0 : ℝ) < R / 4 := by linarith
  have hclosed : IsClosed (Metric.closedBall x₀ R) := Metric.isClosed_closedBall
  have hopen_thick :
      IsOpen (Metric.thickening (R / 4) (Metric.closedBall x₀ R)) :=
    isOpen_thickening
  have hsub : Metric.closedBall x₀ R ⊆
      Metric.thickening (R / 4) (Metric.closedBall x₀ R) :=
    Metric.self_subset_thickening hδ_pos _
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ EuN)
      (s := Metric.thickening (R / 4) (Metric.closedBall x₀ R))
      (t := Metric.closedBall x₀ R)
      hopen_thick hclosed hsub with
    ⟨χ, hχ_smooth, hχ_range, hχ_support, hχ_one_iff⟩
  have h_support_in_closedBall :
      tsupport χ ⊆ Metric.closedBall x₀ (3 * R / 2) := by
    have h_closed : IsClosed (Metric.closedBall x₀ (3 * R / 2)) :=
      Metric.isClosed_closedBall
    rw [tsupport, hχ_support]
    refine closure_minimal ?_ h_closed
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    rcases hy with ⟨z, hz_mem, hyz⟩
    rw [Metric.mem_closedBall] at hz_mem ⊢
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
      _ ≤ R / 4 + R := by
          have hyz_le : dist y z ≤ R / 4 := le_of_lt hyz
          linarith
      _ ≤ 3 * R / 2 := by linarith
  refine ⟨χ, contMDiff_iff_contDiff.mp hχ_smooth, ?_, hχ_range, ?_,
    h_support_in_closedBall⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R / 2)) ?_
    exact (subset_tsupport _).trans h_support_in_closedBall
  · intro x hx
    exact (hχ_one_iff x).1 hx

omit [NeZero d] in
private lemma exists_uniform_iteratedFDeriv_bound
    {χ : EuN → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_compact : HasCompactSupport χ)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x : EuN, ‖iteratedFDeriv ℝ j χ x‖ ≤ C := by
  classical
  have h_per_j : ∀ j, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ x : EuN, ‖iteratedFDeriv ℝ j χ x‖ ≤ Cj := by
    intro j
    have h_cont : Continuous (fun x : EuN => iteratedFDeriv ℝ j χ x) :=
      hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have h_support : HasCompactSupport (fun x : EuN => iteratedFDeriv ℝ j χ x) :=
      hχ_compact.iteratedFDeriv (𝕜 := ℝ) j
    obtain ⟨Mj, hMj⟩ := h_support.exists_bound_of_continuous h_cont
    exact ⟨max 0 Mj, le_max_left _ _, fun x => (hMj x).trans (le_max_right _ _)⟩
  let Cj : ℕ → ℝ := fun j => Classical.choose (h_per_j j)
  have hCj_nn : ∀ j, 0 ≤ Cj j := fun j => (Classical.choose_spec (h_per_j j)).1
  have hCj_bound : ∀ j, ∀ x : EuN, ‖iteratedFDeriv ℝ j χ x‖ ≤ Cj j := fun j =>
    (Classical.choose_spec (h_per_j j)).2
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty Cj
  have hC_ge : ∀ j ∈ Finset.range (m + 1), Cj j ≤ C := fun j hj =>
    Finset.le_sup' Cj hj
  refine ⟨C, le_trans (hCj_nn 0)
    (hC_ge 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))), ?_⟩
  intro j hj x
  exact le_trans (hCj_bound j x)
    (hC_ge j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

omit [NeZero d] in
private lemma cutoff_memWkp_two
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {χ : EuN → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_compact : HasCompactSupport χ)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    (k : ℕ) (hu : MemWkp (d := d) k 2 u Ω) :
    MemWkp (d := d) k 2 (fun x => χ x * u x) (Metric.ball x₀ (2 * R)) := by
  have h2R_pos : (0 : ℝ) < 2 * R := by linarith
  have hball_open : IsOpen (Metric.ball x₀ (2 * R)) := Metric.isOpen_ball
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hu_ball : MemWkp (d := d) k 2 u (Metric.ball x₀ (2 * R)) :=
    MemWkp.mono_set (d := d) hp_one hball_open hball hu
  obtain ⟨C, _hC_nn, hC_bound⟩ :=
    exists_uniform_iteratedFDeriv_bound (d := d) hχ hχ_compact k
  have hχ_bound : ∀ j ≤ k, ∀ x ∈ Metric.ball x₀ (2 * R),
      ‖iteratedFDeriv ℝ j χ x‖ ≤ C := fun j hj x _ => hC_bound j hj x
  exact MemWkp.smul_smooth_bounded (d := d) k hp_one hball_open hχ hχ_bound hu_ball

private theorem tower_to_supercritical
    {Ω : Set EuN} (hΩ_open : IsOpen Ω) (m : ℕ) :
    ∀ (s : ℕ) {p : ℝ}, 1 ≤ p →
      RegularExponent.IsRegular (d : ℝ) p (s + 1) →
      (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p →
      ∀ {f : EuN → ℝ}, HasCompactSupport f → tsupport f ⊆ Ω →
        MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p) f Ω →
          ∃ q : ℝ, 1 ≤ q ∧ (d : ℝ) < q ∧
            MemWkp (d := d) (m + 1) (ENNReal.ofReal q) f Ω := by
  intro s
  induction s with
  | zero =>
      intro p hp_one _hreg hkp f _hf_compact _hf_support hf
      have hp_dim : (d : ℝ) < p := by
        have : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [this, one_mul] at hkp
        exact hkp
      exact ⟨p, hp_one, hp_dim, by simpa using hf⟩
  | succ s ih =>
      intro p hp_one hreg hkp f hf_compact hf_support hf
      have hp_ne_d : p ≠ (d : ℝ) := hreg.p_ne_n_of_one_le (by omega)
      rcases lt_or_gt_of_ne hp_ne_d with hp_lt | hp_gt
      · have hp_pos : 0 < p := by linarith
        have hf' : MemWkp (d := d) ((m + 1 + s) + 1) (ENNReal.ofReal p) f Ω := by
          have h_idx : m + 1 + (s + 1) = (m + 1 + s) + 1 := by ring
          rw [h_idx] at hf
          exact hf
        obtain ⟨h_mem_p1, _h_norm_p1⟩ :=
          TowerStep.MemWkp_subcritical_iterated (d := d) (m + 1 + s)
            hp_one hp_lt hΩ_open hf_compact hf_support hf'
        set p_1 : ℝ := (d : ℝ) * p / ((d : ℝ) - p) with hp_1_def
        have hd_pos : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
        have hd_p_pos : 0 < (d : ℝ) - p := by linarith
        have hp_1_ge_p : p ≤ p_1 := by
          rw [hp_1_def, le_div_iff₀ hd_p_pos]
          nlinarith [hp_pos]
        have hp_1_one : 1 ≤ p_1 := le_trans hp_one hp_1_ge_p
        have hkp_next : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * p_1 := by
          have h_form : (d : ℝ) < ((s + 1 : ℕ) + 1 : ℝ) * p := by
            have hkp_cast : ((s + 1 + 1 : ℕ) : ℝ) * p =
                ((s + 1 : ℕ) + 1 : ℝ) * p := by push_cast; ring
            rw [hkp_cast] at hkp
            exact hkp
          have h_id :=
            IterationCalc.kp1_real_gt_d_of_kp1p_gt_d d (s + 1) p hp_pos hp_lt h_form
          rw [hp_1_def]
          exact h_id
        have hreg_p_1 : RegularExponent.IsRegular (d : ℝ) p_1 (s + 1) := by
          rw [hp_1_def]
          exact hreg.tower_step hp_one hp_lt
        have h_mem_p1' : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p_1) f Ω := by
          rw [hp_1_def]; exact h_mem_p1
        exact ih hp_1_one hreg_p_1 hkp_next hf_compact hf_support h_mem_p1'
      · exact ⟨p, hp_one, hp_gt, MemWkp.le_of_le (by omega) hf⟩

private theorem exists_contDiff_m_rep_ball
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    (m s : ℕ) (hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * 2)
    (hu : MemWkp (d := d) (m + 1 + s) 2 u Ω) :
    ∃ f : EuN → ℝ,
      ContDiff ℝ m f ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
  classical
  have h2R_pos : (0 : ℝ) < 2 * R := by linarith
  have hball_open : IsOpen (Metric.ball x₀ (2 * R)) := Metric.isOpen_ball
  obtain ⟨χ, hχ_smooth, hχ_compact, _hχ_range, hχ_one, hχ_support⟩ :=
    exists_cutoff_ball (d := d) hR
  set v : EuN → ℝ := fun x => χ x * u x with hv_def
  have hv_memWkp : MemWkp (d := d) (m + 1 + s) 2 v (Metric.ball x₀ (2 * R)) :=
    cutoff_memWkp_two (d := d) hR hχ_smooth hχ_compact hball (m + 1 + s) hu
  have h_support_subset : Function.support v ⊆ Function.support χ := by
    intro x hx
    have hvx : v x ≠ 0 := hx
    intro hχx
    exact hvx (by simp [hv_def, hχx])
  have hv_support_subset_χ : tsupport v ⊆ tsupport χ := closure_mono h_support_subset
  have hv_support_closed : tsupport v ⊆ Metric.closedBall x₀ (3 * R / 2) :=
    hv_support_subset_χ.trans hχ_support
  have hcball_subset_ball :
      Metric.closedBall x₀ (3 * R / 2) ⊆ Metric.ball x₀ (2 * R) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hv_support_ball : tsupport v ⊆ Metric.ball x₀ (2 * R) :=
    hv_support_closed.trans hcball_subset_ball
  have hv_compact : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R / 2))
      ((subset_tsupport _).trans hv_support_closed)
  obtain ⟨p₀, hp₀_one, hp₀_lt, h_d_lt_kp₀, hp₀_regularity⟩ :=
    RegularExponent.exists_regular_exponent_below
      (d : ℝ) (s + 1) (by omega) (by norm_num : (1 : ℝ) < 2) hs
  have hv_mem_two : MemWkp (d := d) (m + 1 + s) 2 v
      (Metric.ball x₀ (2 * R)) := hv_memWkp
  have hp₀_le_two_enn : ENNReal.ofReal p₀ ≤ (2 : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.ofReal_natCast]; rfl]
    exact ENNReal.ofReal_le_ofReal hp₀_lt.le
  have hp₀_one_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₀ := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp₀_one
  have hv_mem_p₀ : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p₀) v
      (Metric.ball x₀ (2 * R)) :=
    EuclideanIteratedMonoExp.memWkp_mono_exponent_of_tsupport_subset (d := d)
      (m + 1 + s) hball_open Metric.isClosed_closedBall
      ((measure_closedBall_lt_top (x := x₀) (r := 3 * R / 2)).ne)
      hp₀_one_enn hp₀_le_two_enn hv_support_closed hv_mem_two
  obtain ⟨q, _hq_one, hq_dim, hv_mem_q⟩ :=
    tower_to_supercritical (d := d) hball_open m s hp₀_one hp₀_regularity
      h_d_lt_kp₀ hv_compact hv_support_ball hv_mem_p₀
  obtain ⟨f, hf_cdiff, hf_ae⟩ :=
    EuclideanMorrey.morrey_iteratedFDeriv_representative (d := d) (p := q)
      (x₀ := x₀) (R := 2 * R) (u := v) hq_dim h2R_pos m hv_mem_q
  refine ⟨f, hf_cdiff, ?_⟩
  have h_ball_eq : Metric.ball x₀ (2 * R / 4) = Metric.ball x₀ (R / 2) := by
    congr 1; ring
  have hu_eq_v : u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] v := by
    refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mpr ?_
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hx_closed : x ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_ball] at hx
      rw [Metric.mem_closedBall]
      linarith
    simp only [hv_def, hχ_one x hx_closed, one_mul]
  have hv_eq_f : v =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
    rw [← h_ball_eq]
    exact hf_ae
  exact hu_eq_v.trans hv_eq_f

private theorem exists_contDiffOn_rep_nhd_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) {x : EuN} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ f : EuN → ℝ,
        ContDiffOn ℝ m f (Metric.ball x r) ∧
        u =ᵐ[volume.restrict (Metric.ball x r)] f := by
  have hmk : m < k := by
    exact_mod_cast (show (m : ℝ) < k by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  let s := k - m - 1
  have hks : m + 1 + s = k := by dsimp [s]; omega
  have hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * 2 := by
    have hcast : (m : ℝ) + 1 + (s : ℝ) = (k : ℝ) := by exact_mod_cast hks
    push_cast
    linarith
  obtain ⟨ρ, hρ_pos, hρ_subset⟩ := Metric.isOpen_iff.mp hΩ x hx
  set R : ℝ := ρ / 4 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith
  have hball_subset : Metric.ball x (2 * R) ⊆ Ω := by
    intro y hy
    refine hρ_subset ?_
    rw [Metric.mem_ball] at hy ⊢
    have h2R : 2 * R ≤ ρ := by rw [hR_def]; linarith
    exact lt_of_lt_of_le hy h2R
  obtain ⟨f, hf, hfae⟩ :=
    exists_contDiff_m_rep_ball (d := d) hR_pos hball_subset m s hs (hks.symm ▸ hu)
  exact ⟨R / 2, by linarith, fun y hy => hball_subset (by
    rw [Metric.mem_ball] at hy ⊢; linarith), f, hf.contDiffOn, hfae⟩

private theorem exists_contDiffOn_ae_eq_of_memWkp_two_of_neZero
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ∃ u_smooth : EuN → ℝ,
      ContDiffOn ℝ m u_smooth Ω ∧
      u =ᵐ[volume.restrict Ω] u_smooth := by
  classical
  have h_choice : ∀ x : Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : EuN) r ⊆ Ω ∧
      ∃ f : EuN → ℝ,
        ContDiffOn ℝ m f (Metric.ball (x : EuN) r) ∧
        u =ᵐ[volume.restrict (Metric.ball (x : EuN) r)] f := fun x =>
    exists_contDiffOn_rep_nhd_of_memWkp_two (d := d) hΩ hkm hu x.2
  choose rad hrad_pos hball_subset frep hfrep_cdiff hfrep_ae using h_choice
  set S : Ω → Set EuN := fun x => Metric.ball (x : EuN) (rad x) with hS_def
  have hS_open : ∀ x : Ω, IsOpen (S x) := fun x => Metric.isOpen_ball
  have hS_subset : ∀ x : Ω, S x ⊆ Ω := hball_subset
  have hx_mem_S : ∀ x : Ω, (x : EuN) ∈ S x := fun x => by
    rw [hS_def]; exact Metric.mem_ball_self (hrad_pos x)
  have hΩ_subset_iUnion : Ω ⊆ ⋃ x : Ω, S x := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem_S ⟨y, hy⟩⟩
  have hfrep_cont : ∀ x : Ω, ContinuousOn (frep x) (S x) := fun x =>
    (hfrep_cdiff x).continuousOn
  have h_consistent : ∀ (x y : Ω) (z : EuN) (hzx : z ∈ S x) (hzy : z ∈ S y),
      frep x z = frep y z := by
    intro x y z hzx hzy
    set W : Set EuN := S x ∩ S y with hW_def
    have hW_open : IsOpen W := (hS_open x).inter (hS_open y)
    have hW_sub_x : W ⊆ S x := Set.inter_subset_left
    have hW_sub_y : W ⊆ S y := Set.inter_subset_right
    have hae_x : u =ᵐ[volume.restrict W] frep x :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_x (hfrep_ae x)
    have hae_y : u =ᵐ[volume.restrict W] frep y :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_y (hfrep_ae y)
    have hae_xy : frep x =ᵐ[volume.restrict W] frep y := (hae_x.symm).trans hae_y
    have h_eqOn : Set.EqOn (frep x) (frep y) W :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae_xy hW_open
        ((hfrep_cont x).mono hW_sub_x) ((hfrep_cont y).mono hW_sub_y)
    exact h_eqOn ⟨hzx, hzy⟩
  set gΩ : ↥Ω → ℝ :=
    Set.iUnionLift S (fun x z => frep x (z : EuN))
      (fun x y z hzx hzy => h_consistent x y z hzx hzy) Ω hΩ_subset_iUnion
    with hgΩ_def
  set u_smooth : EuN → ℝ := fun y => if h : y ∈ Ω then gΩ ⟨y, h⟩ else 0
    with hu_smooth_def
  have h_u_smooth_eq : ∀ (x : Ω) (z : EuN), z ∈ S x →
      u_smooth z = frep x z := by
    intro x z hz
    have hz_Ω : z ∈ Ω := hS_subset x hz
    have h_lift : gΩ ⟨z, hz_Ω⟩ = frep x (z : EuN) :=
      Set.iUnionLift_of_mem (S := S) (T := (Ω : Set EuN)) ⟨z, hz_Ω⟩ hz
    rw [hu_smooth_def]
    simp only [hz_Ω, dite_eq_left]
    exact h_lift
  refine ⟨u_smooth, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn ?_
    intro y hy
    refine ⟨S ⟨y, hy⟩, hS_open ⟨y, hy⟩, hx_mem_S ⟨y, hy⟩, ?_⟩
    refine ((hfrep_cdiff ⟨y, hy⟩).mono (Set.inter_subset_right)).congr ?_
    intro z hz
    exact h_u_smooth_eq ⟨y, hy⟩ z hz.2
  · obtain ⟨T, hT_countable, hT_cover⟩ :=
      TopologicalSpace.isOpen_iUnion_countable S hS_open
    have hΩ_sub_biUnion : Ω ⊆ ⋃ x ∈ T, S x := by
      rw [hT_cover]; exact hΩ_subset_iUnion
    have hae_each : ∀ x ∈ T, u =ᵐ[volume.restrict (S x)] u_smooth := by
      intro x _hxT
      have h1 : u =ᵐ[volume.restrict (S x)] frep x := hfrep_ae x
      refine h1.trans ?_
      refine (ae_restrict_iff' (hS_open x).measurableSet).mpr ?_
      exact Filter.Eventually.of_forall fun z hz => (h_u_smooth_eq x z hz).symm
    have hae_biUnion :
        u =ᵐ[volume.restrict (⋃ x ∈ T, S x)] u_smooth :=
      (MeasureTheory.ae_eq_restrict_biUnion_iff S hT_countable u u_smooth).mpr
        hae_each
    exact hae_biUnion.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hΩ_sub_biUnion le_rfl))

omit [NeZero d] in
theorem exists_contDiffOn_ae_eq_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ∃ v : EuN → ℝ, ContDiffOn ℝ m v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  by_cases hd : d = 0
  · subst d
    have heq : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    exact ⟨u, heq ▸ contDiffOn_const, EventuallyEq.rfl⟩
  · let : NeZero d := ⟨hd⟩
    exact exists_contDiffOn_ae_eq_of_memWkp_two_of_neZero hΩ hkm hu

omit [NeZero d] in
theorem contDiffOn_of_continuousOn_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k) (hu_cont : ContinuousOn u Ω)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ContDiffOn ℝ m u Ω := by
  obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_memWkp_two hΩ hkm hu
  exact hv.congr (Measure.eqOn_open_of_ae_eq huv hΩ hu_cont hv.continuousOn)

end EuclideanIteratedEmbedding
end Sobolev
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/FiniteOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Mixed.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private def mixedJetIndex : (n : ℕ) → (Fin n → Fin (d + 1)) →
    (ℕ × (Σ r : ℕ, Fin r → Fin d))
  | 0, _ => ⟨0, 0, fun i => Fin.elim0 i⟩
  | n + 1, α =>
      let z := mixedJetIndex n (Fin.tail α)
      Fin.cases ⟨z.1 + 1, z.2.1, z.2.2⟩
        (fun i => ⟨z.1, z.2.1 + 1, Fin.cons i z.2.2⟩) (α 0)

private theorem mixedJetIndex_add (n : ℕ) (α : Fin n → Fin (d + 1)) :
    (mixedJetIndex n α).1 + (mixedJetIndex n α).2.1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hz := ih (Fin.tail α)
      unfold mixedJetIndex
      generalize h : α 0 = i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp only [Fin.cases_zero, Fin.cases_succ]
      · omega
      · omega

private theorem mixedJetIndex_cons_zero (n : ℕ) (α : Fin n → Fin (d + 1)) :
    mixedJetIndex (n + 1) (Fin.cons 0 α) =
      ⟨(mixedJetIndex n α).1 + 1, (mixedJetIndex n α).2⟩ := by
  conv_lhs => unfold mixedJetIndex
  rw [Fin.tail_cons, Fin.cons_zero]
  simp only [Fin.cases_zero]

private theorem mixedJetIndex_cons_succ (n : ℕ) (α : Fin n → Fin (d + 1)) (i : Fin d) :
    mixedJetIndex (n + 1) (Fin.cons i.succ α) =
      ⟨(mixedJetIndex n α).1,
        (mixedJetIndex n α).2.1 + 1, Fin.cons i (mixedJetIndex n α).2.2⟩ := by
  conv_lhs => unfold mixedJetIndex
  rw [Fin.tail_cons, Fin.cons_zero]
  simp only [Fin.cases_succ]

theorem exists_lp_mixed_weak_partial_tree
    {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} {Ω : Set E} (K : ℕ)
    (U : ℕ → ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspace : ∀ j n, j + n < K → ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => U j (n + 1) (Fin.cons i α) (t, x)) (fun x => U j n α (t, x)) Ω)
    (htime : ∀ j n, j + n < K → ∀ α (φ : ℝ × E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, U j n α q * fderiv ℝ φ q (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, U (j + 1) n α q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
    ∃ Y : ∀ n : ℕ, (Fin n → Fin (d + 1)) → Lp ℝ p ν,
      Y 0 (fun i => Fin.elim0 i) = U 0 0 (fun i => Fin.elim0 i) ∧
      ∀ n < K, ∀ α i (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Y n α q * fderiv ℝ φ q
          (Fin.cases (1, 0) (fun l => (0, EuclideanSpace.single l 1)) i) ∂ν) =
          -∫ q, Y (n + 1) (Fin.cons i α) q * φ q ∂ν := by
  intro ν
  let Y : ∀ n : ℕ, (Fin n → Fin (d + 1)) → Lp ℝ p ν := fun n α =>
    U (mixedJetIndex n α).1 (mixedJetIndex n α).2.1 (mixedJetIndex n α).2.2
  refine ⟨Y, rfl, ?_⟩
  intro n hn α i φ hφ hφc hφs
  have hbudget := mixedJetIndex_add n α
  have hYtime : Y (n + 1) (Fin.cons 0 α) =
      U ((mixedJetIndex n α).1 + 1) (mixedJetIndex n α).2.1 (mixedJetIndex n α).2.2 :=
    congrArg (fun z : ℕ × (Σ r : ℕ, Fin r → Fin d) => U z.1 z.2.1 z.2.2)
      (mixedJetIndex_cons_zero n α)
  have hYspace (i : Fin d) : Y (n + 1) (Fin.cons i.succ α) =
      U (mixedJetIndex n α).1 ((mixedJetIndex n α).2.1 + 1)
        (Fin.cons i (mixedJetIndex n α).2.2) :=
    congrArg (fun z : ℕ × (Σ r : ℕ, Fin r → Fin d) => U z.1 z.2.1 z.2.2)
      (mixedJetIndex_cons_succ n α i)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [hYtime]
    simpa only [Y, Fin.cases_zero] using
      htime (mixedJetIndex n α).1 (mixedJetIndex n α).2.1 (by omega)
        (mixedJetIndex n α).2.2 φ hφ hφc hφs
  · have h := integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp (Y n α)).locallyIntegrable hp)
      ((Lp.memLp (U (mixedJetIndex n α).1 ((mixedJetIndex n α).2.1 + 1)
        (Fin.cons i (mixedJetIndex n α).2.2))).locallyIntegrable hp)
      i (hspace (mixedJetIndex n α).1 (mixedJetIndex n α).2.1 (by omega)
        (mixedJetIndex n α).2.2 i) φ hφ hφc
      (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
    rw [hYspace]
    simpa only [Y, Fin.cases_succ] using h

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_mixed_weak_partial_tree_of_finite_time_trees
    {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} {Ω : Set E} (K : ℕ)
    (U : Fin (K + 1) → ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspace : ∀ j n, j.val + n < K → ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => U j (n + 1) (Fin.cons i α) (t, x)) (fun x => U j n α (t, x)) Ω)
    (htime : ∀ (j : Fin K) n, j.val + n < K → ∀ α (φ : ℝ × E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, U j.castSucc n α q * fderiv ℝ φ q (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, U j.succ n α q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
    ∃ Y : ∀ n : ℕ, (Fin n → Fin (d + 1)) → Lp ℝ p ν,
      Y 0 (fun i => Fin.elim0 i) = U 0 0 (fun i => Fin.elim0 i) ∧
      ∀ n < K, ∀ α i (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, Y n α q * fderiv ℝ φ q
          (Fin.cases (1, 0) (fun l => (0, EuclideanSpace.single l 1)) i) ∂ν) =
          -∫ q, Y (n + 1) (Fin.cons i α) q * φ q ∂ν := by
  intro ν
  classical
  let V : ℕ → ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p ν :=
    fun j n α => if hj : j < K + 1 then U ⟨j, hj⟩ n α else 0
  have hVspace j n (hjn : j + n < K) :
      ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv i
        (fun x => V j (n + 1) (Fin.cons i α) (t, x)) (fun x => V j n α (t, x)) Ω := by
    have hj : j < K + 1 := by omega
    simpa only [V, dite_eq_left hj] using hspace ⟨j, hj⟩ n hjn
  have hVtime j n (hjn : j + n < K) : ∀ α (φ : ℝ × E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, V j n α q * fderiv ℝ φ q (1, 0) ∂ν) =
        -∫ q, V (j + 1) n α q * φ q ∂ν := by
    have hj : j < K := by omega
    have hj₀ : j < K + 1 := by omega
    have hj₁ : j + 1 < K + 1 := by omega
    have hcast : (⟨j, hj⟩ : Fin K).castSucc = ⟨j, hj₀⟩ := Fin.ext rfl
    have hsucc : (⟨j, hj⟩ : Fin K).succ = ⟨j + 1, hj₁⟩ := Fin.ext rfl
    simpa only [V, dite_eq_left hj₀, dite_eq_left hj₁, hcast, hsucc] using htime ⟨j, hj⟩ n hjn
  obtain ⟨Y, hYzero, hYweak⟩ := exists_lp_mixed_weak_partial_tree hp K V hVspace hVtime
  refine ⟨Y, ?_, hYweak⟩
  have hz : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) = 0 := Fin.ext rfl
  simpa only [V, dite_eq_left (Nat.zero_lt_succ K), hz] using hYzero

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Mixed.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/LinearEquiv.lean ======
section


noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasWeakPartialDeriv_comp_continuousLinearEquiv
    (e : E ≃L[ℝ] F) {μ : Measure F} (he : MeasurePreserving e volume μ)
    {Ω : Set F} (i : Fin d) {u v : F → ℝ}
    (hweak : ∀ φ : F → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ q, u q * fderiv ℝ φ q (e (EuclideanSpace.single i 1)) ∂μ.restrict Ω) =
        -∫ q, v q * φ q ∂μ.restrict Ω) :
    DeGiorgi.HasWeakPartialDeriv i (v ∘ e) (u ∘ e) (e ⁻¹' Ω) := by
  intro φ hφ hφc hφs
  let ψ : F → ℝ := φ ∘ e.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp e.symm.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm.toHomeomorph
  have hψs : tsupport ψ ⊆ Ω := by
    intro y hy
    have hmem := hφs (tsupport_comp_subset_preimage φ e.symm.continuous hy)
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hmem
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hrestr := he.restrict_preimage_emb hemb Ω
  have hd (x : E) : fderiv ℝ ψ (e x) (e (EuclideanSpace.single i 1)) =
      fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    change fderiv ℝ (φ ∘ e.symm) (e x) (e (EuclideanSpace.single i 1)) = _
    rw [fderiv_comp _ (hφ.differentiable (by simp) _) e.symm.differentiableAt]
    rw [e.symm.hasFDerivAt.fderiv]
    simp
  have hleft := hrestr.integral_comp hemb
    (fun y => u y * fderiv ℝ ψ y (e (EuclideanSpace.single i 1)))
  have hright := hrestr.integral_comp hemb (fun y => v y * ψ y)
  simp only [hd] at hleft
  simp only [ψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at hright
  exact hleft.trans ((hweak ψ hψ hψc hψs).trans (congrArg Neg.neg hright.symm))

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/LinearEquiv.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Spacetime.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E₁" => EuclideanSpace ℝ (Fin (d + 1))

theorem exists_lp_spacetime_weak_partial_tree
    {p : ℝ≥0∞} {a b : ℝ} {Ω : Set E} (K : ℕ)
    (Y : ∀ n : ℕ, (Fin n → Fin (d + 1)) →
      Lp ℝ p ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hweak : ∀ n < K, ∀ α i (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, Y n α q * fderiv ℝ φ q
        (Fin.cases (1, 0) (fun l => (0, EuclideanSpace.single l 1)) i)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, Y (n + 1) (Fin.cons i α) q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    let e := EuclideanSpace.finSuccEquivProd d
    let Ω₁ := e ⁻¹' (Ioo a b ×ˢ Ω)
    ∃ Z : ∀ n : ℕ, (Fin n → Fin (d + 1)) → Lp ℝ p (volume.restrict Ω₁),
      (∀ n α, Z n α =ᵐ[volume.restrict Ω₁] (Y n α) ∘ e) ∧
      ∀ n < K, ∀ α i, DeGiorgi.HasWeakPartialDeriv i
        (Z (n + 1) (Fin.cons i α)) (Z n α) Ω₁ := by
  intro e Ω₁
  let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
  have hν : (volume : Measure (ℝ × E)).restrict (Ioo a b ×ˢ Ω) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have he : MeasurePreserving e (volume.restrict Ω₁) ν := by
    have h := (EuclideanSpace.measurePreserving_finSuccEquivProd d).restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo a b ×ˢ Ω)
    simpa only [hν] using h
  let Z : ∀ n : ℕ, (Fin n → Fin (d + 1)) → Lp ℝ p (volume.restrict Ω₁) :=
    fun n α => Lp.compMeasurePreserving e he (Y n α)
  have hZ (n : ℕ) (α : Fin n → Fin (d + 1)) :
      Z n α =ᵐ[volume.restrict Ω₁] (Y n α) ∘ e :=
    Lp.coeFn_compMeasurePreserving (Y n α) he
  refine ⟨Z, hZ, ?_⟩
  intro n hn α i
  have hdir : e (EuclideanSpace.single i 1) =
      Fin.cases (1, 0) (fun l => (0, EuclideanSpace.single l 1)) i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact EuclideanSpace.finSuccEquivProd_single_zero d
    · exact EuclideanSpace.finSuccEquivProd_single_succ d i
  have h := hasWeakPartialDeriv_comp_continuousLinearEquiv e
    (EuclideanSpace.measurePreserving_finSuccEquivProd d) i
    (u := Y n α) (v := Y (n + 1) (Fin.cons i α)) (by
      intro φ hφ hφc hφs
      change (∫ q, Y n α q * fderiv ℝ φ q (e (EuclideanSpace.single i 1))
        ∂(volume : Measure (ℝ × E)).restrict (Ioo a b ×ˢ Ω)) =
          -∫ q, Y (n + 1) (Fin.cons i α) q * φ q
            ∂(volume : Measure (ℝ × E)).restrict (Ioo a b ×ˢ Ω)
      rw [hν, hdir]
      exact hweak n hn α i φ hφ hφc hφs)
  exact h.congr_ae (hZ n α).symm (hZ (n + 1) (Fin.cons i α)).symm

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Spacetime.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/SpacetimeRegularity.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem contDiffOn_of_continuousOn_mixed_weak_partial_tree
    {a b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {m K : ℕ}
    (hKm : (m : ℝ) + (d + 1 : ℝ) / 2 < K)
    (u : ℝ × E → ℝ) (hu : ContinuousOn u (Ioo a b ×ˢ Ω))
    (Y : ∀ n : ℕ, (Fin n → Fin (d + 1)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hroot : Y 0 (fun i => Fin.elim0 i)
      =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u)
    (hweak : ∀ n < K, ∀ α i (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, Y n α q * fderiv ℝ φ q
        (Fin.cases (1, 0) (fun l => (0, EuclideanSpace.single l 1)) i)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, Y (n + 1) (Fin.cons i α) q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    ContDiffOn ℝ m u (Ioo a b ×ˢ Ω) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let Ω₁ := e ⁻¹' (Ioo a b ×ˢ Ω)
  have hΩ₁ : IsOpen Ω₁ := (isOpen_Ioo.prod hΩ).preimage e.continuous
  obtain ⟨Z, hZ, hZweak⟩ := exists_lp_spacetime_weak_partial_tree K Y hweak
  have hmem : MemWkp K 2 (Z 0 (fun i => Fin.elim0 i)) Ω₁ :=
    memWkp_of_finite_weak_partial_tree (by norm_num) hΩ₁ K
      (fun n α x => Z n α x) (fun n _ α => Lp.memLp (Z n α)) hZweak
  have hν : (volume : Measure (ℝ × E)).restrict (Ioo a b ×ˢ Ω) =
      (volume.restrict (Icc a b)).prod (volume.restrict Ω) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have he : MeasurePreserving e (volume.restrict Ω₁)
      ((volume.restrict (Icc a b)).prod (volume.restrict Ω)) := by
    have h := (EuclideanSpace.measurePreserving_finSuccEquivProd d).restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo a b ×ˢ Ω)
    simpa only [hν] using h
  have hzu : Z 0 (fun i => Fin.elim0 i) =ᵐ[volume.restrict Ω₁] u ∘ e :=
    (hZ 0 (fun i => Fin.elim0 i)).trans (he.quasiMeasurePreserving.ae hroot)
  have huMem : MemWkp K 2 (u ∘ e) Ω₁ :=
    (MemWkp_congr_ae (by norm_num) hΩ₁ hzu).mp hmem
  have huCont : ContinuousOn (u ∘ e) Ω₁ :=
    hu.comp e.continuous.continuousOn (fun _ hx => hx)
  have huDiff : ContDiffOn ℝ m (u ∘ e) Ω₁ :=
    EuclideanIteratedEmbedding.contDiffOn_of_continuousOn_of_memWkp_two
      hΩ₁ (by simpa only [Nat.cast_add, Nat.cast_one] using hKm) huCont huMem
  have hcomp := huDiff.comp e.symm.contDiff.contDiffOn
    (show MapsTo e.symm (Ioo a b ×ˢ Ω) Ω₁ from fun p hp => by
      simpa only [Ω₁, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hp)
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hcomp


theorem contDiffOn_of_continuousOn_finite_time_weak_partial_trees
    {a b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {m K : ℕ}
    (hKm : (m : ℝ) + (d + 1 : ℝ) / 2 < K)
    (u : ℝ × E → ℝ) (hu : ContinuousOn u (Ioo a b ×ˢ Ω))
    (U : Fin (K + 1) → ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hroot : U 0 0 (fun i => Fin.elim0 i)
      =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] u)
    (hspace : ∀ j n, j.val + n < K → ∀ α i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => U j (n + 1) (Fin.cons i α) (t, x)) (fun x => U j n α (t, x)) Ω)
    (htime : ∀ (j : Fin K) n, j.val + n < K → ∀ α (φ : ℝ × E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ q, U j.castSucc n α q * fderiv ℝ φ q (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ q, U j.succ n α q * φ q
          ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) :
    ContDiffOn ℝ m u (Ioo a b ×ˢ Ω) := by
  obtain ⟨Y, hYroot, hYweak⟩ := exists_lp_mixed_weak_partial_tree_of_finite_time_trees
    (by norm_num) K U hspace htime
  apply contDiffOn_of_continuousOn_mixed_weak_partial_tree hΩ hKm u hu Y _ hYweak
  simpa only [hYroot] using hroot

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/SpacetimeRegularity.lean ======
