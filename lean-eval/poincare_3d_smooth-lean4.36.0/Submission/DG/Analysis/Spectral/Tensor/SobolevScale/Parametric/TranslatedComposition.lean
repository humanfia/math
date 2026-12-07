-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/FunctionalAnalysis/ClosedBall.lean, DifferentialGeometry/Analysis/FunctionalAnalysis/ContinuousLinearMap/ClosedBall.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/VectorTimeComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/SimultaneousComposition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/TranslatedComposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Operator.NNNorm
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Parametric.TimeComposition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/FunctionalAnalysis/ClosedBall.lean ======
section


open scoped NNReal

namespace Metric

variable {X : Type*} [SeminormedAddGroup X]

def closedBallTranslate (h : X) {r R : ℝ} (hR : ‖h‖ + r ≤ R) :
    closedBall (0 : X) r → closedBall (0 : X) R := fun z =>
  ⟨h + z, by
    rw [mem_closedBall, dist_zero_right]
    have hz : ‖(z : X)‖ ≤ r := by
      simpa only [mem_closedBall, dist_zero_right] using z.property
    exact (norm_add_le _ _).trans ((add_le_add le_rfl hz).trans hR)⟩

@[simp] theorem closedBallTranslate_coe (h : X) {r R : ℝ} (hR : ‖h‖ + r ≤ R)
    (z : closedBall (0 : X) r) : (closedBallTranslate h hR z : X) = h + z := rfl

theorem isometry_closedBallTranslate (h : X) {r R : ℝ} (hR : ‖h‖ + r ≤ R) :
    Isometry (closedBallTranslate h hR) := by
  apply Isometry.of_dist_eq
  intro z w
  simp only [Subtype.dist_eq, closedBallTranslate_coe, dist_add_left]

end Metric

namespace LipschitzWith

variable {X Y T : Type*} [SeminormedAddGroup X] [PseudoMetricSpace Y]
  [PseudoMetricSpace T] {r R : ℝ} {C : ℝ≥0}
  {N : T × Metric.closedBall (0 : X) R → Y}

theorem prod_precomp_closedBallTranslate (hN : LipschitzWith C N)
    (h : X) (hR : ‖h‖ + r ≤ R) :
    LipschitzWith C
      (fun p : T × Metric.closedBall (0 : X) r => N (p.1, Metric.closedBallTranslate h hR p.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [Prod.dist_eq, Subtype.dist_eq, Metric.closedBallTranslate_coe,
    dist_add_left] using
    hN.dist_le_mul (p.1, Metric.closedBallTranslate h hR p.2)
      (q.1, Metric.closedBallTranslate h hR q.2)

theorem time_precomp_closedBallTranslate (hN : LipschitzWith C N)
    (h : X) (hR : ‖h‖ + r ≤ R) (t : T) :
    LipschitzWith C
      (fun z : Metric.closedBall (0 : X) r => N (t, Metric.closedBallTranslate h hR z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [Prod.dist_eq, dist_self, Subtype.dist_eq, Metric.closedBallTranslate_coe,
    dist_add_left, max_eq_right dist_nonneg] using
    hN.dist_le_mul (t, Metric.closedBallTranslate h hR z)
      (t, Metric.closedBallTranslate h hR w)

end LipschitzWith

namespace LipschitzWith

variable {X Y : Type*} [SeminormedAddGroup X] [SeminormedAddCommGroup Y]
  {r R : ℝ} {C : ℝ≥0} {N : ℝ × Metric.closedBall (0 : X) R → Y}

theorem norm_sub_origin_time_precomp_closedBallTranslate (hN : LipschitzWith C N)
    (h : X) (hh : ‖h‖ ≤ r) (hr : 0 ≤ r) (hR : 2 * r ≤ R)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) r) (z : Metric.closedBall (0 : X) r) :
    ‖N (t, Metric.closedBallTranslate h
      ((add_le_add hh le_rfl).trans (by simpa only [two_mul] using hR)) z) -
      N (0, ⟨0, Metric.mem_closedBall_self ((mul_nonneg zero_le_two hr).trans hR)⟩)‖ ≤
      C * (2 * r) := by
  have hz : ‖(z : X)‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  have hsp : ‖h + (z : X)‖ ≤ 2 * r := by
    simpa only [two_mul] using (norm_add_le _ _).trans (add_le_add hh hz)
  have htime : |t| ≤ 2 * r := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (le_mul_of_one_le_left hr (by norm_num))
  have hdist := hN.dist_le_mul
    (t, Metric.closedBallTranslate h
      ((add_le_add hh le_rfl).trans (by simpa only [two_mul] using hR)) z)
    (0, ⟨0, Metric.mem_closedBall_self ((mul_nonneg zero_le_two hr).trans hR)⟩)
  have hn : ‖N (t, Metric.closedBallTranslate h
      ((add_le_add hh le_rfl).trans (by simpa only [two_mul] using hR)) z) -
      N (0, ⟨0, Metric.mem_closedBall_self ((mul_nonneg zero_le_two hr).trans hR)⟩)‖ ≤
      C * max |t| ‖h + (z : X)‖ := by
    simpa only [Prod.dist_eq, Subtype.dist_eq, Metric.closedBallTranslate_coe,
      dist_zero_right, dist_eq_norm, sub_zero, Real.norm_eq_abs] using hdist
  exact hn.trans (mul_le_mul_of_nonneg_left (max_le htime hsp) C.coe_nonneg)

end LipschitzWith

namespace LipschitzWith

variable {X Y T : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [PseudoMetricSpace T] {r R : ℝ} {C : ℝ≥0}
  {N : T × Metric.closedBall (0 : X) R → Y}

theorem norm_sub_time_closedBallTranslate (hN : LipschitzWith C N)
    (h k : X) (hh : ‖h‖ + r ≤ R) (hk : ‖k‖ + r ≤ R)
    (t : T) (z : Metric.closedBall (0 : X) r) :
    ‖N (t, Metric.closedBallTranslate h hh z) - N (t, Metric.closedBallTranslate k hk z)‖ ≤
      C * ‖h - k‖ := by
  simpa only [Prod.dist_eq, dist_self, Subtype.dist_eq, Metric.closedBallTranslate_coe,
    dist_add_right, max_eq_right dist_nonneg, dist_eq_norm,
    add_sub_add_right_eq_sub, max_eq_right (norm_nonneg _)] using
    hN.dist_le_mul (t, Metric.closedBallTranslate h hh z)
      (t, Metric.closedBallTranslate k hk z)

end LipschitzWith
end
-- ====== end DifferentialGeometry/Analysis/FunctionalAnalysis/ClosedBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/FunctionalAnalysis/ContinuousLinearMap/ClosedBall.lean ======
section


noncomputable section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 L V : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup L] [NormedSpace 𝕜 L]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

def closedBallMap (J : L →L[𝕜] V) {r R : ℝ} (hR : ‖J‖ * r ≤ R) :
    Metric.closedBall (0 : L) r → Metric.closedBall (0 : V) R := fun u =>
  ⟨J u, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu : ‖(u : L)‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using u.2
    exact (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg J)).trans hR)⟩

@[simp] theorem closedBallMap_coe (J : L →L[𝕜] V) {r R : ℝ} (hR : ‖J‖ * r ≤ R)
    (u : Metric.closedBall (0 : L) r) : (J.closedBallMap hR u : V) = J u := rfl

theorem lipschitzWith_closedBallMap (J : L →L[𝕜] V) {r R : ℝ} (hR : ‖J‖ * r ≤ R) :
    LipschitzWith ‖J‖₊ (J.closedBallMap hR) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (J (u : L)) (J (v : L)) ≤ ‖J‖ * dist (u : L) (v : L)
  exact J.dist_le_opNorm _ _

theorem exists_pos_norm_mul_le (J : L →L[𝕜] V) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ‖J‖ * r ≤ R := by
  obtain ⟨s, hs, hsJ⟩ := exists_pos_mul_lt hR ‖J‖
  refine ⟨min s R, lt_min hs hR, min_le_right _ _, ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg J)).trans hsJ.le

end ContinuousLinearMap

namespace LipschitzWith

variable {𝕜 L V A T : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup L] [NormedSpace 𝕜 L]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [PseudoMetricSpace A] [PseudoMetricSpace T]
  {r R : ℝ} {C : ℝ≥0}
  {N : T × Metric.closedBall (0 : V) R → A}

theorem prod_precomp_closedBall (hN : LipschitzWith C N)
    (J : L →L[𝕜] V) (hR : ‖J‖ * r ≤ R) :
    LipschitzWith (C * (1 + ‖J‖₊))
      (fun p : T × Metric.closedBall (0 : L) r => N (p.1, J.closedBallMap hR p.2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have hn := hN.dist_le_mul (p.1, J.closedBallMap hR p.2) (q.1, J.closedBallMap hR q.2)
  have hj := (J.lipschitzWith_closedBallMap hR).dist_le_mul p.2 q.2
  have ht : dist p.1 q.1 ≤ (1 + ‖J‖) * max (dist p.1 q.1) (dist p.2 q.2) := by
    calc
      _ ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _
      _ ≤ (1 + ‖J‖) * max (dist p.1 q.1) (dist p.2 q.2) := by
        exact le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _))
          (le_add_of_nonneg_right (norm_nonneg J))
  have hu : dist (J.closedBallMap hR p.2) (J.closedBallMap hR q.2) ≤
      (1 + ‖J‖) * max (dist p.1 q.1) (dist p.2 q.2) := by
    calc
      _ ≤ ‖J‖ * dist p.2 q.2 := hj
      _ ≤ ‖J‖ * max (dist p.1 q.1) (dist p.2 q.2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg J)
      _ ≤ (1 + ‖J‖) * max (dist p.1 q.1) (dist p.2 q.2) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (le_trans dist_nonneg (le_max_left _ _))
  calc
    dist _ _ ≤ C * max (dist p.1 q.1)
        (dist (J.closedBallMap hR p.2) (J.closedBallMap hR q.2)) := by
      simpa only [Prod.dist_eq] using hn
    _ ≤ C * ((1 + ‖J‖) * max (dist p.1 q.1) (dist p.2 q.2)) :=
      mul_le_mul_of_nonneg_left (max_le ht hu) C.coe_nonneg
    _ = (C * (1 + ‖J‖₊)) * dist p q := by
      simp only [coe_nnnorm, Prod.dist_eq, mul_assoc]

end LipschitzWith

namespace LipschitzWith

variable {𝕜 L V A : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup L] [NormedSpace 𝕜 L]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup A]
  {r R : ℝ} {C : ℝ≥0}
  {N : ℝ × Metric.closedBall (0 : V) R → A}

theorem norm_sub_time_precomp_closedBall (hN : LipschitzWith C N)
    (J : L →L[𝕜] V) (hR : ‖J‖ * r ≤ R)
    (t : ℝ) (u v : Metric.closedBall (0 : L) r) :
    ‖N (t, J.closedBallMap hR u) - N (t, J.closedBallMap hR v)‖ ≤
      C * ‖J ((u : L) - (v : L))‖ := by
  have h := hN.dist_le_mul (t, J.closedBallMap hR u) (t, J.closedBallMap hR v)
  rw [Prod.dist_eq] at h
  simpa only [dist_self, max_eq_right (norm_nonneg _), Subtype.dist_eq,
    dist_eq_norm, ContinuousLinearMap.closedBallMap_coe, map_sub] using h

theorem norm_sub_origin_time_precomp_closedBall_le_max (hN : LipschitzWith C N)
    (J : L →L[𝕜] V) (hr : 0 ≤ r) (hR : ‖J‖ * r ≤ R)
    (t : ℝ) (u : Metric.closedBall (0 : L) r) :
    ‖N (t, J.closedBallMap hR u) -
      N (0, J.closedBallMap hR ⟨0, Metric.mem_closedBall_self hr⟩)‖ ≤
      C * max |t| ‖J (u : L)‖ := by
  simpa only [Prod.dist_eq, Subtype.dist_eq, ContinuousLinearMap.closedBallMap_coe,
    map_zero, dist_eq_norm, sub_zero, Real.norm_eq_abs] using
      hN.dist_le_mul (t, J.closedBallMap hR u)
        (0, J.closedBallMap hR ⟨0, Metric.mem_closedBall_self hr⟩)

theorem norm_sub_origin_time_precomp_closedBall (hN : LipschitzWith C N)
    (J : L →L[𝕜] V) (hr : 0 ≤ r) (hR : ‖J‖ * r ≤ R)
    (t : ℝ) (u : Metric.closedBall (0 : L) r) :
    ‖N (t, J.closedBallMap hR u) -
      N (0, J.closedBallMap hR ⟨0, Metric.mem_closedBall_self hr⟩)‖ ≤
      C * (|t| + ‖J‖ * ‖(u : L)‖) := by
  refine (hN.norm_sub_origin_time_precomp_closedBall_le_max J hr hR t u).trans
    (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  apply max_le
  · exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg J) (norm_nonneg (u : L)))
  · exact (J.le_opNorm (u : L)).trans (le_add_of_nonneg_left (abs_nonneg t))

theorem norm_time_precomp_closedBall_le (hN : LipschitzWith C N)
    (J : L →L[𝕜] V) (hr : 0 ≤ r) (hR : ‖J‖ * r ≤ R)
    (t : ℝ) (u : Metric.closedBall (0 : L) r) :
    ‖N (t, J.closedBallMap hR u)‖ ≤
      ‖N (0, J.closedBallMap hR ⟨0, Metric.mem_closedBall_self hr⟩)‖ +
        C * max |t| ‖J (u : L)‖ := by
  have h := hN.norm_sub_origin_time_precomp_closedBall_le_max J hr hR t u
  exact (norm_le_insert' _ _).trans (add_le_add le_rfl h)

end LipschitzWith
end
end
-- ====== end DifferentialGeometry/Analysis/FunctionalAnalysis/ContinuousLinearMap/ClosedBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/VectorTimeComposition.lean ======
section


noncomputable section
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold 𝓘(ℝ, ℝ) M]
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

theorem exists_vectorH1_time_composition_on_symmetric_time_interval
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (n : ℕ)
    (F : (Option ι → ℝ) → (Fin n → ℝ)) {U : Set (Option ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1))
    (hu0 : Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0, u0))) ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ≥0,
      ∃ N : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R →
        PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1),
      LipschitzWith C (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R => N p.1 p.2) ∧
      (∀ t ∈ Set.Icc (-R) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R,
        Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0 + t, u0 + u))) ⊆ U) ∧
      ∀ t ∈ Set.Icc (-R) R, ∀ u x j,
        scalarH1ToContinuous g (N t u j) x = F (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (u0 i + u.1 i) x) j := by
  classical
  let Fj : Option (Fin n) → (Option ι → ℝ) → ℝ := fun j => match j with
    | none => fun _ => 0
    | some k => fun z => F z k
  have hFj (j : Option (Fin n)) : ContDiffOn ℝ ∞ (Fj j) U := by
    cases j with
    | none => exact contDiffOn_const
    | some k => exact contDiffOn_pi.mp hF k
  have hs (j : Option (Fin n)) := exists_scalarH1_time_composition_on_symmetric_time_interval
    g (Fj j) (hFj j) hU t0 u0 hu0
  choose r hr C Nj hNj hRange hEval using hs
  let R := (Finset.univ : Finset (Option (Fin n))).inf' Finset.univ_nonempty r
  have hR : 0 < R := (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun j _ => hr j)
  have hRle (j : Option (Fin n)) : R ≤ r j := Finset.inf'_le r (Finset.mem_univ j)
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R
  let incl (j : Option (Fin n)) :
      S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) (r j) :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (hRle j)) u.2⟩
  let K : ℝ≥0 := Finset.univ.sup C
  have hCle (j : Option (Fin n)) : C j ≤ K := Finset.le_sup (Finset.mem_univ j)
  let f : ℝ × S → Fin n → TensorHs g 0 0 1 := fun p j => Nj (some j) p.1 (incl (some j) p.2)
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).2
    intro j
    have h := (hNj (some j)).dist_le_mul (p.1, incl (some j) p.2) (q.1, incl (some j) q.2)
    change dist (f p j) (f q j) ≤ (C (some j) : ℝ) * dist p q at h
    simpa only [Pi.sub_apply, dist_eq_norm] using
      h.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (hCle (some j))) dist_nonneg)
  let N : ℝ → S → PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1) :=
    fun t u => WithLp.toLp 2 (f (t, u))
  have hN := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => TensorHs g 0 0 1)).comp hf
  refine ⟨R, hR, _, N, hN, ?_, ?_⟩
  · intro t ht u hu
    exact hRange none t ⟨(neg_le_neg (hRle none)).trans ht.1, ht.2.trans (hRle none)⟩ u
      ((Metric.closedBall_subset_closedBall (hRle none)) hu)
  · intro t ht u x j
    exact hEval (some j) t
      ⟨(neg_le_neg (hRle (some j))).trans ht.1, ht.2.trans (hRle (some j))⟩
      (incl (some j) u) x


theorem exists_vectorH1_time_composition_on_closedBall
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (n : ℕ)
    (F : (Option ι → ℝ) → (Fin n → ℝ)) {U : Set (Option ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1))
    (hu0 : Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0, u0))) ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ≥0,
      ∃ N : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R →
        PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1),
      LipschitzWith C (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R => N p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R,
        Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0 + t, u0 + u))) ⊆ U) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x j,
        scalarH1ToContinuous g (N t u j) x = F (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (u0 i + u.1 i) x) j := by
  classical
  let Fj : Option (Fin n) → (Option ι → ℝ) → ℝ := fun j => match j with
    | none => fun _ => 0
    | some k => fun z => F z k
  have hFj (j : Option (Fin n)) : ContDiffOn ℝ ∞ (Fj j) U := by
    cases j with
    | none => exact contDiffOn_const
    | some k => exact contDiffOn_pi.mp hF k
  have hs (j : Option (Fin n)) := exists_scalarH1_time_composition_on_closedBall
    g (Fj j) (hFj j) hU t0 u0 hu0
  choose r hr C Nj hNj hRange hEval using hs
  let R := (Finset.univ : Finset (Option (Fin n))).inf' Finset.univ_nonempty r
  have hR : 0 < R := (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun j _ => hr j)
  have hRle (j : Option (Fin n)) : R ≤ r j := Finset.inf'_le r (Finset.mem_univ j)
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R
  let incl (j : Option (Fin n)) : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) (r j) :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (hRle j)) u.2⟩
  let K : ℝ≥0 := Finset.univ.sup C
  have hCle (j : Option (Fin n)) : C j ≤ K := Finset.le_sup (Finset.mem_univ j)
  let f : ℝ × S → Fin n → TensorHs g 0 0 1 := fun p j => Nj (some j) p.1 (incl (some j) p.2)
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg dist_nonneg)).2
    intro j
    have h := (hNj (some j)).dist_le_mul (p.1, incl (some j) p.2) (q.1, incl (some j) q.2)
    change dist (f p j) (f q j) ≤ (C (some j) : ℝ) * dist p q at h
    simpa only [Pi.sub_apply, dist_eq_norm] using h.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hCle (some j))) dist_nonneg)
  let N : ℝ → S → PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1) :=
    fun t u => WithLp.toLp 2 (f (t, u))
  have hN := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n => TensorHs g 0 0 1)).comp hf
  refine ⟨R, hR, _, N, hN, ?_, ?_⟩
  · intro t ht u hu
    exact hRange none t ⟨ht.1, ht.2.trans (hRle none)⟩ u
      ((Metric.closedBall_subset_closedBall (hRle none)) hu)
  · intro t ht u x j
    exact hEval (some j) t ⟨ht.1, ht.2.trans (hRle (some j))⟩ (incl (some j) u) x

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/VectorTimeComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/SimultaneousComposition.lean ======
section


noncomputable section
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold 𝓘(ℝ, ℝ) M]
private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by norm_num⟩

theorem exists_scalar_vectorH1_time_composition_on_symmetric_time_interval
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (n : ℕ)
    (F : (Option ι → ℝ) → ℝ) (G : (Option ι → ℝ) → (Fin n → ℝ))
    {U : Set (Option ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hU : IsOpen U) (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1))
    (hu0 : Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0, u0))) ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ ∃ Cα CB : ℝ≥0,
      ∃ α : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R → TensorHs g 0 0 1,
      ∃ B : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R →
        PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1),
      LipschitzWith Cα (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R => α p.1 p.2) ∧
      LipschitzWith CB (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R => B p.1 p.2) ∧
      (∀ t ∈ Set.Icc (-R) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R,
        Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0 + t, u0 + u))) ⊆ U) ∧
      (∀ t ∈ Set.Icc (-R) R, ∀ u x,
        scalarH1ToContinuous g (α t u) x = F (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (u0 i + u.1 i) x)) ∧
      ∀ t ∈ Set.Icc (-R) R, ∀ u x j,
        scalarH1ToContinuous g (B t u j) x = G (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (u0 i + u.1 i) x) j := by
  obtain ⟨r, hr, Cα, α, hα, hRange, hαeval⟩ :=
    exists_scalarH1_time_composition_on_symmetric_time_interval g F hF hU t0 u0 hu0
  obtain ⟨s, hs, CB, B, hB, _, hBeval⟩ :=
    exists_vectorH1_time_composition_on_symmetric_time_interval g n G hG hU t0 u0 hu0
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R
  let inclα : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (min_le_left r s)) u.2⟩
  let inclB : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) s :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (min_le_right r s)) u.2⟩
  refine ⟨R, hR, Cα, CB, fun t u => α t (inclα u), fun t u => B t (inclB u), ?_, ?_, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact hα.dist_le_mul (p.1, inclα p.2) (q.1, inclα q.2)
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact hB.dist_le_mul (p.1, inclB p.2) (q.1, inclB q.2)
  · intro t ht u hu
    exact hRange t ⟨(neg_le_neg (min_le_left r s)).trans ht.1, ht.2.trans (min_le_left r s)⟩ u
      ((Metric.closedBall_subset_closedBall (min_le_left r s)) hu)
  · intro t ht u x
    exact hαeval t
      ⟨(neg_le_neg (min_le_left r s)).trans ht.1, ht.2.trans (min_le_left r s)⟩
      (inclα u) x
  · intro t ht u x j
    exact hBeval t
      ⟨(neg_le_neg (min_le_right r s)).trans ht.1, ht.2.trans (min_le_right r s)⟩
      (inclB u) x j


theorem exists_scalar_vectorH1_time_composition_on_closedBall
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (n : ℕ)
    (F : (Option ι → ℝ) → ℝ) (G : (Option ι → ℝ) → (Fin n → ℝ))
    {U : Set (Option ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hU : IsOpen U) (t0 : ℝ) (u0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1))
    (hu0 : Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0, u0))) ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ ∃ Cα CB : ℝ≥0,
      ∃ α : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R → TensorHs g 0 0 1,
      ∃ B : ℝ → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R →
        PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1),
      LipschitzWith Cα (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R => α p.1 p.2) ∧
      LipschitzWith CB (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R => B p.1 p.2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R,
        ∀ u ∈ Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R,
        Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t0 + t, u0 + u))) ⊆ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x,
        scalarH1ToContinuous g (α t u) x = F (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (u0 i + u.1 i) x)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) R, ∀ u x j,
        scalarH1ToContinuous g (B t u j) x = G (fun i => match i with
          | none => t0 + t
          | some i => scalarH1ToContinuous g (u0 i + u.1 i) x) j := by
  obtain ⟨r, hr, Cα, α, hα, hRange, hαeval⟩ :=
    exists_scalarH1_time_composition_on_closedBall g F hF hU t0 u0 hu0
  obtain ⟨s, hs, CB, B, hB, _, hBeval⟩ :=
    exists_vectorH1_time_composition_on_closedBall g n G hG hU t0 u0 hu0
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  let S := Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R
  let inclα : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (min_le_left r s)) u.2⟩
  let inclB : S → Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) s :=
    fun u => ⟨u.1, (Metric.closedBall_subset_closedBall (min_le_right r s)) u.2⟩
  refine ⟨R, hR, Cα, CB, fun t u => α t (inclα u), fun t u => B t (inclB u), ?_, ?_, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact hα.dist_le_mul (p.1, inclα p.2) (q.1, inclα q.2)
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    exact hB.dist_le_mul (p.1, inclB p.2) (q.1, inclB q.2)
  · intro t ht u hu
    exact hRange t ⟨ht.1, ht.2.trans (min_le_left r s)⟩ u
      ((Metric.closedBall_subset_closedBall (min_le_left r s)) hu)
  · intro t ht u x
    exact hαeval t ⟨ht.1, ht.2.trans (min_le_left r s)⟩ (inclα u) x
  · intro t ht u x j
    exact hBeval t ⟨ht.1, ht.2.trans (min_le_right r s)⟩ (inclB u) x j

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/SimultaneousComposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/TranslatedComposition.lean ======
section


noncomputable section
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold 𝓘(ℝ, ℝ) M]

theorem exists_scalar_vectorH1_time_composition_on_symmetric_translated_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (n : ℕ)
    (J : X →L[ℝ] PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) (t₀ : ℝ) (f₀ : X)
    (F : (Option ι → ℝ) → ℝ) (G : (Option ι → ℝ) → (Fin n → ℝ))
    {U : Set (Option ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hU : IsOpen U)
    (hf₀ : Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t₀, J f₀))) ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ), ‖J‖ * δ ≤ r ∧
      ∃ Ca Cb : ℝ≥0,
      r ≤ ε ∧ (Ca : ℝ) * r ≤ ε ∧ (Cb : ℝ) * r ≤ ε ∧
      ∃ alpha : Metric.closedBall f₀ δ → ℝ →
        Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r → TensorHs g 0 0 1,
      ∃ reaction : Metric.closedBall f₀ δ → ℝ →
        Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r →
          PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1),
      (∀ f, LipschitzWith Ca (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r => alpha f p.1 p.2)) ∧
      (∀ f, LipschitzWith Cb (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r => reaction f p.1 p.2)) ∧
      (∀ f t, t ∈ Set.Icc (-r) r → ∀ v,
        ‖alpha f t v - alpha ⟨f₀, Metric.mem_closedBall_self hδ.le⟩ 0
          ⟨0, Metric.mem_closedBall_self hr.le⟩‖ ≤ (Ca : ℝ) * (2 * r)) ∧
      (∀ f t, t ∈ Set.Icc (-r) r → ∀ v,
        ‖reaction f t v - reaction ⟨f₀, Metric.mem_closedBall_self hδ.le⟩ 0
          ⟨0, Metric.mem_closedBall_self hr.le⟩‖ ≤ (Cb : ℝ) * (2 * r)) ∧
      (∀ f k t s v, ‖alpha f t v - alpha k s v‖ ≤
        (Ca : ℝ) * max |t - s| ‖J (f - k)‖) ∧
      (∀ f k t s v, ‖reaction f t v - reaction k s v‖ ≤
        (Cb : ℝ) * max |t - s| ‖J (f - k)‖) ∧
      (∀ (f : Metric.closedBall f₀ δ) t
        (v : Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r),
        t ∈ Set.Icc (-r) r →
        Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t₀ + t, J f + v.val))) ⊆ U) ∧
      (∀ f t, t ∈ Set.Icc (-r) r → ∀ v x,
        scalarH1ToContinuous g (alpha f t v) x = F (fun i => match i with
          | none => t₀ + t
          | some i => scalarH1ToContinuous g ((J f) i + v.val i) x)) ∧
      (∀ f t, t ∈ Set.Icc (-r) r → ∀ v x j,
        scalarH1ToContinuous g (reaction f t v j) x = G (fun i => match i with
          | none => t₀ + t
          | some i => scalarH1ToContinuous g ((J f) i + v.val i) x) j) := by
  obtain ⟨R, hR, Ca, Cb, a, b, ha, hb, hRange, haeval, hbeval⟩ :=
    exists_scalar_vectorH1_time_composition_on_symmetric_time_interval
      g n F G hF hG hU t₀ (J f₀) hf₀
  let r := min (R / 2) (ε / ((Ca : ℝ) + Cb + 1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : 2 * r ≤ R := by
    have := min_le_left (R / 2) (ε / ((Ca : ℝ) + Cb + 1))
    dsimp only [r]
    linarith
  have hsmall : ((Ca : ℝ) + Cb + 1) * r ≤ ε := by
    have hdenom : 0 < (Ca : ℝ) + Cb + 1 := by positivity
    have h := (le_div_iff₀ hdenom).mp
      (min_le_right (R / 2) (ε / ((Ca : ℝ) + Cb + 1)))
    simpa only [mul_comm] using h
  have hrε : r ≤ ε := by nlinarith [Ca.coe_nonneg, Cb.coe_nonneg]
  have hCaε : (Ca : ℝ) * r ≤ ε := by nlinarith [Cb.coe_nonneg]
  have hCbε : (Cb : ℝ) * r ≤ ε := by nlinarith [Ca.coe_nonneg]
  obtain ⟨δ, hδ, _, hJδ⟩ := J.exists_pos_norm_mul_le hr
  have hJf (f : Metric.closedBall f₀ δ) : ‖J (f - f₀)‖ ≤ r := by
    have hf : ‖f.val - f₀‖ ≤ δ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using f.property
    exact (J.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hf (norm_nonneg J)).trans hJδ)
  let shift : Metric.closedBall f₀ δ →
      Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r →
      Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R :=
    fun f => Metric.closedBallTranslate (J (f - f₀))
      ((add_le_add (hJf f) le_rfl).trans (by simpa only [two_mul] using hrR))
  have heq (f : Metric.closedBall f₀ δ) (v : Metric.closedBall
      (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r) :
      J f₀ + (shift f v).val = J f + v.val := by
    simp only [shift, Metric.closedBallTranslate_coe, map_sub]
    abel
  have hshift0 : shift ⟨f₀, Metric.mem_closedBall_self hδ.le⟩
      ⟨0, Metric.mem_closedBall_self hr.le⟩ =
      ⟨0, Metric.mem_closedBall_self hR.le⟩ := by
    apply Subtype.ext
    simp only [shift, Metric.closedBallTranslate_coe, sub_self, map_zero, add_zero]
  refine ⟨r, δ, hr, hδ, hJδ, Ca, Cb, hrε, hCaε, hCbε,
    fun f t v => a t (shift f v), fun f t v => b t (shift f v),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
      dist_add_left] using
      ha.dist_le_mul (p.1, shift f p.2) (q.1, shift f q.2)
  · intro f
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
      dist_add_left] using
      hb.dist_le_mul (p.1, shift f p.2) (q.1, shift f q.2)
  · intro f t ht v
    dsimp only
    rw [hshift0]
    have hsp : ‖J (f - f₀) + v.val‖ ≤ 2 * r := by
      have hv : ‖v.val‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
      simpa only [two_mul] using (norm_add_le _ _).trans (add_le_add (hJf f) hv)
    have htime : |t| ≤ 2 * r := (abs_le.mpr ht).trans (by linarith)
    have hdist := ha.dist_le_mul (t, shift f v)
      (0, ⟨0, Metric.mem_closedBall_self hR.le⟩)
    have hn : ‖a t (shift f v) - a 0 ⟨0, Metric.mem_closedBall_self hR.le⟩‖ ≤
        (Ca : ℝ) * max |t| ‖J (f - f₀) + v.val‖ := by
      simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
        dist_zero_right, dist_eq_norm, sub_zero, Real.norm_eq_abs] using hdist
    exact hn.trans (mul_le_mul_of_nonneg_left (max_le htime hsp) Ca.coe_nonneg)
  · intro f t ht v
    dsimp only
    rw [hshift0]
    have hsp : ‖J (f - f₀) + v.val‖ ≤ 2 * r := by
      have hv : ‖v.val‖ ≤ r := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using v.property
      simpa only [two_mul] using (norm_add_le _ _).trans (add_le_add (hJf f) hv)
    have htime : |t| ≤ 2 * r := (abs_le.mpr ht).trans (by linarith)
    have hdist := hb.dist_le_mul (t, shift f v)
      (0, ⟨0, Metric.mem_closedBall_self hR.le⟩)
    have hn : ‖b t (shift f v) - b 0 ⟨0, Metric.mem_closedBall_self hR.le⟩‖ ≤
        (Cb : ℝ) * max |t| ‖J (f - f₀) + v.val‖ := by
      simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
        dist_zero_right, dist_eq_norm, sub_zero, Real.norm_eq_abs] using hdist
    exact hn.trans (mul_le_mul_of_nonneg_left (max_le htime hsp) Cb.coe_nonneg)
  · intro f k t s v
    have heqfk : J (f - f₀) - J (k - f₀) = J (f - k) := by
      rw [← map_sub]
      congr 1
      abel
    simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
      dist_add_right, dist_eq_norm, Real.norm_eq_abs, add_sub_add_right_eq_sub, heqfk] using
      ha.dist_le_mul (t, shift f v) (s, shift k v)
  · intro f k t s v
    have heqfk : J (f - f₀) - J (k - f₀) = J (f - k) := by
      rw [← map_sub]
      congr 1
      abel
    simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
      dist_add_right, dist_eq_norm, Real.norm_eq_abs, add_sub_add_right_eq_sub, heqfk] using
      hb.dist_le_mul (t, shift f v) (s, shift k v)
  · intro f t v ht
    have hrR' : r ≤ R := by linarith
    have htR : t ∈ Set.Icc (-R) R := ⟨(neg_le_neg hrR').trans ht.1, ht.2.trans hrR'⟩
    simpa only [zero_add, heq] using hRange t htR (shift f v).val (shift f v).property
  · intro f t ht v x
    have hrR' : r ≤ R := by linarith
    have htR : t ∈ Set.Icc (-R) R := ⟨(neg_le_neg hrR').trans ht.1, ht.2.trans hrR'⟩
    have h := haeval t htR (shift f v) x
    have hpoint (i : ι) : J f₀ i + (shift f v).val i = J f i + v.val i := by
      exact congrArg (fun u => u i) (heq f v)
    calc
      _ = _ := h
      _ = _ := by
        congr 1
        funext i
        cases i with
        | none => rfl
        | some i =>
          change scalarH1ToContinuous g (J f₀ i + (shift f v).val i) x =
            scalarH1ToContinuous g (J f i + v.val i) x
          rw [hpoint]
  · intro f t ht v x j
    have hrR' : r ≤ R := by linarith
    have htR : t ∈ Set.Icc (-R) R := ⟨(neg_le_neg hrR').trans ht.1, ht.2.trans hrR'⟩
    have h := hbeval t htR (shift f v) x j
    have hpoint (i : ι) : J f₀ i + (shift f v).val i = J f i + v.val i := by
      exact congrArg (fun u => u i) (heq f v)
    calc
      _ = _ := h
      _ = _ := by
        congr 1
        funext i
        cases i with
        | none => rfl
        | some i =>
          change scalarH1ToContinuous g (J f₀ i + (shift f v).val i) x =
            scalarH1ToContinuous g (J f i + v.val i) x
          rw [hpoint]


theorem exists_scalar_vectorH1_time_composition_on_translated_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M) (n : ℕ)
    (J : X →L[ℝ] PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) (f₀ : X)
    (F : (Option ι → ℝ) → ℝ) (G : (Option ι → ℝ) → (Fin n → ℝ))
    {U : Set (Option ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hU : IsOpen U)
    (hf₀ : Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (0, J f₀))) ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ), ‖J‖ * δ ≤ r ∧
      ∃ Ca Cb : ℝ≥0,
      r ≤ ε ∧ (Ca : ℝ) * r ≤ ε ∧ (Cb : ℝ) * r ≤ ε ∧
      ∃ alpha : Metric.closedBall f₀ δ → ℝ →
        Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r → TensorHs g 0 0 1,
      ∃ reaction : Metric.closedBall f₀ δ → ℝ →
        Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r →
          PiLp 2 (fun _ : Fin n => TensorHs g 0 0 1),
      (∀ f, LipschitzWith Ca (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r => alpha f p.1 p.2)) ∧
      (∀ f, LipschitzWith Cb (fun p : ℝ × Metric.closedBall
        (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r => reaction f p.1 p.2)) ∧
      (∀ f t, t ∈ Set.Icc (0 : ℝ) r → ∀ v,
        ‖alpha f t v - alpha ⟨f₀, Metric.mem_closedBall_self hδ.le⟩ 0
          ⟨0, Metric.mem_closedBall_self hr.le⟩‖ ≤ (Ca : ℝ) * (2 * r)) ∧
      (∀ f t, t ∈ Set.Icc (0 : ℝ) r → ∀ v,
        ‖reaction f t v - reaction ⟨f₀, Metric.mem_closedBall_self hδ.le⟩ 0
          ⟨0, Metric.mem_closedBall_self hr.le⟩‖ ≤ (Cb : ℝ) * (2 * r)) ∧
      (∀ f k t v, ‖alpha f t v - alpha k t v‖ ≤ (Ca : ℝ) * ‖J (f - k)‖) ∧
      (∀ f k t v, ‖reaction f t v - reaction k t v‖ ≤ (Cb : ℝ) * ‖J (f - k)‖) ∧
      (∀ (f : Metric.closedBall f₀ δ) t (v : Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r),
        t ∈ Set.Icc (0 : ℝ) r →
        Set.range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t, J f + v.val))) ⊆ U) ∧
      (∀ f t, t ∈ Set.Icc (0 : ℝ) r → ∀ v x,
        scalarH1ToContinuous g (alpha f t v) x = F (fun i => match i with
          | none => t
          | some i => scalarH1ToContinuous g ((J f) i + v.val i) x)) ∧
      (∀ f t, t ∈ Set.Icc (0 : ℝ) r → ∀ v x j,
        scalarH1ToContinuous g (reaction f t v j) x = G (fun i => match i with
          | none => t
          | some i => scalarH1ToContinuous g ((J f) i + v.val i) x) j) := by
  obtain ⟨R, hR, Ca, Cb, a, b, ha, hb, hRange, haeval, hbeval⟩ :=
    exists_scalar_vectorH1_time_composition_on_closedBall g n F G hF hG hU 0 (J f₀) hf₀
  let r := min (R / 2) (ε / ((Ca : ℝ) + Cb + 1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : 2 * r ≤ R := by
    have := min_le_left (R / 2) (ε / ((Ca : ℝ) + Cb + 1))
    dsimp only [r]
    linarith
  have hsmall : ((Ca : ℝ) + Cb + 1) * r ≤ ε := by
    have hdenom : 0 < (Ca : ℝ) + Cb + 1 := by positivity
    have h := (le_div_iff₀ hdenom).mp
      (min_le_right (R / 2) (ε / ((Ca : ℝ) + Cb + 1)))
    simpa only [mul_comm] using h
  have hrε : r ≤ ε := by nlinarith [Ca.coe_nonneg, Cb.coe_nonneg]
  have hCaε : (Ca : ℝ) * r ≤ ε := by nlinarith [Cb.coe_nonneg]
  have hCbε : (Cb : ℝ) * r ≤ ε := by nlinarith [Ca.coe_nonneg]
  obtain ⟨δ, hδ, _, hJδ⟩ := J.exists_pos_norm_mul_le hr
  have hJf (f : Metric.closedBall f₀ δ) : ‖J (f - f₀)‖ ≤ r := by
    have hf : ‖f.val - f₀‖ ≤ δ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using f.property
    exact (J.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hf (norm_nonneg J)).trans hJδ)
  let shift : Metric.closedBall f₀ δ →
      Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r →
      Metric.closedBall (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) R :=
    fun f => Metric.closedBallTranslate (J (f - f₀))
      ((add_le_add (hJf f) le_rfl).trans (by simpa only [two_mul] using hrR))
  have heq (f : Metric.closedBall f₀ δ) (v : Metric.closedBall
      (0 : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) r) :
      J f₀ + (shift f v).val = J f + v.val := by
    simp only [shift, Metric.closedBallTranslate_coe, map_sub]
    abel
  have hshift0 : shift ⟨f₀, Metric.mem_closedBall_self hδ.le⟩
      ⟨0, Metric.mem_closedBall_self hr.le⟩ =
      ⟨0, Metric.mem_closedBall_self hR.le⟩ := by
    apply Subtype.ext
    simp only [shift, Metric.closedBallTranslate_coe, sub_self, map_zero, add_zero]
  refine ⟨r, δ, hr, hδ, hJδ, Ca, Cb, hrε, hCaε, hCbε,
    fun f t v => a t (shift f v), fun f t v => b t (shift f v),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
      dist_add_left] using
      ha.dist_le_mul (p.1, shift f p.2) (q.1, shift f q.2)
  · intro f
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [Prod.dist_eq, Subtype.dist_eq, shift, Metric.closedBallTranslate_coe,
      dist_add_left] using
      hb.dist_le_mul (p.1, shift f p.2) (q.1, shift f q.2)
  · intro f t ht v
    dsimp only
    rw [hshift0]
    exact ha.norm_sub_origin_time_precomp_closedBallTranslate
      (J (f - f₀)) (hJf f) hr.le hrR t ht v
  · intro f t ht v
    dsimp only
    rw [hshift0]
    exact hb.norm_sub_origin_time_precomp_closedBallTranslate
      (J (f - f₀)) (hJf f) hr.le hrR t ht v
  · intro f k t v
    have heqfk : J (f - f₀) - J (k - f₀) = J (f - k) := by
      rw [← map_sub]
      congr 1
      abel
    simpa only [heqfk] using ha.norm_sub_time_closedBallTranslate
      (J (f - f₀)) (J (k - f₀))
      ((add_le_add (hJf f) le_rfl).trans (by simpa only [two_mul] using hrR))
      ((add_le_add (hJf k) le_rfl).trans (by simpa only [two_mul] using hrR)) t v
  · intro f k t v
    have heqfk : J (f - f₀) - J (k - f₀) = J (f - k) := by
      rw [← map_sub]
      congr 1
      abel
    simpa only [heqfk] using hb.norm_sub_time_closedBallTranslate
      (J (f - f₀)) (J (k - f₀))
      ((add_le_add (hJf f) le_rfl).trans (by simpa only [two_mul] using hrR))
      ((add_le_add (hJf k) le_rfl).trans (by simpa only [two_mul] using hrR)) t v
  · intro f t v ht
    have htR : t ∈ Set.Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans (by dsimp only [r]; linarith)⟩
    simpa only [zero_add, heq] using hRange t htR (shift f v).val (shift f v).property
  · intro f t ht v x
    have htR : t ∈ Set.Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans (by dsimp only [r]; linarith)⟩
    have h := haeval t htR (shift f v) x
    have hpoint (i : ι) : J f₀ i + (shift f v).val i = J f i + v.val i := by
      exact congrArg (fun u => u i) (heq f v)
    calc
      _ = _ := h
      _ = _ := by
        congr 1
        funext i
        cases i with
        | none => simp only [zero_add]
        | some i =>
          change scalarH1ToContinuous g (J f₀ i + (shift f v).val i) x =
            scalarH1ToContinuous g (J f i + v.val i) x
          rw [hpoint]
  · intro f t ht v x j
    have htR : t ∈ Set.Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans (by dsimp only [r]; linarith)⟩
    have h := hbeval t htR (shift f v) x j
    have hpoint (i : ι) : J f₀ i + (shift f v).val i = J f i + v.val i := by
      exact congrArg (fun u => u i) (heq f v)
    calc
      _ = _ := h
      _ = _ := by
        congr 1
        funext i
        cases i with
        | none => simp only [zero_add]
        | some i =>
          change scalarH1ToContinuous g (J f₀ i + (shift f v).val i) x =
            scalarH1ToContinuous g (J f i + v.val i) x
          rw [hpoint]

end DifferentialGeometry.Analysis.Spectral

end

noncomputable section

open Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {ι : Type*} [Fintype ι]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

private local instance : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩

theorem exists_scalarH1TimeCoordinate_bounds_on_translated_closedBall
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) M)
    (P : X →L[ℝ] PiLp 2 (fun _ : ι => TensorHs g 0 0 1))
    (J : Y →L[ℝ] PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) (f₀ : X)
    {S : Set (Option ι → ℝ)} (hS : IsOpen S)
    (hf₀ : range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (0, P f₀))) ⊆ S) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      ∃ Krange : Set (Option ι → ℝ), IsCompact Krange ∧ Krange ⊆ S ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ f : X, dist f f₀ ≤ δ →
        ∀ t ∈ Icc (0 : ℝ) ρ, ∀ w : Y, ‖w‖ ≤ ρ →
          range (scalarH1PiToContinuous g (scalarH1TimeCoordinate g (t, P f + J w))) ⊆ Krange ∧
            (∑ i, ‖scalarH1TimeCoordinate g (t, P f + J w) i‖) ≤ R := by
  let q₀ := scalarH1TimeCoordinate g (0, P f₀)
  obtain ⟨η, hη, Krange, hK, hKS, hrange⟩ :=
    exists_scalarH1Pi_ball_range_subset g q₀ hS hf₀
  let A : X × Y →L[ℝ] PiLp 2 (fun _ : ι => TensorHs g 0 0 1) :=
    P.comp (ContinuousLinearMap.fst ℝ X Y) + J.comp (ContinuousLinearMap.snd ℝ X Y)
  let B : ℝ × (X × Y) →L[ℝ] PiLp 2 (fun _ : Option ι => TensorHs g 0 0 1) :=
    (scalarH1TimeCoordinate g).comp ((ContinuousLinearMap.fst ℝ ℝ (X × Y)).prod
      (A.comp (ContinuousLinearMap.snd ℝ ℝ (X × Y))))
  obtain ⟨r, hr, _, hB⟩ := B.exists_pos_norm_mul_le (half_pos hη)
  let R := (Fintype.card (Option ι) : ℝ) * (‖q₀‖ + η)
  refine ⟨r, r, hr, hr, Krange, hK, hKS, R, by positivity, ?_⟩
  intro f hf t ht w hw
  have hp : ‖(t, (f - f₀, w))‖ ≤ r := by
    rw [Prod.norm_def, Prod.norm_def]
    apply max_le
    · simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
    · exact max_le (by simpa only [dist_eq_norm] using hf) hw
  have hpert : ‖B (t, (f - f₀, w))‖ < η := by
    calc
      _ ≤ ‖B‖ * ‖(t, (f - f₀, w))‖ := B.le_opNorm _
      _ ≤ ‖B‖ * r := mul_le_mul_of_nonneg_left hp (norm_nonneg B)
      _ ≤ η / 2 := hB
      _ < η := half_lt_self hη
  have hq : scalarH1TimeCoordinate g (t, P f + J w) = q₀ + B (t, (f - f₀, w)) := by
    change scalarH1TimeCoordinate g (t, P f + J w) =
      scalarH1TimeCoordinate g (0, P f₀) + scalarH1TimeCoordinate g (t, P (f - f₀) + J w)
    rw [← map_add]
    congr 1
    simp only [Prod.mk_add_mk, zero_add, map_sub]
    abel_nf
  have hmem : scalarH1TimeCoordinate g (t, P f + J w) ∈ Metric.ball q₀ η := by
    rw [Metric.mem_ball, dist_eq_norm, hq, add_sub_cancel_left]
    exact hpert
  refine ⟨hrange _ hmem, ?_⟩
  have hnorm : ‖scalarH1TimeCoordinate g (t, P f + J w)‖ ≤ ‖q₀‖ + η := by
    rw [hq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hpert.le)
  calc
    _ ≤ ∑ _i : Option ι, ‖scalarH1TimeCoordinate g (t, P f + J w)‖ :=
      Finset.sum_le_sum (fun i _ => PiLp.norm_apply_le _ i)
    _ = (Fintype.card (Option ι) : ℝ) * ‖scalarH1TimeCoordinate g (t, P f + J w)‖ := by simp
    _ ≤ R := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/SobolevScale/Parametric/TranslatedComposition.lean ======
