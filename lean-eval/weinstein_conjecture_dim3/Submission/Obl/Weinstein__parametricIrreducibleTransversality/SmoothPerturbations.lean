import Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates

/-! # A Hilbert space of smooth perturbations

Weight a countable family of smooth tests diagonally with respect to all chart
derivative seminorms. Its values form smooth fields of continuous linear functionals
on real ℓ², so evaluation at any parameter gives a smooth perturbation.
-/
noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality

open Function Set Filter TopologicalSpace Metric MeasureTheory
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball box_open box_in_double)
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open scoped Manifold ContDiff Topology

abbrev PerturbationParameter := Lp ℝ 2 (Measure.count : Measure ℕ)

def parameterAxis (n : ℕ) : PerturbationParameter :=
  indicatorConstLp 2 (measurableSet_singleton n) (by simp) 1

private theorem parameterAxis_inner (m n : ℕ) :
    inner ℝ (parameterAxis m) (parameterAxis n) = if m = n then 1 else 0 := by
  rw [parameterAxis, parameterAxis, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ (by simp) (by simp)]
  by_cases h : m = n
  · subst n
    simp [Measure.real]
  · simp [h, Set.singleton_inter_of_notMem (show m ∉ ({n} : Set ℕ) from h), Measure.real]

/-- All the derivatives on a finite list of charts can be damped by a single sequence
of positive weights. -/
theorem smooth_weighted_series {X V J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Finite J]
    (v : ℕ → J → X → V) (hs : ∀ n j, ContDiff ℝ ∞ (v n j))
    (hc : ∀ n j, HasCompactSupport (v n j)) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧
      (∀ j x, Summable (fun n => w n • v n j x)) ∧
      ∀ j, ContDiff ℝ ∞ (fun x => ∑' n, w n • v n j x) := by
  classical
  have bound (n : ℕ) : ∃ B ≥ (1 : ℝ), ∀ j k, k ≤ n → ∀ x, ‖iteratedFDeriv ℝ k (v n j) x‖ ≤ B := by
    have bnd (a : J × Fin (n+1)) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ a.2.val (v n a.1) x‖ ≤ C := by
      obtain ⟨C,hC⟩ := ((hs n a.1).continuous_iteratedFDeriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
        ((hc n a.1).iteratedFDeriv a.2.val |>.comp_left norm_zero)
      exact ⟨C, fun x => hC (mem_range_self _)⟩
    choose C hC using bnd
    obtain ⟨B,hB⟩ := Finite.bddAbove_range C
    refine ⟨max 1 B, le_max_left _ _, fun j k hk x => ?_⟩
    let a : J × Fin (n+1) := (j, ⟨k, Nat.lt_succ_of_le hk⟩)
    exact (hC a x).trans ((hB (mem_range_self a)).trans (le_max_right _ _))
  choose B hB hDb using bound
  let w (n : ℕ) := (1 / 2 : ℝ)^n / B n
  have hpos (n : ℕ) : 0 < w n := div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hB n))
  have hbound (n : ℕ) (j : J) (k : ℕ) (hk : k ≤ n) (x : X) :
      ‖iteratedFDeriv ℝ k (w n • v n j) x‖ ≤ (1/2 : ℝ)^n := by
    rw [iteratedFDeriv_const_smul_apply ((hs n j).contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (hpos n).le]
    calc
      _ ≤ w n * B n := mul_le_mul_of_nonneg_left (hDb n j k hk x) (hpos n).le
      _ = _ := div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (hB n)))
  refine ⟨w, hpos, fun j x => summable_geometric_two.of_norm_bounded (fun n => ?_), fun j => ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Pi.smul_apply] using hbound n j 0 (Nat.zero_le _) x
  · apply contDiff_tsum_of_eventually (fun n => (hs n j).const_smul (w n)) (fun _ _ => summable_geometric_two)
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact eventually_atTop.2 ⟨k, fun n hn x => hbound n j k hn x⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def boxCut : ContDiffBump (0 : BoxSpace) := ⟨1, 2, by norm_num, by norm_num⟩

/-- For a sequence of smooth fields on a finite box cover, choose one weight sequence
so that the resulting series is summable and smooth on the manifold. -/
theorem smooth_weighted_manifold_series {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [Finite J] (c : BoxCover I M) (v : ℕ → J → M → V)
    (hv : ∀ n j, ContMDiff I 𝓘(ℝ,V) ∞ (v n j)) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧
      (∀ j x, Summable (fun n => w n • v n j x)) ∧
      ∀ j, ContMDiff I 𝓘(ℝ,V) ∞ (fun x => ∑' n, w n • v n j x) := by
  let T (n : ℕ) (s : Fin c.size × J) (p : BoxSpace) := boxCut p • v n s.2 (c.chart s.1 p)
  have hs (n : ℕ) (s : Fin c.size × J) : ContDiff ℝ ∞ (T n s) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hm : p ∈ tsupport boxCut
    · have hm' : p ∈ closedBall (0 : BoxSpace) 2 := boxCut.tsupport_eq ▸ hm
      exact boxCut.contDiff.contDiffAt.smul
        (((hv n s.2 (c.chart s.1 p)).comp p (c.smooth s.1 p hm').2.1).contDiffAt)
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with y hy
      simp [T,show boxCut y = 0 from hy]
  obtain ⟨w,hw,hsum,hsm⟩ := smooth_weighted_series T hs (fun n s => boxCut.hasCompactSupport.smul_right)
  have heq (n : ℕ) (i : Fin c.size) (j : J) {p : BoxSpace} (hp : p ∈ box) :
      T n (i,j) p = v n j (c.chart i p) := by
    have hp' : p ∈ ball (0 : BoxSpace) boxCut.rIn := box_ball ▸ hp
    simp only [T, boxCut.one_of_mem_closedBall (ball_subset_closedBall hp'), one_smul]
  refine ⟨w,hw,?_,?_⟩
  · intro j x
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    simpa only [heq _ i j hp] using hsum (i,j) p
  · intro j x
    obtain ⟨i,p,hp,rfl⟩ := c.covers x
    obtain ⟨hsrc, _, hci⟩ := c.smooth i p (box_in_double hp)
    have hh := (hsm (i,j)).contMDiff.contMDiffAt.comp (c.chart i p) hci
    apply hh.congr_of_eventuallyEq
    have hp' : (c.chart i).symm (c.chart i p) ∈ box := by rwa [(c.chart i).left_inv hsrc]
    filter_upwards [hci.continuousAt.preimage_mem_nhds (box_open.mem_nhds hp'),
      (c.chart i).eventually_right_inverse ((c.chart i).map_source hsrc)] with y hy hy'
    change (∑' n, w n • v n j y) = ∑' n, w n • T n (i,j) ((c.chart i).symm y)
    simp only [heq _ i j hy, hy']

/-- The coframe determines a one-form uniquely. -/
theorem form_ext (f : Frame I M) {P Q : OneForm I (M := M)}
    (h : ∀ x j, f.components P x j = f.components Q x j) : P = Q := by
  ext x v
  rw [← f.expand x v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, show P x (f.vec j x) = Q x (f.vec j x) from h x j]

/-- Each input form is a nonzero multiple of one of the coordinate directions of
a single, smoothly varying field of functionals on ℓ². -/
theorem smooth_dual_tests (c : BoxCover I M) (f : Frame I M) (k : ℕ → OneForm I (M := M)) :
    ∃ (b : Fin 3 → M → PerturbationParameter →L[ℝ] ℝ) (w : ℕ → ℝ),
      (∀ j, ContMDiff I 𝓘(ℝ, PerturbationParameter →L[ℝ] ℝ) ∞ (b j)) ∧ (∀ n, 0 < w n) ∧
      ∀ n j x, b j x (parameterAxis n) = w n * f.components (k n) x j := by
  let A (n : ℕ) := innerSL ℝ (parameterAxis n)
  let v (n : ℕ) (j : Fin 3) (x : M) := f.components (k n) x j • A n
  have hv (n : ℕ) (j : Fin 3) : ContMDiff I 𝓘(ℝ, PerturbationParameter →L[ℝ] ℝ) ∞ (v n j) :=
    (contMDiff_oneForm_apply (k n) (f.vec j)).smul contMDiff_const
  obtain ⟨w,hw,hs,hsm⟩ := smooth_weighted_manifold_series c v hv
  refine ⟨_,w,hsm,hw,fun n j x => ?_⟩
  let ev := ContinuousLinearMap.apply ℝ ℝ (parameterAxis n)
  change ev (∑' m, w m • v m j x) = _
  rw [ev.map_tsum (hs j x), tsum_eq_single n]
  · change w n * (f.components (k n) x j * inner ℝ (parameterAxis n) (parameterAxis n)) = _
    simp only [parameterAxis_inner, ↓reduceIte, mul_one]
  · intro m hm
    change w m * (f.components (k m) x j * inner ℝ (parameterAxis m) (parameterAxis n)) = 0
    simp [parameterAxis_inner, hm]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ =>
  inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Recover the smooth one-form linearly from the parameter. -/
def formsOfDual (f : Frame I M) (b : Fin 3 → M → P →L[ℝ] ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) : P →ₗ[ℝ] OneForm I (M := M) := by
  let k (z : P) : OneForm I (M := M) := oneFormOfComponents f (fun x j => b j x z)
    (fun j => (ContinuousLinearMap.apply ℝ ℝ z).contDiff.contMDiff.comp (hb j))
  have hk (z : P) : f.components (k z) = fun x j => b j x z := components_oneFormOfComponents ..
  exact
    { toFun := k
      map_add' := fun z y => form_ext f fun x j => by
        change f.components (k (z+y)) x j = f.components (k z) x j + f.components (k y) x j
        simp only [hk,map_add]
      map_smul' := fun t z => form_ext f fun x j => by
        change f.components (k (t • z)) x j = t • f.components (k z) x j
        simp only [hk,map_smul] }

theorem components_formsOfDual (f : Frame I M) (b : Fin 3 → M → P →L[ℝ] ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) (z : P) :
    f.components (formsOfDual f b hb z) = fun x j => b j x z := components_oneFormOfComponents ..

def iterFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Frame I M) :
    List (Fin 3) → (M → V) → M → V
  | [], u => u
  | j :: js, u => f.deriv j (iterFrame f js u)

private theorem iterFrame_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Frame I M) {v : M → V} (hv : ContMDiff I 𝓘(ℝ,V) ∞ v) (js : List (Fin 3)) :
    ContMDiff I 𝓘(ℝ,V) ∞ (iterFrame f js v) := by
  induction js with
  | nil => exact hv
  | cons j js ih => exact frame_deriv_smooth f ih j

theorem iterDeriv_dual (f : Frame I M) {v : M → P →L[ℝ] ℝ}
    (hv : ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ v) (js : List (Fin 3)) (z : P) :
    f.iterDeriv js (fun y => v y z) = fun x => iterFrame f js v x z := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [Frame.iterDeriv, ih]
    exact funext <| frame_deriv_linear f (ContinuousLinearMap.apply ℝ ℝ z) (iterFrame_smooth f hv js) j

/-- A single norm bound controls all framed derivatives up to order four. -/
theorem small_formsOfDual [CompactSpace M] (f : Frame I M) (b : Fin 3 → M → P →L[ℝ] ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) :
    ∃ C > 0, ∀ z, f.Small (formsOfDual f b hb z) (C * ‖z‖) := by
  let J := {js : List (Fin 3) // js.length ≤ 4}
  let : Finite J := List.finite_length_le (Fin 3) 4
  have bound (q : Fin 3 × J) : ∃ B : ℝ, ∀ x, ‖iterFrame f q.2.val (b q.1) x‖ ≤ B := by
    simpa using isCompact_univ.exists_bound_of_continuousOn
      (iterFrame_smooth f (hb q.1) q.2.val).continuous.continuousOn
  choose B hB using bound
  obtain ⟨C,hC⟩ := Finite.bddAbove_range B
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z j js hs x => ?_⟩
  rw [components_formsOfDual,iterDeriv_dual f (hb j)]
  let q : Fin 3 × J := (j, ⟨js, hs⟩)
  exact ((iterFrame f js (b j) x).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right ((hB q x).trans ((hC (mem_range_self q)).trans (le_max_right _ _))) (norm_nonneg z))

/-- The smooth dual coefficients of the parameter-dependent exact curvature. -/
def curlDual (f : Frame I M) (b : Fin 3 → M → P →L[ℝ] ℝ) (j : Fin 3) (x : M) : P →L[ℝ] ℝ :=
  f.deriv (j+1) (b (j+2)) x - f.deriv (j+2) (b (j+1)) x -
    ∑ k, f.bracket (j+1) (j+2) k x • b k x

theorem curlDual_smooth [CompleteSpace E] (f : Frame I M) {b : Fin 3 → M → P →L[ℝ] ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ,P →L[ℝ] ℝ) ∞ (curlDual f b j) :=
  ((frame_deriv_smooth f (hb _) _).sub (frame_deriv_smooth f (hb _) _)).sub
    (ContMDiff.sum fun k _ => (frame_bracket_smooth f _ _ k).smul (hb k))

theorem curl_formsOfDual (f : Frame I M) {b : Fin 3 → M → P →L[ℝ] ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) (z : P) (x : M) (j : Fin 3) :
    f.curl (f.components (formsOfDual f b hb z)) x j = curlDual f b j x z := by
  rw [components_formsOfDual]
  change f.deriv (j + 1) (fun y => b (j + 2) y z) x -
    f.deriv (j + 2) (fun y => b (j + 1) y z) x - _ = _
  have hd (i k : Fin 3) : f.deriv i (fun y => b k y z) x = (f.deriv i (b k) x) z :=
    frame_deriv_linear f (ContinuousLinearMap.apply ℝ ℝ z) (hb k) i x
  rw [hd, hd]
  simp [curlDual, smul_eq_mul]

/-- A continuous field of bounded functionals gives a bounded map into the
supremum norm on continuous fields over a compact base. -/
def evaluations [CompactSpace M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : M → P →L[ℝ] V) (hB : Continuous B) : P →L[ℝ] C(M,V) := by
  let L : P →ₗ[ℝ] C(M,V) :=
    { toFun := fun z => ⟨fun x => B x z, (ContinuousLinearMap.apply ℝ V z).continuous.comp hB⟩
      map_add' := fun z y => ContinuousMap.ext fun x => (B x).map_add z y
      map_smul' := fun t z => ContinuousMap.ext fun x => (B x).map_smul t z }
  let s : C(M, P →L[ℝ] V) := ⟨B,hB⟩
  refine L.mkContinuous ‖s‖ ?_
  intro z
  apply (ContinuousMap.norm_le (L z) (mul_nonneg (norm_nonneg s) (norm_nonneg z))).2
  intro x
  exact ((B x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (s.norm_coe_le_norm x) (norm_nonneg z))

def curlMap [CompactSpace M] [CompleteSpace E] (f : Frame I M) (b : Fin 3 → M → P →L[ℝ] ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) : P →L[ℝ] C(M, Fin 3 → ℝ) :=
  evaluations (fun x => ContinuousLinearMap.pi fun j => curlDual f b j x)
    ((ContinuousLinearMap.piEquivL ℝ P (fun _ : Fin 3 => ℝ)).continuous.comp
      (continuous_pi fun j => (curlDual_smooth f hb j).continuous))

theorem curlMap_eq [CompactSpace M] [CompleteSpace E] (f : Frame I M) {b : Fin 3 → M → P →L[ℝ] ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ, P →L[ℝ] ℝ) ∞ (b j)) (z : P) (x : M) (j : Fin 3) :
    curlMap f b hb z x j = f.curl (f.components (formsOfDual f b hb z)) x j :=
  (curl_formsOfDual f hb z x j).symm

end Submission.Obl.Weinstein__parametricIrreducibleTransversality
