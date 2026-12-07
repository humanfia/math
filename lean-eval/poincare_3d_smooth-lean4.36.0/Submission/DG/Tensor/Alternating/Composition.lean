-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/AnalyticTransfer.lean, DifferentialGeometry/Tensor/Multilinear/Smoothness/LinearIsometry.lean, DifferentialGeometry/Tensor/Multilinear/Composition.lean, DifferentialGeometry/Tensor/Alternating/Composition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/AnalyticTransfer.lean ======
section


noncomputable section


open Filter
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace AnalyticTransfer

variable {𝕜 X F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

lemma tendsto_slope_of_hasFDerivAt {f : X → F} {f' : X →L[𝕜] F} {x : X}
    (hf : HasFDerivAt f f' x) (v : X) :
    Tendsto (fun t : 𝕜 => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] (0 : 𝕜)) (𝓝 (f' v)) := by
  have hlim : Tendsto (fun t : 𝕜 => t⁻¹ • (f (x + (t⁻¹)⁻¹ • v) - f x))
      (𝓝[≠] (0 : 𝕜)) (𝓝 (f' v)) := by
    exact hf.lim v (l := 𝓝[≠] (0 : 𝕜)) (c := fun t : 𝕜 => t⁻¹) (by
      convert (tendsto_norm_cobounded_atTop (E := 𝕜)).comp
        (tendsto_inv₀_nhdsNE_zero (α := 𝕜)) using 1
      rfl)
  convert hlim using 1
  ext t
  rw [inv_inv]

lemma mem_submodule_of_hasFDerivAt {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : X → F} {f' : X →L[𝕜] F} {x : X} (hf : HasFDerivAt f f' x)
    (hfS : ∀ y, f y ∈ S) (v : X) : f' v ∈ S := by
  have h₁ : Tendsto (fun t : 𝕜 => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] (0 : 𝕜)) (𝓝 (f' v)) :=
    tendsto_slope_of_hasFDerivAt hf v
  have h₂ : ∀ᶠ t : 𝕜 in 𝓝[≠] (0 : 𝕜), t⁻¹ • (f (x + t • v) - f x) ∈ S := by
    filter_upwards with t
    exact S.smul_mem _ (S.sub_mem (hfS (x + t • v)) (hfS x))
  have h₃ : f' v ∈ closure (S : Set F) := mem_closure_of_tendsto h₁ h₂
  exact hS.closure_subset h₃

lemma hasFDerivAt_codRestrict {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : X → F} {f' : X →L[𝕜] F} {x : X} (hf : HasFDerivAt f f' x)
    (hfS : ∀ y, f y ∈ S) :
    HasFDerivAt (fun y => ⟨f y, hfS y⟩ : X → S)
      (f'.codRestrict S (fun v => mem_submodule_of_hasFDerivAt hS hf hfS v)) x := by
  refine (hasFDerivAt_iff_tendsto (E := X) (F := S)
    (f := fun y : X => ⟨f y, hfS y⟩)
    (f' := f'.codRestrict S (fun v => mem_submodule_of_hasFDerivAt hS hf hfS v))
    (x := x)).2 ?_
  simpa [← Submodule.norm_coe] using (hasFDerivAt_iff_tendsto.mp hf)

def multilinearValues (S : Submodule 𝕜 F) (k : ℕ) : Submodule 𝕜 (X [×k]→L[𝕜] F) where
  carrier := {T | ∀ v : Fin k → X, T v ∈ S}
  zero_mem' := by intro v; exact S.zero_mem
  add_mem' := by
    intro T U hT hU v
    exact S.add_mem (hT v) (hU v)
  smul_mem' := by
    intro c T hT v
    exact S.smul_mem c (hT v)

lemma isClosed_multilinearValues {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) (k : ℕ) :
    IsClosed {T : X [×k]→L[𝕜] F | ∀ v : Fin k → X, T v ∈ S} := by
  rw [show {T : X [×k]→L[𝕜] F | ∀ v : Fin k → X, T v ∈ S} =
      ⋂ v : Fin k → X, {T : X [×k]→L[𝕜] F | T v ∈ S} by
    ext T
    simp]
  exact isClosed_iInter (fun v : Fin k → X => hS.preimage
    (show Continuous fun T : X [×k]→L[𝕜] F => T v from continuous_eval_const v))

lemma fderiv_mem_multilinearValues {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {k : ℕ} {g : X → X [×k]→L[𝕜] F} {g' : X →L[𝕜] X [×k]→L[𝕜] F} {x : X} (hg : HasFDerivAt g g' x)
    (hgS : ∀ y v, g y v ∈ S) (v : X) (w : Fin k → X) : g' v w ∈ S := by
  have hw : g' v ∈ multilinearValues S k :=
    mem_submodule_of_hasFDerivAt (F := X [×k]→L[𝕜] F) (S := multilinearValues S k)
      (by simpa [multilinearValues] using isClosed_multilinearValues hS k)
      hg (fun y w' => hgS y w') v
  exact hw w

lemma hasFTaylorSeriesUpTo_coe_mem {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : X → F} {p : X → FormalMultilinearSeries 𝕜 X F} {n : WithTop ℕ∞}
    (hp : HasFTaylorSeriesUpTo n f p) (hfS : ∀ x, f x ∈ S) :
    ∀ k : ℕ, k ≤ n → ∀ x : X, ∀ v : Fin k → X, p x k v ∈ S := by
  intro k
  induction k
  case zero =>
    intro hk x v
    have h : (p x 0) v = f x := by
      calc
        (p x 0) v = (p x 0).curry0 := by
          rw [ContinuousMultilinearMap.curry0_apply]
          congr
          ext i
          exact Fin.elim0 i
        _ = f x := hp.zero_eq x
    simpa [h] using hfS x
  case succ k ih =>
    intro hk x v
    have hmn : (k : WithTop ℕ∞) < n := by
      have hklt : (k : WithTop ℕ∞) < (k + 1 : WithTop ℕ∞) := by
        exact_mod_cast (Nat.lt_succ_self k)
      exact hklt.trans_le hk
    have hderiv : HasFDerivAt (fun y => p y k) (p x (k + 1)).curryLeft x :=
      hp.fderiv k hmn x
    have hmem : ∀ (y : X) (w : Fin k → X), p y k w ∈ S := by
      intro y w
      have hkle : (k : WithTop ℕ∞) ≤ (k + 1 : WithTop ℕ∞) := by
        exact_mod_cast (Nat.le_succ k)
      exact ih (le_trans hkle hk) y w
    have hfderiv : ∀ (v : X) (w : Fin k → X), fderiv 𝕜 (fun y => p y k) x v w ∈ S := by
      intro v w
      have hw : fderiv 𝕜 (fun y => p y k) x v ∈ multilinearValues S k :=
        by
          rw [hderiv.fderiv]
          exact mem_submodule_of_hasFDerivAt (F := X [×k]→L[𝕜] F) (S := multilinearValues S k)
            (by simpa [multilinearValues] using isClosed_multilinearValues hS k)
            hderiv (fun y w' => hmem y w') v
      exact hw w
    have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    have hmain : p x (k + 1) v = (fderiv 𝕜 (fun y => p y k) x (v 0)) (Fin.tail v) := by
      rw [← hcons, hderiv.fderiv, ContinuousMultilinearMap.curryLeft_apply]
      simp [Fin.cons_zero]
    simpa [hmain] using hfderiv (v 0) (Fin.tail v)

lemma iteratedFDeriv_mem_submodule {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : X → F} {x : X} {n : ℕ} (hf : ContDiff 𝕜 ω f) (hfS : ∀ y, f y ∈ S)
    (v : Fin n → X) : iteratedFDeriv 𝕜 n f x v ∈ S := by
  exact hasFTaylorSeriesUpTo_coe_mem hS hf.ftaylorSeries hfS n (by exact le_top) x v

lemma fpowerSeries_diag_eq_inv_factorial_smul_iteratedFDeriv [CharZero 𝕜]
    {f : X → F} {p : FormalMultilinearSeries 𝕜 X F} {x : X} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p x r) (hfa : AnalyticOn 𝕜 f Set.univ) (n : ℕ) (y : X) :
    p n (fun _ : Fin n => y) = ((Nat.factorial n : 𝕜)⁻¹) • iteratedFDeriv 𝕜 n f x
      (fun _ : Fin n => y) := by
  have h := HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum hp hfa (v := fun _ : Fin n => y)
  have hsum : (∑ σ : Equiv.Perm (Fin n), p n (fun _ : Fin n => y)) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : 𝕜) • p n (fun _ : Fin n => y) := by
    rw [Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul 𝕜 (Fintype.card (Equiv.Perm (Fin n)))
      (p n (fun _ : Fin n => y))).symm
  have hdiag : iteratedFDeriv 𝕜 n f x (fun _ : Fin n => y) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : 𝕜) • p n (fun _ : Fin n => y) := by
    rw [h, hsum]
  have hfact : (Fintype.card (Equiv.Perm (Fin n)) : ℕ) = Nat.factorial n := by
    simpa using (Fintype.card_perm (α := Fin n))
  rw [hfact] at hdiag
  calc
    p n (fun _ : Fin n => y) = ((Nat.factorial n : 𝕜)⁻¹) •
        ((Nat.factorial n : 𝕜) • p n (fun _ : Fin n => y)) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      simp
    _ = ((Nat.factorial n : 𝕜)⁻¹) • iteratedFDeriv 𝕜 n f x (fun _ : Fin n => y) := by
      rw [hdiag]

section real

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance mlNormSubmodule (S : Submodule ℝ F) (k : ℕ) :
    Norm (X [×k]→L[ℝ] S) := ⟨fun T =>
      ‖(S.subtypeₗᵢ : S →ₗᵢ[ℝ] F).toContinuousLinearMap.compContinuousMultilinearMap T‖⟩

lemma radius_le_radius_of_norm_le {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    {p : FormalMultilinearSeries ℝ X G₁} {q : FormalMultilinearSeries ℝ X G₂}
    (h : ∀ n, ‖q n‖ ≤ ‖p n‖) : p.radius ≤ q.radius := by
  rw [FormalMultilinearSeries.radius, FormalMultilinearSeries.radius]
  exact iSup_le fun r => iSup_le fun C => iSup_le fun hC =>
    le_iSup_of_le r <| le_iSup_of_le C <|
      le_iSup (f := fun _ : ∀ n, ‖q n‖ * (r : ℝ) ^ n ≤ C => (r : ℝ≥0∞))
        (fun n => (mul_le_mul_of_nonneg_right (h n) (pow_nonneg (by positivity) n)).trans (hC n))

lemma ftaylorSeries_norm_le {f : X → F} {p : FormalMultilinearSeries ℝ X F} {x : X} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p x r) (hfa : AnalyticOn ℝ f Set.univ) (n : ℕ) :
    ‖ftaylorSeries ℝ f x n‖ ≤ (Nat.factorial n : ℝ) * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (f := ftaylorSeries ℝ f x n) (M := (Nat.factorial n : ℝ) * ‖p n‖) (by positivity) ?_
  intro v
  calc
    ‖(ftaylorSeries ℝ f x n) v‖ = ‖iteratedFDeriv ℝ n f x v‖ := rfl
    _ = ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))‖ := by
      rw [HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum hp hfa]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i => v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      calc
        ‖p n (fun i => v (σ i))‖ ≤ ‖p n‖ * ∏ i, ‖v (σ i)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖p n‖ * ∏ i, ‖v i‖ := by
          simp [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = (Nat.factorial n : ℝ) * (‖p n‖ * ∏ i, ‖v i‖) := by
      rw [Finset.sum_const, Finset.card_univ]
      norm_num [Fintype.card_perm (α := Fin n)]
    _ = (Nat.factorial n : ℝ) * ‖p n‖ * ∏ i, ‖v i‖ := by ring

lemma analyticOnNhd_codRestrict_real {S : Submodule ℝ F} (hS : IsClosed (S : Set F))
    {f : X → F} (hf : AnalyticOnNhd ℝ f Set.univ) (hfS : ∀ x, f x ∈ S) :
    AnalyticOnNhd ℝ (fun x => ⟨f x, hfS x⟩ : X → S) Set.univ := by
  intro x hx
  rcases hf x hx with ⟨p, r, hp⟩
  have hfa : AnalyticOn ℝ f Set.univ := hf.analyticOn
  have hft : HasFTaylorSeriesUpTo ω f (ftaylorSeries ℝ f) := hf.contDiff.ftaylorSeries
  have hmem : ∀ (n : ℕ) (v : Fin n → X), (ftaylorSeries ℝ f x n) v ∈ S := by
    intro n v
    exact hasFTaylorSeriesUpTo_coe_mem hS hft hfS n (by exact le_top) x v
  let q : FormalMultilinearSeries ℝ X S := fun n =>
    ((Nat.factorial n : ℝ)⁻¹ • (ftaylorSeries ℝ f x n).codRestrict S (hmem n))
  have hasSum : ∀ {y}, y ∈ Metric.eball (0 : X) r →
      HasSum (fun n : ℕ => q n (fun _ : Fin n => y)) (⟨f (x + y), hfS (x + y)⟩ : S) := by
    intro y hy
    have hqF : ∀ n : ℕ, ((q n (fun _ : Fin n => y) : S) : F) = p n (fun _ : Fin n => y) := by
      intro n
      have hrel : p n (fun _ : Fin n => y) =
          ((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f x (fun _ : Fin n => y) :=
        fpowerSeries_diag_eq_inv_factorial_smul_iteratedFDeriv (𝕜 := ℝ) hp hfa n y
      calc
        ((q n (fun _ : Fin n => y) : S) : F)
            = ((Nat.factorial n : ℝ)⁻¹) • (ftaylorSeries ℝ f x n) (fun _ : Fin n => y) := by
              rfl
        _ = ((Nat.factorial n : ℝ)⁻¹) • iteratedFDeriv ℝ n f x (fun _ : Fin n => y) := by
              rw [ftaylorSeries]
        _ = p n (fun _ : Fin n => y) := hrel.symm
    have hF : HasSum (fun n : ℕ => (q n (fun _ : Fin n => y) : F)) (f (x + y)) := by
      exact (tendsto_congr (fun s : Finset ℕ => by
        apply Finset.sum_congr rfl
        intro n hn
        exact hqF n)).mpr (hp.hasSum hy)
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, q n (fun _ : Fin n => y))
      (SummationFilter.unconditional ℕ).filter (𝓝 (⟨f (x + y), hfS (x + y)⟩ : S))
    rw [tendsto_subtype_rng]
    simpa [HasSum] using hF
  have hqnorm : ∀ n, ‖q n‖ ≤ ‖p n‖ := by
    intro n
    have hincl : (S.subtypeₗᵢ : S →ₗᵢ[ℝ] F).toContinuousLinearMap.compContinuousMultilinearMap (q n)
        = (Nat.factorial n : ℝ)⁻¹ • (ftaylorSeries ℝ f x n) := by
      ext v
      rfl
    have hnorm : ‖(Nat.factorial n : ℝ)⁻¹‖ = (Nat.factorial n : ℝ)⁻¹ := by
      exact Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (Nat.factorial n : ℝ)))
    calc
      ‖q n‖ = ‖(S.subtypeₗᵢ : S →ₗᵢ[ℝ] F).toContinuousLinearMap.compContinuousMultilinearMap
        (q n)‖ := rfl
      _ = ‖(Nat.factorial n : ℝ)⁻¹ • (ftaylorSeries ℝ f x n)‖ := by rw [hincl]
      _ ≤ ‖(Nat.factorial n : ℝ)⁻¹‖ * ‖ftaylorSeries ℝ f x n‖ :=
        norm_smul_le (r := (Nat.factorial n : ℝ)⁻¹) (x := ftaylorSeries ℝ f x n)
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * ((Nat.factorial n : ℝ) * ‖p n‖) := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left (ftaylorSeries_norm_le hp hfa n) (by positivity)
      _ = ‖p n‖ := by
        have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
  have hrad : r ≤ q.radius := by
    exact (hp.r_le).trans (radius_le_radius_of_norm_le (p := p) (q := q) hqnorm)
  exact ⟨q, r, ⟨hrad, hp.r_pos, hasSum⟩⟩

def linearIsometryEquivRange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E →ₗᵢ[ℝ] F) : E ≃ₗᵢ[ℝ] e.toLinearMap.range where
  toFun := fun x => ⟨e x, LinearMap.mem_range_self (e : E →ₗ[ℝ] F) x⟩
  invFun := fun y => Classical.choose y.2
  left_inv := by
    intro x
    have hspec := Classical.choose_spec
      (show ∃ x' : E, (e : E →ₗ[ℝ] F) x' = e x from
        LinearMap.mem_range_self (e : E →ₗ[ℝ] F) x)
    exact e.injective hspec
  right_inv := by
    intro y
    ext
    exact Classical.choose_spec y.2
  map_add' := by
    intro x y
    ext
    simp [map_add]
  map_smul' := by
    intro c x
    ext
    simp [map_smul]
  norm_map' := by
    intro x
    simp [e.norm_map]

theorem contDiff_of_comp_linearIsometry_omega {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E →ₗᵢ[ℝ] F) (he : IsClosed (Set.range e)) {g : X → E}
    (hg : ContDiff ℝ ω fun x => e (g x)) : ContDiff ℝ ω g := by
  rw [contDiff_omega_iff_analyticOnNhd] at hg ⊢
  intro x hx
  let S : Submodule ℝ F := e.toLinearMap.range
  have heS : IsClosed (S : Set F) := by
    dsimp only [S]
    rw [LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
    exact he
  have h₁ : AnalyticOnNhd ℝ (fun x : X => ⟨e (g x),
    LinearMap.mem_range_self (e : E →ₗ[ℝ] F) (g x)⟩ : X → S)
      Set.univ := by
    exact analyticOnNhd_codRestrict_real heS hg (fun x =>
      LinearMap.mem_range_self (e : E →ₗ[ℝ] F) (g x))
  let e₀ : E ≃ₗᵢ[ℝ] S := linearIsometryEquivRange e
  have h₂ : AnalyticAt ℝ (e₀.symm ∘ (fun x : X => ⟨e (g x),
    LinearMap.mem_range_self (e : E →ₗ[ℝ] F) (g x)⟩ : X → S)) x := by
    have hlin : AnalyticOnNhd ℝ (e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap) Set.univ :=
      (e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap).analyticOnNhd Set.univ
    exact AnalyticAt.comp (hlin (⟨e (g x),
      LinearMap.mem_range_self (e : E →ₗ[ℝ] F) (g x)⟩ : S) (by simp))
      (h₁ x hx)
  have hcongr : (fun x : X => e₀.symm (⟨e (g x),
    LinearMap.mem_range_self (e : E →ₗ[ℝ] F) (g x)⟩ : S)) = g := by
    funext x
    exact (congrArg e₀.symm (by rfl : (⟨e (g x),
      LinearMap.mem_range_self (e : E →ₗ[ℝ] F) (g x)⟩ : S) = e₀ (g x))).trans
      (e₀.symm_apply_apply (g x))
  simpa [Function.comp_def, hcongr] using h₂

lemma isClosed_range_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ψ : E →ₗᵢ[ℝ] F) (hψ : IsClosed (Set.range ψ)) :
    IsClosed (Set.range (fun T : G →L[ℝ] E => ψ.toContinuousLinearMap.comp T)) := by
  let e₀ : E ≃ₗᵢ[ℝ] ψ.toLinearMap.range := linearIsometryEquivRange ψ
  have hmem : ∀ T' : G →L[ℝ] F,
    T' ∈ Set.range (fun T : G →L[ℝ] E => ψ.toContinuousLinearMap.comp T) ↔
      ∀ x, T' x ∈ Set.range ψ := by
    intro T'
    constructor
    · rintro ⟨T, rfl⟩ x
      exact ⟨T x, rfl⟩
    · intro hT'
      let T : G →L[ℝ] E :=
        (e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (T'.codRestrict (ψ.toLinearMap.range) hT')
      refine ⟨T, ?_⟩
      ext x
      change ψ (e₀.symm ⟨T' x, hT' x⟩) = T' x
      exact congrArg Subtype.val (e₀.right_inv ⟨T' x, hT' x⟩)
  have hset : Set.range (fun T : G →L[ℝ] E => ψ.toContinuousLinearMap.comp T) =
      {T' | ∀ x, T' x ∈ Set.range ψ} := by
    ext T'
    exact hmem T'
  rw [hset]
  convert isClosed_iInter (fun x : G => hψ.preimage
    (show Continuous fun T' : G →L[ℝ] F => T' x from continuous_eval_const x)) using 1
  ext T'
  simp

end real


end AnalyticTransfer

end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/AnalyticTransfer.lean ======

-- ====== begin DifferentialGeometry/Tensor/Multilinear/Smoothness/LinearIsometry.lean ======
section


namespace LinearIsometry

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    [Module.Finite 𝕜 F]

theorem comp_contDiff_iff {L : E →ₗᵢ[𝕜] F} {f : G → E} {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (L ∘ f) ↔ ContDiff 𝕜 n f := by
  have hL : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot_of_injective L.injective
  have ⟨K', hK'⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap hL
  let K : F →L[𝕜] E := LinearMap.toContinuousLinearMap K'
  constructor
  · intro h
    have h2 : ContDiff 𝕜 n (K ∘ (L ∘ f)) := ContDiff.comp K.contDiff h
    have e1 : K ∘ L ∘ f = f := by
      ext x
      exact LinearMap.ext_iff.1 hK' (f x)
    rwa [e1] at h2
  · intro h
    exact ContDiff.comp L.contDiff h

end LinearIsometry
end
-- ====== end DifferentialGeometry/Tensor/Multilinear/Smoothness/LinearIsometry.lean ======

-- ====== begin DifferentialGeometry/Tensor/Multilinear/Composition.lean ======
section


noncomputable section Comp

namespace ContinuousLinearMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {ι : Type*} [Finite ι]

theorem compContinuousMultilinearMapL_diag_continuous :
    Continuous (fun p : M →L[𝕜] M' ↦
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : ι ↦ p) :
        ContinuousMultilinearMap 𝕜 (fun _ ↦ M') N →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ ↦ M) N))
  := by
  let := Fintype.ofFinite ι
  let φ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M →L[𝕜] M') _ :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ M) (fun _ : ι ↦ M') N
  change Continuous (fun p : M →L[𝕜] M' ↦ φ (fun _ : ι ↦ p))
  exact φ.cont.comp (continuous_pi (fun _ ↦ continuous_id))

end ContinuousLinearMap

section Continuous

variable
  (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (ι : Type*) [Finite ι]
  (F₁ F₂ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [ContinuousAdd F₁]

theorem ContinuousMultilinearMap.compContinuousLinearMapL_diag_continuous :
  Continuous (fun p : F₁ →L[𝕜] F₁ ↦
  (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : ι ↦ p) :
    ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂ →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂))
  := by
  let := Fintype.ofFinite ι
  let φ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁ →L[𝕜] F₁) _ :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ F₁) (fun _ : ι ↦ F₁) F₂
  change Continuous (fun p : F₁ →L[𝕜] F₁ ↦ φ (fun _ : ι ↦ p))
  apply Continuous.comp
  · apply ContinuousMultilinearMap.cont
  · apply continuous_pi
    intro _
    exact continuous_id

end Continuous

section Smooth
variable {𝕜 ι F₁ F₂} [NontriviallyNormedField 𝕜] [Fintype ι]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

theorem ContinuousMultilinearMap.compContinuousLinearMapL_diag_contDiff :
  ContDiff 𝕜 ⊤ (fun p : F₁ →L[𝕜] F₁ ↦
  (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : ι ↦ p) :
    ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂ →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂))
  := by
  let φ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁ →L[𝕜] F₁) _ :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ F₁) (fun _ : ι ↦ F₁) F₂
  change ContDiff 𝕜 ⊤ (fun p : F₁ →L[𝕜] F₁ ↦ φ (fun _ : ι ↦ p))
  rw [show (fun p : F₁ →L[𝕜] F₁ => φ (fun _ : ι => p)) =
    (φ : (ι → (F₁ →L[𝕜] F₁)) → _) ∘ (fun p : F₁ →L[𝕜] F₁ => (fun _ : ι => p)) from rfl]
  exact (ContinuousMultilinearMap.contDiff φ).comp
    (contDiff_pi.2 (fun _ => contDiff_id))

theorem ContinuousMultilinearMap.compContinuousLinearMapL_diag_contDiff_of_space
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] :
    ContDiff 𝕜 ⊤ (fun p : F₁ →L[𝕜] F₁' ↦
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : ι ↦ p) :
        ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁') F₂ →L[𝕜]
        ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂)) := by
  let φ : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F₁ →L[𝕜] F₁') _ :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ F₁) (fun _ : ι ↦ F₁') F₂
  change ContDiff 𝕜 ⊤ (fun p : F₁ →L[𝕜] F₁' ↦ φ (fun _ : ι ↦ p))
  rw [show (fun p : F₁ →L[𝕜] F₁' => φ (fun _ : ι => p)) =
    (φ : (ι → (F₁ →L[𝕜] F₁')) → _) ∘ (fun p : F₁ →L[𝕜] F₁' => (fun _ : ι => p)) from rfl]
  exact (ContinuousMultilinearMap.contDiff φ).comp
    (contDiff_pi.2 (fun _ => contDiff_id))

end Smooth

end Comp
end
-- ====== end DifferentialGeometry/Tensor/Multilinear/Composition.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Composition.lean ======
section


open ContinuousAlternatingMap

noncomputable section Comp

namespace ContinuousLinearMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {ι : Type*} [Fintype ι]
  {ι' : Type*} [Fintype ι']

def compContinuousAlternatingMap₂ (f : N →L[𝕜] N' →L[𝕜] N'')
    (g : M [⋀^ι]→L[𝕜] N) (h : M' [⋀^ι']→L[𝕜] N') : M [⋀^ι]→L[𝕜] M' [⋀^ι']→L[𝕜] N'' := by
  let F₁ : MultilinearMap (RingHom.id 𝕜) (fun _ ↦ M) (M' [⋀^ι']→L[𝕜] N'') := MultilinearMap.mk
    (toFun := fun v => (f (g v)).compContinuousAlternatingMap h)
    (map_update_add' := fun m i x y => by
      simp only [ContinuousAlternatingMap.map_update_add, map_add]
      congr)
    (map_update_smul' := fun m i c x => by
      rw [ContinuousAlternatingMap.map_update_smul, ContinuousLinearMap.map_smul, RingHom.id_apply]
      congr)
  let F₂ : ContinuousMultilinearMap 𝕜 (fun _ ↦ M) (M' [⋀^ι']→L[𝕜] N'') :=
    F₁.mkContinuous (‖f‖ * ‖g‖ * ‖h‖) (H := by
      intro m
      unfold F₁
      simp only [MultilinearMap.coe_mk]
      apply ContinuousAlternatingMap.opNorm_le_bound
      · positivity
      intro m'
      simp only [compContinuousAlternatingMap_coe, Function.comp_apply]
      calc
        ‖(f (g m)) (h m')‖ ≤ ‖f (g m)‖ * ‖h m'‖ := ContinuousLinearMap.le_opNorm (f (g m)) (h m')
        _ ≤ ‖f (g m)‖ * (‖h‖ * ∏ i, ‖m' i‖) := by
          apply mul_le_mul_of_nonneg_left
          · exact ContinuousAlternatingMap.le_opNorm h m'
          positivity
        _ ≤ ‖f‖ * ‖g m‖ * (‖h‖ * ∏ i, ‖m' i‖) := by
          apply mul_le_mul_of_nonneg_right
          · exact ContinuousLinearMap.le_opNorm f (g m)
          positivity
        _ ≤ ‖f‖ * (‖g‖ * ∏ i, ‖m i‖) * (‖h‖ * ∏ i, ‖m' i‖) := by
          apply mul_le_mul_of_nonneg_right
          · apply mul_le_mul_of_nonneg_left
            · exact ContinuousAlternatingMap.le_opNorm g m
            positivity
          positivity
        _ = (‖f‖ * ‖g‖ * ‖h‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)
  exact ContinuousAlternatingMap.mk F₂ (map_eq_zero_of_eq' := by
    intro v i j h₁ h₂
    simp only [MultilinearMap.toFun_eq_coe, ContinuousMultilinearMap.coe_coe,
      MultilinearMap.coe_mkContinuous, MultilinearMap.coe_mk, F₂, F₁]
    have : g v = 0 := g.map_eq_zero_of_eq' v i j h₁ h₂
    rw [this, ContinuousLinearMap.map_zero]
    ext v'
    rfl)

theorem compContinuousAlternatingMap₂_apply (f : N →L[𝕜] N' →L[𝕜] N'')
    (g : M [⋀^ι]→L[𝕜] N) (h : M' [⋀^ι']→L[𝕜] N') (m : ι → M) (m' : ι' → M') :
    f.compContinuousAlternatingMap₂ g h m m' = f (g m) (h m') :=
  rfl

theorem compContinuousAlternatingMap₂_mul_apply
    (g : M [⋀^ι]→L[𝕜] 𝕜) (h : M' [⋀^ι']→L[𝕜] 𝕜) (m : ι → M) (m' : ι' → M') :
    (ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h m m' = (g m) * (h m') :=
  rfl

theorem compContinuousAlternatingMap₂_lsmul_apply
    (g : M [⋀^ι]→L[𝕜] 𝕜) (h : M' [⋀^ι']→L[𝕜] N) (m : ι → M) (m' : ι' → M') :
    (ContinuousLinearMap.lsmul 𝕜 𝕜).compContinuousAlternatingMap₂ g h m m' = (g m) • (h m') :=
  rfl

noncomputable def _root_.LinearIsometry.compLeft {𝕜 : Type*} {𝕜₂ : Type*}
    {𝕜₃ : Type*} (E : Type*) {F : Type*} {G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G] (σ₁₂ : 𝕜 →+* 𝕜₂) {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜 →+* 𝕜₃}
    [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃]
    [RingHomIsometric σ₁₃] (f : F →ₛₗᵢ[σ₂₃] G) :
    (E →SL[σ₁₂] F) →ₛₗᵢ[σ₂₃] (E →SL[σ₁₃] G) :=
  { ContinuousLinearMap.compSL _ _ _ _ _ f.toContinuousLinearMap with
    norm_map' := fun _ ↦ f.norm_toContinuousLinearMap_comp }

omit [Fintype ι] in
theorem compContinuousAlternatingMapCLM_cont [Finite ι] :
    Continuous (ContinuousAlternatingMap.compContinuousLinearMapCLM :
    (M →L[𝕜] M') → (M' [⋀^ι]→L[𝕜] N) →L[𝕜] (M [⋀^ι]→L[𝕜] N)) := by
  let := Fintype.ofFinite ι
  let φ : (M [⋀^ι]→L[𝕜] N) →ₗᵢ[𝕜] _ := ContinuousAlternatingMap.toContinuousMultilinearMapLI
  let Φ : ((M' [⋀^ι]→L[𝕜] N) →L[𝕜] (M [⋀^ι]→L[𝕜] N)) →ₗᵢ[𝕜] _ := φ.compLeft _ (RingHom.id _)
  rw [← Φ.comp_continuous_iff]
  change Continuous (fun p : M →L[𝕜] M' ↦
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ p) :
    ContinuousMultilinearMap 𝕜 (fun _ ↦ M') N →L[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ ↦ M) N).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜))
  exact Continuous.clm_comp compContinuousMultilinearMapL_diag_continuous continuous_const

end ContinuousLinearMap

namespace ContinuousAlternatingMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {ι ι' : Type*}
variable
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  [Fintype ι] [Fintype ι']

def compContinuousAlternatingMap₂ (f : N →L[𝕜] N' →L[𝕜] N'')
    (g : M [⋀^ι]→L[𝕜] N) (h : M' [⋀^ι']→L[𝕜] N') : M [⋀^ι]→L[𝕜] M' [⋀^ι']→L[𝕜] N'' :=
  f.compContinuousAlternatingMap₂ g h

theorem compContinuousAlternatingMap₂_apply (f : N →L[𝕜] N' →L[𝕜] N'')
    (g : M [⋀^ι]→L[𝕜] N) (h : M' [⋀^ι']→L[𝕜] N') (m : ι → M) (m' : ι' → M') :
    f.compContinuousAlternatingMap₂ g h m m' = f (g m) (h m') :=
  rfl

theorem compContinuousAlternatingMap₂_mul_apply
    (g : M [⋀^ι]→L[𝕜] 𝕜) (h : M' [⋀^ι']→L[𝕜] 𝕜) (m : ι → M) (m' : ι' → M') :
    (ContinuousLinearMap.mul 𝕜 𝕜).compContinuousAlternatingMap₂ g h m m' = (g m) * (h m') :=
  rfl

theorem compContinuousAlternatingMap₂_lsmul_apply
    (g : M [⋀^ι]→L[𝕜] 𝕜) (h : M' [⋀^ι']→L[𝕜] N) (m : ι → M) (m' : ι' → M') :
    (ContinuousLinearMap.lsmul 𝕜 𝕜).compContinuousAlternatingMap₂ g h m m' = (g m) • (h m') :=
  rfl

omit [Fintype ι] in
theorem compContinuousLinearMap_compContinuousLinearMap
    {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    (L : E [⋀^ι]→L[𝕜] N) (A : E' →L[𝕜] E) (B : E'' →L[𝕜] E') :
    (L.compContinuousLinearMap A).compContinuousLinearMap B =
      L.compContinuousLinearMap (A ∘L B) := by
  ext v
  rfl

omit [Fintype ι] in
theorem compContinuousLinearMap_id {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (L : E [⋀^ι]→L[𝕜] N) :
    L.compContinuousLinearMap (ContinuousLinearMap.id 𝕜 E) = L := by
  ext v
  rfl

omit [Fintype ι] in
theorem compContinuousLinearMap_add {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (L₁ L₂ : E [⋀^ι]→L[𝕜] N)
    (A : E' →L[𝕜] E) :
    (L₁ + L₂).compContinuousLinearMap A =
      L₁.compContinuousLinearMap A + L₂.compContinuousLinearMap A := by
  ext v
  rfl

omit [Fintype ι] in
theorem compContinuousLinearMap_smul {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (c : 𝕜) (L : E [⋀^ι]→L[𝕜] N)
    (A : E' →L[𝕜] E) :
    (c • L).compContinuousLinearMap A = c • L.compContinuousLinearMap A := by
  ext v
  rfl

omit [Fintype ι] in
theorem compContinuousLinearMap_zero {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (A : E' →L[𝕜] E) :
    (0 : E [⋀^ι]→L[𝕜] N).compContinuousLinearMap A = 0 := by
  ext v
  rfl

end ContinuousAlternatingMap

section Continuous

variable
  (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (ι : Type*) [Finite ι]
  (F₁ F₂ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [ContinuousAdd F₁]

theorem ContinuousAlternatingMap.compContinuousLinearMapL_continuous :
    Continuous (fun p : F₁ →L[𝕜] F₁ ↦
    (ContinuousAlternatingMap.compContinuousLinearMapCLM p :
    (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) := by
  let := Fintype.ofFinite ι
  let φ : (F₁ [⋀^ι]→L[𝕜] F₂) →ₗᵢ[𝕜] _ := ContinuousAlternatingMap.toContinuousMultilinearMapLI
  let Φ : ((F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)) →ₗᵢ[𝕜] _ := φ.compLeft _ (RingHom.id _)
  rw [← Φ.comp_continuous_iff]
  change Continuous (fun p : F₁ →L[𝕜] F₁ ↦
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ p) :
    ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂ →L[𝕜]
    ContinuousMultilinearMap 𝕜 (fun _ ↦ F₁) F₂).comp
    (toContinuousMultilinearMapCLM 𝕜))
  exact (ContinuousMultilinearMap.compContinuousLinearMapL_diag_continuous 𝕜 ι F₁ F₂).clm_comp
    continuous_const

end Continuous

section Smooth
variable {𝕜 ι F₁ F₂} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

open scoped Bundle Manifold

omit [CharZero 𝕜] in
private theorem norm_alternatization_le (f : ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) :
    ‖ContinuousMultilinearMap.alternatization f‖ ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) * ‖f‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖ContinuousMultilinearMap.alternatization f v‖ ≤
    (Fintype.card (Equiv.Perm ι) : ℝ) * ‖f‖ * ∏ i, ‖v i‖
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  calc
    ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • f (v ∘ σ)‖
        ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm ι, ‖f‖ * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      have hnorm : ‖Equiv.Perm.sign σ • f (v ∘ σ)‖ = ‖f (v ∘ σ)‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hnorm]
      calc
        ‖f (v ∘ σ)‖ ≤ ‖f‖ * ∏ i, ‖(v ∘ σ) i‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖f‖ * ∏ i, ‖v i‖ := by
          simp only [Function.comp_apply]
          rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = (Fintype.card (Equiv.Perm ι) : ℝ) * (‖f‖ * ∏ i, ‖v i‖) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card (Equiv.Perm ι) : ℝ) * ‖f‖ * ∏ i, ‖v i‖ := by ring

noncomputable def ContinuousMultilinearMap.alternatizationCLM : (ContinuousMultilinearMap 𝕜
    (fun _ : ι => F₁) F₂) →L[𝕜]
    (F₁ [⋀^ι]→L[𝕜] F₂) :=
  LinearMap.mkContinuous
    { toFun := fun f => (↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹ •
        ContinuousMultilinearMap.alternatization f
      map_add' := by
        intro f g
        ext v
        rw [show ContinuousMultilinearMap.alternatization (f + g) =
            ContinuousMultilinearMap.alternatization f +
              ContinuousMultilinearMap.alternatization g from
          (ContinuousMultilinearMap.alternatization.map_add f g)]
        rw [smul_add]
      map_smul' := by
        intro c f
        have hlin : ContinuousMultilinearMap.alternatization (c • f) =
            c • ContinuousMultilinearMap.alternatization f := by
          ext v
          rw [ContinuousMultilinearMap.alternatization_apply_apply]
          simp only [_root_.smul_apply]
          rw [ContinuousAlternatingMap.smul_apply,
            ContinuousMultilinearMap.alternatization_apply_apply,
            Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        ext v
        simp only [ContinuousAlternatingMap.smul_apply, hlin]
        exact smul_comm ((↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹) c
          (ContinuousMultilinearMap.alternatization f v) }
    (‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ * Fintype.card (Equiv.Perm ι))
    (by
      intro f
      calc
        ‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹ • ContinuousMultilinearMap.alternatization f‖
            ≤ ‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ *
                ‖ContinuousMultilinearMap.alternatization f‖ :=
              norm_smul_le (r := (↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹)
                (x := ContinuousMultilinearMap.alternatization f)
        _ ≤ ‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ *
                ((Fintype.card (Equiv.Perm ι) : ℝ) * ‖f‖) := by
          exact mul_le_mul_of_nonneg_left (norm_alternatization_le f) (norm_nonneg _)
        _ = (‖(↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹‖ * Fintype.card (Equiv.Perm ι)) * ‖f‖ := by
          ring)

theorem ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap
    (L : F₁ [⋀^ι]→L[𝕜] F₂) :
    ContinuousMultilinearMap.alternatizationCLM
      (ContinuousAlternatingMap.toContinuousMultilinearMap L) = L := by
  ext v
  simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousAlternatingMap.smul_apply]
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  change ((↑(Fintype.card (Equiv.Perm ι)) : 𝕜)⁻¹ •
    (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • L (v ∘ σ))) = L v
  have hsum : ∑ σ : Equiv.Perm ι,
    Equiv.Perm.sign σ • L (v ∘ σ) = (Fintype.card (Equiv.Perm ι) : 𝕜) • L v := by
    calc
      (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • L (v ∘ σ)) = ∑ σ : Equiv.Perm ι, L v := by
        apply Finset.sum_congr rfl
        intro σ _
        change Equiv.Perm.sign σ • (L.toAlternatingMap (v ∘ σ)) = L.toAlternatingMap v
        rw [L.toAlternatingMap.map_perm v σ]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · rw [hs]
          exact (one_zsmul (a := ((↑(1 : ℤˣ) : ℤ) • L.toAlternatingMap v))).trans
            (one_zsmul (a := L.toAlternatingMap v))
        · rw [hs]
          exact ((neg_one_zsmul (x := ((↑(-1 : ℤˣ) : ℤ) • L.toAlternatingMap v))).trans
            (congrArg Neg.neg (neg_one_zsmul (x := L.toAlternatingMap v)))).trans
            (neg_neg (a := L.toAlternatingMap v))
      _ = (Fintype.card (Equiv.Perm ι) : 𝕜) • L v := by
        rw [Finset.sum_const]
        exact (Nat.cast_smul_eq_nsmul 𝕜 (Fintype.card (Equiv.Perm ι)) (L v)).symm
  rw [hsum]
  simp only [Fintype.card_perm, smul_smul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos (Fintype.card ι)).ne',
    Nat.factorial_ne_zero (Fintype.card ι)]
  simp

omit [CharZero 𝕜] in
theorem ContinuousMultilinearMap.alternatizationCLM_compContinuousLinearMap
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁']
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)
    (A : F₁' →L[𝕜] F₁) :
    ContinuousMultilinearMap.alternatizationCLM
        (f.compContinuousLinearMap (fun _ => A)) =
      (ContinuousMultilinearMap.alternatizationCLM f).compContinuousLinearMap A := by
  ext v
  simp only [ContinuousMultilinearMap.alternatizationCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1

omit [DecidableEq ι] in
theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff :
    ContDiff 𝕜 ⊤ (fun p : F₁ →L[𝕜] F₁ =>
      (compContinuousLinearMapCLM p : (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜]
        (F₁ [⋀^ι]→L[𝕜] F₂))) := by
  classical
  let ψ : (F₁ [⋀^ι]→L[𝕜] F₂) →ₗᵢ[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI
  let altCLM : (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂) :=
    ContinuousMultilinearMap.alternatizationCLM
  let B : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) →ₗ[𝕜]
      (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂) :=
    { toFun := fun M => altCLM.comp (M.comp ψ.toContinuousLinearMap)
      map_add' := by intro M₁ M₂; ext L; simp
      map_smul' := by intro c M; ext L; simp }
  have hbound : ∀ (M : (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)),
      ‖B M‖ ≤ ‖altCLM‖ * ‖M‖ := by
    intro M
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg altCLM)
      (norm_nonneg M)) ?_
    intro L
    calc
      ‖altCLM (M (ψ L))‖ ≤ ‖altCLM‖ * ‖M (ψ L)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖altCLM‖ * (‖M‖ * ‖L‖) := by
        have h1 : ‖M (ψ L)‖ ≤ ‖M‖ * ‖L‖ := by
          calc
            ‖M (ψ L)‖ ≤ ‖M‖ * ‖ψ L‖ := ContinuousLinearMap.le_opNorm M (ψ L)
            _ = ‖M‖ * ‖L‖ := by rw [ψ.norm_map]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg altCLM)
      _ = ‖altCLM‖ * ‖M‖ * ‖L‖ := by rw [← mul_assoc]
  have hΦlin : IsLinearMap 𝕜 (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
      (B M : (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) :=
    { map_add := by intro M₁ M₂; ext L; simp
      map_smul := by intro c M; ext L; simp }
  have hΦ : IsBoundedLinearMap 𝕜 (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
      (B M : (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) :=
    hΦlin.with_bound (‖altCLM‖) hbound
  have hΦcont : ContDiff 𝕜 ⊤ (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
      (B M : (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) := by
    simpa using (IsBoundedLinearMap.contDiff (𝕜 := 𝕜) (n := ⊤)
      (f := (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜]
        (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
        (B M : (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)))) hΦ)
  convert hΦcont.comp ContinuousMultilinearMap.compContinuousLinearMapL_diag_contDiff using 1
  funext p
  ext L x
  change (compContinuousLinearMapCLM p) L x =
    (ContinuousMultilinearMap.alternatizationCLM
      (ContinuousAlternatingMap.toContinuousMultilinearMap
      (L.compContinuousLinearMap p))) x
  rw [ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap]
  rfl

omit [DecidableEq ι] in
theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff :
    let F : (F₁ →L[𝕜] F₁) → (F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)
      := fun p ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM p
    ContMDiff (𝓘(𝕜, (F₁ →L[𝕜] F₁))) (𝓘(𝕜, ((F₁ [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)))) ⊤ F := by
  rw [contMDiff_iff_contDiff]
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff

omit [DecidableEq ι] in
theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] :
    ContDiff 𝕜 ⊤ (fun p : F₁ →L[𝕜] F₁' =>
      (compContinuousLinearMapCLM p : (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜]
        (F₁ [⋀^ι]→L[𝕜] F₂))) := by
  classical
  let ψ : (F₁' [⋀^ι]→L[𝕜] F₂) →ₗᵢ[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI
  let ψ₀ : (F₁ [⋀^ι]→L[𝕜] F₂) →ₗᵢ[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI
  let altCLM : (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜] (F₁' [⋀^ι]→L[𝕜] F₂) :=
    ContinuousMultilinearMap.alternatizationCLM
  let altCLM₀ : (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂) :=
    ContinuousMultilinearMap.alternatizationCLM
  let B : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) →ₗ[𝕜]
      (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂) :=
    { toFun := fun M => altCLM₀.comp (M.comp ψ.toContinuousLinearMap)
      map_add' := by intro M₁ M₂; ext L; simp
      map_smul' := by intro c M; ext L; simp }
  have hbound : ∀ (M : (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)),
      ‖B M‖ ≤ ‖altCLM₀‖ * ‖M‖ := by
    intro M
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg altCLM₀)
      (norm_nonneg M)) ?_
    intro L
    calc
      ‖altCLM₀ (M (ψ L))‖ ≤ ‖altCLM₀‖ * ‖M (ψ L)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖altCLM₀‖ * (‖M‖ * ‖L‖) := by
        have h1 : ‖M (ψ L)‖ ≤ ‖M‖ * ‖L‖ := by
          calc
            ‖M (ψ L)‖ ≤ ‖M‖ * ‖ψ L‖ := ContinuousLinearMap.le_opNorm M (ψ L)
            _ = ‖M‖ * ‖L‖ := by rw [ψ.norm_map]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg altCLM₀)
      _ = ‖altCLM₀‖ * ‖M‖ * ‖L‖ := by rw [← mul_assoc]
  have hΦlin : IsLinearMap 𝕜 (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
      (B M : (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) :=
    { map_add := by intro M₁ M₂; ext L; simp
      map_smul := by intro c M; ext L; simp }
  have hΦ : IsBoundedLinearMap 𝕜 (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
      (B M : (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) :=
    hΦlin.with_bound (‖altCLM₀‖) hbound
  have hΦcont : ContDiff 𝕜 ⊤ (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜]
      (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
      (B M : (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂))) := by
    simpa using (IsBoundedLinearMap.contDiff (𝕜 := 𝕜) (n := ⊤)
      (f := (fun M : ((ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁') F₂) →L[𝕜]
        (ContinuousMultilinearMap 𝕜 (fun _ : ι => F₁) F₂)) =>
        (B M : (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)))) hΦ)
  convert hΦcont.comp ContinuousMultilinearMap.compContinuousLinearMapL_diag_contDiff_of_space
    using 1
  funext p
  ext L x
  change (compContinuousLinearMapCLM p) L x =
    (ContinuousMultilinearMap.alternatizationCLM
      (ContinuousAlternatingMap.toContinuousMultilinearMap
      (L.compContinuousLinearMap p))) x
  rw [ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap]
  rfl

omit [DecidableEq ι] in
theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] :
    let F : (F₁ →L[𝕜] F₁') → (F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)
      := fun p ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM p
    ContMDiff (𝓘(𝕜, (F₁ →L[𝕜] F₁'))) (𝓘(𝕜,
      ((F₁' [⋀^ι]→L[𝕜] F₂) →L[𝕜] (F₁ [⋀^ι]→L[𝕜] F₂)))) ⊤ F := by
  rw [contMDiff_iff_contDiff]
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space

end Smooth

section Smooth
variable {ι F₁ F₂} [Fintype ι]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

open scoped Bundle Manifold

theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_real :
    ContDiff ℝ ⊤ (fun p : F₁ →L[ℝ] F₁ =>
      (compContinuousLinearMapCLM p : (F₁ [⋀^ι]→L[ℝ] F₂) →L[ℝ]
        (F₁ [⋀^ι]→L[ℝ] F₂))) := by
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff

theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_real :
    let F : (F₁ →L[ℝ] F₁) → (F₁ [⋀^ι]→L[ℝ] F₂) →L[ℝ] (F₁ [⋀^ι]→L[ℝ] F₂)
      := fun p ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM p
    ContMDiff (𝓘(ℝ, (F₁ →L[ℝ] F₁))) (𝓘(ℝ, ((F₁ [⋀^ι]→L[ℝ] F₂) →L[ℝ] (F₁ [⋀^ι]→L[ℝ] F₂)))) ⊤ F := by
  rw [contMDiff_iff_contDiff]
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_real

theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space_real
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] :
    ContDiff ℝ ⊤ (fun p : F₁ →L[ℝ] F₁' =>
      (compContinuousLinearMapCLM p : (F₁' [⋀^ι]→L[ℝ] F₂) →L[ℝ]
        (F₁ [⋀^ι]→L[ℝ] F₂))) := by
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space

theorem ContinuousAlternatingMap.compContinuousLinearMapCLM_contMDiff_of_space_real
    {F₁' : Type*} [NormedAddCommGroup F₁'] [NormedSpace ℝ F₁'] :
    let F : (F₁ →L[ℝ] F₁') → (F₁' [⋀^ι]→L[ℝ] F₂) →L[ℝ] (F₁ [⋀^ι]→L[ℝ] F₂)
      := fun p ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM p
    ContMDiff (𝓘(ℝ, (F₁ →L[ℝ] F₁'))) (𝓘(ℝ,
      ((F₁' [⋀^ι]→L[ℝ] F₂) →L[ℝ] (F₁ [⋀^ι]→L[ℝ] F₂)))) ⊤ F := by
  rw [contMDiff_iff_contDiff]
  exact ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space_real

end Smooth

end Comp
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Composition.lean ======
