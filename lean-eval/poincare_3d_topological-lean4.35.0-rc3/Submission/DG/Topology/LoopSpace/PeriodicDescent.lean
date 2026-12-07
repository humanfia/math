-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Periodic/SmoothingFamilies.lean, DifferentialGeometry/Topology/LoopSpace/UniformSmoothing.lean, DifferentialGeometry/Topology/LoopSpace/PeriodicDescent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Support
import Submission.DG.Analysis.Calculus.Periodic.Smoothing
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Periodic/SmoothingFamilies.lean ======
section










noncomputable section

open MeasureTheory Filter Function ContinuousLinearMap Set
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]



theorem continuous_convolution_family {k : ℝ → ℝ} (hk : Continuous k)
    (hks : HasCompactSupport k) {f : K × ℝ → F} (hf : Continuous f) :
    Continuous (fun p : K × ℝ => (k ⋆[lsmul ℝ ℝ, volume] (fun t => f (p.1, t))) p.2) := by
  let G : (K × ℝ) → ℝ → F := fun p t => k t • f (p.1, p.2 - t)
  have hG : Continuous G.uncurry := by
    apply Continuous.smul (hk.comp continuous_snd)
    exact hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))
  have hzero : ∀ p t, p ∈ (univ : Set (K × ℝ)) → t ∉ tsupport k → G p t = 0 := by
    intro p t _ ht
    have hkt : k t = 0 := by
      by_contra hn
      exact ht (subset_closure hn)
    simp only [G, hkt, zero_smul]
  have hi := continuousOn_integral_of_compact_support hks hG.continuousOn hzero (μ := volume)
  simpa only [continuousOn_univ, G, convolution_def, lsmul_apply] using hi

theorem hasCompactSupport_iteratedDeriv {k : ℝ → ℝ} (hk : HasCompactSupport k) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n k) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hk
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv


theorem iteratedDeriv_convolution_left {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hks : HasCompactSupport k) {f : ℝ → F} (hf : Continuous f) (n : ℕ) :
    iteratedDeriv n (k ⋆[lsmul ℝ ℝ, volume] f) =
      (iteratedDeriv n k ⋆[lsmul ℝ ℝ, volume] f) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hkn : ContDiff ℝ ∞ (iteratedDeriv n k) := by
      rw [iteratedDeriv_eq_iterate]
      exact hk.iterate_deriv n
    exact ((hasCompactSupport_iteratedDeriv hks n).hasDerivAt_convolution_left
      (lsmul ℝ ℝ) (hkn.of_le (by simp)) hf.locallyIntegrable x).deriv


theorem continuous_iteratedDeriv_smoothPeriodic (φ : ContDiffBump (0 : ℝ))
    {f : K × ℝ → F} (hf : Continuous f) (n : ℕ) :
    Continuous (fun p : K × ℝ => iteratedDeriv n
      (smoothPeriodic φ (fun t => f (p.1, t))) p.2) := by
  have heq (p : K × ℝ) : iteratedDeriv n (smoothPeriodic φ (fun t => f (p.1, t))) =
      (iteratedDeriv n (φ.normed volume) ⋆[lsmul ℝ ℝ, volume] (fun t => f (p.1, t))) :=
    iteratedDeriv_convolution_left φ.contDiff_normed φ.hasCompactSupport_normed
      (hf.comp (continuous_const.prodMk continuous_id)) n
  simp_rw [heq]
  apply continuous_convolution_family _ (hasCompactSupport_iteratedDeriv φ.hasCompactSupport_normed n) hf
  have hk : ContDiff ℝ ∞ (iteratedDeriv n (φ.normed volume)) := by
    rw [iteratedDeriv_eq_iterate]
    exact φ.contDiff_normed.iterate_deriv n
  exact hk.continuous

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Periodic/SmoothingFamilies.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/UniformSmoothing.lean ======
section










noncomputable section

open ContinuousMap Function Metric Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology

variable {K F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem loopFamily_uniform_parameter_modulus {f : K × loopCircle → F}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k (x y : ℝ), dist x y < δ →
      dist (f (k, (x : loopCircle))) (f (k, (y : loopCircle))) < ε := by
  let A : C(loopCircle, C(K, F)) := (⟨f ∘ Prod.swap, hf.comp continuous_swap⟩ :
    C(loopCircle × K, F)).curry
  have hA : UniformContinuous A := CompactSpace.uniformContinuous_of_continuous A.continuous
  have hq : UniformContinuous (fun t : ℝ => (t : loopCircle)) :=
    (AddSubgroup.zmultiples (1 : ℝ)).normedMk.uniformContinuous
  obtain ⟨δ, hδ, hδA⟩ := Metric.uniformContinuous_iff.mp (hA.comp hq) ε hε
  refine ⟨δ, hδ, fun k x y hxy => ?_⟩
  exact (ContinuousMap.dist_apply_le_dist k).trans_lt (hδA hxy)

variable [CompleteSpace F]



theorem smoothPeriodic_uniform_approximation {f : K × loopCircle → F}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < δ →
      ∀ k t, dist (DifferentialGeometry.Analysis.smoothPeriodic φ
        (fun s : ℝ => f (k, (s : loopCircle))) t) (f (k, (t : loopCircle))) < ε := by
  obtain ⟨δ, hδ, hmod⟩ := loopFamily_uniform_parameter_modulus hf (half_pos hε)
  refine ⟨δ, hδ, fun φ hφ k t => ?_⟩
  have hfc : Continuous (fun s : ℝ => f (k, (s : loopCircle))) :=
    hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' (1 : ℝ)))
  apply lt_of_le_of_lt (DifferentialGeometry.Analysis.dist_smoothPeriodic_le φ hfc ?_) (half_lt_self hε)
  intro s hs
  exact (hmod k s t (hs.trans hφ)).le

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/UniformSmoothing.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/PeriodicDescent.lean ======
section




noncomputable section

open ContinuousMap Function
open scoped Topology

namespace DifferentialGeometry.Topology

variable {K Q : Type*} [TopologicalSpace K] [TopologicalSpace Q]


def periodicLoop (f : ℝ → Q) (hp : Periodic f 1) (hc : Continuous f) : freeLoop Q :=
  ⟨hp.lift, hc.quotient_liftOn' _⟩

@[simp] theorem periodicLoop_coe (f : ℝ → Q) (hp : Periodic f 1) (hc : Continuous f) (t : ℝ) :
    periodicLoop f hp hc (t : loopCircle) = f t := rfl



theorem continuous_periodic_family {f : K × ℝ → Q} (hf : Continuous f)
    (hp : ∀ k, Periodic (fun t => f (k, t)) 1) :
    Continuous (fun p : K × loopCircle => (hp p.1).lift p.2) := by
  have hq := (_root_.IsOpenQuotientMap.id (X := K)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
  apply hq.isQuotientMap.continuous_iff.mpr
  exact hf


theorem continuous_periodicLoop_family {f : K × ℝ → Q} (hf : Continuous f)
    (hp : ∀ k, Periodic (fun t => f (k, t)) 1) :
    Continuous (fun k => periodicLoop (fun t => f (k, t)) (hp k)
      (hf.comp (continuous_const.prodMk continuous_id))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_periodic_family hf hp)

open Set in
theorem continuous_of_continuousOn_Icc_of_add_one {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] {g : K × ℝ → X} (hcont : ContinuousOn g (univ ×ˢ Icc (0 : ℝ) 1))
    (hper : ∀ k t, g (k, t + 1) = g (k, t)) : Continuous g := by
  have hper_nat : ∀ n : ℕ, ∀ k t, g (k, t + (n : ℝ)) = g (k, t) := by
    intro n
    induction n with
    | zero => intro k t; simp
    | succ n ih =>
        intro k t
        have h1 : g (k, t + (n : ℝ) + 1) = g (k, t + (n : ℝ)) := hper k (t + (n : ℝ))
        have h2 : t + ((n : ℝ) + 1) = t + (n : ℝ) + 1 := by ring
        rw [Nat.cast_succ, h2, h1, ih]
  have hper_int : ∀ m : ℤ, ∀ k t, g (k, t + (m : ℝ)) = g (k, t) := by
    intro m k t
    rcases le_or_gt (0 : ℤ) m with hm | hm
    · have hcast : (m.toNat : ℝ) = (m : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hm : (m.toNat : ℤ) = m)
      rw [← hcast]
      exact hper_nat m.toNat k t
    · have hcast : ((-m).toNat : ℝ) = ((-m : ℤ) : ℝ) := by
        have h0 : (0 : ℤ) ≤ -m := by omega
        exact_mod_cast (Int.toNat_of_nonneg h0 : ((-m).toNat : ℤ) = -m)
      have h := hper_nat ((-m).toNat) k (t + (m : ℝ))
      rw [hcast] at h
      have h2 : t + (m : ℝ) + ((-m : ℤ) : ℝ) = t := by push_cast; ring
      rw [h2] at h
      exact h.symm
  have hstrip : ∀ m : ℤ, ContinuousOn g (univ ×ˢ Icc ((m : ℝ)) ((m : ℝ) + 1)) := by
    intro m
    have hshift : ContinuousOn (fun p : K × ℝ => (p.1, p.2 - (m : ℝ)))
        (univ ×ˢ Icc ((m : ℝ)) ((m : ℝ) + 1)) :=
      (continuous_fst.continuousOn).prodMk
        ((continuous_snd.continuousOn).sub continuous_const.continuousOn)
    have hmaps : MapsTo (fun p : K × ℝ => (p.1, p.2 - (m : ℝ)))
        (univ ×ˢ Icc ((m : ℝ)) ((m : ℝ) + 1)) (univ ×ˢ Icc (0 : ℝ) 1) := by
      rintro ⟨k, t⟩ ⟨-, ht⟩
      refine ⟨trivial, ?_, ?_⟩ <;> linarith [ht.1, ht.2]
    have hcomp : ContinuousOn (g ∘ fun p : K × ℝ => (p.1, p.2 - (m : ℝ)))
        (univ ×ˢ Icc ((m : ℝ)) ((m : ℝ) + 1)) :=
      hcont.comp hshift hmaps
    refine hcomp.congr ?_
    rintro ⟨k, t⟩ -
    have h := hper_int m k (t - (m : ℝ))
    have hsub : t - (m : ℝ) + (m : ℝ) = t := by ring
    rw [hsub] at h
    exact h
  rw [continuous_iff_continuousAt]
  rintro ⟨k₀, t₀⟩
  set m : ℤ := ⌊t₀⌋ with hm
  have hlt : (m : ℝ) ≤ t₀ := by rw [hm]; exact Int.floor_le t₀
  have hgt : t₀ < (m : ℝ) + 1 := by rw [hm]; exact Int.lt_floor_add_one t₀
  have hc : ContinuousOn g (univ ×ˢ Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) := by
    have h₁ := hstrip (m - 1)
    have h₂ := hstrip m
    have hcast : (((m - 1 : ℤ)) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
    rw [hcast] at h₁
    have hadd : (m : ℝ) - 1 + 1 = (m : ℝ) := by ring
    rw [hadd] at h₁
    have hunion : ((univ : Set K) ×ˢ Icc ((m : ℝ) - 1) (m : ℝ)) ∪
        ((univ : Set K) ×ˢ Icc (m : ℝ) ((m : ℝ) + 1)) =
        (univ : Set K) ×ˢ Icc ((m : ℝ) - 1) ((m : ℝ) + 1) := by
      ext p
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_Icc, true_and]
      constructor
      · rintro (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩)
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        rcases le_total p.2 (m : ℝ) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
    rw [← hunion]
    have hc₁ : IsClosed ((univ : Set K) ×ˢ Icc ((m : ℝ) - 1) (m : ℝ)) :=
      isClosed_univ.prod isClosed_Icc
    have hc₂ : IsClosed ((univ : Set K) ×ˢ Icc ((m : ℝ)) ((m : ℝ) + 1)) :=
      isClosed_univ.prod isClosed_Icc
    exact h₁.union_of_isClosed h₂ hc₁ hc₂
  refine hc.continuousAt ?_
  have h1 : (m : ℝ) - 1 < t₀ := by linarith
  have h2 : t₀ < (m : ℝ) + 1 := by linarith
  refine Filter.mem_of_superset (prod_mem_nhds
    (Filter.univ_mem : (univ : Set K) ∈ 𝓝 k₀)
    (Ioo_mem_nhds h1 h2)) ?_
  rintro ⟨k, t⟩ ⟨-, ht⟩
  exact ⟨trivial, le_of_lt ht.1, le_of_lt ht.2⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


def averagedLoop (φ : ContDiffBump (0 : ℝ)) (γ : freeLoop F) : freeLoop F :=
  periodicLoop (DifferentialGeometry.Analysis.smoothPeriodic φ (fun t : ℝ => γ (t : loopCircle)))
    (DifferentialGeometry.Analysis.smoothPeriodic_periodic φ (by
      intro t
      simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]))
    (DifferentialGeometry.Analysis.smoothPeriodic_contDiff φ
      (γ.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))).continuous

@[simp] theorem averagedLoop_coe (φ : ContDiffBump (0 : ℝ)) (γ : freeLoop F) (t : ℝ) :
    averagedLoop φ γ (t : loopCircle) =
      DifferentialGeometry.Analysis.smoothPeriodic φ (fun s : ℝ => γ (s : loopCircle)) t := rfl

@[simp] theorem averagedLoop_const [CompleteSpace F] (φ : ContDiffBump (0 : ℝ)) (v : F) :
    averagedLoop φ (.const loopCircle v) = .const loopCircle v := by
  ext θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact congrFun (DifferentialGeometry.Analysis.smoothPeriodic_const φ v) t

theorem averagedLoop_continuous_family (φ : ContDiffBump (0 : ℝ))
    {Γ : K → freeLoop F} (hΓ : Continuous Γ) :
    Continuous (fun k => averagedLoop φ (Γ k)) := by
  have hf : Continuous (fun p : K × ℝ => Γ p.1 (p.2 : loopCircle)) :=
    continuous_eval.comp ((hΓ.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  have hs := DifferentialGeometry.Analysis.continuous_iteratedDeriv_smoothPeriodic φ hf 0
  simp only [iteratedDeriv_zero] at hs
  exact continuous_periodicLoop_family hs _

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/PeriodicDescent.lean ======
