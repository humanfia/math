import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Defs
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# Basic dynamics: the filled Julia set, the repelling coordinate, the escaping set `E`

All statements here are elementary consequences of the definitions and hypothesis blocks.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}

/-! ## Elementary estimates for `f = Tantibar c` -/

/-- `f` is continuous. -/
theorem Tantibar_continuous (c : ℂ) : Continuous (Tantibar c) := by
  unfold Tantibar
  fun_prop

/-- `f(-w) = f(w)`. -/
theorem Tantibar_neg (c w : ℂ) : Tantibar c (-w) = Tantibar c w := by
  simp [Tantibar]

theorem norm_Tantibar_le (c w : ℂ) : ‖Tantibar c w‖ ≤ ‖w‖ ^ 2 + ‖c‖ := by
  calc ‖Tantibar c w‖ = ‖conj w ^ 2 + c‖ := rfl
    _ ≤ ‖conj w ^ 2‖ + ‖c‖ := norm_add_le _ _
    _ = ‖w‖ ^ 2 + ‖c‖ := by rw [norm_pow, Complex.norm_conj]

theorem norm_sq_sub_le_norm_Tantibar (c w : ℂ) : ‖w‖ ^ 2 - ‖c‖ ≤ ‖Tantibar c w‖ := by
  calc ‖w‖ ^ 2 - ‖c‖ = ‖conj w ^ 2‖ - ‖c‖ := by rw [norm_pow, Complex.norm_conj]
    _ ≤ ‖conj w ^ 2 + c‖ := norm_sub_le_norm_add _ _
    _ = ‖Tantibar c w‖ := rfl

/-- Escape estimate: outside the disc of radius `‖c‖ + 2` the norm grows by at least one. -/
theorem norm_add_one_le_norm_Tantibar {c w : ℂ} (hw : ‖c‖ + 2 ≤ ‖w‖) :
    ‖w‖ + 1 ≤ ‖Tantibar c w‖ := by
  have h1 := norm_sq_sub_le_norm_Tantibar c w
  have hc := norm_nonneg c
  nlinarith [mul_nonneg (sub_nonneg.2 hw) (by linarith : (0 : ℝ) ≤ ‖w‖ + ‖c‖ + 1)]

theorem norm_add_le_norm_iterate_Tantibar {c w : ℂ} (hw : ‖c‖ + 2 ≤ ‖w‖) (k : ℕ) :
    ‖w‖ + k ≤ ‖(Tantibar c)^[k] w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h2 : ‖c‖ + 2 ≤ ‖(Tantibar c)^[k] w‖ := by linarith
    have := norm_add_one_le_norm_Tantibar h2
    push_cast
    linarith

/-! ## The filled Julia set -/

theorem tantibar_mem_Kset_iff (c w : ℂ) : Tantibar c w ∈ Kset c ↔ w ∈ Kset c := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M ‖w‖, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply]
      exact (hM n).trans (le_max_left _ _)
  · rintro ⟨M, hM⟩
    refine ⟨M, fun n => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact hM (n + 1)

theorem iterate_mem_Kset_iff (c w : ℂ) (n : ℕ) : (Tantibar c)^[n] w ∈ Kset c ↔ w ∈ Kset c := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', tantibar_mem_Kset_iff, ih]

theorem neg_mem_Kset_iff (c w : ℂ) : -w ∈ Kset c ↔ w ∈ Kset c := by
  rw [← tantibar_mem_Kset_iff, Tantibar_neg, tantibar_mem_Kset_iff]

/-- Points of norm at least `‖c‖ + 2` escape. -/
theorem not_mem_Kset_of_norm_ge {c w : ℂ} (hw : ‖c‖ + 2 ≤ ‖w‖) : w ∉ Kset c := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M - ‖w‖)
  have h1 := norm_add_le_norm_iterate_Tantibar hw k
  have h2 := hM k
  linarith

/-- Escape radius `‖c‖ + 2`. -/
theorem mem_Kset_iff_forall_norm_lt (c w : ℂ) :
    w ∈ Kset c ↔ ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ < ‖c‖ + 2 := by
  constructor
  · intro hw n
    by_contra h
    exact not_mem_Kset_of_norm_ge (not_lt.1 h) ((iterate_mem_Kset_iff c w n).2 hw)
  · intro h
    exact ⟨‖c‖ + 2, fun n => (h n).le⟩

theorem norm_lt_of_mem_Kset {c w : ℂ} (hw : w ∈ Kset c) : ‖w‖ < ‖c‖ + 2 := by
  simpa using (mem_Kset_iff_forall_norm_lt c w).1 hw 0

/-- An orbit which comes back infinitely often to a bounded set is bounded. -/
theorem mem_Kset_of_frequently_norm_le {c w : ℂ} (B : ℝ)
    (h : ∀ N : ℕ, ∃ m, N ≤ m ∧ ‖(Tantibar c)^[m] w‖ ≤ B) : w ∈ Kset c := by
  by_contra hw
  have hex : ∃ n, ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] w‖ := by
    by_contra h'
    exact hw ((mem_Kset_iff_forall_norm_lt c w).2 fun n => not_le.1 fun hn => h' ⟨n, hn⟩)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨m, hm, hmB⟩ := h (n + k)
  have h1 := norm_add_le_norm_iterate_Tantibar hn (m - n)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at h1
  have h2 : (k : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ m - n)
  have h3 := norm_nonneg ((Tantibar c)^[n] w)
  linarith

theorem isClosed_Kset (c : ℂ) : IsClosed (Kset c) := by
  have : Kset c = ⋂ n : ℕ, {w | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hw n
      exact ((mem_Kset_iff_forall_norm_lt c w).1 hw n).le
    · intro h
      exact ⟨_, h⟩
  rw [this]
  exact isClosed_iInter fun n =>
    isClosed_le ((Tantibar_continuous c).iterate n).norm continuous_const

theorem Kset_subset_closedBall (c : ℂ) : Kset c ⊆ Metric.closedBall 0 (‖c‖ + 2) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_lt_of_mem_Kset hw).le

theorem isBounded_Kset (c : ℂ) : Bornology.IsBounded (Kset c) :=
  Metric.isBounded_closedBall.subset (Kset_subset_closedBall c)

theorem z_mem_Kset (hData : DataHyp c z) : z ∈ Kset c := by
  have hper : Function.IsPeriodicPt (Tantibar c) 5 z := hData.2.2.1
  refine ⟨∑ i ∈ Finset.range 5, ‖(Tantibar c)^[i] z‖, fun n => ?_⟩
  rw [← hper.iterate_mod_apply n]
  exact Finset.single_le_sum (f := fun i => ‖(Tantibar c)^[i] z‖) (fun i _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt n (by norm_num)))

theorem c_mem_Kset (hData : DataHyp c z) : c ∈ Kset c := by
  have ht := hData.2.2.2.2.2.2
  have hev : ∀ᶠ n in atTop, ‖(Tantibar c)^[5 * n] c‖ ≤ ‖z‖ + 1 := by
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds z one_pos)] with n hn
    exact norm_le_of_mem_closedBall hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact mem_Kset_of_frequently_norm_le (‖z‖ + 1) fun M =>
    ⟨5 * (N + M), by omega, hN _ (by omega)⟩

/-- The critical orbit is bounded (its fifth-return subsequence converges). -/
theorem zero_mem_Kset (hData : DataHyp c z) : (0 : ℂ) ∈ Kset c := by
  rw [← tantibar_mem_Kset_iff]
  have : Tantibar c 0 = c := by simp [Tantibar]
  rw [this]
  exact c_mem_Kset hData

/-- The points `f^[j] z` (`j < 5`) are pairwise distinct. -/
theorem iterate_z_injOn (hData : DataHyp c z) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (h : (Tantibar c)^[i] z = (Tantibar c)^[j] z) : i = j := by
  have key : ∀ i j : ℕ, i < j → j < 5 → (Tantibar c)^[i] z = (Tantibar c)^[j] z → False := by
    intro i j hij hj h
    apply hData.2.2.2.1 (5 - j + i) (by omega) (by omega)
    rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le,
      hData.2.2.1]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (key i j hij hj h).elim
  · exact hij
  · exact (key j i hij hi h.symm).elim

/-- `0` is not periodic (injective critical orbit), so no point of the cycle of `z` is `0`. -/
theorem iterate_z_ne_zero (hData : DataHyp c z) (j : ℕ) : (Tantibar c)^[j] z ≠ 0 := by
  intro h
  have h5 : (Tantibar c)^[5] ((Tantibar c)^[j] z) = (Tantibar c)^[j] z := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hData.2.2.1]
  rw [h] at h5
  have h50 : (Tantibar c)^[5] 0 = (Tantibar c)^[0] 0 := by simpa using h5
  have := hData.2.1 h50
  omega

/-! ## The repelling coordinate -/

theorem isOpen_re_lt_halfPlane (r : ℝ) : IsOpen {ξ : ℂ | ξ.re < r} :=
  isOpen_lt Complex.continuous_re continuous_const

theorem isPreconnected_re_lt_halfPlane (r : ℝ) : IsPreconnected {ξ : ℂ | ξ.re < r} :=
  (convex_halfSpace_re_lt r).isPreconnected

theorem continuousOn_Ψ (hRep : RepHyp c z Ψ R) : ContinuousOn Ψ {ξ : ℂ | ξ.re < -R} :=
  hRep.1.continuousOn

/-- `f^[2] w = (w ^ 2 + conj c) ^ 2 + c` is a polynomial. -/
theorem iterate_two_Tantibar (c : ℂ) :
    (Tantibar c)^[2] = fun w => (w ^ 2 + conj c) ^ 2 + c := by
  funext w
  simp [Tantibar, map_add, map_pow]

theorem differentiable_iterate_ten_Tantibar (c : ℂ) : Differentiable ℂ ((Tantibar c)^[10]) := by
  have h2 : Differentiable ℂ ((Tantibar c)^[2]) := by
    rw [iterate_two_Tantibar]
    fun_prop
  have : (Tantibar c)^[10] = ((Tantibar c)^[2])^[5] := Function.iterate_mul _ 2 5
  rw [this]
  exact h2.iterate 5

theorem tau_re_eq (ξ : ℂ) : (tau ξ).re = ξ.re + 1 / 2 := by
  simp [tau]

/-- The translation identity, extended by analytic continuation to `Re ξ < -R - 1`. -/
theorem iterate_ten_Ψ (hRep : RepHyp c z Ψ R) {ξ : ℂ} (hξ : ξ.re < -R - 1) :
    (Tantibar c)^[10] (Ψ ξ) = Ψ (ξ + 1) := by
  -- on the smaller half-plane `Re ξ < -R - 3/2`, apply the functional equation twice
  have hsmall : ∀ η : ℂ, η.re < -R - 3 / 2 → (Tantibar c)^[10] (Ψ η) = Ψ (η + 1) := by
    intro η hη
    have h1 := hRep.2.2.1 η (by linarith)
    have h2 := hRep.2.2.1 (conj η + 1 / 2) (by simp; linarith)
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h1, h2]
    congr 1
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  -- identity theorem on the connected half-plane `Re ξ < -R - 1`
  have hU := isOpen_re_lt_halfPlane (-R - 1)
  have hf : AnalyticOnNhd ℂ (fun ξ => (Tantibar c)^[10] (Ψ ξ)) {ξ : ℂ | ξ.re < -R - 1} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact (differentiable_iterate_ten_Tantibar c).comp_differentiableOn
      (hRep.1.mono fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; linarith)
  have hg : AnalyticOnNhd ℂ (fun ξ => Ψ (ξ + 1)) {ξ : ℂ | ξ.re < -R - 1} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact hRep.1.comp (differentiableOn_id.add_const 1)
      (fun x hx => by simp only [mem_ofPred_eq] at hx ⊢; simp; linarith)
  have z0 : ((-R - 2 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R - 1} := by
    simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
  have hev : (fun ξ => (Tantibar c)^[10] (Ψ ξ)) =ᶠ[𝓝 ((-R - 2 : ℝ) : ℂ)]
      (fun ξ => Ψ (ξ + 1)) := by
    filter_upwards [(isOpen_re_lt_halfPlane (-R - 3 / 2)).mem_nhds
      (by simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith)] with η hη
    exact hsmall η hη
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (isPreconnected_re_lt_halfPlane _) z0 hev hξ

/-- Open mapping: `Ψ` maps open subsets of the half-plane to open sets. -/
theorem isOpen_image_Ψ_of_subset (hRep : RepHyp c z Ψ R) {s : Set ℂ}
    (hs : s ⊆ {ξ : ℂ | ξ.re < -R}) (ho : IsOpen s) : IsOpen (Ψ '' s) := by
  have han : AnalyticOnNhd ℂ Ψ {ξ : ℂ | ξ.re < -R} :=
    hRep.1.analyticOnNhd (isOpen_re_lt_halfPlane _)
  rcases han.is_constant_or_isOpen (isPreconnected_re_lt_halfPlane _) with ⟨w, hw⟩ | h
  · exfalso
    have h1 : ((-R - 1 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
      simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
    have h2 : ((-R - 2 : ℝ) : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
      simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
    have h12 := hRep.2.1 h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have := congrArg Complex.re h12
    simp only [Complex.ofReal_re] at this
    linarith
  · exact h s hs ho

/-- `Ψ` maps the half-plane homeomorphically onto an open set. -/
theorem isOpen_image_Ψ (hRep : RepHyp c z Ψ R) : IsOpen (Ψ '' {ξ : ℂ | ξ.re < -R}) :=
  isOpen_image_Ψ_of_subset hRep subset_rfl (isOpen_re_lt_halfPlane _)

theorem continuousOn_invFunOn_Ψ (hRep : RepHyp c z Ψ R) :
    ContinuousOn (Function.invFunOn Ψ {ξ : ℂ | ξ.re < -R}) (Ψ '' {ξ : ℂ | ξ.re < -R}) := by
  rw [continuousOn_iff]
  rintro _ ⟨x, hx, rfl⟩ t ht hxt
  rw [hRep.2.1.leftInvOn_invFunOn hx] at hxt
  refine ⟨Ψ '' (t ∩ {ξ : ℂ | ξ.re < -R}),
    isOpen_image_Ψ_of_subset hRep inter_subset_right (ht.inter (isOpen_re_lt_halfPlane _)),
    ⟨x, ⟨hxt, hx⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨y, ⟨hyt, hyH⟩, rfl⟩, -⟩
  show Function.invFunOn Ψ {ξ : ℂ | ξ.re < -R} (Ψ y) ∈ t
  rw [hRep.2.1.leftInvOn_invFunOn hyH]
  exact hyt

/-! ## The escaping set `E` -/

theorem mem_Eset_of {ξ : ℂ} (hξ : ξ.re < -R) (hΨ : Ψ ξ ∉ Kset c) : ξ ∈ Eset c Ψ R :=
  ⟨0, by simpa using hξ, by simpa using hΨ⟩

theorem add_nat_mem_Eset {ξ : ℂ} (hξ : ξ ∈ Eset c Ψ R) (k : ℕ) : ξ + k ∈ Eset c Ψ R := by
  obtain ⟨n, hn1, hn2⟩ := hξ
  have : ξ + k - ((n + k : ℕ) : ℂ) = ξ - n := by push_cast; ring
  exact ⟨n + k, by rw [this]; exact hn1, by rw [this]; exact hn2⟩

/-- Backward translates of escaping points escape. -/
theorem Ψ_sub_nat_not_mem_Kset (hRep : RepHyp c z Ψ R) {η : ℂ} (hη : η.re < -R)
    (hΨ : Ψ η ∉ Kset c) (k : ℕ) : Ψ (η - k) ∉ Kset c := by
  induction k with
  | zero => simpa using hΨ
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hre : (η - ((k + 1 : ℕ) : ℂ)).re < -R - 1 := by
      simp only [Complex.sub_re, Complex.natCast_re]
      push_cast
      linarith
    have := iterate_ten_Ψ hRep hre
    rw [show η - ((k + 1 : ℕ) : ℂ) + 1 = η - k by push_cast; ring] at this
    rw [← iterate_mem_Kset_iff c _ 10, this]
    exact ih

theorem sub_nat_mem_Eset (hRep : RepHyp c z Ψ R) {ξ : ℂ} (hξ : ξ ∈ Eset c Ψ R) (k : ℕ) :
    ξ - k ∈ Eset c Ψ R := by
  obtain ⟨n, hn1, hn2⟩ := hξ
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have : ξ - k - n = (ξ - n) - k := by ring
  refine ⟨n, ?_, ?_⟩
  · rw [this]
    simp only [Complex.sub_re, Complex.natCast_re] at hn1 ⊢
    linarith
  · rw [this]
    exact Ψ_sub_nat_not_mem_Kset hRep hn1 hn2 k

theorem tau_mem_Eset (hRep : RepHyp c z Ψ R) {ξ : ℂ} (hξ : ξ ∈ Eset c Ψ R) :
    tau ξ ∈ Eset c Ψ R := by
  obtain ⟨n, hn1, hn2⟩ := hξ
  have h1 : Ψ (ξ - n - 1) ∉ Kset c := by
    simpa using Ψ_sub_nat_not_mem_Kset hRep hn1 hn2 1
  have hre : (ξ - n - 1).re < -R - 1 := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re] at hn1 ⊢
    linarith
  have hfe := hRep.2.2.1 _ hre
  have heq : tau ξ - ((n + 1 : ℕ) : ℂ) = conj (ξ - n - 1) + 1 / 2 := by
    simp only [tau, map_sub, map_natCast, map_one]
    push_cast
    ring
  refine ⟨n + 1, ?_, ?_⟩
  · rw [heq]
    simp only [Complex.add_re, Complex.conj_re, Complex.sub_re, Complex.natCast_re,
      Complex.one_re] at hn1 ⊢
    norm_num
    linarith
  · rw [heq, ← hfe, iterate_mem_Kset_iff]
    exact h1

theorem joinedIn_add_nat {x y : ℂ} (h : JoinedIn (Eset c Ψ R) x y) (k : ℕ) :
    JoinedIn (Eset c Ψ R) (x + k) (y + k) := by
  refine (h.map (f := fun w => w + (k : ℂ)) (continuous_id.add continuous_const).continuousOn).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact add_nat_mem_Eset hw k

theorem tau_continuous : Continuous tau := by
  unfold tau
  fun_prop

theorem joinedIn_tau (hRep : RepHyp c z Ψ R) {x y : ℂ} (h : JoinedIn (Eset c Ψ R) x y) :
    JoinedIn (Eset c Ψ R) (tau x) (tau y) := by
  refine (h.map tau_continuous.continuousOn).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact tau_mem_Eset hRep hw

end Submission.Obl.root_essential_loop_component_classification
