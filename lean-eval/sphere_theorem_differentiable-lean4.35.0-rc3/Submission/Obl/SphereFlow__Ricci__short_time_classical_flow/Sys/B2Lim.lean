import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B2Op
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Gen

/-!
# The limit of the regularized family (systems, dimension `d`)

Vector version of o071's `An/CoreB2Lim.lean`. `RegData` packages the conclusions of
`reg_family`. The sequence `Wn n = W (εs n)` is Cauchy in every `C^m`, componentwise (chart
derivatives on the supports of the partition functions, by interpolation between the `L²` rate and
the uniform energy bounds, and the Sobolev embedding); in every chart, locally, the chart
derivatives are uniformly Cauchy on `[0,T₀] ×` a ball (transfer through the transition maps).
The limit `w` is smooth in space and all its chart derivatives are jointly continuous.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace CoreB2

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.CoreB2
  (εs εs_pos εs_le_one εs_mem ρ ρ_nonneg tendstoUniformlyOn_of_rate smooth_limit)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas d M}
  {N : ℕ}

/-- The data provided by `reg_family` (together with `0 < d` and the compatibility of the
operator). -/
structure RegData (A : Atlas d M) (P : QOp A N) (φ : Fin N → M → ℝ) where
  hd : 0 < d
  hP : P.Compatible
  T₀ : ℝ
  hT₀ : 0 < T₀
  W : ℝ → ℝ → Fin N → M → ℝ
  W0 : ∀ ε, W ε 0 = φ
  Wsm : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α, A.Smooth (W ε t α) ∧ Continuous (W ε t α)
  Wint : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α x,
    W ε t α x = φ α x + ∫ s in (0 : ℝ)..t, A.Gr P ε (W ε s) α x
  Wcont : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α,
    TendstoUniformly (fun s => W ε s α) (W ε t α) (𝓝[Icc 0 T₀] t)
  Wderiv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i α, ∀ m : ℕ, ContinuousOn
    (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i (W ε p.1 α)) p.2)
    (Icc 0 T₀ ×ˢ (A.ch i).target)
  Wen : ∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.venergy n (W ε t) ≤ B
  Wcau : ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
    ∑ α, A.integral ((W ε t α - W δ t α) ^ 2) ≤ C * (ε + δ)

namespace RegData

variable {P : QOp A N} {φ : Fin N → M → ℝ} (D : RegData A P φ)

/-- The sequence of regularized solutions. -/
noncomputable def Wn (n : ℕ) (t : ℝ) : Fin N → M → ℝ := D.W (εs n) t

omit [CompactSpace M] [T2Space M] in
lemma Wn_smooth (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (α : Fin N) : A.Smooth (D.Wn n t α) :=
  (D.Wsm _ (εs_mem n) t ht α).1

omit [CompactSpace M] [T2Space M] in
lemma Wn_cont (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (α : Fin N) : Continuous (D.Wn n t α) :=
  (D.Wsm _ (εs_mem n) t ht α).2

/-- Step 1: the chart derivatives are Cauchy on the supports of the partition functions. -/
lemma step1 (m : ℕ) : ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ α l, ∀ x ∈ tsupport (A.σ l),
    ‖iteratedFDeriv ℝ m (A.hat l (D.Wn n t α)) (A.ch l x) -
      iteratedFDeriv ℝ m (A.hat l (D.Wn p t α)) (A.ch l x)‖ ≤ c * ρ n p := by
  obtain ⟨C, hC0, hC⟩ := deriv_le_interp A D.hd m
  obtain ⟨B, hB⟩ := D.Wen (2 * (m + d))
  obtain ⟨C7, hC7⟩ := D.Wcau
  refine ⟨C * Real.sqrt (Real.sqrt |C7|) * Real.sqrt (Real.sqrt (4 * |B|)),
    fun n p t ht α l x hx => ?_⟩
  have hsn := D.Wn_smooth n ht α
  have hsp := D.Wn_smooth p ht α
  rw [← iteratedFDeriv_hat_sub A hsn hsp (ch_mem_target A hx) m]
  refine (hC _ (smooth_sub A hsn hsp) ((D.Wn_cont n ht α).sub (D.Wn_cont p ht α)) l x
    hx).trans ?_
  have hε : 0 ≤ εs n + εs p := by linarith [εs_pos n, εs_pos p]
  have hI : A.integral ((D.Wn n t α - D.Wn p t α) ^ 2) ≤ |C7| * (εs n + εs p) :=
    (integral_sq_le_sum A (D.Wn n t) (D.Wn p t) α).trans
      ((hC7 _ (εs_mem n) _ (εs_mem p) t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hε))
  have hE : A.energy (2 * (m + d)) (D.Wn n t α - D.Wn p t α) ≤ 4 * |B| := by
    have := energy_sub_le A (2 * (m + d)) hsn hsp
    have h1 := (energy_le_venergy A (2 * (m + d)) (D.Wn n t) α).trans
      (hB _ (εs_mem n) t ht)
    have h2 := (energy_le_venergy A (2 * (m + d)) (D.Wn p t) α).trans
      (hB _ (εs_mem p) t ht)
    have := le_abs_self B
    unfold Wn at *
    linarith
  calc C * Real.sqrt (Real.sqrt (A.integral ((D.Wn n t α - D.Wn p t α) ^ 2))) *
        Real.sqrt (Real.sqrt (A.energy (2 * (m + d)) (D.Wn n t α - D.Wn p t α)))
      ≤ C * Real.sqrt (Real.sqrt (|C7| * (εs n + εs p))) * Real.sqrt (Real.sqrt (4 * |B|)) := by
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
        unfold ρ
        ring

/-- Step 1, sup norm. -/
lemma step1_sup : ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ α x,
    ‖D.Wn n t α x - D.Wn p t α x‖ ≤ c * ρ n p := by
  obtain ⟨c, hc⟩ := D.step1 0
  refine ⟨c, fun n p t ht α x => ?_⟩
  obtain ⟨l, hl⟩ := exists_sigma_ne A x
  have hx := mem_tsupport_of_ne A hl
  have := hc n p t ht α l x hx
  rwa [← iteratedFDeriv_hat_sub A (D.Wn_smooth n ht α) (D.Wn_smooth p ht α) (ch_mem_target A hx),
    norm_iteratedFDeriv_zero, hat_apply_ch A _ (mem_source_of_tsupport A hx)] at this

/-- The limit. -/
noncomputable def w (t : ℝ) (α : Fin N) (x : M) : ℝ := limUnder atTop (fun n => D.Wn n t α x)

lemma w_spec : ∃ c, (∀ n, ∀ t ∈ Icc 0 D.T₀, ∀ α x,
      |D.Wn n t α x - D.w t α x| ≤ c * Real.sqrt (Real.sqrt (εs n))) ∧
    ∀ t ∈ Icc 0 D.T₀, ∀ α x, Tendsto (fun n => D.Wn n t α x) atTop (𝓝 (D.w t α x)) := by
  obtain ⟨c, hc⟩ := D.step1_sup
  obtain ⟨-, h2, h3⟩ := tendstoUniformlyOn_of_rate
    (F := fun n (q : ℝ × Fin N × M) => D.Wn n q.1 q.2.1 q.2.2)
    (s := Icc 0 D.T₀ ×ˢ univ) (c := c)
    (fun n p q hq => hc n p q.1 hq.1 q.2.1 q.2.2)
  refine ⟨c, fun n t ht α x => ?_, fun t ht α x => h2 (t, α, x) ⟨ht, mem_univ _⟩⟩
  have := h3 n (t, α, x) ⟨ht, mem_univ _⟩
  rw [Real.norm_eq_abs] at this
  exact this

lemma w_zero (α : Fin N) (x : M) : D.w 0 α x = φ α x := by
  obtain ⟨c, -, h2⟩ := D.w_spec
  have h := h2 0 ⟨le_rfl, D.hT₀.le⟩ α x
  have : (fun n => D.Wn n 0 α x) = fun _ => φ α x := by
    funext n
    simp [Wn, D.W0]
  rw [this] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Step 2: locally in every chart, the chart derivatives are uniformly Cauchy. -/
lemma step2 (i : A.ι) {z₀ : Rn d} (hz₀ : z₀ ∈ (A.ch i).target) :
    ∃ r > 0, Metric.ball z₀ r ⊆ (A.ch i).target ∧
    ∀ m : ℕ, ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ α, ∀ z ∈ Metric.ball z₀ r,
      ‖iteratedFDeriv ℝ m (A.hat i (D.Wn n t α)) z -
        iteratedFDeriv ℝ m (A.hat i (D.Wn p t α)) z‖ ≤ c * ρ n p := by
  obtain ⟨l, hl⟩ := exists_sigma_ne A ((A.ch i).symm z₀)
  set O : Set M := {x | A.σ l x ≠ 0} with hOdef
  have hO : IsOpen O := isOpen_ne_fun (sigma_continuous A l) continuous_const
  have hOs : O ⊆ tsupport (A.σ l) := fun x hx => subset_tsupport _ hx
  have hOsrc : O ⊆ (A.ch l).source := hOs.trans (A.σ_supp l)
  set S := (A.ch i).target ∩ (A.ch i).symm ⁻¹' O with hSdef
  have hS : IsOpen S :=
    (A.ch i).continuousOn_symm.isOpen_inter_preimage (A.ch i).open_target hO
  have hz₀S : z₀ ∈ S := ⟨hz₀, hl⟩
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS z₀ hz₀S
  have hbS : Metric.ball z₀ (r / 2) ⊆ S := (Metric.ball_subset_ball (by linarith)).trans hrS
  have hcb : Metric.closedBall z₀ (r / 2) ⊆ S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrS
  refine ⟨r / 2, by positivity, hbS.trans inter_subset_left, fun m => ?_⟩
  set τ : Rn d → Rn d := A.ch l ∘ (A.ch i).symm with hτdef
  have hτS : ContDiffOn ℝ ∞ τ S :=
    (A.trans_smooth i l).mono (fun z hz => ⟨hz.1, hOsrc hz.2⟩)
  have hbd : ∀ q, ∃ b, ∀ z ∈ Metric.closedBall z₀ (r / 2), ‖iteratedFDeriv ℝ q τ z‖ ≤ b :=
    fun q => (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hτS hS (by exact_mod_cast le_top)).mono hcb)
  choose b hb using hbd
  set Dτ : ℝ := 1 + ∑ q ∈ Finset.range (m + 1), |b q| with hDτdef
  have hDτ1 : 1 ≤ Dτ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hs1 : ∀ q, ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ α l, ∀ x ∈ tsupport (A.σ l),
      ‖iteratedFDeriv ℝ q (A.hat l (D.Wn n t α)) (A.ch l x) -
        iteratedFDeriv ℝ q (A.hat l (D.Wn p t α)) (A.ch l x)‖ ≤ c * ρ n p := fun q => D.step1 q
  choose c1 hc1 using hs1
  set C : ℝ := ∑ q ∈ Finset.range (m + 1), |c1 q| with hCdef
  refine ⟨m.factorial * C * Dτ ^ m, fun n p t ht α z hz => ?_⟩
  have hsn := D.Wn_smooth n ht α
  have hsp := D.Wn_smooth p ht α
  have hzS : z ∈ S := hbS hz
  set g := A.hat l (D.Wn n t α - D.Wn p t α) with hgdef
  have heq : A.hat i (D.Wn n t α - D.Wn p t α) =ᶠ[𝓝 z] g ∘ τ := by
    filter_upwards [hS.mem_nhds hzS] with y hy
    simp only [hgdef, hτdef, Atlas.hat, Function.comp_apply, (A.ch l).left_inv (hOsrc hy.2)]
  rw [← iteratedFDeriv_hat_sub A hsn hsp hzS.1 m, (heq.iteratedFDeriv ℝ m).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hz]
  set V := A.ch l '' O with hVdef
  have hV : IsOpen V := (A.ch l).isOpen_image_of_subset_source hO hOsrc
  have hVt : V ⊆ (A.ch l).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (A.ch l).map_source (hOsrc hx)
  have hgV : ContDiffOn ℝ ∞ g V := (smooth_sub A hsn hsp l).mono hVt
  have hmaps : MapsTo τ (Metric.ball z₀ (r / 2)) V :=
    fun y hy => ⟨(A.ch i).symm y, (hbS hy).2, rfl⟩
  have hρ := ρ_nonneg n p
  refine (norm_iteratedFDerivWithin_comp_le hgV (hτS.mono hbS) (by exact_mod_cast le_top)
    hV.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hmaps hz (C := C * ρ n p) (D := Dτ) ?_
    ?_).trans (le_of_eq (by ring))
  · intro q hq
    rw [iteratedFDerivWithin_of_isOpen q hV (hmaps hz)]
    have hx : (A.ch i).symm z ∈ tsupport (A.σ l) := hOs hzS.2
    have h1 := hc1 q n p t ht α l _ hx
    rw [← iteratedFDeriv_hat_sub A hsn hsp (ch_mem_target A hx) q] at h1
    calc ‖iteratedFDeriv ℝ q g (τ z)‖ ≤ c1 q * ρ n p := h1
      _ ≤ |c1 q| * ρ n p := mul_le_mul_of_nonneg_right (le_abs_self _) hρ
      _ ≤ C * ρ n p := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun q => |c1 q|)
            (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hq))) hρ
  · intro q hq1 hqm
    rw [iteratedFDerivWithin_of_isOpen q Metric.isOpen_ball hz]
    calc ‖iteratedFDeriv ℝ q τ z‖ ≤ b q := hb q z (Metric.ball_subset_closedBall hz)
      _ ≤ |b q| := le_abs_self _
      _ ≤ Dτ := by
          have := Finset.single_le_sum (f := fun q => |b q|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hqm))
          linarith
      _ ≤ Dτ ^ q := le_self_pow₀ hDτ1 (by omega)

/-- Step 3, local version. -/
lemma step3_local (i : A.ι) {z₀ : Rn d} (hz₀ : z₀ ∈ (A.ch i).target) :
    ∃ r > 0, Metric.ball z₀ r ⊆ (A.ch i).target ∧
    (∀ t ∈ Icc 0 D.T₀, ∀ α, ContDiffOn ℝ ∞ (A.hat i (D.w t α)) (Metric.ball z₀ r)) ∧
    ∀ α, ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i (D.w p.1 α)) p.2)
      (Icc 0 D.T₀ ×ˢ Metric.ball z₀ r) := by
  obtain ⟨r, hr, hball, hcau⟩ := D.step2 i hz₀
  choose c hc using hcau
  set s := Icc 0 D.T₀ ×ˢ Metric.ball z₀ r with hsdef
  have hlim : ∀ α, ∀ m : ℕ, TendstoUniformlyOn
      (fun n (p : ℝ × Rn d) => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1 α)) p.2)
      (fun p => limUnder atTop (fun n => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1 α)) p.2))
      atTop s := fun α m =>
    (tendstoUniformlyOn_of_rate
      (F := fun n (p : ℝ × Rn d) => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1 α)) p.2) (s := s)
      (c := c m) (fun n p q hq => hc m n p q.1 hq.1 α q.2 hq.2)).1
  set G : Fin N → ℝ × Rn d → FormalMultilinearSeries ℝ (Rn d) ℝ := fun α p m =>
    limUnder atTop (fun n => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1 α)) p.2) with hGdef
  obtain ⟨cw, -, hw⟩ := D.w_spec
  have hsl : ∀ t ∈ Icc 0 D.T₀, ∀ α,
      ContDiffOn ℝ ∞ (A.hat i (D.w t α)) (Metric.ball z₀ r) ∧
      ∀ m : ℕ, ∀ z ∈ Metric.ball z₀ r, iteratedFDeriv ℝ m (A.hat i (D.w t α)) z = G α (t, z) m := by
    intro t ht α
    refine smooth_limit Metric.isOpen_ball (f := fun n => A.hat i (D.Wn n t α))
      (fun n => (D.Wn_smooth n ht α i).mono hball) (fun z => G α (t, z)) (fun m => ?_)
      (fun z _ => hw t ht α _)
    have := (hlim α m).comp (fun z : Rn d => (t, z))
    exact this.mono (fun z hz => ⟨ht, hz⟩)
  refine ⟨r, hr, hball, fun t ht α => (hsl t ht α).1, fun α m => ?_⟩
  have hc' : ContinuousOn (fun p => G α p m) s :=
    (hlim α m).continuousOn (Frequently.of_forall fun n =>
      (D.Wderiv _ (εs_mem n) i α m).mono (prod_mono subset_rfl hball))
  exact hc'.congr fun p hp => (hsl p.1 hp.1 α).2 m p.2 hp.2

/-- Step 3: the limit is smooth in every chart, with jointly continuous chart derivatives. -/
lemma step3 (i : A.ι) :
    (∀ t ∈ Icc 0 D.T₀, ∀ α, ContDiffOn ℝ ∞ (A.hat i (D.w t α)) (A.ch i).target) ∧
    ∀ α, ∀ m : ℕ, ContinuousOn
      (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i (D.w p.1 α)) p.2)
      (Icc 0 D.T₀ ×ˢ (A.ch i).target) := by
  choose r hr hball hsm hcont using fun z (hz : z ∈ (A.ch i).target) => D.step3_local i hz
  constructor
  · intro t ht α
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    exact ⟨Metric.ball z (r z hz), Metric.isOpen_ball, Metric.mem_ball_self (hr z hz),
      (hsm z hz t ht α).mono inter_subset_right⟩
  · intro α m p hp
    have h1 := hcont p.2 hp.2 α m p ⟨hp.1, Metric.mem_ball_self (hr p.2 hp.2)⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨univ ×ˢ Metric.ball p.2 (r p.2 hp.2),
      isOpen_univ.prod Metric.isOpen_ball, ⟨mem_univ _, Metric.mem_ball_self (hr p.2 hp.2)⟩, ?_⟩
    rintro q ⟨⟨-, hq2⟩, hq1, -⟩
    exact ⟨hq1, hq2⟩

lemma w_smooth {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (α : Fin N) : A.Smooth (D.w t α) :=
  fun i => (D.step3 i).1 t ht α

lemma w_cont {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (α : Fin N) : Continuous (D.w t α) :=
  smooth_continuous A (D.w_smooth ht α)

end RegData

end CoreB2

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
