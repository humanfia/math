import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamily
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Gen
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Man

/-!
# The limit of the regularized family

From `reg_family`: the family `W ε` is Cauchy in every `C^m` (chart derivatives on the supports
of the partition functions, by interpolation and Sobolev); in every chart, locally, the chart
derivatives are uniformly Cauchy on `[0,T₀] ×` a ball (transfer through the transition maps).
The limit `w` is smooth in space and all its chart derivatives are jointly continuous.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace CoreB2

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}

/-- The data provided by `reg_family`. -/
structure RegData (A : Atlas M) (P : EllOp A) (K : M → ℝ) (k : ℝ) (φ : M → ℝ) where
  T₀ : ℝ
  hT₀ : 0 < T₀
  W : ℝ → ℝ → M → ℝ
  W0 : ∀ ε, W ε 0 = φ
  Wsm : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.Smooth (W ε t) ∧ Continuous (W ε t)
  Wint : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ x,
    W ε t x = φ x + ∫ s in (0 : ℝ)..t, A.Gr P K k ε (W ε s) x
  Wcont : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
    TendstoUniformly (fun s => W ε s) (W ε t) (𝓝[Icc 0 T₀] t)
  Wderiv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i, ∀ m : ℕ, ContinuousOn
    (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i (W ε p.1)) p.2) (Icc 0 T₀ ×ˢ (A.ch i).target)
  Wen : ∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.energy n (W ε t) ≤ B
  Wcau : ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
    A.integral ((W ε t - W δ t) ^ 2) ≤ C * (ε + δ)

lemma regData_exists (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ)
    (φ : M → ℝ) (hφ : A.Smooth φ) : Nonempty (RegData A P K k φ) := by
  obtain ⟨T₀, hT₀, W, h1, h2, h3, h4, h5, h6, h7⟩ := reg_family A P hP K hK k φ hφ
  exact ⟨⟨T₀, hT₀, W, h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace RegData

variable {P : EllOp A} {K : M → ℝ} {k : ℝ} {φ : M → ℝ} (D : RegData A P K k φ)

/-- The sequence of regularized solutions. -/
noncomputable def Wn (n : ℕ) (t : ℝ) : M → ℝ := D.W (εs n) t

omit [CompactSpace M] [T2Space M] in
lemma Wn_smooth (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T₀) : A.Smooth (D.Wn n t) :=
  (D.Wsm _ (εs_mem n) t ht).1

omit [CompactSpace M] [T2Space M] in
lemma Wn_cont (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T₀) : Continuous (D.Wn n t) :=
  (D.Wsm _ (εs_mem n) t ht).2

/-- Step 1: the chart derivatives are Cauchy on the supports of the partition functions. -/
lemma step1 (m : ℕ) : ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ l, ∀ x ∈ tsupport (A.σ l),
    ‖iteratedFDeriv ℝ m (A.hat l (D.Wn n t)) (A.ch l x) -
      iteratedFDeriv ℝ m (A.hat l (D.Wn p t)) (A.ch l x)‖ ≤ c * ρ n p := by
  obtain ⟨C, hC0, hC⟩ := deriv_le_interp A m
  obtain ⟨B, hB⟩ := D.Wen (2 * (m + 2))
  obtain ⟨C7, hC7⟩ := D.Wcau
  refine ⟨C * Real.sqrt (Real.sqrt |C7|) * Real.sqrt (Real.sqrt (4 * |B|)),
    fun n p t ht l x hx => ?_⟩
  have hsn := D.Wn_smooth n ht
  have hsp := D.Wn_smooth p ht
  rw [← iteratedFDeriv_hat_sub A hsn hsp (ch_mem_target A hx) m]
  refine (hC _ (smooth_sub A hsn hsp) ((D.Wn_cont n ht).sub (D.Wn_cont p ht)) l x hx).trans ?_
  have hε : 0 ≤ εs n + εs p := by linarith [εs_pos n, εs_pos p]
  have hI : A.integral ((D.Wn n t - D.Wn p t) ^ 2) ≤ |C7| * (εs n + εs p) :=
    (hC7 _ (εs_mem n) _ (εs_mem p) t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε)
  have hE : A.energy (2 * (m + 2)) (D.Wn n t - D.Wn p t) ≤ 4 * |B| := by
    have := energy_sub_le A (2 * (m + 2)) hsn hsp
    have h1 := hB _ (εs_mem n) t ht
    have h2 := hB _ (εs_mem p) t ht
    have := le_abs_self B
    unfold Wn at *
    linarith
  calc C * Real.sqrt (Real.sqrt (A.integral ((D.Wn n t - D.Wn p t) ^ 2))) *
        Real.sqrt (Real.sqrt (A.energy (2 * (m + 2)) (D.Wn n t - D.Wn p t)))
      ≤ C * Real.sqrt (Real.sqrt (|C7| * (εs n + εs p))) * Real.sqrt (Real.sqrt (4 * |B|)) := by
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
        unfold ρ
        ring

/-- Step 1, sup norm. -/
lemma step1_sup : ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ x,
    ‖D.Wn n t x - D.Wn p t x‖ ≤ c * ρ n p := by
  obtain ⟨c, hc⟩ := D.step1 0
  refine ⟨c, fun n p t ht x => ?_⟩
  obtain ⟨l, hl⟩ := exists_sigma_ne A x
  have hx := mem_tsupport_of_ne A hl
  have := hc n p t ht l x hx
  rwa [← iteratedFDeriv_hat_sub A (D.Wn_smooth n ht) (D.Wn_smooth p ht) (ch_mem_target A hx),
    norm_iteratedFDeriv_zero, hat_apply_ch A _ (mem_source_of_tsupport A hx)] at this

/-- The limit. -/
noncomputable def w (t : ℝ) (x : M) : ℝ := limUnder atTop (fun n => D.Wn n t x)

lemma w_spec : ∃ c, (∀ n, ∀ t ∈ Icc 0 D.T₀, ∀ x,
      |D.Wn n t x - D.w t x| ≤ c * Real.sqrt (Real.sqrt (εs n))) ∧
    ∀ t ∈ Icc 0 D.T₀, ∀ x, Tendsto (fun n => D.Wn n t x) atTop (𝓝 (D.w t x)) := by
  obtain ⟨c, hc⟩ := D.step1_sup
  obtain ⟨-, h2, h3⟩ := tendstoUniformlyOn_of_rate
    (F := fun n (q : ℝ × M) => D.Wn n q.1 q.2) (s := Icc 0 D.T₀ ×ˢ univ) (c := c)
    (fun n p q hq => hc n p q.1 hq.1 q.2)
  refine ⟨c, fun n t ht x => ?_, fun t ht x => h2 (t, x) ⟨ht, mem_univ _⟩⟩
  have := h3 n (t, x) ⟨ht, mem_univ _⟩
  rw [Real.norm_eq_abs] at this
  exact this

lemma w_zero (x : M) : D.w 0 x = φ x := by
  obtain ⟨c, -, h2⟩ := D.w_spec
  have h := h2 0 ⟨le_rfl, D.hT₀.le⟩ x
  have : (fun n => D.Wn n 0 x) = fun _ => φ x := by
    funext n
    simp [Wn, D.W0]
  rw [this] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Step 2: locally in every chart, the chart derivatives are uniformly Cauchy. -/
lemma step2 (i : A.ι) {z₀ : R2} (hz₀ : z₀ ∈ (A.ch i).target) :
    ∃ r > 0, Metric.ball z₀ r ⊆ (A.ch i).target ∧
    ∀ m : ℕ, ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ z ∈ Metric.ball z₀ r,
      ‖iteratedFDeriv ℝ m (A.hat i (D.Wn n t)) z - iteratedFDeriv ℝ m (A.hat i (D.Wn p t)) z‖ ≤
        c * ρ n p := by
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
  set τ : R2 → R2 := A.ch l ∘ (A.ch i).symm with hτdef
  have hτS : ContDiffOn ℝ ∞ τ S :=
    (A.trans_smooth i l).mono (fun z hz => ⟨hz.1, hOsrc hz.2⟩)
  have hbd : ∀ q, ∃ b, ∀ z ∈ Metric.closedBall z₀ (r / 2), ‖iteratedFDeriv ℝ q τ z‖ ≤ b :=
    fun q => (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_of_isOpen hτS hS q).mono hcb)
  choose b hb using hbd
  set Dτ : ℝ := 1 + ∑ q ∈ Finset.range (m + 1), |b q| with hDτdef
  have hDτ1 : 1 ≤ Dτ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hs1 : ∀ q, ∃ c, ∀ n p, ∀ t ∈ Icc 0 D.T₀, ∀ l, ∀ x ∈ tsupport (A.σ l),
      ‖iteratedFDeriv ℝ q (A.hat l (D.Wn n t)) (A.ch l x) -
        iteratedFDeriv ℝ q (A.hat l (D.Wn p t)) (A.ch l x)‖ ≤ c * ρ n p := fun q => D.step1 q
  choose c1 hc1 using hs1
  set C : ℝ := ∑ q ∈ Finset.range (m + 1), |c1 q| with hCdef
  refine ⟨m.factorial * C * Dτ ^ m, fun n p t ht z hz => ?_⟩
  have hsn := D.Wn_smooth n ht
  have hsp := D.Wn_smooth p ht
  have hzS : z ∈ S := hbS hz
  set g := A.hat l (D.Wn n t - D.Wn p t) with hgdef
  have heq : A.hat i (D.Wn n t - D.Wn p t) =ᶠ[𝓝 z] g ∘ τ := by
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
    hV.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hmaps hz (C := C * ρ n p) (D := Dτ) ?_ ?_).trans
    (le_of_eq (by ring))
  · intro q hq
    rw [iteratedFDerivWithin_of_isOpen q hV (hmaps hz)]
    have hx : (A.ch i).symm z ∈ tsupport (A.σ l) := hOs hzS.2
    have h1 := hc1 q n p t ht l _ hx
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
lemma step3_local (i : A.ι) {z₀ : R2} (hz₀ : z₀ ∈ (A.ch i).target) :
    ∃ r > 0, Metric.ball z₀ r ⊆ (A.ch i).target ∧
    (∀ t ∈ Icc 0 D.T₀, ContDiffOn ℝ ∞ (A.hat i (D.w t)) (Metric.ball z₀ r)) ∧
    ∀ m : ℕ, ContinuousOn (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i (D.w p.1)) p.2)
      (Icc 0 D.T₀ ×ˢ Metric.ball z₀ r) := by
  obtain ⟨r, hr, hball, hcau⟩ := D.step2 i hz₀
  choose c hc using hcau
  set s := Icc 0 D.T₀ ×ˢ Metric.ball z₀ r with hsdef
  have hlim : ∀ m : ℕ, TendstoUniformlyOn
      (fun n (p : ℝ × R2) => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1)) p.2)
      (fun p => limUnder atTop (fun n => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1)) p.2))
      atTop s := fun m =>
    (tendstoUniformlyOn_of_rate
      (F := fun n (p : ℝ × R2) => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1)) p.2) (s := s)
      (c := c m) (fun n p q hq => hc m n p q.1 hq.1 q.2 hq.2)).1
  set G : ℝ × R2 → FormalMultilinearSeries ℝ R2 ℝ := fun p m =>
    limUnder atTop (fun n => iteratedFDeriv ℝ m (A.hat i (D.Wn n p.1)) p.2) with hGdef
  obtain ⟨cw, -, hw⟩ := D.w_spec
  have hsl : ∀ t ∈ Icc 0 D.T₀, ContDiffOn ℝ ∞ (A.hat i (D.w t)) (Metric.ball z₀ r) ∧
      ∀ m : ℕ, ∀ z ∈ Metric.ball z₀ r, iteratedFDeriv ℝ m (A.hat i (D.w t)) z = G (t, z) m := by
    intro t ht
    refine smooth_limit Metric.isOpen_ball (f := fun n => A.hat i (D.Wn n t))
      (fun n => (D.Wn_smooth n ht i).mono hball) (fun z => G (t, z)) (fun m => ?_)
      (fun z _ => hw t ht _)
    have := (hlim m).comp (fun z : R2 => (t, z))
    exact this.mono (fun z hz => ⟨ht, hz⟩)
  refine ⟨r, hr, hball, fun t ht => (hsl t ht).1, fun m => ?_⟩
  have hc' : ContinuousOn (fun p => G p m) s :=
    (hlim m).continuousOn (Frequently.of_forall fun n =>
      (D.Wderiv _ (εs_mem n) i m).mono (prod_mono subset_rfl hball))
  exact hc'.congr fun p hp => (hsl p.1 hp.1).2 m p.2 hp.2

/-- Step 3: the limit is smooth in every chart, with jointly continuous chart derivatives. -/
lemma step3 (i : A.ι) :
    (∀ t ∈ Icc 0 D.T₀, ContDiffOn ℝ ∞ (A.hat i (D.w t)) (A.ch i).target) ∧
    ∀ m : ℕ, ContinuousOn (fun p : ℝ × R2 => iteratedFDeriv ℝ m (A.hat i (D.w p.1)) p.2)
      (Icc 0 D.T₀ ×ˢ (A.ch i).target) := by
  choose r hr hball hsm hcont using fun z (hz : z ∈ (A.ch i).target) => D.step3_local i hz
  constructor
  · intro t ht
    apply contDiffOn_of_locally_contDiffOn
    intro z hz
    exact ⟨Metric.ball z (r z hz), Metric.isOpen_ball, Metric.mem_ball_self (hr z hz),
      (hsm z hz t ht).mono inter_subset_right⟩
  · intro m p hp
    have h1 := hcont p.2 hp.2 m p ⟨hp.1, Metric.mem_ball_self (hr p.2 hp.2)⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨univ ×ˢ Metric.ball p.2 (r p.2 hp.2),
      isOpen_univ.prod Metric.isOpen_ball, ⟨mem_univ _, Metric.mem_ball_self (hr p.2 hp.2)⟩, ?_⟩
    rintro q ⟨⟨-, hq2⟩, hq1, -⟩
    exact ⟨hq1, hq2⟩

lemma w_smooth {t : ℝ} (ht : t ∈ Icc 0 D.T₀) : A.Smooth (D.w t) := fun i => (D.step3 i).1 t ht

lemma w_cont {t : ℝ} (ht : t ∈ Icc 0 D.T₀) : Continuous (D.w t) :=
  smooth_continuous A (D.w_smooth ht)

end RegData

end CoreB2

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
