import Mathlib

/-! # Cutoffs with bounded derivatives on the max-norm plane -/

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

namespace Submission.Lib.CliffordThinTrial.Box

abbrev P := ℝ × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : P → E} {h M : ℝ}

def line (h : ℝ) (v : P) (f : P → E) (x : P) : E :=
  (2*h)⁻¹ • ∫ t in -h..h, f (x + t • v)

omit [CompleteSpace E] in
theorem line_smooth (hf : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (line h v f) :=
  ((show ContDiff ℝ ∞ (fun x : P × ℝ => f (x.1+x.2 • v)) from
    hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))).parametric_intervalIntegral
    (μ := volume) (a := -h) (b := h)).const_smul _

omit [CompleteSpace E] in
theorem dline (hf : ContDiff ℝ ∞ f) (v : P) :
    fderiv ℝ (line h v f) = line h v (fderiv ℝ f) := by
  funext x
  have hs : ContDiff ℝ ∞ (fun p : P × ℝ => f (p.1+p.2 • v)) :=
    hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have hr := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun (y : P) t => f (y + t • v)) (μ := volume) (a := -h) (b := h)
    (univ_mem (f := 𝓝 x)) (hs.of_le (by simp)).contDiffOn
  have eq (t : ℝ) : fderiv ℝ (fun y => f (y+t • v)) x = fderiv ℝ f (x + t • v) := by
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (t • v))).fderiv
  simp only [eq] at hr
  exact (hr.const_smul ((2*h)⁻¹)).fderiv

omit [CompleteSpace E] in
theorem line_d (hf : ContDiff ℝ ∞ f) (v w : P) (x : P) :
    fderiv ℝ (line h v f) x w = line h v (fun y => fderiv ℝ f y w) x := by
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x+t • v)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  rw [dline hf,line,smul_apply,
    ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  rfl

theorem line_self (hf : ContDiff ℝ ∞ f) (v : P) (x : P) :
    fderiv ℝ (line h v f) x v = (2*h)⁻¹ • (f (x+h • v) - f (x + -h • v)) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x+s • v))
      (fderiv ℝ f (x+t • v) v) t := by
    have hg := ((hasDerivAt_id' t).smul_const v).const_add x
    rw [one_smul] at hg
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hg
  have hc : Continuous (fun t : ℝ => fderiv ℝ f (x+t • v) v) :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [line_d hf,line, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)]

omit [CompleteSpace E] in
theorem line_bound (hh : 0 < h) {v : P} {x : P}
    (hm : ∀ t ∈ Icc (-h) h, ‖f (x+t • v)‖ ≤ M) :
    ‖line h v f x‖ ≤ M := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h)
    (f := fun t : ℝ => f (x+t • v)) (C := M) (by
      rw [uIoc_of_le (by linarith : -h ≤ h)]
      exact fun t ht => hm _ (Ioc_subset_Icc_self ht))
  rw [line,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  rw [sub_neg_eq_add,← two_mul,abs_of_pos (by positivity)] at hb
  exact hb.trans_eq (mul_comm _ _)

theorem line_self_bound (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (hm : ∀ p, ‖f p‖ ≤ M)
    (v x : P) : ‖fderiv ℝ (line h v f) x v‖ ≤ M/h := by
  rw [line_self hf,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (hm _) (hm _))) (by positivity)).trans_eq ?_
  field_simp; ring

def first : P := (1,0)
def second : P := (0,1)

def square (h : ℝ) (f : P → E) := line h first (line h second f)

theorem gain_one (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (hm : ∀ p, ‖f p‖ ≤ M)
    (x : P) : ‖fderiv ℝ (square h f) x‖ ≤ M*(2/h) := by
  have hM := (norm_nonneg _).trans (hm x)
  have h₁ : ‖fderiv ℝ (square h f) x first‖ ≤ M/h :=
    line_self_bound hh (line_smooth hf _) (fun _ => line_bound hh (fun _ _ => hm _)) first x
  have h₂ : ‖fderiv ℝ (square h f) x second‖ ≤ M/h := by
    rw [square,line_d (line_smooth hf _)]
    apply line_bound hh
    exact fun _ _ => line_self_bound hh hf hm second _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : v = v.1 • first + v.2 • second := by ext <;> simp [first,second]
  conv_lhs => rw [hv]
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le _) h₁ (by positivity) (by positivity))
    (mul_le_mul (norm_snd_le _) h₂ (by positivity) (by positivity))).trans_eq (by ring)

theorem gain (hh : 0 < h) (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hm : ∀ p, ‖iteratedFDeriv ℝ n f p‖ ≤ M) (x : P) :
    ‖iteratedFDeriv ℝ (n+1) (square h f) x‖ ≤ M*(2/h) := by
  induction n generalizing E with
  | zero =>
    rw [norm_iteratedFDeriv_one]
    exact gain_one hh hf (fun p => by simpa only [norm_iteratedFDeriv_zero] using hm p) _
  | succ n ih =>
    have eq : fderiv ℝ (square h f) = square h (fderiv ℝ f) := by
      rw [square,square,dline (line_smooth hf _),dline hf]
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact ih (hf.fderiv_right (by simp)) (fun p => by rw [norm_iteratedFDeriv_fderiv]; exact hm p)


theorem line_const (hh : 0 < h) {f : P → ℝ} {v : P} {x : P} {c : ℝ}
    (hc : ∀ t ∈ Icc (-h) h, f (x+t • v) = c) : line h v f x = c := by
  have he : EqOn (fun t : ℝ => f (x+t • v)) (fun _ => c) (uIcc (-h) h) := by
    rw [uIcc_of_le (by linarith : -h ≤ h)]
    exact hc
  rw [line,intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_smul,
    sub_neg_eq_add,← two_mul,inv_mul_cancel₀ (by positivity),one_smul]

theorem square_const (hh : 0 < h) {f : P → ℝ} {x : P} {c : ℝ}
    (hc : ∀ y : P, dist y x ≤ h → f y = c) : square h f x = c := by
  apply line_const hh
  intro s hs
  apply line_const hh
  intro t ht
  apply hc
  rw [dist_eq_norm,add_right_comm,add_assoc,add_sub_cancel_left]
  simpa [first,second,Prod.norm_def,abs_le] using And.intro hs ht

/-- In a max-norm square, n averages gain all n derivatives and preserve
the value of a constant outside a margin n*h from any changes. -/
theorem regularize (hh : 0 < h) (n : ℕ) {f : P → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : P → ℝ, ContDiff ℝ ∞ g ∧
      (∀ j : ℕ, j ≤ n → ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ (2/h)^j) ∧
      (∀ x c, (∀ y, dist y x ≤ n*h → f y = c) → g x = c) := by
  induction n with
  | zero =>
    refine ⟨f,hf,?_,fun x c hc => hc _ (by simp)⟩
    intro j hj x
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa only [norm_iteratedFDeriv_zero,pow_zero] using hb x
  | succ n ih =>
    obtain ⟨g,hg,hm,hc⟩ := ih
    refine ⟨square h g,line_smooth (line_smooth hg _) _,?_,?_⟩
    · rintro (_|j) hj x
      · rw [norm_iteratedFDeriv_zero,pow_zero]
        apply line_bound hh
        intro _ _
        apply line_bound hh
        intro _ _
        simpa only [norm_iteratedFDeriv_zero,pow_zero] using hm 0 (Nat.zero_le _) _
      · rw [pow_succ]
        exact gain hh hg j (hm j (by omega)) x
    · intro x c hx
      refine square_const hh fun y hy => hc y c fun z hz => hx z ?_
      push_cast
      linarith [dist_triangle z y x]

open scoped Manifold in
theorem cutoff (K : Set P) (hh : 0 < h) :
    ∃ g : P → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ K, g x = 1) ∧
      (∀ x ∉ thickening (18*h) K, g =ᶠ[𝓝 x] fun _ => 0) ∧
      (∀ j : ℕ, j ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ (2/h)^j) := by
  let L := closure (thickening (17*h/2) K)
  let U := thickening (9*h) K
  have hsub : L ⊆ U := by
    intro p hp
    obtain ⟨q,hq,hd⟩ := mem_closure_iff.mp hp (h/2) (by positivity)
    obtain ⟨y,hy,hd'⟩ := mem_thickening_iff.mp hq
    exact mem_thickening_iff.mpr ⟨y,hy,by linarith [dist_triangle p q y]⟩
  obtain ⟨b,h0,h1,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, P)
    (n := ⊤) (show IsOpen U from isOpen_thickening).isClosed_compl
      (show IsClosed L from isClosed_closure) (disjoint_right.mpr fun _ hl hu => hu (hsub hl))
  obtain ⟨g,hg,hm,hc⟩ := regularize hh 8 (contMDiff_iff_contDiff.mp b.contMDiff)
    (fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hb p).1]; exact (hb p).2)
  refine ⟨g,hg,?_,?_,hm⟩
  · intro x hx
    refine hc x 1 fun y hy => h1.self_of_nhdsSet y (subset_closure ?_)
    exact mem_thickening_iff.mpr ⟨x,hx,by push_cast at hy; linarith⟩
  · intro x hx
    filter_upwards [ball_mem_nhds x hh] with z hz
    refine hc z 0 fun y hy => h0.self_of_nhdsSet y ?_
    intro h'
    obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp h'
    apply hx
    refine mem_thickening_iff.mpr ⟨w,hw,?_⟩
    rw [mem_ball,dist_comm] at hz
    rw [dist_comm] at hy
    push_cast at hy
    linarith [dist_triangle x z y,dist_triangle x y w]

end Submission.Lib.CliffordThinTrial.Box
