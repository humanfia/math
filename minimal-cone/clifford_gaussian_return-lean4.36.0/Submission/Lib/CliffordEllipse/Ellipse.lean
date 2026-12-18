import Mathlib

/-! # Complex ellipses in a simplex

We use the sum of the norms of the three barycentric coordinates to
measure distance from the triangle. A complex point with sum cosh t
is the value at t of a curve with sum cosh(Re w) everywhere. On the
imaginary axis it therefore runs inside the real triangle.
-/

open Set Real Complex.HadamardThreeLines
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEllipse.Ellipse

structure Ray where
  a : ℝ
  b : ℝ
  c : ℝ

def curve (r : Ray) (w : ℂ) : ℂ :=
  r.a + r.b * Complex.cosh w + r.c * Complex.I * Complex.sinh w

def direction (t : ℝ) (z : ℂ) : Ray :=
  ⟨(cosh t * ‖z‖ - z.re) / (sinh t)^2,
    (cosh t * z.re - ‖z‖) / (sinh t)^2, z.im / sinh t⟩

variable {t : ℝ}

theorem curve_diff (r : Ray) : Differentiable ℂ (curve r) := by
  unfold curve
  fun_prop

theorem curve_value (ht : 0 < t) (z : ℂ) :
    curve (direction t z) t = z := by
  have hs := sinh_pos_iff.mpr ht
  rw [curve,←Complex.ofReal_cosh,←Complex.ofReal_sinh]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
      add_zero,mul_one,sub_zero]
    dsimp only [direction]
    field_simp
    linear_combination z.re * cosh_sq_sub_sinh_sq t
  · simp only [Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
      add_zero,zero_add,mul_one,sub_zero]
    dsimp only [direction]
    field_simp

theorem cone (ht : 0 < t) (z : ℂ) :
    let r := direction t z
    0 ≤ r.a ∧ r.b^2 + r.c^2 = r.a^2 := by
  have hs := sinh_pos_iff.mpr ht
  have h : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  constructor
  · exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm z).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_cosh _)))) (sq_nonneg _)
  · dsimp [direction]
    field_simp
    linear_combination (z.re^2-‖z‖^2) * cosh_sq_sub_sinh_sq t - (sinh t)^2 * h

def along (r : Ray) (v : ℝ) := r.b*cos v-r.c*sin v
def across (r : Ray) (v : ℝ) := r.b*sin v+r.c*cos v

theorem curve_parts (r : Ray) (w : ℂ) :
    (curve r w).re = r.a + along r w.im * cosh w.re ∧
    (curve r w).im = across r w.im * sinh w.re := by
  have hw := Complex.re_add_im w
  rw [curve,←hw,Complex.cosh_add,Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cosh,←Complex.ofReal_sinh,←Complex.ofReal_sin,←Complex.ofReal_cos]
  simp only [along,across,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
      add_zero,zero_add,mul_one,sub_zero,zero_sub]
  constructor <;> ring

theorem curve_norm {r : Ray} (h : 0 ≤ r.a ∧ r.b^2 + r.c^2 = r.a^2) (w : ℂ) :
    ‖curve r w‖ = r.a*cosh w.re + along r w.im := by
  have ha : along r w.im ^ 2 + across r w.im ^ 2 = r.a^2 := by
    unfold along across
    linear_combination h.2 + (r.b^2+r.c^2) * cos_sq_add_sin_sq w.im
  have h1 : 0 ≤ r.a*cosh w.re + along r w.im := by
    have hv := le_mul_of_one_le_right h.1 (one_le_cosh w.re)
    nlinarith [h.1,sq_nonneg (across r w.im)]
  apply (sq_eq_sq₀ (norm_nonneg _) h1).mp
  rw [Complex.sq_norm,Complex.normSq_apply,(curve_parts r w).1,(curve_parts r w).2]
  linear_combination (along r w.im ^ 2-r.a^2) * cosh_sq_sub_sinh_sq w.re +
    (sinh w.re)^2 * ha


abbrev Space := ℂ × ℂ

def left (p : Space) := (p.1+p.2)/2
def right (p : Space) := (p.1-p.2)/2
def bottom (p : Space) := 1-p.1
def gauge (p : Space) := ‖bottom p‖ + ‖left p‖ + ‖right p‖

theorem sum_coords (p : Space) : bottom p + left p + right p = 1 := by
  unfold bottom left right
  ring

theorem gauge_one (p : Space) : 1 ≤ gauge p := by
  calc
    1 = ‖bottom p + left p + right p‖ := by rw [sum_coords,norm_one]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

def path (t : ℝ) (p : Space) (w : ℂ) : Space :=
  let a := curve (direction t (left p)) w
  let b := curve (direction t (right p)) w
  (a+b,a-b)

theorem path_diff (t : ℝ) (p : Space) : Differentiable ℂ (path t p) :=
  ((curve_diff _).add (curve_diff _)).prodMk ((curve_diff _).sub (curve_diff _))

theorem path_hit (ht : 0 < t) (p : Space) : path t p t = p := by
  simp only [path,curve_value ht,left,right]
  ext1 <;> simp only <;> ring

theorem totals (ht : 0 < t) {p : Space} (hg : gauge p = cosh t) :
    let u := direction t (bottom p)
    let v := direction t (left p)
    let w := direction t (right p)
    u.a+v.a+w.a=1 ∧ u.b+v.b+w.b=0 ∧ u.c+v.c+w.c=0 := by
  have h₀ := congrArg Complex.re (sum_coords p)
  have h₁ := congrArg Complex.im (sum_coords p)
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] at h₀ h₁
  have hs := sinh_pos_iff.mpr ht
  unfold gauge at hg
  dsimp only [direction]
  simp only [← add_div]
  constructor
  · rw [div_eq_iff (by positivity)]
    linear_combination cosh t*hg - h₀ + cosh_sq_sub_sinh_sq t
  constructor
  · rw [div_eq_iff (by positivity)]
    linear_combination cosh t*h₀ - hg
  rw [h₁,zero_div]

theorem sum_curve (u v w : Ray) (h : u.a+v.a+w.a=1 ∧ u.b+v.b+w.b=0 ∧ u.c+v.c+w.c=0)
    (z : ℂ) : curve u z + curve v z + curve w z = 1 := by
  rw [show curve u z + curve v z + curve w z =
    ((u.a+v.a+w.a:ℝ):ℂ)+((u.b+v.b+w.b:ℝ):ℂ)*Complex.cosh z+
      ((u.c+v.c+w.c:ℝ):ℂ)*Complex.I*Complex.sinh z by
    simp only [curve,Complex.ofReal_add]; ring,h.1,h.2.1,h.2.2]
  simp

theorem path_gauge (ht : 0 < t) {p : Space} (hg : gauge p = cosh t) (z : ℂ) :
    gauge (path t p z) = cosh z.re := by
  have h := totals ht hg
  have h₀ : bottom (path t p z) = curve (direction t (bottom p)) z := by
    rw [bottom]
    dsimp only [path]
    linear_combination -(sum_curve _ _ _ h z)
  have h₁ : left (path t p z) = curve (direction t (left p)) z := by
    rw [left,path]
    dsimp only
    ring
  have h₂ : right (path t p z) = curve (direction t (right p)) z := by
    rw [right,path]
    dsimp only
    ring
  rw [gauge,h₀,h₁,h₂,curve_norm (cone ht _),curve_norm (cone ht _),curve_norm (cone ht _)]
  unfold along
  linear_combination cosh z.re * h.1 + cos z.im * h.2.1 - sin z.im * h.2.2


theorem nonneg_coord {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖:ℂ) := by
  have he := Complex.sq_norm z
  rw [Complex.normSq_apply] at he
  apply Complex.ext
  · exact h.trans (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im]
    rw [h] at he
    nlinarith

theorem real_point {p : Space} (h : gauge p ≤ 1) :
    ∃ s y : ℝ, |y| ≤ s ∧ s ≤ 1 ∧ p = ((s:ℂ),(y:ℂ)) := by
  have ha := congrArg Complex.re (sum_coords p)
  rw [Complex.add_re,Complex.add_re,Complex.one_re] at ha
  have hb := Complex.re_le_norm (bottom p)
  have hl := Complex.re_le_norm (left p)
  have hr := Complex.re_le_norm (right p)
  unfold gauge at h
  have h1 := nonneg_coord (show (left p).re = ‖left p‖ by linarith)
  have h2 := nonneg_coord (show (right p).re = ‖right p‖ by linarith)
  refine ⟨‖left p‖ + ‖right p‖, ‖left p‖ - ‖right p‖, ?_, ?_, ?_⟩
  · simpa only [abs_norm] using abs_sub ‖left p‖ ‖right p‖
  · linarith [norm_nonneg (bottom p)]
  · rw [Complex.ofReal_add,Complex.ofReal_sub,← h1,← h2]
    ext1 <;> simp only [left,right] <;> ring

def tube (r : ℝ) := {p : Space | gauge p ≤ cosh r}

variable {P : Space → ℂ} {T ε N : ℝ}

def OnTriangle (P : Space → ℂ) (ε : ℝ) : Prop :=
  ∀ s y : ℝ, |y| ≤ s → s ≤ 1 → ‖P (s,y)‖ ≤ ε

theorem OnTriangle.at_point (h : OnTriangle P ε) {p : Space} (hp : gauge p ≤ 1) :
    ‖P p‖ ≤ ε := by
  obtain ⟨s,y,h₁,h₂,rfl⟩ := real_point hp
  exact h _ _ h₁ h₂

theorem interp_exp (hT : 0 < T) (he : 0 < ε) (t N : ℝ) :
    ε ^ (1-t/T) * (ε * exp (N*T)) ^ (t/T) = ε * exp (N*t) := by
  rw [rpow_def_of_pos he, rpow_def_of_pos (by positivity),log_mul he.ne'
    (exp_pos _).ne',log_exp,← exp_add]
  rw [show log ε * (1-t/T)+(log ε+N*T)*(t/T) = log ε + N*t by field_simp; ring,
    exp_add,exp_log he]

theorem tube_bound (hT : 0 < T) (he : 0 < ε) (ht : 0 < t) (hle : t ≤ T)
    {p : Space} (hp : gauge p = cosh t)
    (hd : DifferentiableOn ℂ P (tube T))
    (h : OnTriangle P ε) (hM : ∀ q ∈ tube T, ‖P q‖ ≤ ε * exp (N*T)) :
    ‖P p‖ ≤ ε * exp (N*t) := by
  have hm : MapsTo (path t p) (verticalClosedStrip 0 T) (tube T) := by
    intro z hz
    change z.re ∈ Icc 0 T at hz
    change gauge (path t p z) ≤ cosh T
    rw [path_gauge ht hp,cosh_le_cosh,abs_of_nonneg hz.1,abs_of_pos hT]
    exact hz.2
  have hh : closure (verticalStrip 0 T) ⊆ verticalClosedStrip 0 T :=
    closure_minimal (fun _ h => Ioo_subset_Icc_self h)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hc : DiffContOnCl ℂ (P ∘ path t p) (verticalStrip 0 T) :=
    ((hd.comp (path_diff t p).differentiableOn hm).mono hh).diffContOnCl
  have hs : BddAbove ((norm ∘ (P ∘ path t p)) '' verticalClosedStrip 0 T) := by
    refine ⟨ε * exp (N*T),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hM _ (hm hz)
  have ha : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖(P ∘ path t p) z‖ ≤ ε := by
    intro z hz
    apply h.at_point
    rw [path_gauge ht hp,show z.re=0 from hz,cosh_zero]
  have hb : ∀ z ∈ Complex.re ⁻¹' ({T} : Set ℝ),
      ‖(P ∘ path t p) z‖ ≤ ε * exp (N*T) := by
    intro z hz
    apply hM
    apply hm
    change z.re ∈ Icc 0 T
    rw [show z.re=T from hz]
    exact ⟨hT.le,le_rfl⟩
  have hf := norm_le_interp_of_mem_verticalClosedStrip' hT
    (show (t:ℂ) ∈ verticalClosedStrip 0 T from ⟨ht.le,hle⟩) hc hs ha hb
  rw [Function.comp_apply,path_hit ht,Complex.ofReal_re,sub_zero,sub_zero,interp_exp hT he] at hf
  exact hf


theorem interpolate (hT : 0 < T) (he : 0 < ε) (hN : 0 ≤ N)
    (hd : DifferentiableOn ℂ P (tube T))
    (h : OnTriangle P ε) (hM : ∀ q ∈ tube T, ‖P q‖ ≤ ε * exp (N*T))
    (ht : 0 ≤ t) (hle : t ≤ T) {p : Space} (hp : p ∈ tube t) :
    ‖P p‖ ≤ ε * exp (N*t) := by
  by_cases h1 : gauge p ≤ 1
  · exact (h.at_point h1).trans
      (le_mul_of_one_le_right he.le (one_le_exp (by positivity)))
  have h2 := arcosh_pos (lt_of_not_ge h1)
  have h3 : arcosh (gauge p) ≤ t := by
    rw [← arcosh_cosh ht,arcosh_le_arcosh (by linarith) (cosh_pos t)]
    exact hp
  exact (tube_bound hT he h2 (h3.trans hle) (cosh_arcosh (gauge_one p)).symm hd h hM).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h3 hN)) he.le)

theorem real_gauge {s y : ℝ} (hy : |y| ≤ s) (hs : s ≤ 1) :
    gauge (s,y) = 1 := by
  change ‖1-(s:ℂ)‖+‖((s:ℂ)+y)/2‖+‖((s:ℂ)-y)/2‖=1
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  norm_cast
  simp only [norm_div,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs),
    abs_of_nonneg (show 0 ≤ s+y by linarith),abs_of_nonneg (sub_nonneg.mpr h₂),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem gauge_change (p v : Space) :
    gauge (p+v) ≤ gauge p + ‖v.1‖ + √(‖v.1‖^2 + ‖v.2‖^2) := by
  have h : ‖left v‖+‖right v‖ ≤ √(‖v.1‖^2 + ‖v.2‖^2) := by
    simp only [left,right,norm_div,Complex.norm_ofNat]
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    nlinarith [parallelogram_law_with_norm ℂ v.1 v.2, sq_nonneg (‖v.1+v.2‖-‖v.1-v.2‖)]
  rw [gauge,gauge,show bottom (p+v) = bottom p - v.1 by simp [bottom]; ring,
    show left (p+v) = left p + left v by simp [left]; ring,
    show right (p+v) = right p + right v by simp [right]; ring]
  linarith only [h,norm_sub_le (bottom p) v.1,norm_add_le (left p) (left v),
    norm_add_le (right p) (right v)]

theorem cosh_lower (ht : 0 ≤ t) : 1+t^2/2 ≤ cosh t := by
  have h1 := cosh_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cosh_sq] at h1
  nlinarith only [h1,pow_le_pow_left₀ (show 0 ≤ t/2 by positivity)
    (self_le_sinh_iff.mpr (show 0 ≤ t/2 by positivity)) 2]

theorem around {p v : Space} (hp : gauge p = 1) {d : ℝ} (hv : ‖v‖ ≤ d) (ht : 0 ≤ t)
    (hd : 5*d ≤ t^2) : p+v ∈ tube t := by
  have h0 := (norm_nonneg _).trans hv
  have h₁ := (norm_fst_le v).trans hv
  have h₂ := (norm_snd_le v).trans hv
  have h : √(‖v.1‖^2 + ‖v.2‖^2) ≤ 3*d/2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2]
  apply (gauge_change p v).trans
  linarith only [h₁,h,hp,hd,cosh_lower ht]


open Metric
open scoped ContDiff

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}
    {x : E} {d M : ℝ}

theorem first_bound (hd : 0 < d) (hf : ∀ y ∈ closedBall x d, DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ closedBall x d, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/d := by
  have hx := mem_closedBall_self (x := x) hd.le
  have hM := (norm_nonneg _).trans (hb x hx)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let l := fun t : ℂ => x + t • v
  have hl (t : ℂ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hm : MapsTo l (closedBall 0 d) (closedBall x d) := by
    intro t ht
    simpa only [mem_closedBall,l,dist_eq_norm,add_sub_cancel_left,sub_zero,norm_smul,hv,
      mul_one] using ht
  have hg : DifferentiableOn ℂ (f ∘ l) (closedBall 0 d) :=
    fun t ht => ((hf _ (hm ht)).comp t (hl t).differentiableAt).differentiableWithinAt
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
    (fun t ht => hb _ (hm (sphere_subset_closedBall ht)))
  have hz : l 0 = x := by simp [l]
  have h0 := hf _ (hm (mem_closedBall_self hd.le))
  rw [(h0.hasFDerivAt.comp_hasDerivAt _ (hl _)).deriv,hz] at he
  exact he

theorem cauchy (n : ℕ) (hd : 0 < d)
    (hf : ∀ y ∈ closedBall x (n*d), ContDiffAt ℂ ∞ f y)
    (hb : ∀ y ∈ closedBall x (n*d), ‖f y‖ ≤ M) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M/d^n := by
  induction n generalizing F M with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact hb x (mem_closedBall_self (by positivity))
  | succ n ih =>
    have hs {z : E} (hz : z ∈ closedBall x (n*d)) :
        closedBall z d ⊆ closedBall x (↑(n+1:ℕ)*d) :=
      closedBall_subset_closedBall' (by
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ d]
        exact add_le_add_right (mem_closedBall.mp hz) _)
    rw [← norm_iteratedFDeriv_fderiv,pow_succ',show M/(d*d^n) = M/d/d^n by field_simp]
    apply ih
    · exact fun z hz => (hf z (hs hz (mem_closedBall_self hd.le))).fderiv_right (by simp)
    · intro z hz
      exact first_bound hd (fun y hy => (hf y (hs hz hy)).differentiableAt (by simp))
        (fun y hy => hb y (hs hz hy))
end


open Filter
open scoped Topology
abbrev Plane := ℝ × ℝ

def emb : Plane →L[ℝ] Space :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem emb_norm : ‖emb‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖((x.1:ℂ),(x.2:ℂ))‖ ≤ 1*‖x‖
  simp only [Prod.norm_def,Complex.norm_real,one_mul,le_refl]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

def cut : (Space →L[ℂ] F) →L[ℝ] (Plane →L[ℝ] F) :=
  (emb.precomp F).comp (ContinuousLinearMap.restrictScalarsL ℂ Space F ℝ ℝ)

theorem cut_norm : ‖cut (F := F)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  change ‖(L.restrictScalars ℝ).comp emb‖ ≤ _
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  rw [ContinuousLinearMap.norm_restrictScalars,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) emb_norm

theorem jet_emb {f : Space → F} {p : Plane} (hf : ContDiffAt ℂ ∞ f (emb p)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ emb) p‖ ≤ ‖iteratedFDeriv ℂ n f (emb p)‖ := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have he : fderiv ℝ (f ∘ emb) =ᶠ[𝓝 p] cut ∘ (fderiv ℂ f ∘ emb) := by
      have h := (hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
      filter_upwards [emb.continuous.continuousAt h] with y hy
      change ContDiffAt ℂ 1 f (emb y) at hy
      exact ((((hy.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp y
        emb.hasFDerivAt).fderiv)
    have hh : ContDiffAt ℂ ∞ (fderiv ℂ f) (emb p) := hf.fderiv_right (by simp)
    have hk : ContDiffAt ℝ ∞ (fderiv ℂ f ∘ emb) p :=
      (hh.restrict_scalars ℝ).comp p emb.contDiff.contDiffAt
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv (𝕜 := ℂ),
      (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    apply (cut.norm_iteratedFDeriv_comp_left hk (by simp)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) cut_norm).trans (ih hh)

end

def restrict (P : Space → ℂ) : Plane → ℝ := Complex.reCLM ∘ (P ∘ emb)

theorem jet_restrict {p : Plane} (hf : ContDiffAt ℂ ∞ P (emb p)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (restrict P) p‖ ≤ ‖iteratedFDeriv ℂ n P (emb p)‖ := by
  have h : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    simpa using fun z : ℂ => Complex.abs_re_le_norm z
  have hk : ContDiffAt ℝ ∞ (P ∘ emb) p :=
    (hf.restrict_scalars ℝ).comp p emb.contDiff.contDiffAt
  apply (Complex.reCLM.norm_iteratedFDeriv_comp_left hk (by simp)).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (jet_emb hf n)


/-- Each additional derivative uses up d units of complex radius.
Here b is the amount already used to move away from the triangle. -/
theorem derivative (hT : 0 < T) (he : 0 < ε) (hN : 0 ≤ N)
    (hd : ∀ p ∈ tube T, ContDiffAt ℂ ∞ P p)
    (h : OnTriangle P ε) (hM : ∀ q ∈ tube T, ‖P q‖ ≤ ε * exp (N*T))
    (ht : 0 ≤ t) (hle : t ≤ T) {s y : ℝ} (hy : |y| ≤ s) (hs : s ≤ 1)
    {p : Plane} {b d : ℝ} (hp : dist p (s,y) ≤ b)
    (n : ℕ) (hd' : 0 < d) (hr : 5*(b+n*d) ≤ t^2) :
    ‖iteratedFDeriv ℝ n (restrict P) p‖ ≤ ε * exp (N*t) / d^n := by
  have hr' : closedBall (emb p) (n*d) ⊆ tube t := by
    intro z hz
    have h1 : dist (emb p) (emb (s,y)) ≤ b := by
      rw [dist_eq_norm,←map_sub]
      rw [dist_eq_norm] at hp
      exact ((emb.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) emb_norm)).trans hp
    have h2 : ‖z-emb (s,y)‖ ≤ b+n*d := by
      rw [←dist_eq_norm,add_comm]
      exact (dist_triangle _ (emb p) _).trans (add_le_add (mem_closedBall.mp hz) h1)
    simpa only [add_sub_cancel] using around (show gauge (emb (s,y)) = 1 from real_gauge hy hs)
      h2 ht hr
  have hm : tube t ⊆ tube T := fun z hz =>
    le_trans hz (cosh_le_cosh.mpr (by rwa [abs_of_nonneg ht,abs_of_pos hT]))
  apply (jet_restrict (hd _ (hm (hr' (mem_closedBall_self (by positivity))))) n).trans
  exact cauchy n hd' (fun z hz => hd _ (hm (hr' hz))) (fun z hz =>
    interpolate hT he hN (fun q hq =>
      ((hd q hq).differentiableAt (by simp)).differentiableWithinAt) h hM ht hle (hr' hz))

end Submission.Lib.CliffordEllipse.Ellipse
