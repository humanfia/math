import Mathlib
import Submission.Lib.CliffordTransport
import Submission.Lib.CliffordAngular.Tests

/-!
# A criterion for taking one prescribed step

It suffices to produce downward differences over a sequence of decrements
tending to zero with a converging subsequence of their first three jets.
The criterion requires no velocity or estimates for the moving domains.
-/

section
open Filter Set Asymptotics
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport Submission.Lib.CliffordJets
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Differences

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι} {s : ι → ℝ}

theorem quotient {f : E → F} {x v : E} {p u : ι → E}
    (hf : ContDiffAt ℝ 1 f x) (hp : Tendsto p l (𝓝 x)) (hu : Tendsto u l (𝓝 v))
    (hs : Tendsto s l (𝓝 0)) (hne : ∀ᶠ i in l, s i ≠ 0) :
    Tendsto (fun i => (s i)⁻¹ • (f (p i + s i • u i) - f (p i))) l
      (𝓝 (fderiv ℝ f x v)) := by
  have he := hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have ht : Tendsto (fun i => p i + s i • u i) l (𝓝 x) := by
    simpa using hp.add (hs.smul hu)
  have ho := he.isLittleO.comp_tendsto (ht.prodMk_nhds hp)
  simp only [Function.comp_def,add_sub_cancel_left,map_smul] at ho
  have hb : (fun i => s i • u i) =O[l] s := by
    simpa using (isBigO_refl s l).smul (hu.isBigO_one ℝ)
  have h := (ho.trans_isBigO hb).norm_left.norm_right.tendsto_div_nhds_zero
  have hh := tendsto_zero_iff_norm_tendsto_zero.mpr
    (show Tendsto (fun i => ‖(s i)⁻¹ •
      (f (p i + s i • u i) - f (p i) - s i • fderiv ℝ f x (u i))‖) l (𝓝 0) by
      simpa only [norm_smul,norm_inv,div_eq_inv_mul] using h)
  have hh' := hh.add (((fderiv ℝ f x).continuous.tendsto v).comp hu)
  rw [zero_add] at hh'
  apply hh'.congr'
  filter_upwards [hne] with i hi
  simp only [Function.comp_apply, smul_sub, inv_smul_smul₀ hi, sub_add_cancel]

variable {g k : Scalar} {z : Base}

def Inward (g : Scalar) (z X : Base) : Prop :=
  (z.1 + z.2^2 = 1 → X.1 + 2*z.2*X.2 < 0) ∧
  ∀ σ : ℝ, |σ| = 1 → σ * g z = z.1 → σ * fderiv ℝ g z X < X.1

theorem Inward.scale {X : Base} (h : Inward g z X) {c : ℝ} (hc : 0 < c) :
    Inward g z (c • X) := by
  constructor
  · intro hz
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith [mul_neg_of_pos_of_neg hc (h.1 hz)]
  · intro σ hσ he
    rw [map_smul,Prod.smul_fst,smul_eq_mul,smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left (h.2 σ hσ he) hc]

theorem inward (hg : Shape g) (hz : z ∈ domain g) : ∃ X, Inward g z X := by
  rcases eq_or_lt_of_le ((abs_nonneg _).trans hz.1) with hq|hq
  · have ht : z.2 = 0 := by
      by_contra h
      apply hg.pole z.2 (by linarith [hz.2]) h
      conv => lhs; rw [hq]
      exact abs_nonpos_iff.mp (hz.1.trans hq.ge)
    have he : fderiv ℝ g z (1,0) = 0 := by
      have hd := (hg.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
        ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
      apply hd.unique
      apply (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      filter_upwards with r
      have ho := hg.odd (r,z.2)
      change g (r,-z.2) = -g (r,z.2) at ho
      rw [ht,neg_zero] at ho
      dsimp only [Function.comp_apply]
      rw [ht]
      linarith
    refine ⟨(1,0),fun h => by rw [ht] at h; norm_num at h; linarith,?_⟩
    intro σ _ _
    rw [he,mul_zero]
    exact zero_lt_one
  by_cases hb : |g z| = z.1
  · let V : Base := (-2*z.2*z.1,z.1)
    let D := 2*z.2*g z + fderiv ℝ g z V
    have hd : D ≠ 0 := hg.side z hz hq hb
    let X : Base := (-(D*g z)) • V
    have hx : g z * fderiv ℝ g z X - z.1*X.1 < 0 := by
      simp only [X,map_smul,smul_eq_mul,Prod.smul_fst]
      have he : g z ^ 2 = z.1 ^ 2 := by rw [← hb,sq_abs]
      have hh := mul_pos (sq_pos_of_ne_zero hd) (sq_pos_of_pos hq)
      dsimp [D,V] at hh ⊢
      linear_combination hh + (2*z.2*g z + fderiv ℝ g z (-2*z.2*z.1,z.1)) *
        (-fderiv ℝ g z (-2*z.2*z.1,z.1)) * he
    have ha : X.1 + 2*z.2*X.2 = 0 := by simp only [X,V, Prod.smul_mk,smul_eq_mul]; ring
    have hc : Continuous (fun r : ℝ => g z * fderiv ℝ g z (X - (r,0)) -
        z.1 * (X - (r,0)).1) := by fun_prop
    have h0 : g z * fderiv ℝ g z (X - ((0:ℝ),0)) - z.1 * (X - ((0:ℝ),0)).1 < 0 := by
      change g z * fderiv ℝ g z (X - 0) - z.1 * (X - 0).1 < 0
      rwa [sub_zero]
    obtain ⟨r,hr,hn⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((hc.tendsto 0).eventually_lt_const h0 |>.filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0)))).exists
    refine ⟨X - (r,0),?_,?_⟩
    · intro _
      change 0 < r at hr
      simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
      linarith
    intro σ hσ he
    apply (mul_lt_mul_iff_right₀ hq).mp
    have hsg : z.1 * σ = g z := by
      rw [← he,mul_comm σ (g z),mul_assoc,← sq,← sq_abs,hσ]
      ring
    rw [← mul_assoc,hsg]
    exact sub_neg.mp hn
  · refine ⟨(-1,0),fun _ => by norm_num,?_⟩
    intro σ hσ he
    apply (hb _).elim
    simpa only [abs_mul,hσ,one_mul,abs_of_pos hq] using congrArg abs he

theorem small_inward (hg : Shape g) (hz : z ∈ domain g) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Base, Inward g z X ∧ ‖X‖ ≤ ε ∧
      ∀ j : ℕ, j ≤ 3 → ‖fderiv ℝ (iteratedFDeriv ℝ j g) z X‖ < ε := by
  obtain ⟨X,hX⟩ := inward hg hz
  have hn : ∀ᶠ c in 𝓝 (0:ℝ), ‖c • X‖ ≤ ε :=
    (continuousAt_id.smul continuousAt_const).norm.tendsto.eventually_le_const (by simpa)
  have hj : ∀ᶠ c in 𝓝 (0:ℝ), ∀ j ∈ Iic (3:ℕ),
      ‖fderiv ℝ (iteratedFDeriv ℝ j g) z (c • X)‖ < ε := by
    rw [eventually_all_finite (finite_Iic _)]
    intro j _
    have hc : Continuous (fun c : ℝ => ‖fderiv ℝ (iteratedFDeriv ℝ j g) z (c • X)‖) :=
      ((fderiv ℝ (iteratedFDeriv ℝ j g) z).continuous.comp
        (continuous_id.smul continuous_const)).norm
    exact (hc.tendsto 0).eventually_lt_const (by simpa)
  obtain ⟨c,hc,h₁,h₂⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    ((hn.and hj).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,hX.scale hc,h₁,h₂⟩

variable {p : ι → Base} {u v : ι → Scalar} {X : Base}

theorem enter_cap (hz : z ∈ domain g) (hX : Inward g z X)
    (hp : Tendsto p l (𝓝 z)) (hs : Tendsto s l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < s i) (hc : ∀ᶠ i in l, (p i).1 + (p i).2^2 ≤ 1) :
    ∀ᶠ i in l, (p i + s i • X).1 + (p i + s i • X).2^2 ≤ 1 := by
  rcases hz.2.eq_or_lt with h|h
  · have hn : Tendsto (fun i => X.1 + 2*(p i).2*X.2 + s i * X.2^2) l
        (𝓝 (X.1 + 2*z.2*X.2)) := by
      simpa using (tendsto_const_nhds (x := X.1) |>.add
        ((hp.snd_nhds.const_mul 2).mul_const X.2)).add (hs.mul_const (X.2^2))
    filter_upwards [hc,hpos,hn.eventually_lt_const (hX.1 h)] with i hi hsi hni
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [hi,mul_neg_of_pos_of_neg hsi hni]
  · have hw : Tendsto (fun i => p i + s i • X) l (𝓝 z) := by
      simpa using hp.add (hs.smul_const X)
    exact (hw.fst_nhds.add (hw.snd_nhds.pow 2)).eventually_le_const h

theorem enter_side (hg : Shape g) (hz : z ∈ domain g) (hX : Inward g z X)
    (hp : Tendsto p l (𝓝 z)) (hs : Tendsto s l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < s i) (hd : ∀ᶠ i in l, p i ∈ domain (g + s i • u i))
    {a : ℝ} (hu : Tendsto (fun i => u i (p i)) l (𝓝 a))
    (hv : Tendsto (fun i => v i (p i + s i • X)) l (𝓝 a)) (σ : ℝ) (hσ : |σ| = 1) :
    ∀ᶠ i in l, σ * (g + s i • v i) (p i + s i • X) ≤ (p i + s i • X).1 := by
  have bound (x y : ℝ) (h : |x| ≤ y) : σ*x ≤ y := by
    apply (le_abs_self _).trans
    rwa [abs_mul,hσ,one_mul]
  rcases (bound _ _ hz.1).eq_or_lt with h|h
  · have hq := quotient (hg.smooth.of_le (by simp) |>.contDiffAt) hp
      (tendsto_const_nhds (x := X)) hs (hpos.mono fun _ hi => hi.ne')
    have hh := ((hq.add hv).sub hu).const_mul σ
    rw [add_sub_cancel_right] at hh
    filter_upwards [hh.eventually_lt_const (hX.2 σ hσ h), hd, hpos] with i hi hi' hi''
    have hb := bound _ _ hi'.1
    simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hb hi ⊢
    have he := mul_lt_mul_of_pos_left hi hi''
    field_simp at he
    linarith only [he,hb]
  · have hw : Tendsto (fun i => p i + s i • X) l (𝓝 z) := by
      simpa using hp.add (hs.smul_const X)
    have hl := (((hg.smooth.continuous.tendsto z).comp hw).add (hs.mul hv)).const_mul σ
    rw [zero_mul,add_zero] at hl
    exact (hl.eventually_lt hw.fst_nhds h).mono fun _ h' => h'.le

theorem match_jet (hg : Shape g) (hp : Tendsto p l (𝓝 z)) (hs : Tendsto s l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < s i)
    (hu : JetTendsto 3 l u k p z) (hv : JetTendsto 3 l v k (fun i => p i + s i • X) z)
    {j : ℕ} (hj : j ≤ 3) {ε : ℝ} (he : ‖fderiv ℝ (iteratedFDeriv ℝ j g) z X‖ < ε) :
    ∀ᶠ i in l, ‖iteratedFDeriv ℝ j (g + s i • u i) (p i) -
      iteratedFDeriv ℝ j (g + s i • v i) (p i + s i • X)‖ ≤ s i * ε := by
  have hq := quotient (hg.smooth.iteratedFDeriv_right (i := j) (by simp) |>.contDiffAt) hp
    (tendsto_const_nhds (x := X)) hs (hpos.mono fun _ hi => hi.ne')
  have ht := (hq.add (hv.jet j hj)).sub (hu.jet j hj)
  rw [add_sub_cancel_right] at ht
  filter_upwards [ht.norm.eventually_lt_const he,hu.smooth,hv.smooth,hpos] with i hi hiu hiv hsi
  rw [norm_sub_rev,iteratedFDeriv_add_apply (g := s i • v i) (hg.smooth.of_le (by simp)).contDiffAt
    ((hiv.const_smul (s i)).of_le (by simp)),iteratedFDeriv_add_apply (g := s i • u i)
    (hg.smooth.of_le (by simp)).contDiffAt ((hiu.const_smul (s i)).of_le (by simp)),
    iteratedFDeriv_const_smul_apply (hiv.of_le (by simp)),
    iteratedFDeriv_const_smul_apply (hiu.of_le (by simp))]
  have hh := mul_le_mul_of_nonneg_left hi.le hsi.le
  conv at hh => lhs; lhs; rw [← abs_of_pos hsi, ← Real.norm_eq_abs]
  rw [← norm_smul,smul_sub,smul_add,smul_inv_smul₀ hsi.ne'] at hh
  exact le_trans (le_of_eq (congrArg norm (by abel))) hh

theorem norm_le (hz : z ∈ domain g) : ‖z‖ ≤ 1 := by
  have hq := (abs_nonneg _).trans hz.1
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq,abs_le]
  exact ⟨by nlinarith [hz.2], by constructor <;> nlinarith [hz.2]⟩

theorem odd_add (hg : SmoothOdd g) (hk : SmoothOdd k) (s : ℝ) : SmoothOdd (g + s • k) := by
  refine ⟨hg.1.add (hk.1.const_smul s),fun z => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hg.2,hk.2]
  ring

def Converges (U : ℕ → Scalar) (k : Scalar) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ z : Base, ‖z‖ ≤ 1 →
    ∀ p : ℕ → Base, Tendsto p atTop (𝓝 z) → JetTendsto 3 atTop (U ∘ φ) k p z

variable {U V : ℕ → Scalar} {a : ℕ → ℝ}

theorem covers (hg : Shape g) (hu : Converges U k) (hv : Converges V k)
    (hs : Tendsto a atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < a i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, Covers (g + a i • U i) (g + a i • V i) (a i * ε) := by
  by_contra bad
  obtain ⟨φ,hφ,h⟩ := frequently_iff_seq_forall.mp (not_eventually.mp bad)
  delta Covers at h
  push Not at h
  choose p hp hn using h
  obtain ⟨z,hz,ψ,hψ,hp'⟩ := (isCompact_closedBall (0:Base) 1).tendsto_subseq
    (x := p) fun i => by simpa using norm_le (hp i)
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  let r := φ ∘ ψ
  have hr := hφ.comp hψ.tendsto_atTop
  have hU := hu r hr z hz _ hp'
  have ha := hs.comp hr
  have h₁ : ∀ᶠ i in atTop, 0 < a (r i) := hr.eventually hpos
  have hd : ∀ᶠ i in atTop, (p ∘ ψ) i ∈ domain (g + (a ∘ r) i • (U ∘ r) i) :=
    Eventually.of_forall fun i => hp (ψ i)
  have hg' : z ∈ domain g := by
    have ht := ((hg.smooth.continuous.tendsto z).comp hp').add (ha.mul hU.value)
    rw [zero_mul,add_zero] at ht
    exact ⟨le_of_tendsto_of_tendsto ht.abs hp'.fst_nhds (hd.mono fun _ h => h.1),
      le_of_tendsto (hp'.fst_nhds.add (hp'.snd_nhds.pow 2)) (hd.mono fun _ h => h.2)⟩
  obtain ⟨X,hX,hb,hj⟩ := small_inward hg hg' he
  let w i := (p ∘ ψ) i + (a ∘ r) i • X
  have hw : Tendsto w atTop (𝓝 z) := by simpa [w,r] using hp'.add (ha.smul_const X)
  have hV := hv r hr z hz _ hw
  have hi := enter_side hg hg' hX hp' ha h₁ hd hU.value hV.value
  have hm : ∀ᶠ i in atTop, w i ∈ domain (g + (a ∘ r) i • (V ∘ r) i) := by
    filter_upwards [hi 1 (by simp), hi (-1) (by simp),
      enter_cap hg' hX hp' ha h₁ (hd.mono fun _ h => h.2)] with i h₁ h₂ h₃
    rw [one_mul] at h₁
    rw [neg_one_mul] at h₂
    exact ⟨abs_le.mpr ⟨neg_le.mp h₂,h₁⟩,h₃⟩
  have hJ : ∀ᶠ i in atTop, ∀ j ∈ Iic (3:ℕ),
      ‖iteratedFDeriv ℝ j (g + a (r i) • U (r i)) (p (ψ i)) -
        iteratedFDeriv ℝ j (g + a (r i) • V (r i)) (w i)‖ ≤ a (r i) * ε :=
    (eventually_all_finite (finite_Iic _)).mpr fun j h =>
      match_jet hg hp' ha h₁ hU hV h (hj _ h)
  obtain ⟨i,hmi,hJi,h₀⟩ := (hm.and (hJ.and h₁)).exists
  have hw' : ‖p (ψ i) - w i‖ ≤ a (r i) * ε := by
    change ‖p (ψ i) - (p (ψ i) + a (r i) • X)‖ ≤ _
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h₀]
    exact mul_le_mul_of_nonneg_left hb h₀.le
  obtain ⟨j,hle,hgt⟩ := hn (ψ i) _ hmi hw'
  exact hgt.not_ge (hJi j hle)

theorem band (hg : Shape g) (hk : SmoothOdd k) (hu : Converges U k)
    (ho : ∀ᶠ i in atTop, SmoothOdd (U i)) (hs : Tendsto a atTop (𝓝 0))
    (hpos : ∀ᶠ i in atTop, 0 < a i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, Band (g + a i • k) (a i * ε) (g + a i • U i) := by
  have hc : Converges (fun _ => k) k := fun _ _ _ _ _ hp =>
    JetTendsto.fixed hp hk.1.contDiffAt (Eventually.of_forall fun _ => hk.1.contDiffAt)
  filter_upwards [ho,covers hg hc hu hs hpos he,covers hg hu hc hs hpos he] with i hi hi' hi''
  exact ⟨odd_add ⟨hg.smooth,hg.odd⟩ hi _,hi',hi''⟩

end Submission.Obl.Clifford__prescribedLocalStep.Differences

end
end

section
open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport Submission.Lib.CliffordJets
open Submission.Lib.CliffordAngular Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary (gx_smooth)
open Submission.Lib.CliffordPolynomial (embed lift)
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Differences

variable {g k f : Scalar} {z : Base} {t : ℝ}

def polar (z : Base) : Base := (z.1 + z.2^2,z.2)

def state (z : Base) (t : ℝ) (g : Scalar) : ℝ × Samples :=
  (t,-g z,record 0 (jet (angular g) (polar z)) (polar z).1 z.2)

def tangent (z : Base) (b : ℝ) (k : Scalar) : ℝ × Samples :=
  (b,-k z,record 0 (jet (angular k) (polar z)) 0 0)

def op (c : ℝ) (p : ℝ × Samples) := -eval p.2 2 - p.1 * c * (√(eval p.2 0))^3

theorem squared (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (t : ℝ) :
    Q (profile g) (chart g z) = eval (state z t g).2 0 := by
  let x := (chart g z).1
  have hr : Mode.radius x = z.1 + z.2^2 := by
    change dot x x = _
    rw [dot_q,(chart_q hz).1]
    rfl
  have he : embed x = chart g z := Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hr)
  have ht : x 4 = z.2 := rfl
  have hL : BlockGraph.bX x = -g z := (chart_q hz).2
  have hf := (fields (angular_smooth hg) x).1
  have hw : coordinates x = polar z := Prod.ext hr ht
  rw [he,hw,hr,ht,hL] at hf
  let U := lift (surface (angular g))
  have hn : ContDiffAt ℝ ∞ U (chart g z) := by
    rw [← he]
    exact (lift_near (smooth (angular_smooth hg)) x).self_of_nhds
  have hgrad : gx (profile g) (chart g z) = -gx U (chart g z) := by
    apply at_closed_face (u := fun p => -gx U p) (gx_smooth (profile_smooth (chart_ne hz) hg)).continuousAt
      ((gx_smooth hn).continuousAt.neg) (chart_nonneg hz)
    intro y hy
    have h : profile g =ᶠ[𝓝 y] -U := by
      filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hy)] with p hp
      exact profile_eq _ hp.le (point_ne hp)
    funext i
    delta gx
    rw [h.fderiv_eq,fderiv_neg]
    rfl
  delta Q
  rw [hgrad]
  have hd (w : X) : dot (-w) (-w) = dot w w := by simp [dot_def]
  rw [hd]
  exact hf

theorem defect_eq (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) (f : Scalar) (t : ℝ) :
    defect f t g z = op (f z) (state z t g) := by
  delta defect
  rw [squared hg hz t]
  rfl

theorem op_smooth (hg : Shape g) (hz : z ∈ domain g) (c t : ℝ) :
    ContDiffAt ℝ 1 (op c) (state z t g) := by
  have hq : eval (state z t g).2 0 ≠ 0 := by
    rw [← squared hg.smooth hz t]
    exact (regular hg _ (chart_nonneg hz) (chart_ne hz) (chart_zero hz)).ne'
  have h (i : Fin 3) : ContDiffAt ℝ 1 (fun p : ℝ × Samples => eval p.2 i) (state z t g) :=
    (contDiff_pi.mp (eval_smooth.comp contDiff_snd) i).contDiffAt
  exact (h 2).neg.sub ((contDiffAt_fst.mul contDiffAt_const).mul (((h 0).sqrt hq).pow 3))

theorem partial_add {u v : Scalar} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (s : ℝ) :
    dr (u + s • v) = dr u + s • dr v ∧ dt (u + s • v) = dt u + s • dt v := by
  constructor <;> funext x <;> delta dr dt <;>
    rw [fderiv_add (hu.differentiable (by simp) _) ((hv.differentiable (by simp) _).const_smul _),
      fderiv_const_smul (hv.differentiable (by simp) _)] <;> rfl

theorem state_add (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (t s b : ℝ) (z : Base) :
    state z (t + s*b) (g + s • k) = state z t g + s • tangent z b k := by
  have h : angular (g + s • k) = angular g + s • angular k := by
    funext y
    delta angular
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₁ := angular_smooth hg
  have h₂ := angular_smooth hk
  obtain ⟨h₃,h₄⟩ := partial_add h₁ h₂ s
  obtain ⟨h₅,h₆⟩ := partial_add (dr_smooth h₁) (dr_smooth h₂) s
  obtain ⟨h₇,h₈⟩ := partial_add (dt_smooth h₁) (dt_smooth h₂) s
  delta state tangent record jet
  rw [h,h₃,h₄,h₅,h₆,h₇,h₈]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp; ring
  · funext i
    fin_cases i <;> simp
    ring

variable {ι : Type*} {l : Filter ι} {u : ι → Scalar} {s b : ι → ℝ} {d : ℝ}

theorem tangent_limit (hu : JetTendsto 2 l u k (fun _ => z) z) (hb : Tendsto b l (𝓝 d)) :
    Tendsto (fun i => tangent z (b i) (u i)) l (𝓝 (tangent z d k)) := by
  let ψ := fun y : Base => (y.1 - y.2^2,y.2)
  have he : ψ (polar z) = z := Prod.ext (add_sub_cancel_right _ _) rfl
  have hψ : ContDiff ℝ ∞ ψ := by dsimp [ψ]; fun_prop
  have h₁ : JetTendsto 2 l (fun _ => ψ) ψ (fun _ => polar z) (polar z) :=
    JetTendsto.fixed tendsto_const_nhds hψ.contDiffAt (Eventually.of_forall fun _ => hψ.contDiffAt)
  have h₂ : JetTendsto 2 l u k (fun _ => ψ (polar z)) (ψ (polar z)) := by rw [he]; exact hu
  have h₃ : JetTendsto 2 l (fun i => angular (u i)) (angular k) (fun _ => polar z) (polar z) :=
    (h₂.comp h₁).postcomp (v := fun a => -a) (by fun_prop)
  have hr := h₃.direction (1,0)
  have ht := h₃.direction (0,1)
  apply hb.prodMk_nhds
  apply hu.value.neg.prodMk_nhds
  refine tendsto_pi_nhds.mpr ?_
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact h₃.value
  · exact hr.value
  · exact ht.value
  · exact (hr.direction (1,0)).value
  · exact ((hr.direction (0,1)).value.add (ht.direction (1,0)).value)
  · exact (ht.direction (0,1)).value

theorem deriv_eq (hg : Shape g) (hk : ContDiff ℝ ∞ k) (hz : z ∈ core g) (t d : ℝ) (f : Scalar) :
    deriv (fun τ : ℝ => defect f (t + τ*d) (g + τ • k) z) 0 =
      fderiv ℝ (op (f z)) (state z t g) (tangent z d k) := by
  let F := fun τ : ℝ => state z t g + τ • tangent z d k
  have hf : HasDerivAt F (tangent z d k) 0 := by
    simpa [F] using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent z d k)).const_add (state z t g))
  have h₀ : F 0 = state z t g := by simp [F]
  have he : HasFDerivAt (op (f z)) (fderiv ℝ (op (f z)) (state z t g)) (F 0) := by
    rw [h₀]
    exact ((op_smooth hg (core_domain hz) _ _).differentiableAt one_ne_zero).hasFDerivAt
  apply HasDerivAt.deriv
  apply (he.comp_hasDerivAt 0 hf).congr_of_eventuallyEq
  filter_upwards [perturbed_domain k hz] with τ hτ
  rw [defect_eq (g := g + τ • k) (hg.smooth.add (hk.const_smul τ)) hτ,state_add hg.smooth hk]
  rfl

theorem scaled_defect (hg : Shape g) (hk : ContDiff ℝ ∞ k) (hz : z ∈ core g)
    (hs : Tendsto s l (𝓝 0)) (hne : ∀ᶠ i in l, s i ≠ 0) (hb : Tendsto b l (𝓝 d))
    (hsm : ∀ᶠ i in l, ContDiff ℝ ∞ (u i)) (hu : JetTendsto 2 l u k (fun _ => z) z)
    (f : Scalar) (t : ℝ) :
    Tendsto (fun i => (s i)⁻¹ * (defect f (t + s i*b i) (g + s i • u i) z - defect f t g z))
      l (𝓝 (deriv (fun τ : ℝ => defect f (t + τ*d) (g + τ • k) z) 0)) := by
  rw [deriv_eq hg hk hz]
  have h := tendsto_const_nhds (x := g z) (f := l) |>.add (hs.mul hu.value)
  rw [zero_mul,add_zero] at h
  apply (quotient (op_smooth hg (core_domain hz) (f z) t) tendsto_const_nhds
    (tangent_limit hu hb) hs hne).congr'
  filter_upwards [h.abs.eventually_lt_const hz.1,hsm] with i hi hmi
  have hd : z ∈ domain (g + s i • u i) := ⟨hi.le,hz.2.le⟩
  rw [defect_eq (g := g + s i • u i) (hg.smooth.add (hmi.const_smul (s i))) hd,defect_eq hg.smooth (core_domain hz),
    state_add hg.smooth hmi]
  rfl

theorem linearized [l.NeBot] (hg : Shape g) (he : Prescribed f t g)
    (hk : ContDiff ℝ ∞ k) (hs : Tendsto s l (𝓝 0)) (hne : ∀ᶠ i in l, s i ≠ 0)
    (hb : Tendsto b l (𝓝 d)) (hsm : ∀ᶠ i in l, ContDiff ℝ ∞ (u i))
    (hu : ∀ z ∈ core g, JetTendsto 2 l u k (fun _ => z) z)
    (hp : ∀ᶠ i in l, Prescribed f (t + s i*b i) (g + s i • u i)) :
    Linearized f t g k d := by
  intro z hz
  apply tendsto_nhds_unique (scaled_defect hg hk hz hs hne hb hsm (hu z hz) f t)
  have h := tendsto_const_nhds (x := g z) (f := l) |>.add (hs.mul (hu z hz).value)
  rw [zero_mul,add_zero] at h
  apply tendsto_const_nhds.congr'
  filter_upwards [h.abs.eventually_lt_const hz.1,hp] with i hi hpi
  rw [hpi z ⟨hi.le,hz.2.le⟩,he _ (core_domain hz),sub_self,mul_zero]

end Submission.Obl.Clifford__prescribedLocalStep.Differences

end
end

section
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport Submission.Lib.CliffordJets
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Differences

variable {f g k : Scalar} {t : ℝ} {U : ℕ → Scalar} {s : ℕ → ℝ}

def Step (f : Scalar) (t : ℝ) (g : Scalar) : Prop :=
  ∃ k : Scalar, SmoothOdd k ∧ Linearized f t g k 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ s ∈ Ioo 0 (min ε t), ∃ h : Scalar, Band (g + (-s) • k) (s*ε) h ∧ Prescribed f (t-s) h

theorem of_converges (hg : Shape g) (ht : 0 < t) (he : Prescribed f t g)
    (hs : Tendsto s atTop (𝓝 0)) (hpos : ∀ᶠ i in atTop, 0 < s i)
    (hu : ∀ᶠ i in atTop, SmoothOdd (U i)) (hk : SmoothOdd k) (hc : Converges U k)
    (hp : ∀ᶠ i in atTop, Prescribed f (t-s i) (g + (-s i) • U i)) : Step f t g := by
  refine ⟨k,hk,?_,?_⟩
  · apply linearized (s := fun i => -s i) (u := U) hg he hk.1 (by simpa using hs.neg)
      (hpos.mono fun _ h => neg_ne_zero.mpr h.ne') tendsto_const_nhds (hu.mono fun _ h => h.1)
    · exact fun z hz => (hc id tendsto_id z (norm_le (core_domain hz)) _
        tendsto_const_nhds).mono (by decide)
    · simpa only [mul_one,← sub_eq_add_neg] using hp
  intro ε hε
  have hneg (u : Scalar) (h : SmoothOdd u) : SmoothOdd (-u) :=
    ⟨h.1.neg,fun z => congrArg Neg.neg (h.2 z)⟩
  have hc' : Converges (fun i => -U i) (-k) := fun φ hφ z hz p hp =>
    (hc φ hφ z hz p hp).postcomp (v := Neg.neg) (by fun_prop)
  have hm := band hg (hneg _ hk) hc' (hu.mono fun _ h => hneg _ h) hs hpos hε
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ :=
    (hpos.and ((hs.eventually_lt_const (lt_min hε ht)).and (hp.and hm))).exists
  refine ⟨s i,⟨h₁,h₂⟩,_,?_,h₃⟩
  simpa only [neg_smul,smul_neg] using h₄

theorem unforced (hg : Shape g) (ht : 0 < t) (he : Prescribed f t g)
    (h : ∀ z ∈ domain g, f z = 0) : Step f t g := by
  have h₀ : SmoothOdd 0 := ⟨contDiff_const, by simp⟩
  have hp (r : ℝ) : Prescribed f r g := by
    intro z hz
    have hh : defect f t g z = 0 := he z hz
    delta Submission.Lib.CliffordGraph.defect at hh
    delta Submission.Lib.CliffordGraph.defect
    rw [h z hz,mul_zero,zero_mul,sub_zero] at hh ⊢
    exact hh
  refine ⟨0,h₀,fun z hz => ?_,fun ε hε => ?_⟩
  · simp only [smul_zero,add_zero,hp _ _ (core_domain hz),deriv_const]
  · obtain ⟨s,h₁,h₂⟩ := exists_between (lt_min hε ht)
    have hn := (mul_pos h₁ hε).le
    have hc : Covers g g (s*ε) := fun z hz =>
      ⟨z,hz,by simpa using hn,fun _ _ => by simpa using hn⟩
    exact ⟨s,⟨h₁,h₂⟩,g,by simpa only [smul_zero,add_zero] using
      (show Band g (s*ε) g from ⟨⟨hg.smooth,hg.odd⟩,hc,hc⟩),hp _⟩

end Submission.Obl.Clifford__prescribedLocalStep.Differences

end
end
