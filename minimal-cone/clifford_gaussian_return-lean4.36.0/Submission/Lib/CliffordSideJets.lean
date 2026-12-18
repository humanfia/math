-- Adapted from: here:o096
import Submission.Lib.CliffordStripContact
import Submission.Lib.CliffordJacobi.Contact
import Submission.Lib.CliffordStripMass

/-! # Diagonal derivatives on the triangle
The two directions (1,s) and (1,-s) with s = ±1 suffice to test the
operator norm in every order. At a pure transverse maximum, the highest
order mixed derivative vanishes and the pure transverse derivative
vanishes after multiplication by the distance to the near face.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordJacobi (dir commute)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripMass (Peak)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordSideJets

abbrev Point := ℝ × ℝ
abbrev Fn := Point → ℝ

def diag (s : ℝ) : Point := (1,s)
def mixed (s : ℝ) (a b : ℕ) (u : Fn) : Fn :=
  (dir (diag s))^[a] ((dir (diag (-s)))^[b] u)

variable {s : ℝ} {u : Fn} {p : Point} {n a b : ℕ}

theorem diag_norm (hs : s = 1 ∨ s = -1) : ‖diag s‖ = 1 := by
  rcases hs with rfl|rfl <;> simp [diag,Prod.norm_def]

theorem opp (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl|rfl <;> simp

theorem norm_diag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : s = 1 ∨ s = -1) (L : Point →L[ℝ] E) :
    ‖L‖ ≤ max ‖L (diag s)‖ ‖L (diag (-s))‖ := by
  rw [Submission.Lib.CliffordStripContact.norm_diag]
  rcases hs with rfl|rfl
  · exact le_rfl
  · rw [max_comm,neg_neg]
    exact le_rfl

theorem smooth_dir (hu : ContDiff ℝ ∞ u) (v : Point) : ContDiff ℝ ∞ (dir v u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_iter (hu : ContDiff ℝ ∞ u) (v : Point) (n : ℕ) :
    ContDiff ℝ ∞ ((dir v)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact smooth_dir ih v

theorem smooth (hu : ContDiff ℝ ∞ u) (s : ℝ) (a b : ℕ) :
    ContDiff ℝ ∞ (mixed s a b u) := smooth_iter (smooth_iter hu _ _) _ _

theorem commute_iter (hu : ContDiff ℝ ∞ u) (v w : Point) (n : ℕ) :
    dir w ((dir v)^[n] u) = (dir v)^[n] (dir w u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (f := dir v) (x := dir w u),
      ← ih]
    exact funext fun _ => commute (smooth_iter hu v n).contDiffAt _ _

theorem tangent (s : ℝ) (a b : ℕ) (u : Fn) :
    dir (diag s) (mixed s a b u) = mixed s (a+1) b u := by
  rw [mixed,mixed,Function.iterate_succ_apply']

theorem transverse (hu : ContDiff ℝ ∞ u) (s : ℝ) (a b : ℕ) :
    dir (diag (-s)) (mixed s a b u) = mixed s a (b+1) u := by
  rw [mixed,mixed,commute_iter (smooth_iter hu _ _),Function.iterate_succ_apply']

theorem mixed_tangent (hu : ContDiff ℝ ∞ u) (s : ℝ) (a b : ℕ) :
    mixed s a b (dir (diag s) u) = mixed s (a+1) b u := by
  rw [mixed,mixed,← commute_iter hu,Function.iterate_succ_apply]

theorem mixed_transverse (s : ℝ) (a b : ℕ) (u : Fn) :
    mixed s a b (dir (diag (-s)) u) = mixed s a (b+1) u := by
  rw [mixed,mixed,Function.iterate_succ_apply]

theorem norm_step (hu : ContDiff ℝ ∞ u) (hs : s = 1 ∨ s = -1) (n : ℕ) (p : Point) :
    ‖iteratedFDeriv ℝ (n+1) u p‖ ≤ max ‖iteratedFDeriv ℝ n (dir (diag s) u) p‖
      ‖iteratedFDeriv ℝ n (dir (diag (-s)) u) p‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  refine (norm_diag hs _).trans ?_
  rw [← iteratedFDeriv_clm_apply_const_apply hd (by simp),
    ← iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  exact max_le (((iteratedFDeriv ℝ n (dir (diag s) u) p).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    (((iteratedFDeriv ℝ n (dir (diag (-s)) u) p).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

theorem dir_le (hu : ContDiff ℝ ∞ u) (hs : s = 1 ∨ s = -1) (n : ℕ) (p : Point) :
    ‖iteratedFDeriv ℝ n (dir (diag s) u) p‖ ≤ ‖iteratedFDeriv ℝ (n+1) u p‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m
  delta dir
  rw [iteratedFDeriv_clm_apply_const_apply hd (by simp)]
  refine ((iteratedFDeriv ℝ n (fderiv ℝ u) p m).le_opNorm _).trans ?_
  rw [diag_norm hs,mul_one]
  exact (iteratedFDeriv ℝ n (fderiv ℝ u) p).le_opNorm m

theorem mixed_le (hu : ContDiff ℝ ∞ u) (hs : s = 1 ∨ s = -1) (a b : ℕ) (p : Point) :
    |mixed s a b u p| ≤ ‖iteratedFDeriv ℝ (a+b) u p‖ := by
  induction a generalizing u with
  | succ a ih =>
    rw [← mixed_tangent hu,Nat.succ_add]
    exact (ih (smooth_dir hu _)).trans (dir_le hu hs _ _)
  | zero =>
    induction b generalizing u with
    | zero => rw [norm_iteratedFDeriv_zero]; exact le_rfl
    | succ b ih =>
      rw [← mixed_transverse,Nat.zero_add]
      have h := ih (smooth_dir hu (diag (-s)))
      rw [Nat.zero_add] at h
      exact h.trans (dir_le hu (opp hs) _ _)

theorem attain (hu : ContDiff ℝ ∞ u) (hs : s = 1 ∨ s = -1) (n : ℕ) (p : Point) :
    ∃ a b : ℕ, a+b = n ∧ |mixed s a b u p| = ‖iteratedFDeriv ℝ n u p‖ := by
  induction n generalizing u with
  | zero => exact ⟨0,0,rfl,by rw [norm_iteratedFDeriv_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨a,b,he,ha⟩ := ih (smooth_dir hu (diag s))
    obtain ⟨c,d,hf,hb⟩ := ih (smooth_dir hu (diag (-s)))
    rw [mixed_tangent hu] at ha
    rw [mixed_transverse] at hb
    have hw := norm_step hu hs n p
    rw [← ha,← hb] at hw
    rcases le_max_iff.mp hw with h|h
    · exact ⟨a+1,b,by omega,le_antisymm ((mixed_le hu hs _ _ p).trans_eq
        (by rw [show a+1+b=n+1 by omega])) h⟩
    · exact ⟨c,d+1,by omega,le_antisymm ((mixed_le hu hs _ _ p).trans_eq
        (by rw [show c+(d+1)=n+1 by omega])) h⟩

variable {v : Point} {K h B : ℝ}

theorem ray_deriv (hu : ContDiff ℝ ∞ u) (p v : Point) (t : ℝ) :
    HasDerivAt (fun a : ℝ => u (p + a • v)) (dir v u (p + t • v)) t := by
  have hd : HasDerivAt (fun a : ℝ => p + a • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
  exact ((hu.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hd

/-- A sharp centered probe along one direction, with just endpoint data
and a bound on the second derivative along the probe. -/
theorem probe (hu : ContDiff ℝ ∞ u) (hh : 0 ≤ h)
    (hp : |u (p + h • v)| ≤ B) (hm : |u (p + (-h) • v)| ≤ B)
    (hb : ∀ t ∈ Icc (-h) h, |dir v (dir v u) (p + t • v)| ≤ K) :
    h * |dir v u p| ≤ B + K * h^2/2 := by
  let g (t : ℝ) := u (p + t • v)
  let a (t : ℝ) := dir v u (p + t • v)
  let G (t : ℝ) := g t - g (-t) - t * (2 * a 0)
  have d (t : ℝ) : HasDerivAt G (a t + a (-t) - 2 * a 0) t := by
    have d₁ : HasDerivAt g (a t) t := ray_deriv hu p v t
    have d₂ : HasDerivAt (fun x : ℝ => g (-x)) (-a (-t)) t := by
      have h₁ : HasDerivAt g (a (-t)) (-t) := ray_deriv hu p v _
      simpa only [mul_neg,mul_one] using! h₁.comp t (hasDerivAt_id' t).neg
    simpa only [sub_neg_eq_add,one_mul] using!
      (d₁.sub d₂).sub ((hasDerivAt_id' t).mul_const (2*a 0))
  have de (t : ℝ) : HasDerivAt (fun x => K * x^2) (2 * K * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul K using 1
    norm_num
    ring
  have hmvt (t : ℝ) (ht : t ∈ Icc (-h) h) : ‖a t - a 0‖ ≤ K * |t| := by
    have H := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := a) (f' := fun z => dir v (dir v u) (p + z • v))
      (fun z _ => (ray_deriv (smooth_dir hu v) p v z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz) (by exact ⟨by linarith,hh⟩ : (0:ℝ) ∈ _)
      ht
    simpa only [sub_zero,Real.norm_eq_abs] using H
  have hf : ‖G h‖ ≤ K * h^2 := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (a := 0) (b := h) (f := G) (f' := fun t => a t + a (-t) - 2 * a 0)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) (by simp [G]) de _ (right_mem_Icc.mpr hh)
    intro t ht
    have h₁ := hmvt t ⟨by linarith [ht.1],ht.2.le⟩
    have h₂ := hmvt (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [abs_of_nonneg ht.1] at h₁
    rw [abs_neg,abs_of_nonneg ht.1] at h₂
    rw [show a t + a (-t) - 2 * a 0 = (a t - a 0)+(a (-t)-a 0) by ring]
    exact (norm_add_le ..).trans (by linarith)
  change |g h| ≤ B at hp
  change |g (-h)| ≤ B at hm
  have h₀ : a 0 = dir v u p := by simp [a]
  dsimp only [G] at hf
  rw [Real.norm_eq_abs,h₀,abs_le] at hf
  have e := abs_le.mp hp
  have f := abs_le.mp hm
  rw [← abs_of_nonneg hh,← abs_mul,abs_le,abs_of_nonneg hh]
  constructor <;> linarith

theorem zero_dir (hu : ContDiff ℝ ∞ u)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, |u (p + t • v)| ≤ |u p|) : dir v u p = 0 := by
  have he : IsLocalExtr (fun t : ℝ => u (p + t • v)) 0 := by
    rcases le_total 0 (u p) with h|h
    · right
      filter_upwards [hm] with t ht
      simpa only [zero_smul,add_zero,abs_of_nonneg h] using (abs_le.mp ht).2
    · left
      filter_upwards [hm] with t ht
      simpa only [zero_smul,add_zero,abs_of_nonpos h,neg_neg] using (abs_le.mp ht).1
  simpa only [zero_smul,add_zero] using he.hasDerivAt_eq_zero (ray_deriv hu p v 0)

theorem ray_mem (hs : s = 1 ∨ s = -1) (hp : p ∈ domain)
    (hq : 0 < p.1 + s*p.2) (hr : p.1 < 1) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • diag s ∈ domain := by
  have hh : |p.2| ≤ p.1 := hp.1
  have hm := abs_le.mp hh
  filter_upwards [Icc_mem_nhds (a := -(p.1+s*p.2)/2) (b := 1-p.1)
    (by linarith : -(p.1+s*p.2)/2 < (0:ℝ)) (by linarith)] with t ht
  obtain ⟨h₁,h₂⟩ := ht
  simp only [domain,mem_ofPred_eq,diag,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one,abs_le]
  rcases hs with rfl|rfl <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

/-- If the pure transverse jet saturates then at the same point the
two order n+1 terms with at most one tangential derivative can be dropped
from the principal part of the differentiated equation. -/
theorem contact (hu : ContDiff ℝ ∞ u) (hs : s = 1 ∨ s = -1) (hp : p ∈ domain)
    (hq : 0 < p.1 + s*p.2) (hr : p.1 < 1)
    (hb : ∀ y ∈ domain, ‖iteratedFDeriv ℝ n u y‖ ≤ B)
    (he : |mixed s 0 n u p| = B) :
    mixed s 1 n u p = 0 ∧ (p.1 - s*p.2) * mixed s 0 (n+1) u p = 0 := by
  have hdiag (v : Point) (hv : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ domain) :
      dir v (mixed s 0 n u) p = 0 := by
    apply zero_dir (smooth hu _ _ _)
    filter_upwards [hv] with t ht
    rw [he]
    have hl := mixed_le hu hs 0 n (p+t • v)
    rw [Nat.zero_add] at hl
    exact hl.trans (hb _ ht)
  constructor
  · rw [← tangent]
    exact hdiag _ (ray_mem hs hp hq hr)
  have hh := abs_le.mp hp.1
  have h0 : 0 ≤ p.1 - s*p.2 := by rcases hs with rfl|rfl <;> linarith
  rcases h0.eq_or_lt with h|h
  · exact mul_eq_zero_of_left h.symm _
  rw [← transverse hu]
  exact mul_eq_zero_of_right _ (hdiag _ (ray_mem (opp hs) hp (by linarith) hr))

open MeasureTheory
open Submission.Lib.CliffordStripMass
open Submission.Lib.CliffordWindow (strip)

variable {r q w S : ℝ}

/-- A strip rectangle touching the edge. Its volume is w²/r and every
point it samples has physical distance at most w from (r,q). -/
theorem sample_edge (hu : Continuous u) (hw : 0 < w) (hq : w ≤ q)
    (hp : q ≤ r) (hr : r + w ≤ 17/18) (hS : 0 ≤ S)
    (hm : mass u < w^2 / r * (1/27 * ((q-w)*S)^2)) :
    ∃ y ∈ domain, ‖y - (r,q)‖ ≤ w ∧ |u y| ≤ S := by
  let D : Set Point := Ioo r (r+w) ×ˢ Ioo ((q-w)/r) (q/r)
  have hr0 : 0 < r := hw.trans_le (hq.trans hp)
  have hc : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hv : volume.real D = w^2 / r := by
    have e : volume.real D = volume.real (Ioo r (r+w)) *
        volume.real (Ioo ((q-w)/r) (q/r)) := by
      change (Measure.prod (volume : Measure ℝ) volume D).toReal = _
      rw [show D = _ from (rfl : D = Ioo r (r+w) ×ˢ Ioo ((q-w)/r) (q/r)),
        Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [e,Real.volume_real_Ioo,Real.volume_real_Ioo,add_sub_cancel_left,← sub_div,
      sub_sub_cancel,max_eq_left hw.le,max_eq_left (div_pos hw hr0).le]
    ring
  have point (x : Point) (hx : x ∈ D) :
      x ∈ strip ∧ x.1 ≤ 17/18 ∧ q-w ≤ x.1*x.2 ∧
      (x.1,x.1*x.2) ∈ domain ∧ ‖(x.1,x.1*x.2)-(r,q)‖ ≤ w := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
    have h₀ := hr0.trans h₁
    have h₅ := (div_nonneg (sub_nonneg.mpr hq) hr0.le).trans_lt h₃
    have h₆ := h₄.trans_le ((div_le_one hr0).mpr hp)
    have hl : q-w ≤ x.1*x.2 := ((div_lt_iff₀ hr0).mp h₃).le.trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h₁.le h₅.le)
    have hh : x.1*x.2 ≤ q+w := by
      have h := mul_le_of_le_one_right (sub_nonneg.mpr h₁.le) h₆.le
      linarith [(lt_div_iff₀ hr0).mp h₄]
    refine ⟨⟨⟨h₀,by linarith⟩,⟨by linarith,h₆⟩⟩,by linarith,hl,⟨?_,by dsimp; linarith⟩,?_⟩
    · exact (abs_of_pos (mul_pos h₀ h₅)).trans_le (mul_le_of_le_one_right h₀.le h₆.le)
    · simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le]
      constructor <;> constructor <;> linarith
  have hsub : D ⊆ strip := fun x hx => (point x hx).1
  have hint := integrable hu
  have hfin : volume D ≠ ⊤ :=
    ((measure_mono (show D ⊆ Icc r (r+w) ×ˢ Icc ((q-w)/r) (q/r) from
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  by_contra! h
  have hlow (x : Point) (hx : x ∈ D) : 1/27 * ((q-w)*S)^2 ≤ density u x := by
    obtain ⟨hz,hb,hl,hy,hd⟩ := point x hx
    have h₁ := weight_lower hz.1.1.le hb
    refine mul_le_mul h₁ (sq_le_sq.mpr ?_) (sq_nonneg _) (by linarith)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq) hS),abs_mul]
    exact mul_le_mul (hl.trans (le_abs_self _)) (h _ hy hd).le hS (abs_nonneg _)
  have hleft := setIntegral_mono_on (integrableOn_const hfin) (hint.mono_set hsub) hc hlow
  have hright := setIntegral_mono_set hint
    ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono
      (fun _ hx => density_nonneg _ hx)) (Eventually.of_forall hsub)
  rw [mass_eq,← hv] at hm
  rw [setIntegral_const,smul_eq_mul] at hleft
  exact hm.not_ge (hleft.trans hright)

theorem value_edge_pos (hc : Convex ℝ domain) (hu : Amplitude u)
    (hm : mass u ≤ 1/10^30) (hb : Slow u)
    (hr : 0.03 ≤ r) (hr' : r ≤ 0.94) (hq : 0.71*r ≤ q) (hp : q ≤ r) :
    |u (r,q)| ≤ 3e-10 := by
  have hr0 : 0 < r := by linarith
  have h : mass u < 0.0003^2 / r * (1/27 * ((q-0.0003)*1.5e-10)^2) := by
    have he : (0.7*r)^2 ≤ (q-0.0003)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    apply hm.trans_lt
    rw [div_mul_eq_mul_div,lt_div_iff₀ hr0,mul_pow (q-0.0003)]
    nlinarith only [he,mul_le_mul_of_nonneg_left hr hr0.le,hr0]
  obtain ⟨y,hy,hd,hs⟩ := sample_edge hu.1.continuous (by norm_num)
    (by linarith) hp (by linarith) (by norm_num) h
  have hB (x) (hx : x ∈ domain) : ‖fderiv ℝ u x‖ ≤ 5e-7 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hb 1 (by decide) _ hx).trans (by norm_num [allowance])
  have he := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hu.1.differentiable (by simp) x) hB
    (show (r,q) ∈ domain from ⟨(abs_of_nonneg (by linarith : 0 ≤ q)).trans_le hp,
      by change r ≤ 1; linarith⟩) hy
  rw [← Real.norm_eq_abs] at hs ⊢
  exact (norm_le_norm_add_norm_sub (u y) (u (r,q))).trans (by linarith)

theorem value_edge (hc : Convex ℝ domain) (hu : Amplitude u)
    (hm : mass u ≤ 1/10^30) (hb : Slow u)
    (hp : p ∈ domain) (hr : 0.03 ≤ p.1) (hr' : p.1 ≤ 0.94)
    (hq : 0.71*p.1 ≤ |p.2|) : |u p| ≤ 3e-10 := by
  have h := value_edge_pos hc hu hm hb hr hr' hq hp.1
  rcases le_total 0 p.2 with h'|h'
  · rwa [abs_of_nonneg h'] at h
  rwa [abs_of_nonpos h',hu.2] at h

/-- An order one tangent probe stays off the axis, as do all
shorter probes. Both endpoints may belong to the physical face. -/
theorem segment (hp : p ∈ domain) (hr : 1/32 < p.1) (hr' : p.1 ≤ 7/8)
    (hq : 3*p.1 < 4*|p.2|) (hs : s = 1 ∨ s = -1) (he : s*p.2 = |p.2|)
    {t : ℝ} (ht : |t| ≤ 0.0012) :
    let y := p + t • diag s
    y ∈ domain ∧ 0.03 ≤ y.1 ∧ y.1 ≤ 0.94 ∧ 0.71*y.1 ≤ |y.2| := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hd : |p.2| ≤ p.1 := hp.1
  simp only [domain,mem_ofPred_eq,diag,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one]
  rcases hs with rfl|rfl
  · rw [abs_of_pos (by linarith : 0 < p.2+t*1)]
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith
  · rw [abs_of_neg (by linarith : p.2+t*(-1) < 0)]
    refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith

def step (j : ℕ) : ℝ := if j = 1 then 0.0012 else 0.0002
def threshold (j : ℕ) : ℝ := if j = 1 then 0.0004 else 4900 * (allowance j / 2)

def Tangential (s : ℝ) (u : Fn) (j : ℕ) (p : Point) : Prop :=
  ∃ a b : ℕ, a+1+b = j ∧ |mixed s (a+1) b u p| = allowance j / 2 ∧
    ∃ t : ℝ, |t| ≤ step j ∧ threshold j < |mixed s (a+2) b u (p + t • diag s)|

def Normal (s : ℝ) (u : Fn) (j : ℕ) (p : Point) : Prop :=
  |mixed s 0 j u p| = allowance j / 2 ∧
  mixed s 1 j u p = 0 ∧ (p.1 - s*p.2) * mixed s 0 (j+1) u p = 0

/-- At a peak in the side patch either a jet with two or more
tangent derivatives is large on the short probe, or the two normal
contact identities hold at the point itself. -/
theorem side_test (hc : Convex ℝ domain) (hu : Amplitude u)
    (hm : mass u ≤ 1/10^30) (hb : Slow u) (hn : n ∈ Icc 1 3)
    (hp : p ∈ domain) (hr : 1/32 < p.1) (hr' : p.1 ≤ 7/8)
    (hq : 3*p.1 < 4*|p.2|) (hs : s = 1 ∨ s = -1) (he : s*p.2 = |p.2|)
    (hk : Peak u n p) :
    Tangential s u n p ∨ Normal s u n p := by
  obtain ⟨a,b,ha,hx⟩ := attain hu.1 hs n p
  rw [hk.1] at hx
  have hn' := hn.2
  cases a with
  | zero =>
    rw [zero_add] at ha
    subst b
    exact Or.inr ⟨hx,contact hu.1 hs hp (by linarith) (by linarith) (hb n hn') hx⟩
  | succ a =>
    left
    refine ⟨a,b,ha,hx,?_⟩
    by_contra! h
    have ht : 0 < step n ∧ step n ≤ 0.0012 := by
      delta step
      split <;> norm_num
    let B := if n = 1 then (3e-10:ℝ) else allowance (a+b) / 2
    have small (t : ℝ) (h' : |t| ≤ step n) : |mixed s a b u (p+t • diag s)| ≤ B := by
      obtain ⟨hy,hy₁,hy₂,hy₃⟩ := segment hp hr hr' hq hs he (h'.trans ht.2)
      dsimp only [B]
      split
      · rw [show a = 0 by omega,show b = 0 by omega]
        exact value_edge hc hu hm hb hy hy₁ hy₂ hy₃
      · exact (mixed_le hu.1 hs a b _).trans (hb (a+b) (by omega) _ hy)
    have htest := probe (smooth hu.1 s a b) ht.1.le
      (small (step n) (abs_of_pos ht.1).le) (small (-step n) (by rw [abs_neg,abs_of_pos ht.1]))
      (K := threshold n) (fun t ht' => by
        rw [tangent,tangent]
        exact h t (abs_le.mpr ht'))
    rw [tangent,hx] at htest
    have e : a+b = n-1 := by omega
    dsimp only [B] at htest
    rw [e] at htest
    obtain ⟨hl,hh⟩ := hn
    interval_cases n <;> norm_num [step,threshold,allowance] at htest

end Submission.Lib.CliffordSideJets
