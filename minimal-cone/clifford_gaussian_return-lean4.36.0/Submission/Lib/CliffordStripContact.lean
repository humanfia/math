-- Adapted from: here:o076
import Mathlib
import Submission.Lib.CliffordAngularCenter
import Submission.Lib.CliffordStripMass
import Submission.Lib.CliffordJacobi.Contact
import Submission.Lib.CliffordDrivenTriangle

/-! # Maximum principle and peak tests on the physical triangle

The drift and diffusion part of the driven equation is nonpositive at any
local maximum relative to the triangle. No boundary conditions are needed,
including at the vertices. This allows comparison tests for functions of
the derivative jets without requiring that the maximum be interior.
-/

section
/-! # First and second derivative tests on the closed triangle

The line test follows the argument of `CliffordStripMaximum.second`
for a box, using all three active constraints for triangle contact.
-/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (jet dr dt)
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordJacobi (dir dir_dir along second_test)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordStripContact

variable {p : Pair} {F : Shape} {u v : ℝ}

def Inward (p : Pair) (u v : ℝ) :=
  (p.1 = 1 → u ≤ 0) ∧ (p.2 = p.1 → 0 ≤ u-v) ∧ (p.2 = -p.1 → 0 ≤ u+v)

def Tangent (p : Pair) (u v : ℝ) :=
  (p.1 = 1 → u = 0) ∧ (p.2 = p.1 → u-v = 0) ∧ (p.2 = -p.1 → u+v = 0)

theorem halfspace {s : Set ℝ} (a b : ℝ) (ha : 0 ≤ a)
    (h : a = 0 → ∀ t ∈ s, 0 ≤ t*b) :
    ∀ᶠ t : ℝ in 𝓝[s] 0, 0 ≤ a+t*b := by
  rcases ha.eq_or_lt with he|he
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_nonneg ha (h he.symm t ht)
  have hc : Continuous (fun t : ℝ => a+t*b) := continuous_const.add
    (continuous_id.mul continuous_const)
  exact ((hc.continuousWithinAt (x := 0) (s := s)).eventually
    (lt_mem_nhds (by simpa using he))).mono fun _ hi => le_of_lt hi

theorem path_mem (hp : p ∈ domain) {s : Set ℝ} (h : ∀ t ∈ s, Inward p (t*u) (t*v)) :
    ∀ᶠ t : ℝ in 𝓝[s] 0, p + t • ((u,v) : Pair) ∈ domain := by
  have hr := hp.2
  obtain ⟨hl,hu⟩ := abs_le.mp hp.1
  have h₁ := halfspace (s := s) (1-p.1) (-u) (by linarith)
    (fun he t ht => by linarith [(h t ht).1 (by linarith)])
  have h₂ := halfspace (s := s) (p.1-p.2) (u-v) (by linarith)
    (fun he t ht => by linarith [(h t ht).2.1 (by linarith)])
  have h₃ := halfspace (s := s) (p.1+p.2) (u+v) (by linarith)
    (fun he t ht => by linarith [(h t ht).2.2 (by linarith)])
  filter_upwards [h₁,h₂,h₃] with t h₁ h₂ h₃
  change |p.2+t*v| ≤ p.1+t*u ∧ p.1+t*u ≤ 1
  rw [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem axes (u v : ℝ) : ((u,v) : Pair) = u • ((1,0) : Pair) + v • ((0,1) : Pair) := by
  ext <;> simp

theorem first (hp : p ∈ domain) (hf : ContDiffAt ℝ ∞ F p) (hm : IsLocalMaxOn F domain p)
    (hi : Inward p u v) : u * dr F p + v * dt F p ≤ 0 := by
  have h : ((u,v) : Pair) ∈ posTangentConeAt domain p := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    refine path_mem hp ?_
    intro t ht
    have ht' := le_of_lt (show 0 < t from ht)
    refine ⟨fun h => mul_nonpos_of_nonneg_of_nonpos ht' (hi.1 h),fun h => ?_,fun h => ?_⟩
    · rw [← mul_sub]; exact mul_nonneg ht' (hi.2.1 h)
    · rw [← mul_add]; exact mul_nonneg ht' (hi.2.2 h)
  have hd := hm.hasFDerivWithinAt_nonpos
    (hf.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt h
  rw [axes u v,map_add,map_smul,map_smul] at hd
  exact hd

theorem second (hp : p ∈ domain) (hf : ContDiffAt ℝ ∞ F p) (hm : IsLocalMaxOn F domain p)
    (hi : Tangent p u v) :
    u^2 * (jet F p).c + u*v * (jet F p).d + v^2 * (jet F p).e ≤ 0 := by
  let γ := fun t : ℝ => p + t • ((u,v) : Pair)
  have he : γ 0 = p := by simp [γ]
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ domain := by
    rw [← nhdsWithin_univ]
    apply path_mem hp
    intro t _
    refine ⟨fun h => by rw [hi.1 h,mul_zero],fun h => ?_,fun h => ?_⟩
    · rw [← mul_sub,hi.2.1 h,mul_zero]
    · rw [← mul_add,hi.2.2 h,mul_zero]
  have hg : ContDiffAt ℝ ∞ γ 0 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have ht : Tendsto γ (𝓝 0) (𝓝[domain] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨he ▸ hg.continuousAt.tendsto,hv⟩
  have hmax : IsLocalMax (F ∘ γ) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), F (γ t) ≤ F (γ 0)
    rw [he]
    exact ht.eventually hm
  have hd (t : ℝ) : HasDerivAt γ (u,v) t := by
    have h := ((hasDerivAt_id' t).smul_const ((u,v) : Pair)).const_add p
    rw [one_smul] at h
    exact h
  have hz : deriv γ = fun _ => (u,v) := funext fun t => (hd t).deriv
  have hc : ContDiffAt ℝ ∞ F (γ 0) := he.symm ▸ hf
  have hh := second_test (hc.comp 0 hg) hmax (along hc hg (hd 0))
  rw [hz,deriv_const',he,dir_dir hf,axes u v] at hh
  simp only [dir,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,map_zero,add_zero] at hh
  change u^2*dir (1,0) (dir (1,0) F) p +
    u*v*(dir (0,1) (dir (1,0) F) p + dir (1,0) (dir (0,1) F) p) +
    v^2*dir (0,1) (dir (0,1) F) p ≤ 0
  rw [dir_dir hf,dir_dir hf,dir_dir hf,dir_dir hf]
  linarith only [hh]

end Submission.Lib.CliffordStripContact
end
end

section
/-! # Transferring a maximum of a derivative of U to the same point of qU

Integrate along a short segment joining (r,sq) to (r,q), using a parameter
whose range does not depend on the point. The dilation by s is a contraction
on all multilinear forms. This gives an estimate with constant one at a
maximum of the derivative norm, including on the axis and the edges.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (dt dt_smooth Function2)
open Submission.Lib.CliffordAngularCenter (axis_dt)
open Submission.Lib.CliffordSupport.Quadratic (T)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripMass (Point Peak)
open Submission.Lib.CliffordStripDrive (Slow allowance)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordStripContact.Division

variable {U : Function2} {x : Point} {s : ℝ}

theorem directional {n : ℕ} (hu : ContDiff ℝ ∞ U) (v : Fin (n+1) → Point) (x : Point) :
    iteratedFDeriv ℝ (n+1) U x v =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ U y (v (Fin.last n))) x (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right,
    iteratedFDeriv_clm_apply_const_apply (hu.fderiv_right (m := ∞) (by simp)) (by simp)]

theorem integral_direction {n : ℕ} {u : Point × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Point) (s : ℝ) (v : Fin n → Point)
    (hs : ContDiff ℝ ∞ (fun y => ∫ t in s..1, u (y,t))) :
    Continuous (fun t => iteratedFDeriv ℝ n (fun y => u (y,t)) x v) ∧
    iteratedFDeriv ℝ n (fun y => ∫ t in s..1, u (y,t)) x v =
      ∫ t in s..1, iteratedFDeriv ℝ n (fun y => u (y,t)) x v := by
  induction n generalizing u with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact ⟨hu.continuous.comp (continuous_const.prodMk continuous_id),trivial⟩
  | succ n ih =>
    let g : Point × ℝ → Point →L[ℝ] ℝ :=
      fun p => fderiv ℝ (fun y => u (y,p.2)) p.1
    have hg : ContDiff ℝ ∞ g := by
      let B := (ContinuousLinearMap.compL ℝ Point (Point × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ Point ℝ)
      have h : g = B ∘ fderiv ℝ u := by
        ext p : 1
        exact ((hu.differentiable (by simp) p).hasFDerivAt.comp p.1
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv
      rw [h]
      exact B.contDiff.comp (hu.fderiv_right (by simp))
    let w := v (Fin.last n)
    let ψ := fun p => g p w
    have hp : ContDiff ℝ ∞ ψ := hg.clm_apply contDiff_const
    have hv (t : ℝ) : iteratedFDeriv ℝ (n+1) (fun y => u (y,t)) x v =
        iteratedFDeriv ℝ n (fun y => ψ (y,t)) x (Fin.init v) :=
      directional (hu.comp (contDiff_id.prodMk contDiff_const)) v x
    have he : fderiv ℝ (fun y => ∫ t in s..1, u (y,t)) =
        fun y => ∫ t in s..1, g (y,t) := by
      funext y
      exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (f := fun z t => u (z,t)) (a := s) (b := 1) (x₀ := y) (μ := volume)
        univ_mem ((hu.of_le (by simp)).contDiffOn)).fderiv
    have hsm := hs.fderiv_right (m := ∞) (by simp)
    rw [he] at hsm
    have hw : (fun y => (∫ t in s..1, g (y,t)) w) = fun y => ∫ t in s..1, ψ (y,t) := by
      funext y
      exact ((ContinuousLinearMap.apply ℝ ℝ w).intervalIntegral_comp_comm
        (f := fun t => g (y,t)) ((hg.continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable s 1)).symm
    rw [funext hv,iteratedFDeriv_succ_apply_right]
    change _ ∧ (iteratedFDeriv ℝ n (fderiv ℝ _) x (Fin.init v)) w = _
    rw [he,← iteratedFDeriv_clm_apply_const_apply hsm (by simp),hw]
    apply ih hp (Fin.init v)
    rw [← hw]
    exact hsm.clm_apply contDiff_const

def L (t : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (t • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem contract (hs : s ∈ Icc (0:ℝ) 1) : ‖L s‖ ≤ 1 := by
  apply (L s).opNorm_le_bound zero_le_one
  intro p
  rw [one_mul]
  change ‖((p.1,s*p.2) : Point)‖ ≤ ‖p‖
  rw [Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_of_nonneg hs.1]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hs.2)

theorem contract_deriv (hs : s ∈ Icc (0:ℝ) 1) (hu : ContDiff ℝ ∞ U) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (U ∘ L s) x‖ ≤ ‖iteratedFDeriv ℝ n U (L s x)‖ := by
  rw [(L s).iteratedFDeriv_comp_right hu x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => contract hs))

theorem maps (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ domain) : L s x ∈ domain := by
  refine ⟨?_,hx.2⟩
  change |s*x.2| ≤ x.1
  rw [abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hx.1

theorem segment (hu : ContDiff ℝ ∞ U) (s : ℝ) :
    (fun y => ∫ t in s..1, dt (T U) (L t y)) = U - s • (U ∘ L s) := by
  funext y
  have hT : ContDiff ℝ ∞ (T U) := contDiff_snd.mul hu
  have hd (t : ℝ) : HasDerivAt (fun t => t * U (L t y)) (dt (T U) (L t y)) t := by
    have he := (axis_dt hT y.1 (t*y.2)).unique
      ((hasDerivAt_id' (t*y.2)).fun_mul (axis_dt hu y.1 (t*y.2)))
    have h := (hasDerivAt_id' t).fun_mul
      ((axis_dt hu y.1 (t*y.2)).comp t ((hasDerivAt_id' t).mul_const y.2))
    change HasDerivAt _ (dt (T U) (y.1,t*y.2)) t
    rw [he]
    convert h using 1 <;> first | rfl | simp only [Function.comp_apply]
    ring
  have hc : Continuous (fun t => dt (T U) (L t y)) :=
    (dt_smooth hT).continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _), one_mul]
  have h1 : L 1 y = y := by change (y.1,(1:ℝ)*y.2) = y; simp
  rw [h1]
  rfl

/-- The error after commuting multiplication by q past n derivatives.
The product rule has exactly n first derivative terms. -/
theorem error (hu : ContDiff ℝ ∞ U) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (T U) x - x.2 • iteratedFDeriv ℝ n U x‖ ≤
      n * ‖iteratedFDeriv ℝ (n-1) U x‖ := by
  let q : Point → ℝ := fun y => y.2 - x.2
  have hq : ContDiff ℝ ∞ q := contDiff_snd.sub contDiff_const
  have hq' : fderiv ℝ q = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun _ => (hasFDerivAt_snd.sub_const _).fderiv
  have hT : ContDiff ℝ ∞ (T U) := contDiff_snd.mul hu
  have he : T U - x.2 • U = fun y => q y * U y := by
    funext y
    exact (sub_mul _ _ _).symm
  rw [← iteratedFDeriv_const_smul_apply (hu.contDiffAt.of_le (by simp)),
    ← iteratedFDeriv_sub_apply (f := T U) (g := x.2 • U) (hT.contDiffAt.of_le (by simp))
      ((hu.const_smul x.2).contDiffAt.of_le (by simp)), he]
  have h := norm_iteratedFDeriv_mul_le hq hu x (n := n) (by simp)
  cases n with
  | zero => simp [q]
  | succ n =>
    apply h.trans
    rw [Finset.sum_eq_single 1, Nat.choose_one_right, norm_iteratedFDeriv_one, hq']
    · exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ))
        (norm_nonneg _)
    · intro i _ hi
      cases i with
      | zero => simp [q]
      | succ i =>
        have hne : i ≠ 0 := by omega
        rw [← norm_iteratedFDeriv_fderiv,hq',iteratedFDeriv_const_of_ne hne]
        simp
    · simp

theorem away (hu : ContDiff ℝ ∞ U) (n : ℕ) (x : Point) :
    |x.2| * ‖iteratedFDeriv ℝ n U x‖ ≤
      ‖iteratedFDeriv ℝ n (T U) x‖ + n * ‖iteratedFDeriv ℝ (n-1) U x‖ := by
  have h := norm_le_norm_sub_add (x.2 • iteratedFDeriv ℝ n U x)
    (iteratedFDeriv ℝ n (T U) x)
  rw [norm_smul, Real.norm_eq_abs, norm_sub_rev, add_comm] at h
  exact h.trans (add_le_add_right (error hu n x) _)

theorem peak_away (hu : ContDiff ℝ ∞ U) (hs : Slow U) (hx : x ∈ domain)
    {n : ℕ} (hn : n ∈ Icc 2 3) (hp : Peak U n x) :
    (|x.2| - 0.0003) * (allowance n / 2) ≤ ‖iteratedFDeriv ℝ n (T U) x‖ := by
  have h := away hu n x
  rw [hp.1] at h
  have h' := mul_le_mul_of_nonneg_left (hs (n-1) (by have := hn.2; omega) x hx)
    (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨h₁,h₂⟩ := hn
  have hal (j : ℕ) : allowance j = (10000:ℝ)^(j-1)/1000000 := rfl
  simp only [hal] at h h' ⊢
  interval_cases n <;> norm_num at h h' ⊢ <;> linarith

/-- A signed scalar functional which attains the maximum of DⁿU also
gives a lower bound for Dⁿ(∂q(qU)), in exactly the same directions. -/
theorem signed (hu : ContDiff ℝ ∞ U) {n : ℕ} {v : Fin n → Point} {e : ℝ}
    (hm : ∀ t ∈ Icc (0:ℝ) 1,
      e * iteratedFDeriv ℝ n (U ∘ L t) x v ≤ e * iteratedFDeriv ℝ n U x v) :
    e * iteratedFDeriv ℝ n U x v ≤ e * iteratedFDeriv ℝ n (dt (T U)) x v := by
  have hf : ContDiff ℝ ∞ (dt (T U)) := dt_smooth (contDiff_snd.mul hu)
  have hq : ContDiff ℝ ∞ (fun p : Point × ℝ => dt (T U) (L p.2 p.1)) :=
    hf.comp ((contDiff_fst.fst).prodMk (contDiff_snd.mul contDiff_fst.snd))
  have hi (s : ℝ) := integral_direction hq x s v
    (by rw [segment hu]; exact hu.sub ((hu.comp (L s).contDiff).const_smul s))
  let g (t : ℝ) := e * iteratedFDeriv ℝ n (fun y => dt (T U) (L t y)) x v
  have hc : Continuous g := continuous_const.mul (hi 0).1
  have he : g 1 = e * iteratedFDeriv ℝ n (dt (T U)) x v := by
    have hid (p : Point) : L 1 p = p := by change (p.1,(1:ℝ)*p.2) = p; simp
    simp only [g,hid]
  rw [← he]
  by_contra! h
  obtain ⟨K,h₁,h₂⟩ := exists_between h
  have hK : {t | g t < K} ∈ 𝓝 (1:ℝ) := hc.continuousAt.eventually (gt_mem_nhds h₁)
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hK
  obtain ⟨s,hs₀,hs₁⟩ := exists_between (max_lt zero_lt_one hab.1)
  obtain ⟨hs₀,has⟩ := max_lt_iff.mp hs₀
  have hb := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => K) hs₁.le
    (hc.intervalIntegrable s 1) intervalIntegrable_const
    (fun y hy => le_of_lt (hs (show y ∈ Ioo a b from ⟨has.trans_le hy.1,hy.2.trans_lt hab.2⟩)))
  have hj := hu.comp (L s).contDiff
  unfold g at hb
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,← (hi s).2,
    segment hu,iteratedFDeriv_sub_apply (g := s • (U ∘ L s)) (hu.contDiffAt.of_le (by simp))
      ((hj.const_smul s).contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply (hj.contDiffAt.of_le (by simp))] at hb
  simp only [sub_apply,smul_apply,
    smul_eq_mul] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left (hm s ⟨hs₀.le,hs₁.le⟩) hs₀.le,
    mul_pos (sub_pos.mpr hs₁) (sub_pos.mpr h₂)]

end Submission.Lib.CliffordStripContact.Division
end
end

open Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (jet dr dt)
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair T bias)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordDrivenTriangle
open Submission.Lib.CliffordStripMass (Peak)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordStripContact

variable {F A f : Shape} {p : Pair} {l t : ℝ}

theorem inward (hl : 0 ≤ l) (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hw : Margins (1/100) A) (t : ℝ) (hp : p ∈ domain) :
    Inward p (driftR l f t A p) (driftQ l f t A p) := by
  rcases p with ⟨r,q⟩
  constructor
  · change r = 1 → _
    intro h
    subst r
    exact (rim_drift hl hf ha hw t hp).2.trans (by norm_num)
  constructor
  · change q = r → _
    intro h
    subst q
    have h := (side_drift hl hf ha hw t (j := 1) (Or.inl rfl)
      (r := r) (by simpa using hp)).2
    simp only [one_mul] at h
    exact le_trans (by norm_num) h
  · change q = -r → _
    intro h
    subst q
    have h := (side_drift hl hf ha hw t (j := -1) (Or.inr rfl)
      (r := r) (by simpa using hp)).2
    simp only [neg_one_mul,sub_neg_eq_add] at h
    exact le_trans (by norm_num) h

theorem trace_decomp (l r q a b c C M E : ℝ) :
    r * principal l r q a b c C M E =
      4*K r a*gap q a*((r^2-q^2)*E + K r a * weight l r * (r^2*C+r*q*M+q^2*E)) +
        4*r*K r a^2*weight l r*(r^2-q^2)*
          (ang q a c^2*C + ang q a c*(-rad q b)*M + (-rad q b)^2*E) := by
  delta principal K weight bias
  ring

theorem diffusion (hl : 0 ≤ l) (hw : Margins (1/100) A) (hp : p ∈ domain)
    (hF : ContDiffAt ℝ ∞ F p) (hm : IsLocalMaxOn F domain p) :
    let J := jet F p
    matrix l A p J.c J.d J.e ≤ 0 := by
  rcases p with ⟨r,q⟩
  obtain ⟨hr,hb,hW⟩ := geometric_bounds hl hp
  let a := A (r,q)
  let b := dr A (r,q)
  let c := dt A (r,q)
  let J := jet F (r,q)
  have hk : 0 ≤ K r a := by delta K; positivity
  have hg : 0 ≤ K r a * gap q a :=
    le_trans (by norm_num) (length_bound hl hp (jet A (r,q)) (hw.upper _ hp)).1
  change principal l r q a b c J.c J.d J.e ≤ 0
  rcases hr.eq_or_lt with he|hr
  · have hq : |q| ≤ r := hp.1
    have h0 := abs_nonpos_iff.mp (hq.trans he.ge)
    delta principal
    simp only [← he,h0,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,
      add_zero,mul_zero]
    exact le_rfl
  have eh (h : q^2 ≠ r^2) : q ≠ r ∧ q ≠ -r :=
    ⟨fun e => h (by rw [e]),fun e => h (by rw [e,neg_sq])⟩
  have h₁ : (r^2-q^2)*J.e ≤ 0 := by
    by_cases h : q^2 = r^2
    · rw [h,sub_self,zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hb
    have hv : Tangent (r,q) 0 1 :=
      ⟨fun _ => rfl,fun e => ((eh h).1 e).elim,fun e => ((eh h).2 e).elim⟩
    simpa [J] using second hp hF hm hv
  have h₂ : K r a * weight l r * (r^2*J.c + r*q*J.d + q^2*J.e) ≤ 0 := by
    by_cases h : r = 1
    · simp [weight,h]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    exact second hp hF hm ⟨fun e => (h e).elim,
      fun e => sub_eq_zero.mpr (Eq.symm e),fun e => by change q = -r at e; rw [e,add_neg_cancel]⟩
  apply nonpos_of_mul_nonpos_right _ hr
  rw [trace_decomp]
  refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos ?_ (add_nonpos h₁ h₂)) ?_
  · rw [mul_assoc]; exact mul_nonneg (by norm_num) hg
  by_cases h : q^2 = r^2
  · rw [h,sub_self,mul_zero,zero_mul]
  by_cases h' : r = 1
  · simp [weight,h']
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (second hp hF hm ⟨fun e => (h' e).elim, fun e => ((eh h).1 e).elim,
      fun e => ((eh h).2 e).elim⟩)

def operator (l : ℝ) (f : Shape) (t : ℝ) (A F : Shape) (p : Pair) :=
  let J := jet F p
  driftR l f t A p * J.a + driftQ l f t A p * J.b + matrix l A p J.c J.d J.e

theorem contact (hl : 0 ≤ l) (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hw : Margins (1/100) A) (t : ℝ) (hp : p ∈ domain)
    (hF : ContDiffAt ℝ ∞ F p) (hm : IsLocalMaxOn F domain p) :
    operator l f t A F p ≤ 0 :=
  add_nonpos (first hp hF hm (inward hl hf ha hw t hp)) (diffusion hl hw hp hF hm)

/-- Comparison with a constant. The differential inequality only needs to
be checked at and above the indicated threshold. -/
theorem comparison (hl : 0 ≤ l) (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A)
    (hw : Margins (1/100) A) (hF : ContinuousOn F domain) {b : ℝ}
    (h : ∀ y ∈ domain, b ≤ F y → ContDiffAt ℝ ∞ F y ∧ 0 < operator l f t A F y) :
    ∀ p ∈ domain, F p < b := by
  intro p hp
  obtain ⟨y,hy,hmax⟩ := Submission.Lib.CliffordWindowChart.compact.exists_isMaxOn ⟨p,hp⟩ hF
  by_contra! he
  obtain ⟨hs,ho⟩ := h y hy (he.trans (hmax hp))
  exact ho.not_ge (contact hl hf ha hw t hy hs hmax.isLocalMaxOn)

theorem op_square (l : ℝ) (f : Shape) (t : ℝ) (A : Shape) (hF : ContDiffAt ℝ ∞ F p) :
    operator l f t A (fun x => F x * F x) p =
      2 * F p * operator l f t A F p +
        2 * matrix l A p ((dr F p)^2) (2*dr F p*dt F p) ((dt F p)^2) := by
  unfold operator
  rw [Submission.Lib.CliffordTriangle.Cylinder.jet_prod hF hF]
  delta Submission.Lib.CliffordTriangle.Cylinder.prod Submission.Lib.CliffordDrivenTriangle.matrix principal
  change _ = 2 * (jet F p).y * _ + 2 * _
  delta jet
  dsimp only
  ring

theorem square_bound (hl : 0 ≤ l) (hw : Margins (1/100) A)
    (hp : p ∈ domain) (hF : ContDiffAt ℝ ∞ F p) (f : Shape) (t : ℝ) :
    2 * p.1 * F p * operator l f t A F p +
      0.1592 * radialAngular l p.1 p.2 (A p) (dr F p) (dt F p) ≤
        p.1 * operator l f t A (fun x => F x * F x) p := by
  rw [op_square l f t A hF]
  have h := (ellipticity hl hp (jet A p) (hw.upper _ hp) (dr F p) (dt F p)).1
  change 0.0796 * radialAngular l p.1 p.2 (A p) (dr F p) (dt F p) ≤
    p.1 * matrix l A p ((dr F p)^2) (2*dr F p*dt F p) ((dt F p)^2) at h
  linarith only [h]

open Submission.Lib.CliffordProfile (scale)

/-- A pointwise inequality on the squared signed variation for every
solution of the driven equation, including scale zero. -/
theorem jacobi_square {m : ℕ} {V : Shape} {d : ℝ} (hm : 1 ≤ m)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (hw : Margins (1/100) A)
    (he : Solves m f t A) (hv : Linearized m f t A V d) (hp : p ∈ domain) :
    let l := scale m
    let W := T V
    2 * p.1 * W p * (d * rhs l f A p - potential l f t A p * W p) +
      0.1592 * radialAngular l p.1 p.2 (A p) (dr W p) (dt W p) ≤
        p.1 * operator l f t A (fun x => W x * W x) p := by
  have hl : 0 ≤ scale m := inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hm))
  have h := equation hm (by norm_num) hf ha hw he hv hp
  have hj : potential (scale m) f t A p * T V p + operator (scale m) f t A (T V) p =
      d * rhs (scale m) f A p := by
    unfold operator
    dsimp only
    rw [← add_assoc,← add_assoc]
    exact h
  dsimp only
  rw [← hj,add_sub_cancel_left]
  exact square_bound hl hw hp (F := T V) (contDiff_snd.mul hv.1.1).contDiffAt f t

/-! ### A finite family of scalar tests attaining the operator norm -/

def Corner (z : Pair) := z = (1,1) ∨ z = (1,-1)

theorem corner_norm {z : Pair} (h : Corner z) : ‖z‖ = 1 := by
  rcases h with rfl|rfl <;> simp [Prod.norm_def]

theorem norm_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Pair →L[ℝ] E) :
    ‖L‖ = max ‖L (1,1)‖ ‖L (1,-1)‖ := by
  let M := max ‖L (1,1)‖ ‖L (1,-1)‖
  have hm : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  refine le_antisymm (L.opNorm_le_bound hm ?_) (max_le ?_ ?_)
  · intro x
    let a := (x.1+x.2)/2
    let b := (x.1-x.2)/2
    have hx : |a| + |b| ≤ ‖x‖ := by
      have h₁ := abs_le.mp (show |x.1| ≤ ‖x‖ from norm_fst_le x)
      have h₂ := abs_le.mp (show |x.2| ≤ ‖x‖ from norm_snd_le x)
      rcases le_total a 0 with h|h <;> rcases le_total b 0 with k|k
      · rw [abs_of_nonpos h,abs_of_nonpos k]; dsimp [a,b]; linarith
      · rw [abs_of_nonpos h,abs_of_nonneg k]; dsimp [a,b]; linarith
      · rw [abs_of_nonneg h,abs_of_nonpos k]; dsimp [a,b]; linarith
      · rw [abs_of_nonneg h,abs_of_nonneg k]; dsimp [a,b]; linarith
    have he : x = a • ((1,1) : Pair) + b • ((1,-1) : Pair) := by
      ext <;> simp [a,b] <;> ring
    rw [show L x = a • L (1,1) + b • L (1,-1) from
      (congrArg L he).trans (by rw [map_add,map_smul,map_smul])]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm M]
    apply le_trans _ (mul_le_mul_of_nonneg_right hx hm)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  · simpa [Prod.norm_def] using L.le_opNorm (1,1)
  · simpa [Prod.norm_def] using L.le_opNorm (1,-1)

theorem attain {n : ℕ} (L : Pair [×n]→L[ℝ] ℝ) :
    ∃ v : Fin n → Pair, (∀ i, Corner (v i)) ∧ ‖L v‖ = ‖L‖ := by
  induction n with
  | zero =>
    let v : Fin 0 → Pair := Fin.elim0
    refine ⟨v,fun i => Fin.elim0 i,le_antisymm ?_ ?_⟩
    · simp
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro w
    rw [Subsingleton.elim w v]
    simp
  | succ n ih =>
    have he : ∃ z, Corner z ∧ ‖L.curryLeft z‖ = ‖L‖ := by
      have h := (L.curryLeft_norm.symm.trans (norm_diag L.curryLeft))
      rcases le_total ‖L.curryLeft (1,1)‖ ‖L.curryLeft (1,-1)‖ with hle|hle
      · exact ⟨_,Or.inr rfl,((h.trans (max_eq_right hle)).symm)⟩
      exact ⟨_,Or.inl rfl,((h.trans (max_eq_left hle)).symm)⟩
    obtain ⟨z,hz,he⟩ := he
    obtain ⟨v,hv,he'⟩ := ih (L.curryLeft z)
    refine ⟨Fin.cons z v,?_,he'.trans he⟩
    exact Fin.cases (by simpa using hz) (fun i => by simpa using hv i)

def test (F : Shape) {n : ℕ} (v : Fin n → Pair) (e : ℝ) (p : Pair) :=
  e * iteratedFDeriv ℝ n F p v

theorem test_smooth (hF : ContDiff ℝ ∞ F) {n : ℕ} (v : Fin n → Pair) (e : ℝ) :
    ContDiff ℝ ∞ (test F v e) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Pair) ℝ v
  exact contDiff_const.mul (L.contDiff.comp (hF.iteratedFDeriv_right (by simp)))

theorem scalar_bound {n : ℕ} (L : Pair [×n]→L[ℝ] ℝ) {v : Fin n → Pair}
    (hv : ∀ i, Corner (v i)) {e : ℝ} (he : |e| = 1) : e * L v ≤ ‖L‖ := by
  apply (le_abs_self _).trans
  rw [abs_mul,he,one_mul]
  have hw : ∀ i, ‖v i‖ = 1 := fun i => corner_norm (hv i)
  simpa [hw,Real.norm_eq_abs] using L.le_opNorm v

/-- At a peak, one scalar test is at a global maximum with nonpositive
operator. The *same* directions and sign give a lower bound for the next
derivative of qU by appending the q direction. -/
theorem peak_test {n : ℕ} (hn : n ≤ 3) (hl : 0 ≤ l)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ ∞ A) (hw : Margins (1/100) A) (t : ℝ)
    (hF : ContDiff ℝ ∞ F) (hs : Slow F) (hp : p ∈ domain) (he : Peak F n p) :
    ∃ (v : Fin n → Pair) (e : ℝ), (∀ i, Corner (v i)) ∧ |e| = 1 ∧
      test F v e p = allowance n / 2 ∧ IsMaxOn (test F v e) domain p ∧
      operator l f t A (test F v e) p ≤ 0 ∧
      allowance n / 2 ≤ test (dt (T F)) v e p := by
  obtain ⟨v,hv,hm⟩ := attain (iteratedFDeriv ℝ n F p)
  rw [Real.norm_eq_abs,he.1] at hm
  obtain ⟨e,hen,hem⟩ : ∃ e : ℝ, |e| = 1 ∧ test F v e p = allowance n/2 := by
    rcases le_total 0 (iteratedFDeriv ℝ n F p v) with h|h
    · rw [abs_of_nonneg h] at hm
      exact ⟨1,abs_one,by rw [test,one_mul,hm]⟩
    rw [abs_of_nonpos h] at hm
    exact ⟨-1,by norm_num,by rw [test,neg_one_mul,hm]⟩
  have hx : IsMaxOn (test F v e) domain p := by
    intro y hy
    rw [hem]
    exact (scalar_bound _ hv hen).trans (hs n hn y hy)
  refine ⟨v,e,hv,hen,hem,hx,
    contact hl hf ha hw t hp (test_smooth hF v e).contDiffAt hx.isLocalMaxOn,?_⟩
  rw [← hem]
  apply Division.signed hF
  intro s hs'
  exact (scalar_bound _ hv hen).trans ((Division.contract_deriv hs' hF n p).trans
    ((hs n hn _ (Division.maps hs' hp)).trans hem.ge))

end Submission.Lib.CliffordStripContact
end
