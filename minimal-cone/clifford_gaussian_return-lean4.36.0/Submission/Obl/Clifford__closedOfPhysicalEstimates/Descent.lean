import Submission.Obl.Clifford__closedOfPhysicalEstimates.Peak
import Submission.Lib.CliffordGraph

/-! # A weighted maximum principle for selecting a graph -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Peak

def triangle := {z : Base | 0 ≤ z.1 ∧ z.1 + z.2^2 ≤ 1}

theorem triangle_compact : IsCompact triangle := by
  have h : IsClosed triangle := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (continuous_fst.add (continuous_snd.pow 2)) continuous_const)
  apply (isCompact_Icc (a := ((0,-1) : Base)) (b := (1,1))).of_isClosed_subset h
  rintro ⟨q,t⟩ ⟨ha,hb⟩
  change 0 ≤ q at ha
  change q + t^2 ≤ 1 at hb
  exact ⟨⟨ha,show -1 ≤ t by nlinarith⟩,
    ⟨show q ≤ 1 by nlinarith,show t ≤ 1 by nlinarith⟩⟩

/-- The sign of this weight automatically cuts out the moving domain. -/
def cost (g : Scalar) (z : Base) := (z.1^2 - g z^2) * (residual g z)^2

theorem family_partial {G : ℝ → Scalar} (hg : ContDiff ℝ ∞ (Function.uncurry G)) (v : Base) :
    ContDiff ℝ ∞ (fun p : ℝ × Base => fderiv ℝ (G p.1) p.2 v) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Base => G p.1)) :=
    hg.comp₂ contDiff_fst.fst contDiff_snd
  exact h.fderiv_apply contDiff_snd contDiff_const (by simp)

set_option maxHeartbeats 800000 in
theorem family_value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → Jet} {r t b : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (ht : ContDiff ℝ ∞ t) (hb : ContDiff ℝ ∞ b)
    (hy : ContDiff ℝ ∞ (fun p => (J p).y))
    (h₁ : ContDiff ℝ ∞ (fun p => (J p).a))
    (h₂ : ContDiff ℝ ∞ (fun p => (J p).b))
    (h₃ : ContDiff ℝ ∞ (fun p => (J p).c))
    (h₄ : ContDiff ℝ ∞ (fun p => (J p).d))
    (h₅ : ContDiff ℝ ∞ (fun p => (J p).e)) :
    ContDiff ℝ ∞ (fun p => value 0 (J p) (r p) (t p) (b p)) := by
  unfold value speed drift square axial laplace difference quadratic
  dsimp only
  fun_prop

theorem family_residual {G : ℝ → Scalar} (hg : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (fun p : ℝ × Base => residual (G p.1) p.2) := by
  let W := fun t => angular (G t)
  have hw : ContDiff ℝ ∞ (Function.uncurry W) :=
    (hg.comp₂ contDiff_fst
      ((contDiff_snd.fst.sub (contDiff_snd.snd.pow 2)).prodMk contDiff_snd.snd)).neg
  have hr : ContDiff ℝ ∞ (Function.uncurry (fun t => dr (W t))) :=
    family_partial hw (1,0)
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun t => dt (W t))) :=
    family_partial hw (0,1)
  let r := fun p : ℝ × Base => p.2.1 + p.2.2^2
  let u := fun p : ℝ × Base => (r p,p.2.2)
  have hR : ContDiff ℝ ∞ r := contDiff_snd.fst.add (contDiff_snd.snd.pow 2)
  have hu : ContDiff ℝ ∞ u := hR.prodMk contDiff_snd.snd
  exact (family_value (J := fun p : ℝ × Base => jet (W p.1) (u p)) hR contDiff_snd.snd hg.neg
    (hw.comp₂ contDiff_fst hu) (hr.comp₂ contDiff_fst hu) (ht.comp₂ contDiff_fst hu)
    ((family_partial hr (1,0)).comp₂ contDiff_fst hu)
    (((family_partial hr (0,1)).comp₂ contDiff_fst hu).add
      ((family_partial ht (1,0)).comp₂ contDiff_fst hu))
    ((family_partial ht (0,1)).comp₂ contDiff_fst hu)).neg

theorem family_cost {G : ℝ → Scalar} (hg : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (fun p : ℝ × Base => cost (G p.1) p.2) :=
  ((contDiff_snd.fst.pow 2).sub (hg.pow 2)).mul ((family_residual hg).pow 2)

variable {g k : Scalar}

theorem residual_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (residual g) :=
  (family_residual (G := fun _ => g) (hg.comp contDiff_snd)).comp₂
    (contDiff_const (c := (0:ℝ))) contDiff_id

/-- At a collapsed orbit a nonzero residual would make the weight peak
at zero on a circle of fixed radius, violating the side derivative test. -/
theorem cost_nonpos (hg : Shape g) (hb : ∀ z ∈ triangle, cost g z ≤ 0) : Equation g := by
  apply (equation_iff_residual hg.smooth).mpr
  intro z hz
  by_contra hne
  have hn (w : Base) (hw : w ∈ triangle) (hr : residual g w ≠ 0) :
      w.1^2 - g w^2 ≤ 0 :=
    nonpos_of_mul_nonpos_left (hb w hw) (sq_pos_of_ne_zero hr)
  have hq := (abs_nonneg _).trans hz.1
  have hc := (residual_smooth hg.smooth).continuous
  rcases hq.eq_or_lt with h | h
  · have hgz := abs_nonpos_iff.mp (hz.1.trans h.ge)
    have hz2 : z.2 = 0 := by
      by_contra h'
      have h'₀ := hg.pole z.2 (by linarith [hz.2]) h'
      rw [h] at h'₀
      exact h'₀ (hgz.trans h)
    have h0 : z = (0,0) := Prod.ext h.symm hz2
    have hres : ContinuousAt (fun u => residual g (u,0)) (0 : ℝ) :=
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hne' : ∀ᶠ u : ℝ in 𝓝[>] 0, residual g (u,0) ≠ 0 :=
      (hres.eventually_ne (by rwa [← h0])).filter_mono nhdsWithin_le_nhds
    have hI : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u < 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨u,hu,hu',hu''⟩ := (hne'.and hI).exists
    have ht : 0 < u := hu'
    have hm := hn (u,0) ⟨ht.le,by simpa using (show u < 1 from hu'').le⟩ hu
    have ho : g (u,0) = - g (u,0) := by simpa [turn] using hg.odd (u,0)
    change u^2 - g (u,0)^2 ≤ 0 at hm
    rw [show g (u,0) = 0 by linarith] at hm
    nlinarith
  have hsq : g z^2 = z.1^2 := by
    have h₁ := hn z ⟨h.le,hz.2⟩ hne
    have h₂ := sq_le_sq.mpr (hz.1.trans (le_abs_self _))
    linarith
  have he : |g z| = z.1 := by nlinarith [sq_abs (g z),abs_nonneg (g z)]
  have hd := hg.side z hz h he
  let w := fun u : ℝ => z.2 + u*z.1
  let p := fun u : ℝ => (z.1 + z.2^2 - (w u)^2,w u)
  have hp : p 0 = z := by simp [p,w]
  have hw : HasDerivAt w z.1 0 := by
    simpa [w] using (((hasDerivAt_id' (0 : ℝ)).mul_const z.1).const_add z.2)
  have ht : HasDerivAt (fun u => (p u).1) (-2*z.2*z.1) 0 := by
    convert (hw.fun_pow 2).const_sub (z.1 + z.2^2) using 1
    simp [w]
  have hdp : HasDerivAt p (-2*z.2*z.1,z.1) 0 := ht.prodMk hw
  have hmax : IsLocalMax (fun u => (p u).1^2 - g (p u)^2) 0 := by
    have hr := hc.continuousAt.comp_of_eq hdp.continuousAt hp
    filter_upwards [ht.continuousAt (Ioi_mem_nhds (by rwa [hp] : 0 < (p 0).1)),
      hr.eventually_ne (by simpa [Function.comp,hp] using hne)] with u hu hu'
    rw [hp,hsq,sub_self]
    exact hn _ ⟨hu.le,by simpa [p] using hz.2⟩ hu'
  have hgp := ((hg.smooth.differentiable (by simp) (p 0)).hasFDerivAt).comp_hasDerivAt 0 hdp
  have hx := hmax.hasDerivAt_eq_zero ((ht.fun_pow 2).fun_sub (hgp.fun_pow 2))
  simp only [Function.comp_apply,hp,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hx
  have hgz : g z ≠ 0 := abs_pos.mp (he.symm ▸ h)
  apply hd
  apply (mul_right_injective₀ hgz)
  dsimp only
  rw [mul_zero]
  linear_combination -hx / 2 + 2 * z.2 * hsq

def adjust (g k : Scalar) (z : Base) : ℝ :=
  (z.1^2 - g z^2) * residual g z *
    deriv (fun t : ℝ => residual (g + t • k) z) 0 -
    g z * k z * residual g z^2

theorem ray (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (Function.uncurry (fun t : ℝ => g + t • k)) :=
  (hg.comp contDiff_snd).add (contDiff_fst.mul (hk.comp contDiff_snd))

theorem cost_deriv (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (z : Base) :
    deriv (fun t : ℝ => cost (g + t • k) z) 0 = 2 * adjust g k z := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => residual (g + t • k) z) :=
    (family_residual (ray hg hk)).comp₂ contDiff_id contDiff_const
  have h₁ := ((hasDerivAt_id' (0:ℝ)).mul_const (k z)).const_add (g z)
  have h₂ := (hc.differentiable (by simp) 0).hasDerivAt
  have hw := (((h₁.fun_pow 2).const_sub (z.1^2)).fun_mul (h₂.fun_pow 2)).deriv
  unfold cost adjust
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul] at *
  rw [hw]
  simp only [zero_mul,add_zero,zero_smul,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  ring

/-- One direction for all maximizers. The ray only needs to belong to K
for sufficiently small positive parameters. -/
def Descent (K : Set Scalar) : Prop :=
  ∀ g ∈ K, ∀ z ∈ triangle, IsMaxOn (cost g) triangle z → 0 < cost g z →
    ∃ k : Scalar, ContDiff ℝ ∞ k ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), g + t • k ∈ K) ∧
      ∀ w ∈ triangle, cost g w = cost g z → adjust g k w < 0

theorem select {K : Set Scalar} (hc : IsCompact K) (hne : K.Nonempty)
    (hs : ∀ g ∈ K, Shape g)
    (hr : ∀ z ∈ triangle, ContinuousOn (fun g => residual g z) K)
    (hd : Descent K) : ∃ g ∈ K, Equation g := by
  have hx : ∀ z ∈ triangle, ContinuousOn (fun g => cost g z) K :=
    fun z hz => (continuousOn_const.sub ((continuous_apply z).continuousOn.pow 2)).mul
      ((hr z hz).pow 2)
  have hz : ∀ g ∈ K, ContinuousOn (cost g) triangle :=
    fun g hg => ((continuous_fst.pow 2).sub ((hs g hg).smooth.continuous.pow 2)).continuousOn.mul
      (((residual_smooth (hs g hg).smooth).continuous.pow 2).continuousOn)
  have hn : triangle.Nonempty := ⟨(0,0),le_rfl,by norm_num⟩
  suffices ∃ g ∈ K, ∀ z ∈ triangle, cost g z ≤ 0 by
    obtain ⟨g,hg,h⟩ := this
    exact ⟨g,hg,cost_nonpos (hs g hg) h⟩
  apply minimize hc hne triangle_compact hn hx hz
  intro g hg z hzt hm hp
  obtain ⟨k,hk,hmem,ha⟩ := hd g hg z hzt hm hp
  refine ⟨fun t => g + t • k, by simp, hmem,
    (family_cost (ray (hs g hg).smooth hk)).of_le (by simp),?_⟩
  intro w hw he
  rw [cost_deriv (hs g hg).smooth hk]
  exact mul_neg_of_pos_of_neg (by norm_num) (ha w hw he)

open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn in
theorem solve {K : Set Scalar} (hc : IsCompact K) (hne : K.Nonempty)
    (hs : ∀ g ∈ K, Shape g)
    (hr : ∀ z ∈ triangle, ContinuousOn (fun g => residual g z) K)
    (hd : Descent K)
    (hl : ∀ g ∈ K, Equation g → ∀ k, Trace g k →
      (∀ z ∈ core g, deriv (fun t : ℝ => residual (g + t • k) z) 0 = 0) →
      ∀ z ∈ domain g, k z = 0) :
    ∃ H : Profile, Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H := by
  obtain ⟨g,hg,he⟩ := select hc hne hs hr hd
  exact ⟨profile g,solution (hs g hg) he ((spectral_iff (hs g hg) he).mpr (hl g hg he))⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Peak
