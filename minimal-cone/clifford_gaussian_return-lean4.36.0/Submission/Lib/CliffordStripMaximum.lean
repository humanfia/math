import Submission.Lib.CliffordStripPrincipal
import Submission.Lib.CliffordJacobi.Contact

/-! # Maximum tests for the strip including the outer corners

The radial coordinate has inward drift where it loses its diffusion.
The angular diffusion has an analogous degeneration at both sides.
Only the lower radius receives boundary data. No lower bound for the
diffusion is required.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Jet Function2 jet dr dt)
open Submission.Lib.CliffordTriangle.Cylinder (radial driftR)
open Submission.Lib.CliffordJacobi (dir dir_dir along second_test)
open Submission.Lib.CliffordStripPrincipal

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordStripMaximum

abbrev Point := ℝ × ℝ
def region (a : ℝ) : Set Point := Icc a 1 ×ˢ Icc (-1) 1

private theorem ray {a b x v : ℝ} (hx : x ∈ Icc a b)
    (hl : x = a → 0 ≤ v) (hu : x = b → v ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t*v ∈ Icc a b := by
  have ht : Tendsto (fun t : ℝ => x + t*v) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x + t*v) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have lo : ∀ᶠ t : ℝ in 𝓝[>] 0, a ≤ x + t*v := by
    rcases hx.1.eq_or_lt with h|h
    · filter_upwards [self_mem_nhdsWithin] with t h0
      exact h.le.trans (le_add_of_nonneg_right (mul_nonneg (le_of_lt h0) (hl h.symm)))
    exact (ht.eventually (lt_mem_nhds h)).mono (fun _ he => le_of_lt he)
  rcases hx.2.eq_or_lt with h|h
  · filter_upwards [lo, self_mem_nhdsWithin] with t h1 h0
    exact ⟨h1, (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h0) (hu h))).trans h.le⟩
  filter_upwards [lo, ht.eventually (gt_mem_nhds h)] with t h1 h2
  exact ⟨h1, le_of_lt h2⟩

private theorem line {a b x v : ℝ} (hx : x ∈ Icc a b)
    (hl : x = a → v = 0) (hu : x = b → v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t*v ∈ Icc a b := by
  by_cases hv : v = 0
  · simpa [hv] using (Eventually.of_forall (f := 𝓝 (0:ℝ)) (fun _ => hx))
  have hc : ContinuousAt (fun t : ℝ => x + t*v) 0 := by fun_prop
  apply hc.eventually
  simp only [zero_mul,add_zero]
  exact Icc_mem_nhds (hx.1.lt_of_ne fun h => hv (hl h.symm)) (hx.2.lt_of_ne fun h => hv (hu h))

variable {a r z : ℝ} {f : Function2}

theorem drift (hf : ContDiffAt ℝ ∞ f (r,z))
    (hx : (r,z) ∈ region a) (ha : a < r) (hm : IsMaxOn f (region a) (r,z))
    {d e : ℝ} (hd : r = 1 → d ≤ 0)
    (he₁ : z = -1 → 0 ≤ e) (he₂ : z = 1 → e ≤ 0) :
    d * dr f (r,z) + e * dt f (r,z) ≤ 0 := by
  have hr : r ∈ Icc a 1 := hx.1
  have hz : z ∈ Icc (-1) 1 := hx.2
  let c (t : ℝ) : Point := (r,z) + t • (d,e)
  have h0 : c 0 = (r,z) := by simp [c]
  have hd' : HasDerivAt c (d,e) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (d,e)).const_add (r,z))
  have hc : ContDiffAt ℝ ∞ f (c 0) := h0.symm ▸ hf
  have ht := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd'
  have h : fderiv ℝ f (c 0) (d,e) ≤ 0 := by
    apply le_of_tendsto ht.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, ray hr (fun h => (ha.ne' h).elim) hd, ray hz he₁ he₂]
      with t h₁ h₂ h₃
    simp only [Function.comp_apply,zero_add,h0,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h₁).le
      (sub_nonpos.mpr (hm (show c t ∈ region a from ⟨h₂,h₃⟩)))
  have he : (d,e) = d • ((1,0) : Point) + e • ((0,1) : Point) := by ext <;> simp
  rw [h0,he,map_add,map_smul,map_smul] at h
  exact h

theorem second (hf : ContDiffAt ℝ ∞ f (r,z))
    (hx : (r,z) ∈ region a) (ha : a < r) (hm : IsMaxOn f (region a) (r,z))
    {u v : ℝ} (hu : r = 1 → u = 0) (hv : z^2 = 1 → v = 0) :
    let t := jet f (r,z)
    u^2 * t.c + u*v * t.d + v^2 * t.e ≤ 0 := by
  have hr : r ∈ Icc a 1 := hx.1
  have hz : z ∈ Icc (-1) 1 := hx.2
  let c (t : ℝ) : Point := (r,z) + t • (u,v)
  have h0 : c 0 = (r,z) := by simp [c]
  have hd (t : ℝ) : HasDerivAt c (u,v) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (u,v)).const_add (r,z))
  have hd' : deriv c = fun _ => (u,v) := funext fun t => (hd t).deriv
  have hc : ContDiffAt ℝ ∞ c 0 := by dsimp only [c]; fun_prop
  have hs : ContDiffAt ℝ ∞ f (c 0) := h0.symm ▸ hf
  have hm' : IsLocalMax (f ∘ c) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f (c t) ≤ f (c 0)
    rw [h0]
    filter_upwards [line hr (fun h => (ha.ne' h).elim) hu,
      line hz (fun e => hv (by rw [e]; norm_num)) (fun e => hv (by rw [e]; norm_num))]
      with t ht ht'
    exact hm (show c t ∈ region a from ⟨ht,ht'⟩)
  have he := second_test (hs.comp 0 hc) hm' (along hs hc (hd 0))
  rw [hd',deriv_const',h0,dir_dir hf] at he
  have hdir : (u,v) = u • ((1,0) : Point) + v • ((0,1) : Point) := by ext <;> simp
  rw [hdir] at he
  simp only [dir, map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,map_zero,add_zero] at he
  change u^2*dir (1,0) (dir (1,0) f) (r,z) +
    u*v*(dir (0,1) (dir (1,0) f) (r,z) + dir (1,0) (dir (0,1) f) (r,z)) +
    v^2*dir (0,1) (dir (0,1) f) (r,z) ≤ 0
  rw [dir_dir hf,dir_dir hf,dir_dir hf,dir_dir hf]
  linarith only [he]

/-- Principal trace at a maximum of a smooth test function. The jet p
belongs to the base strip, t to the test function. -/
theorem diffusion (hf : ContDiffAt ℝ ∞ f (r,z))
    (hx : (r,z) ∈ region a) (ha : a < r) (hm : IsMaxOn f (region a) (r,z))
    {B : ℝ} (hB : 0 ≤ B) (hb : r = 1 → B = 0) {p : Jet} (hp : 0 ≤ P z p) :
    let t := jet f (r,z)
    rr B z p * t.c + rz B z p * t.d + zz B z p * t.e ≤ 0 := by
  let t := jet f (r,z)
  have hh : 0 ≤ h p := by delta h; positivity
  have hw : 0 ≤ 1-z^2 := by
    have hz : z ∈ Icc (-1) 1 := hx.2
    nlinarith [hz.1,hz.2]
  have h1 : P z p * (B*h p) * t.c ≤ 0 := by
    by_cases hu : r = 1
    · rw [hb hu]; simp
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simpa using
      (second hf hx ha hm (u := 1) (v := 0) (fun h => (hu h).elim) (fun _ => rfl))
  have h2 : P z p * (4*(1-z^2)) * t.e ≤ 0 := by
    by_cases hu : z^2 = 1
    · rw [hu]; simp
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simpa using
      (second hf hx ha hm (u := 0) (v := 1) (fun _ => rfl) (fun h => (hu h).elim))
  have h3 : B*h p*(1-z^2)*((J z p)^2*t.c +
      J z p*(-2*z*p.a)*t.d + (-2*z*p.a)^2*t.e) ≤ 0 := by
    by_cases hu : r = 1
    · rw [hb hu]; simp
    by_cases hv : z^2 = 1
    · rw [hv]; simp
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (second hf hx ha hm (fun e => (hu e).elim) (fun e => (hv e).elim))
  change rr B z p * t.c + rz B z p * t.d + zz B z p * t.e ≤ 0
  delta rr rz zz
  linarith only [h1,h2,h3]

/-- The two drift coefficients are in the same normalization as the
cofactor entries. Multiplying by the positive area deals with a normalized
equation. Any additional terms vanishing on the respective faces are fine. -/
def test (l r z : ℝ) (p : Jet) (d e : ℝ) (t : Jet) : ℝ :=
  let B := radial l r
  rr B z p * t.c + rz B z p * t.d + zz B z p * t.e + (d*t.a + e*t.b)

theorem contact {l d e : ℝ} {p : Jet} (hl : 0 ≤ l) (ha₀ : 0 ≤ a)
    (hf : ContDiffAt ℝ ∞ f (r,z))
    (hx : (r,z) ∈ region a) (ha : a < r) (hm : IsMaxOn f (region a) (r,z))
    (hp : 0 ≤ P z p) (hd : r = 1 → d ≤ 0)
    (he₁ : z = -1 → 0 ≤ e) (he₂ : z = 1 → e ≤ 0) :
    test l r z p d e (jet f (r,z)) ≤ 0 := by
  have hr0 := ha₀.trans ha.le
  have h1 : 0 ≤ 1-r := sub_nonneg.mpr hx.1.2
  exact add_nonpos (diffusion hf hx ha hm (by delta radial; positivity)
    (by intro h; rw [h]; delta radial; ring) hp) (drift hf hx ha hm hd he₁ he₂)

/-- Comparison using only an inner boundary and a strict differential
inequality above the threshold. The coefficients may be chosen separately
at each point. Useful with squared norms, barriers and cutoff functions. -/
theorem comparison {l C : ℝ} (hl : 0 ≤ l) (ha₀ : 0 ≤ a)
    (hs : ∀ x ∈ region a, ContDiffAt ℝ ∞ f x)
    (h0 : ∀ z ∈ Icc (-1:ℝ) 1, f (a,z) ≤ C)
    (h : ∀ r z, (r,z) ∈ region a → a < r → C < f (r,z) →
      ∃ (p : Jet) (d e : ℝ), 0 ≤ P z p ∧ (r = 1 → d ≤ 0) ∧
        (z = -1 → 0 ≤ e) ∧ (z = 1 → e ≤ 0) ∧
        0 < test l r z p d e (jet f (r,z))) :
    ∀ x ∈ region a, f x ≤ C := by
  intro x hx
  have hc : IsCompact (region a) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨r,z⟩,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hx⟩
    (show ContinuousOn f (region a) from fun y hy => (hs y hy).continuousAt.continuousWithinAt)
  refine (hm hx).trans ?_
  rcases (show a ≤ r from hy.1.1).eq_or_lt with hr|hr
  · subst r
    exact h0 _ hy.2
  by_contra! he
  obtain ⟨p,d,e,hp,hd,h₁,h₂,ht⟩ := h r z hy hr he
  exact ht.not_ge (contact hl ha₀ (hs _ hy) hy hr hm hp hd h₁ h₂)

/-- Model radial derivative estimate. The coefficient C of the first order
equation for u may vanish anywhere. The radial factor vanishes at r = 1. -/
theorem radial_upper {u C : ℝ → ℝ} {l G : ℝ}
    (hl : 0 ≤ l) (ha : 7/8 ≤ a) (hc : ∀ r ∈ Icc a 1, 0 ≤ C r)
    (hu : ∀ r ∈ Icc a 1, DifferentiableAt ℝ u r)
    (hg : 0 ≤ G)
    (h : ∀ r ∈ Icc a 1, -G ≤ radial l r * C r * deriv u r + driftR l r * u r)
    {x : ℝ} (hx : x ∈ Icc a 1) : u x ≤ 64/63*G := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (show ContinuousOn u (Icc a 1) from fun r hr => (hu r hr).continuousAt.continuousWithinAt)
  refine (hmax hx).trans ?_
  have hd : radial l m * C m * deriv u m ≤ 0 := by
    rcases hm.2.eq_or_lt with h1|h1
    · rw [h1]; delta radial; ring_nf; exact le_rfl
    have hd' : deriv u m ≤ 0 := by
      apply le_of_tendsto (hu m hm).hasDerivAt.tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin,ray hm (v := 1) (fun _ => zero_le_one)
        (fun e => (h1.ne e).elim)] with t ht hmt
      rw [mul_one] at hmt
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le (sub_nonpos.mpr (hmax hmt))
    have hh := hc m hm
    have hm0 : 0 ≤ m := by linarith [hm.1]
    have hn := (sub_pos.mpr h1).le
    exact mul_nonpos_of_nonneg_of_nonpos (by delta radial; positivity) hd'
  by_contra! h'
  have hm' : 0 ≤ u m := by linarith
  linarith only [h', h m hm, hd, mul_le_mul_of_nonneg_right
    (drift_neg hl (ha.trans hm.1) hm.2) hm']

theorem radial_bound {u C : ℝ → ℝ} {l G : ℝ}
    (hl : 0 ≤ l) (ha : 7/8 ≤ a) (hc : ∀ r ∈ Icc a 1, 0 ≤ C r)
    (hu : ∀ r ∈ Icc a 1, DifferentiableAt ℝ u r)
    (h : ∀ r ∈ Icc a 1, |radial l r * C r * deriv u r + driftR l r * u r| ≤ G)
    {x : ℝ} (hx : x ∈ Icc a 1) : |u x| ≤ 64/63*G := by
  have hg := (abs_nonneg _).trans (h x hx)
  refine abs_le.mpr ⟨?_,radial_upper hl ha hc hu hg (fun r hr => (abs_le.mp (h r hr)).1) hx⟩
  have hneg : ∀ r ∈ Icc a 1, DifferentiableAt ℝ (fun y => -u y) r := fun r hr => (hu r hr).neg
  have ht := radial_upper hl ha hc hneg hg (fun r hr => by
    rw [deriv.fun_neg]
    linarith only [(abs_le.mp (h r hr)).2]) hx
  change -u x ≤ _ at ht
  linarith

end Submission.Lib.CliffordStripMaximum
