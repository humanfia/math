-- Adapted from: here:o043
import Submission.Lib.CliffordTransport
import Submission.Lib.CliffordAngularCenter
import Submission.Lib.CliffordEven
import Submission.Lib.CliffordJets

/-! # Prescribing a signed graph and controlling a physical jet band -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
open Submission.Lib.CliffordJets
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAnchor

variable {ι κ X : Type} {l : Filter ι} {k : Filter κ}

/-- Apply compactness only to indices satisfying a moving constraint. -/
theorem on_compact [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {P Q : ι → X → Prop}
    (h : ∀ {κ : Type} {k : Filter κ} [k.NeBot] {i : κ → ι} {x : κ → X} {y : X},
      Tendsto i k l → y ∈ s → Tendsto x k (𝓝 y) → (∀ᶠ b in k, P (i b) (x b)) →
      ∀ᶠ b in k, Q (i b) (x b)) :
    ∀ᶠ i in l, ∀ x ∈ s, P i x → Q i x := by
  suffices ∀ᶠ z in l ×ˢ 𝓝ˢ s, P z.1 z.2 → Q z.1 z.2 from
    this.curry.mono fun _ hv => hv.self_of_nhdsSet
  apply hs.mem_prod_nhdsSet_of_forall
  intro y hy
  let m := l ×ˢ 𝓝 y ⊓ 𝓟 {z : ι × X | P z.1 z.2}
  change ∀ᶠ z in l ×ˢ 𝓝 y, z ∈ {z : ι × X | P z.1 z.2} → Q z.1 z.2
  rw [← eventually_inf_principal]
  rcases eq_or_neBot m with hm|hm
  · change ∀ᶠ z in m, _
    rw [hm]
    simp
  exact h (tendsto_fst.mono_left inf_le_left) hy (tendsto_snd.mono_left inf_le_left)
    (eventually_inf_principal.mpr (Eventually.of_forall fun _ hp => hp))

theorem crossing {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (ha : f a = 0) (hd : ∀ x ∈ Icc a b, f x = 0 → 0 < deriv f x) : 0 < f b := by
  have hs (x) (hx : x ∈ Icc a b) (hz : f x = 0) : ∀ᶠ t in 𝓝[≠] x, 0 < _root_.slope f x t :=
    (hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_of_deriv_ne_zero (hd x hx hz).ne').hasDerivAt).eventually
        (lt_mem_nhds (hd x hx hz))
  obtain ⟨t,ht,ht',h⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab))).and
    ((hs a ⟨le_rfl,hab.le⟩ ha).filter_mono (nhdsGT_le_nhdsNE a)))).exists
  have ht : a < t := ht
  have ht' : t < b := ht'
  have hf := (slope_pos_iff ht).mp h
  rw [ha] at hf
  by_contra! hb
  let K := Icc t b ∩ f ⁻¹' Iic 0
  have hc' := hc.mono (Icc_subset_Icc_left ht.le)
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x,hx,hm⟩ := hk.exists_isLeast ⟨b,⟨ht'.le,le_rfl⟩,hb⟩
  have htx : t < x := lt_of_le_of_ne hx.1.1 (by
    rintro rfl
    exact hf.not_ge hx.2)
  have hleft : ∀ᶠ u in 𝓝[<] x, 0 < f u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds htx)]
      with u hu hu'
    exact lt_of_not_ge fun he => (show u < x from hu).not_ge
      (hm ⟨⟨(show t < u from hu').le,(show u < x from hu).le.trans hx.1.2⟩,he⟩)
  have hx' : 0 ≤ f x := by
    have hh : Icc t b ∈ 𝓝[<] x := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds htx)]
        with u hu hu' using ⟨(show t < u from hu').le,(show u < x from hu).le.trans hx.1.2⟩
    exact ge_of_tendsto ((hc' x hx.1).mono_of_mem_nhdsWithin hh) (hleft.mono fun _ h => h.le)
  have hx0 : f x = 0 := hx'.antisymm' hx.2
  obtain ⟨u,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and (hleft.and
    ((hs x ⟨ht.le.trans htx.le,hx.1.2⟩ hx0).filter_mono (nhdsLT_le_nhdsNE x)))).exists
  rw [slope_comm] at h₃
  exact (lt_trans h₂ ((slope_pos_iff (show u < x from h₁)).mp h₃)).ne hx0.symm

variable {a : Scalar} {g : ι → Scalar} {d : ι → ℝ}

structure Close (a : Scalar) (g : ι → Scalar) (d : ι → ℝ) (l : Filter ι) : Prop where
  size : Tendsto d l (𝓝 0)
  pos : ∀ᶠ i in l, 0 < d i
  band : ∀ᶠ i in l, Band a (d i) (g i)

theorem Close.comp (h : Close a g d l) {u : κ → ι} (hu : Tendsto u k l) :
    Close a (g ∘ u) (d ∘ u) k := ⟨h.size.comp hu,hu.eventually h.pos,hu.eventually h.band⟩

theorem neighborhood {P : ℝ → Scalar → Prop}
    (h : ∀ {ι : Type} {l : Filter ι} {g : ι → Scalar} {d : ι → ℝ},
      Close a g d l → ∀ᶠ i in l, P (d i) (g i)) :
    ∃ d : ℝ, 0 < d ∧ ∀ g, Band a d g → P d g := by
  let L := (𝓝[>] (0:ℝ)) ×ˢ (⊤ : Filter Scalar)
  let f := L ⊓ 𝓟 {z : ℝ × Scalar | Band a z.1 z.2}
  have ht : Tendsto Prod.fst f (𝓝[>] (0:ℝ)) := tendsto_fst.mono_left inf_le_left
  have hc : Close a Prod.snd Prod.fst f := ⟨ht.mono_right nhdsWithin_le_nhds,
    ht.eventually self_mem_nhdsWithin,eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)⟩
  have he := eventually_inf_principal.mp (h hc)
  obtain ⟨r,hr,hg⟩ := (eventually_mem_nhdsWithin.and he.curry).exists
  exact ⟨r,hr,eventually_top.mp hg⟩

theorem Close.jets (ha : Shape a) (h : Close a g d l) {z : ι → Base} {x : Base}
    (hz : Tendsto z l (𝓝 x)) (hm : ∀ᶠ i in l, z i ∈ domain (g i)) :
    JetTendsto 3 l g a z x := by
  have h' (i : ι) (hi : Band a (d i) (g i) ∧ z i ∈ domain (g i)) :=
    hi.1.2.2 _ hi.2
  choose! w hw using h'
  have he := h.band.and hm
  have hw' : Tendsto w l (𝓝 x) := by
    apply hz.congr_dist
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.size
    · exact Eventually.of_forall fun _ => dist_nonneg
    filter_upwards [he] with i hi
    rw [dist_eq_norm]
    exact (hw i hi).2.1
  refine ⟨he.mono fun _ hi => hi.1.1.1.contDiffAt,ha.smooth.contDiffAt,?_⟩
  intro j hj
  apply ((ha.smooth.continuous_iteratedFDeriv (show (j : WithTop ℕ∞) ≤ ∞ by simp)).tendsto
    x |>.comp hw').congr_dist
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.size
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [he] with i hi
  rw [dist_comm,dist_eq_norm]
  exact (hw i hi).2.2 j hj

theorem Close.mem [l.NeBot] (ha : Shape a) (h : Close a g d l) {z : ι → Base} {x : Base}
    (hz : Tendsto z l (𝓝 x)) (hm : ∀ᶠ i in l, z i ∈ domain (g i)) : x ∈ domain a :=
  ⟨le_of_tendsto_of_tendsto (h.jets ha hz hm).value.abs hz.fst_nhds (hm.mono fun _ hi => hi.1),
    le_of_tendsto (hz.fst_nhds.add (hz.snd_nhds.pow 2)) (hm.mono fun _ hi => hi.2)⟩


variable {u : Scalar} {z : Base} {σ r : ℝ}

theorem box (hz : z ∈ domain u) : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
  have h := (abs_nonneg _).trans hz.1
  have hh := hz.2
  exact ⟨⟨h,by nlinarith⟩,by constructor <;> nlinarith⟩

theorem pole_zero (ha : Shape a) (hz : z ∈ domain a) (hq : z.1 ≤ 0) : z = (0,0) := by
  have hx := le_antisymm hq (box hz).1.1
  have ht := hz.2
  refine Prod.ext hx ?_
  by_contra hn
  have h := ha.pole z.2 (by linarith) hn
  rw [← hx] at h
  exact h ((abs_nonpos_iff.mp (hz.1.trans hq)).trans hx.symm)

theorem side_eq (he : u z = σ*z.1) :
    2*z.2*u z + fderiv ℝ u z (-2*z.2*z.1,z.1) = z.1 * CliffordTransport.slope u z σ := by
  rw [he,show (-2*z.2*z.1,z.1) = z.1 • ((-2*z.2,1) : Base) by
    ext <;> simp; ring,map_smul,smul_eq_mul]
  delta CliffordTransport.slope
  ring

theorem side_pos (ha : Shape a) (hz : z ∈ domain a) (hσ : |σ| = 1) :
    0 < |a z - σ*z.1| + |CliffordTransport.slope a z σ| := by
  by_cases h : a z = σ*z.1
  · apply add_pos_of_nonneg_of_pos (abs_nonneg _)
    apply abs_pos.mpr
    rcases lt_or_ge 0 z.1 with hq|hq
    · have he := ha.side z hz hq (by rw [h,abs_mul,hσ,one_mul,abs_of_pos hq])
      rw [side_eq h] at he
      exact right_ne_zero_of_mul he
    · rw [pole_zero ha hz hq]
      simpa [CliffordTransport.slope] using ha.center
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h)) (abs_nonneg _)

theorem shape_of_guard (hu : SmoothOdd u) (hr : 0 < r) (hg : Guard u r) : Shape u := by
  have h := hu.2 (0,0)
  simp only [turn,neg_zero] at h
  have hz : u (0,0) = 0 := by linarith
  refine ⟨hu.1,hu.2,?_,?_,?_⟩
  · have hc := hr.trans_le ((hg (0,0) (by simp [domain,hz])).2 1 (by simp))
    simpa [hz,CliffordTransport.slope] using hc
  · intro t ht hn he
    exact (mul_pos hr (abs_pos.mpr hn)).not_ge (hg (0,t) (by simp [domain,ht,he])).1
  intro z hd hp he
  obtain ⟨σ,hσ,h⟩ : ∃ σ : ℝ, |σ| = 1 ∧ u z = σ*z.1 := by
    rcases le_total 0 (u z) with h|h
    · exact ⟨1,abs_one,by rw [one_mul,← he,abs_of_nonneg h]⟩
    · exact ⟨-1,by simp,by simp [← he,abs_of_nonpos h]⟩
  rw [side_eq h]
  apply mul_ne_zero hp.ne'
  have hc := hr.trans_le ((hg z hd).2 σ hσ)
  rwa [h,sub_self,abs_zero,zero_add,abs_pos] at hc

theorem pole_bound (hu : SmoothOdd u) (c : ℝ) (hc : |c| = 1)
    (hd : ∀ w ∈ domain u, w.1 ≤ r → r < c * fderiv ℝ u w (0,1))
    (hr : 0 < r) (hz : z ∈ domain u) : r * |z.2| ≤ z.1 := by
  by_contra! hn
  have hq := (box hz).1.1
  have hqr : z.1 ≤ r := hn.le.trans (mul_le_of_le_one_right hr.le (abs_le.mpr (box hz).2))
  have hy := pos_of_mul_pos_right (hq.trans_lt hn) hr.le
  have he : |u (z.1,|z.2|)| ≤ z.1 := by
    rcases le_total 0 z.2 with h|h
    · rw [abs_of_nonneg h]; exact hz.1
    rw [abs_of_nonpos h]
    change |u (turn z)| ≤ _
    rw [hu.2,abs_neg]
    exact hz.1
  let m := z.1 / |z.2|
  have hm : m < r := (div_lt_iff₀ hy).mpr hn
  have hm' : 0 ≤ m := div_nonneg hq hy.le
  have hmz : m * |z.2| = z.1 := div_mul_cancel₀ _ hy.ne'
  let f := fun t : ℝ => c * u (z.1,t) - m*t
  have hf : Continuous f := by
    exact (continuous_const.mul (hu.1.continuous.comp (continuous_const.prodMk continuous_id))).sub
      (continuous_const.mul continuous_id)
  have h0 : f 0 = 0 := by
    have h := hu.2 (z.1,0)
    simp only [turn,neg_zero] at h
    simp [f,show u (z.1,0) = 0 by linarith]
  have hpos : 0 < f |z.2| := by
    apply crossing hy hf.continuousOn h0
    intro t ht ht'
    have htz : (z.1,t) ∈ domain u := by
      constructor
      · change |u (z.1,t)| ≤ z.1
        have h := sub_eq_zero.mp ht'
        simpa only [← h,abs_mul,hc,one_mul] using
          ((congrArg abs h).trans_le (by
            rw [abs_of_nonneg (mul_nonneg hm' ht.1)]
            exact (mul_le_mul_of_nonneg_left ht.2 hm').trans_eq hmz))
      · change z.1 + t^2 ≤ 1
        nlinarith [hz.2,sq_abs z.2,ht.1,ht.2]
    have h := Submission.Lib.CliffordAngularCenter.axis_dt hu.1 z.1 t
    have hh := (h.const_mul c).sub ((hasDerivAt_id' t).const_mul m)
    rw [show deriv f t = _ from hh.deriv,mul_one]
    exact sub_pos.mpr (hm.trans (hd _ htz hqr))
  change 0 < c * u (z.1,|z.2|) - m * |z.2| at hpos
  rw [hmz] at hpos
  have hh := le_abs_self (c * u (z.1,|z.2|))
  rw [abs_mul,hc,one_mul] at hh
  linarith

theorem uniform_domain (P : ι → Base → Prop)
    (h : ∀ {κ : Type} {k : Filter κ} [k.NeBot] {i : κ → ι} {x : κ → Base} {y : Base},
      Tendsto i k l → Tendsto x k (𝓝 y) → (∀ᶠ b in k, x b ∈ domain (g (i b))) →
      ∀ᶠ b in k, P (i b) (x b)) :
    ∀ᶠ i in l, ∀ x ∈ domain (g i), P i x := by
  have he := on_compact (l := l) (P := fun i x => x ∈ domain (g i)) (Q := P)
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)) (fun hi _ hx hm => h hi hx hm)
  exact he.mono fun _ hi x hx => hi x (box hx) hx

theorem Close.side (ha : Shape a) (h : Close a g d l) (hσ : |σ| = 1) :
    ∀ᶠ i in l, ∀ z ∈ domain (g i), d i ≤ |g i z - σ*z.1| + |CliffordTransport.slope (g i) z σ| := by
  apply uniform_domain
  intro κ k _ i x y hi hx hm
  have hh := h.comp hi
  have hJ := hh.jets ha hx hm
  have hD := hJ.differentiate.value
  have hc : Continuous (fun p : (Base →L[ℝ] ℝ) × Base =>
      p.1 (-2*p.2.2,1) + 2*σ*p.2.2) := by fun_prop
  have hsl := (hc.tendsto _).comp (hD.prodMk_nhds hx)
  have ht := (hJ.value.sub (hx.fst_nhds.const_mul σ)).abs.add hsl.abs
  exact (hh.size.eventually_lt ht (side_pos ha (hh.mem ha hx hm) hσ)).mono fun _ h => h.le

theorem Close.guard (ha : Shape a) (h : Close a g d l) :
    ∀ᶠ i in l, Guard (g i) (d i) := by
  obtain ⟨c,hc,hp⟩ : ∃ c : ℝ, |c| = 1 ∧ 0 < c * fderiv ℝ a (0,0) (0,1) := by
    rcases ha.center.lt_or_gt with hn|hn
    · exact ⟨-1,by simp,by simpa⟩
    exact ⟨1,abs_one,by simpa⟩
  have hd : ∀ᶠ i in l, ∀ z ∈ domain (g i), z.1 ≤ d i →
      d i < c * fderiv ℝ (g i) z (0,1) := by
    apply uniform_domain
    intro κ k _ i x y hi hx hm
    have hh := h.comp hi
    have hy := hh.mem ha hx hm
    rcases lt_or_ge 0 y.1 with hq|hq
    · filter_upwards [hh.size.eventually_lt hx.fst_nhds hq] with b hb using
        fun hn => False.elim (hb.not_ge hn)
    have he := pole_zero ha hy hq
    subst y
    exact (hh.size.eventually_lt (((hh.jets ha hx hm).direction (0,1)).value.const_mul c)
      hp).mono fun _ h _ => h
  filter_upwards [h.band,h.pos,hd,h.side ha (σ := 1) (by simp),h.side ha (σ := -1) (by simp)]
    with i hi hp hd h₁ h₂ z hz
  refine ⟨pole_bound hi.1 c hc hd hp hz,?_⟩
  intro σ hσ
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact h₁ z hz
  exact h₂ z hz




section Prescription

open CliffordGaussianReturn hiding chart
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi (Point Q regular_near smooth_eqn)
open Submission.Lib.CliffordStationary hiding defect
open Submission.Lib.CliffordPolynomial (embed)

variable {H : Profile} {p : Point}

/-- The additional terms are zero on the physical level. They give a smooth
positive denominator everywhere off the vertex, without a cutoff radius. -/
def denominator (H : Profile) (p : Point) : ℝ :=
  Q H p + (H p / rad p)^2 + expNegInvGlue (-p.2)

def curvature (H : Profile) (p : Point) : ℝ :=
  mass p * equation 0 H p / (Real.sqrt (denominator H p))^3

theorem denom_pos (hh : Admissible H) (hp : p ≠ 0) : 0 < denominator H p := by
  have hq : 0 ≤ Q H p := dot_nonneg _
  delta denominator
  rcases le_or_gt 0 p.2 with hs|hs
  · apply add_pos_of_pos_of_nonneg _ (expNegInvGlue.nonneg _)
    by_cases h : H p = 0
    · exact add_pos_of_pos_of_nonneg (hh.regular _ hs hp h) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos hq (sq_pos_of_ne_zero (div_ne_zero h (rad_pos hp).ne'))
  exact add_pos_of_nonneg_of_pos (add_nonneg hq (sq_nonneg _))
    (expNegInvGlue.pos_of_pos (neg_pos.mpr hs))

theorem curvature_variation (hh : Admissible H) : Variation (curvature H) := by
  have hv : Variation H := ⟨hh.smooth,hh.homog,hh.blocks,hh.odd⟩
  apply signed_variation
  · intro p hp
    have h := regular_near hh.smooth hp
    have hd : ContDiffAt ℝ ∞ (denominator H) p :=
      ((Q_smooth h.self_of_nhds).add
        ((h.self_of_nhds.div (rad_smooth hp) (rad_pos hp).ne').pow 2)).add
          (expNegInvGlue.contDiff.contDiffAt.comp p contDiffAt_snd.neg)
    have hpos := denom_pos hh hp
    exact (((mass_smooth p).mul (smooth_eqn h)).div
      ((hd.sqrt hpos.ne').pow 3) (pow_ne_zero 3 (Real.sqrt_pos.mpr hpos).ne')).contDiffWithinAt
  · intro S c hc p hp
    have hr : rad (move S c p) = c * rad p := by
      rw [rad_eq (move_pos S hc hp).le,mass_move,rad_eq hp.le,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
    have he : denominator H (move S c p) = denominator H p := by
      delta denominator
      rw [Q_move hv S hc hp,signed hv S c hc p hp,hr,mul_assoc,
        mul_div_mul_left _ _ hc.ne',mul_div_assoc,mul_pow,pow_two S.sign,S.sq,one_mul,
        expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hp.le),
        expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr (move_pos S hc hp).le)]
    delta curvature
    rw [he,mass_move,equation_move hv S hc hp,← mul_div_assoc]
    congr 1
    field_simp
  · have hm : mass 0 = 0 := by delta mass dot; simp
    delta curvature
    rw [hm,zero_mul,zero_div]

theorem curvature_eq (ha : Shape a) (hz : z ∈ domain a) :
    residual a z = curvature (profile a) (chart a z) *
      (Real.sqrt (Q (profile a) (chart a z)))^3 := by
  have hpos : 0 < Q (profile a) (chart a z) :=
    regular ha _ (chart_nonneg hz) (chart_ne hz) (chart_zero hz)
  delta curvature denominator
  rw [chart_mass hz,chart_zero hz,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,
    expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr (chart_nonneg hz)),add_zero,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 3 (Real.sqrt_pos.mpr hpos).ne'),residual_eq ha.smooth hz]


/-- Passing through the two squared radii gives a global odd extension of a trace,
also for graphs with no stationarity or linearized equation. -/
theorem trace_extension (ha : Shape a) (hu : Trace a u) :
    ∃ f, SmoothOdd f ∧ EqOn f u (domain a) := by
  obtain ⟨V,hV,he⟩ := hu
  obtain ⟨B,hB,ho,hb⟩ := CliffordEven.signed_factor _ hV
  let f := fun z : Base => B (z.1 + z.2^2,z.2,-a z)
  refine ⟨f,⟨hB.comp ((contDiff_fst.add (contDiff_snd.pow 2)).prodMk
    (contDiff_snd.prodMk ha.smooth.neg)),?_⟩,?_⟩
  · intro z
    dsimp only [f]
    rw [ha.odd]
    simp only [turn,neg_sq,ho]
  intro z hz
  let x := (chart a z).1
  have hd : dot x x = z.1 + z.2^2 := by rw [dot_q,(chart_q hz).1]; rfl
  have hx : embed x = chart a z := Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hd)
  have hv := hb x (hd.trans_le hz.2)
  rw [hx,hd,show L x = -a z from (chart_q hz).2] at hv
  exact hv.symm.trans (he _ hz).symm

variable {k : Scalar}

/-- Smooth signed data lift by radial extension even on the collapsed orbits. -/
theorem trace_of_smooth (g : Scalar) (hk : SmoothOdd k) : Trace g k := by
  refine ⟨vary k,⟨fun p hp => (vary_smooth hp hk.1.contDiffAt).contDiffWithinAt,?_,?_,?_⟩,?_⟩
  · intro x s hs c hc
    rw [vary,coord_scale x hs hc,rad_rescale x hs hc,mul_assoc,vary]
  · intro x y s hs h
    have hq : q x = q y := congrArg₂ (· + ·) (show A x = A y from h.1) (show B x = B y from h.2.1)
    have hr : rad (x,s) = rad (y,s) := by simp only [rad,CliffordStationary.mass,dot_q,hq,h.2.2]
    simp only [vary,coord,hq,h.2.2,hr]
  · intro x s hs
    have hq : q (swap x) = q x := add_comm (B x) (A x)
    have ht : swap x 4 = -x 4 := rfl
    have hr : rad (swap x,s) = rad (x,s) := by simp only [rad,CliffordStationary.mass,dot_q,hq,ht,neg_sq]
    have hc : coord (swap x,s) = turn (coord (x,s)) := by
      simp only [coord,hq,ht,hr,turn,neg_div]
    rw [vary,vary,hc,hk.2,hr,mul_neg]
  · intro z hz
    rw [vary,chart_coord hz,norm_rad (chart_nonneg hz) (chart_mass hz),one_mul]


theorem trace_iff (ha : Shape a) :
    Trace a u ↔ ∃ f, SmoothOdd f ∧ EqOn f u (domain a) := by
  refine ⟨trace_extension ha,?_⟩
  rintro ⟨f,hf,he⟩
  obtain ⟨V,hV,hf'⟩ := trace_of_smooth a hf
  exact ⟨V,hV,fun z hz => (he hz).symm.trans (hf' _ hz)⟩

theorem prescription (ha : Shape a) : ∃ f, SmoothOdd f ∧ Prescribed f 1 a := by
  let F := curvature (profile a)
  have ht : Trace a (F ∘ chart a) := ⟨F,curvature_variation (admissible ha),fun _ _ => rfl⟩
  obtain ⟨f,hf,he⟩ := trace_extension ha ht
  refine ⟨f,hf,fun z hz => ?_⟩
  delta CliffordGraph.defect
  rw [one_mul,he hz]
  exact sub_eq_zero.mpr (curvature_eq ha hz)

end Prescription

/-- All the geometric and initial conditions of the intrinsic seed can be
met simultaneously for any shaped anchor, with the same positive constant
for the bandwidth and both margins. -/
theorem anchor (ha : Shape a) :
    ∃ (f : Scalar) (η : ℝ), 0 < η ∧ SmoothOdd a ∧ SmoothOdd f ∧ Prescribed f 1 a ∧
      ∀ g, Band a η g → Guard g η := by
  obtain ⟨f,hf,hp⟩ := prescription ha
  obtain ⟨η,hη,h⟩ := neighborhood (a := a) (P := fun d g => Guard g d) (fun h => h.guard ha)
  exact ⟨f,η,hη,⟨ha.smooth,ha.odd⟩,hf,hp,h⟩


section Linear
variable {f k : Scalar} {t b : ℝ}

theorem defect_congr (f : Scalar) (t : ℝ) (hz : z ∈ domain a) (he : a =ᶠ[𝓝 z] u) :
    defect f t a z = defect f t u z := by
  have hc : chart a z = chart u z := by rw [chart,chart,he.eq_of_nhds]
  have ht := (coord_smooth (chart_ne hz)).continuousAt.tendsto
  rw [chart_coord hz] at ht
  have h : profile a =ᶠ[𝓝 (chart a z)] profile u := by
    filter_upwards [ht.eventually he] with x hx
    rw [profile,profile,vary,vary,hx]
  have hg : CliffordProfile.gx (profile a) (chart a z) =
      CliffordProfile.gx (profile u) (chart a z) :=
    funext fun _ => DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) _
  delta defect CliffordJacobi.Q
  rw [residual_congr he,hg,hc]

theorem linearized_of_eq (ha : Shape a) (he : EqOn u k (domain a))
    (hl : Linearized f t a k b) : Linearized f t a u b := by
  intro z hz
  have he' := he.eventuallyEq_of_mem (mem_of_superset ((core_open ha).mem_nhds hz)
    (fun _ hy => core_domain hy))
  refine Eq.trans ?_ (hl z hz)
  apply EventuallyEq.deriv_eq
  filter_upwards [perturbed_domain u hz] with c h
  apply defect_congr _ _ h
  filter_upwards [he'] with y hy
  simp only [Pi.add_apply,Pi.smul_apply,hy]

theorem kernel_iff (ha : Shape a) :
    KernelTest f t a ↔ ∀ k, SmoothOdd k → Linearized f t a k 0 → ∀ z ∈ domain a, k z = 0 := by
  refine ⟨fun h k hk => h k (trace_of_smooth a hk),?_⟩
  intro h k hk hl z hz
  obtain ⟨u,hu,he⟩ := trace_extension ha hk
  exact (he hz).symm.trans (h u hu (linearized_of_eq ha he hl) z hz)

end Linear

section Core
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordAngularProfile
open Submission.Lib.CliffordStrip hiding angular box

theorem change_inverse (a : Scalar) : change (angular a) = a := by
  ext z
  simp [change,total,angular]

/-- A shaped graph is a regular angular graph, up to the choice of sign. -/
theorem regular_angular (ha : Shape a) :
    ∃ σ : ℝ, |σ| = 1 ∧ Regular (σ • angular a) := by
  have hs := angular_smooth ha.smooth
  have h := change_velocity hs (0,0) 1
  rw [change_inverse] at h
  have hn : dt (angular a) (0,0) ≠ 0 := by
    intro he
    apply ha.center
    simpa [total,he] using h
  obtain ⟨σ,hσ,hp⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * dt (angular a) (0,0) := by
    rcases hn.lt_or_gt with h|h
    · exact ⟨-1,by simp,by simpa⟩
    exact ⟨1,abs_one,by simpa⟩
  have hd (y : Plane) : dt (σ • angular a) y = σ * dt (angular a) y := by
    delta dt
    rw [fderiv_const_smul (hs.differentiable (by simp) y)]
    rfl
  refine ⟨σ,hσ,⟨⟨hs.const_smul σ,?_⟩,by rwa [hd],?_⟩⟩
  · intro r t
    have ho := ha.odd (r-t^2,t)
    simp only [turn] at ho
    simp only [Pi.smul_apply,angular,neg_sq,ho,smul_neg,neg_neg]
  intro y hy hr
  let z : Base := (y.1-y.2^2,y.2)
  have he : total z = y := Prod.ext (sub_add_cancel _ _) rfl
  have hu : z ∈ domain a := by
    rw [← change_inverse a,change_domain,he]
    simpa only [strip,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,abs_mul,hσ,one_mul] using hy
  have hq : 0 < z.1 := by
    by_contra! h'
    rw [pole_zero ha hu h'] at he
    rw [← he] at hr
    simp [total] at hr
  have hsq : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have heq : gram (dt (σ • angular a) y) y.1 y.2 ((σ • angular a) y) =
      gram (dt (angular a) y) y.1 y.2 (angular a y) := by
    rw [hd,Pi.smul_apply,smul_eq_mul]
    delta gram
    rw [mul_pow,hsq]
    linear_combination (4 * angular a y * (dt (angular a) y * y.2 - angular a y)) * hsq
  rw [heq]
  apply pos_of_mul_pos_right _ hq.le
  change 0 < (y.1-y.2^2) * _
  rw [gram_split,show angular a y = -a z from rfl,neg_sq]
  change 0 < (z.1 * dt (angular a) y + 2*z.2*(-a z))^2 + 4*y.1*(z.1^2 - a z^2)
  rcases hu.1.eq_or_lt with hz|hz
  · have hv := change_velocity hs z z.1
    rw [change_inverse,he] at hv
    have hk := ha.side z hu hq hz
    rw [hv] at hk
    rw [show z.1^2 - a z^2 = 0 by rw [← hz,sq_abs,sub_self],mul_zero,add_zero]
    exact sq_pos_of_ne_zero (fun h' => hk (by linarith))
  have hl := pow_lt_pow_left₀ hz (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hl
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sub_pos.mpr hl))

theorem core_dense (ha : Shape a) : closure (core a) = domain a := by
  have hc : IsClosed (domain a) :=
    (isClosed_le ha.smooth.continuous.abs continuous_fst).inter
      (isClosed_le (continuous_fst.add (continuous_snd.pow 2)) continuous_const)
  refine Subset.antisymm (closure_minimal (fun _ h => core_domain h) hc) ?_
  obtain ⟨σ,hσ,hr⟩ := regular_angular ha
  let v (y : Plane) : Base := (y.1-y.2^2,y.2)
  have hv : Continuous v := by dsimp only [v]; fun_prop
  have hi (z : Base) : v (total z) = z := Prod.ext (add_sub_cancel_right _ _) rfl
  have ht (y : Plane) : total (v y) = y := Prod.ext (sub_add_cancel _ _) rfl
  have hcl := hr.dense
  simp only [strict,strip,Pi.smul_apply,smul_eq_mul,abs_mul,hσ,one_mul] at hcl
  have hsub : strip (angular a) ⊆ v ⁻¹' closure (core a) := by
    rw [← show closure (strict (angular a)) = strip (angular a) from hcl]
    refine closure_minimal ?_ (isClosed_closure.preimage hv)
    intro y hy
    apply subset_closure
    rw [← change_inverse a,change_core,ht]
    exact hy
  intro z hz
  rw [← change_inverse a,change_domain] at hz
  have hx := hsub hz
  rwa [mem_preimage,hi] at hx

end Core

end Submission.Lib.CliffordAnchor
