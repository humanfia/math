import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherInfinity
import Submission.Obl.characteristic_basin_antiquadratic_cover.Uniformization

/-!
# Extension of the Böttcher coordinate to `{green c · > green c 0}`

In the reciprocal coordinate the Böttcher coordinate is `u * κ u`. A pair `(U, κ)` with the
functional equation `conj (κ (reciprocalMap c u)) = (1 + conj c * u ^ 2) * κ u ^ 2`, the
normalization `κ = exp (- rsum c ·)` near `0` and `‖u * κ u‖ = exp (- green c u⁻¹)` is an
`RBott c U κ`. Starting from the product formula on a small disc, a holomorphic square root
on each simply connected reciprocal pullback extends it one stage further.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap reciprocalPullback
  mem_reciprocalPullback reciprocalPullback_open_simplyConnected reciprocalMap_eq_inv
  reciprocalPullback_zero reciprocalMap_ne_zero)

namespace Submission.Obl.attachment_periodic_access_height

attribute [local simp] cj_zero cj_one norm_cj rorb_zero rorb_at_zero rsum_at_zero rbot_at_zero

/-- A reciprocal Böttcher coordinate `u ↦ u * κ u` on `U`. -/
structure RBott (c : ℂ) (U : Set ℂ) (κ : ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  isPreconnected : IsPreconnected U
  zero_mem : (0 : ℂ) ∈ U
  diff : DifferentiableOn ℂ κ U
  ne_zero : ∀ u ∈ U, κ u ≠ 0
  feq : ∀ u ∈ U, reciprocalMap c u ∈ U →
    conj (κ (reciprocalMap c u)) = (1 + conj c * u ^ 2) * κ u ^ 2
  near : ∀ᶠ u in 𝓝 (0 : ℂ), κ u = Complex.exp (- rsum c u)
  norm : ∀ u ∈ U, u ≠ 0 → ‖u * κ u‖ = Real.exp (- green c u⁻¹)

lemma RBott.at_zero {c : ℂ} {U : Set ℂ} {κ : ℂ → ℂ} (h : RBott c U κ) : κ 0 = 1 := by
  rw [h.near.self_of_nhds]; simp

/-- Restriction to a smaller connected open neighbourhood of `0`. -/
lemma RBott.mono {c : ℂ} {U V : Set ℂ} {κ : ℂ → ℂ} (h : RBott c U κ) (hVU : V ⊆ U)
    (hV : IsOpen V) (hVc : IsPreconnected V) (h0 : (0 : ℂ) ∈ V) : RBott c V κ where
  isOpen := hV
  isPreconnected := hVc
  zero_mem := h0
  diff := h.diff.mono hVU
  ne_zero u hu := h.ne_zero u (hVU hu)
  feq u hu hm := h.feq u (hVU hu) (hVU hm)
  near := h.near
  norm u hu := h.norm u (hVU hu)

/-- Uniqueness: two reciprocal Böttcher coordinates on a connected domain agree. -/
lemma RBott.eqOn {c : ℂ} {U : Set ℂ} {κ₁ κ₂ : ℂ → ℂ} (h₁ : RBott c U κ₁) (h₂ : RBott c U κ₂) :
    EqOn κ₁ κ₂ U :=
  (h₁.diff.analyticOnNhd h₁.isOpen).eqOn_of_preconnected_of_eventuallyEq
    (h₂.diff.analyticOnNhd h₂.isOpen) h₁.isPreconnected h₁.zero_mem
    (h₁.near.mp (h₂.near.mono fun u h2 h1 => h1.trans h2.symm))

/-! ### The base disc -/

lemma reciprocalMap_eq_conj (c u : ℂ) :
    reciprocalMap c u = conj (u ^ 2 / (1 + conj c * u ^ 2)) := by
  simp [reciprocalMap]

lemma one_add_conj_ne_zero {c u : ℂ} (hu : ‖u‖ ≤ rrad c) : 1 + conj c * u ^ 2 ≠ 0 := by
  have := one_add_rorb_term_ne_zero hu 0
  simpa using this

lemma rbase {c : ℂ} {t : ℝ} (ht : Real.exp (-t) ≤ rrad c) :
    RBott c (ball 0 (Real.exp (-t))) (fun u => Complex.exp (- rsum c u)) where
  isOpen := isOpen_ball
  isPreconnected := (convex_ball _ _).isPreconnected
  zero_mem := mem_ball_self (Real.exp_pos _)
  diff := ((differentiableOn_rsum c).mono (ball_subset_ball ht)).neg.cexp
  ne_zero u _ := Complex.exp_ne_zero _
  feq u hu _ := by
    have hu' : ‖u‖ ≤ rrad c := (le_of_lt (mem_ball_zero_iff.mp hu)).trans ht
    have h := rbot_reciprocalMap hu'
    have hd := one_add_conj_ne_zero hu'
    by_cases hu0 : u = 0
    · subst hu0; simp [reciprocalMap]
    have hr : reciprocalMap c u = conj u ^ 2 / (1 + c * conj u ^ 2) := rfl
    have hd' : 1 + c * conj u ^ 2 ≠ 0 := by
      intro h0; apply hd
      have := congrArg conj h0
      simpa using this
    unfold rbot at h
    rw [hr] at h ⊢
    have hc0 : conj u ≠ 0 := by simpa using hu0
    have h2 : conj u ^ 2 * Complex.exp (-rsum c (conj u ^ 2 / (1 + c * conj u ^ 2))) =
        conj u ^ 2 * ((1 + c * conj u ^ 2) * conj (Complex.exp (-rsum c u)) ^ 2) := by
      rw [map_mul, mul_pow, div_mul_eq_mul_div, div_eq_iff hd'] at h
      linear_combination h
    have h' := mul_left_cancel₀ (pow_ne_zero 2 hc0) h2
    rw [h']
    simp only [map_mul, map_add, map_one, map_pow, Complex.conj_conj]
  near := Filter.Eventually.of_forall fun u => rfl
  norm u hu hu0 := by
    have hu' : ‖u‖ ≤ rrad c := (le_of_lt (mem_ball_zero_iff.mp hu)).trans ht
    have hw : escR c ≤ ‖u⁻¹‖ := by
      rw [norm_inv]
      have := rrad_pos c
      unfold rrad at hu'
      rw [le_inv_comm₀ (norm_pos_iff.mpr hu0) (escR_pos c)] at hu'
      exact hu'
    rw [green_eq_neg_log_norm_rbot hw, inv_inv, neg_neg, Real.exp_log]
    · rfl
    · unfold rbot
      exact norm_pos_iff.mpr (mul_ne_zero hu0 (Complex.exp_ne_zero _))

/-! ### One square-root extension step -/

/-- The right-hand side whose square root extends a reciprocal Böttcher coordinate. -/
noncomputable def rH (c : ℂ) (κ : ℂ → ℂ) (u : ℂ) : ℂ :=
  conj (κ (reciprocalMap c u)) / (1 + conj c * u ^ 2)

/-- The square-root extension through one reciprocal pullback. -/
theorem RBott.extend {c : ℂ} {U : Set ℂ} {κ : ℂ → ℂ} (h : RBott c U κ)
    (hgood : ∀ v ∈ U, 1 - c * v ≠ 0) (hsc' : IsSimplyConnected (reciprocalPullback c U))
    (hopen' : IsOpen (reciprocalPullback c U))
    (hsub : U ⊆ reciprocalPullback c U) :
    ∃ κ' : ℂ → ℂ, RBott c (reciprocalPullback c U) κ' ∧ EqOn κ' κ U := by
  set U' := reciprocalPullback c U
  have hmem : ∀ u ∈ U', 1 + c * conj u ^ 2 ≠ 0 ∧ reciprocalMap c u ∈ U :=
    fun u hu => (mem_reciprocalPullback hgood).mp hu
  have hden : ∀ u ∈ U', 1 + conj c * u ^ 2 ≠ 0 := by
    intro u hu h0
    apply (hmem u hu).1
    have := congrArg conj h0
    simpa using this
  -- the function whose square root we take
  have hH : DifferentiableOn ℂ (rH c κ) U' := by
    intro u hu
    have hr := (hmem u hu).2
    have hk : DifferentiableAt ℂ κ (reciprocalMap c u) :=
      (h.diff _ hr).differentiableAt (h.isOpen.mem_nhds hr)
    have hg : DifferentiableAt ℂ (fun v : ℂ => v ^ 2 / (1 + conj c * v ^ 2)) u :=
      (differentiableAt_id.pow 2).div ((differentiableAt_const _).add
        ((differentiableAt_const _).mul (differentiableAt_id.pow 2))) (hden u hu)
    have hcc : DifferentiableAt ℂ ((starRingEnd ℂ) ∘ κ ∘ (starRingEnd ℂ))
        (u ^ 2 / (1 + conj c * u ^ 2)) := by
      have := hk.conj_conj
      rwa [reciprocalMap_eq_conj, Complex.conj_conj] at this
    have hcomp : DifferentiableAt ℂ (fun v => conj (κ (reciprocalMap c v))) u := by
      have := hcc.comp u hg
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
      simp [Function.comp, reciprocalMap_eq_conj]
    have hden' : DifferentiableAt ℂ (fun v : ℂ => 1 + conj c * v ^ 2) u :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
    exact (hcomp.div hden' (hden u hu)).differentiableWithinAt
  have hHne : ∀ u ∈ U', rH c κ u ≠ 0 := by
    intro u hu
    have hk := h.ne_zero _ (hmem u hu).2
    have hk' : conj (κ (reciprocalMap c u)) ≠ 0 := by simpa using hk
    exact div_ne_zero hk' (hden u hu)
  obtain ⟨s, hs, hs2⟩ := Submission.Obl.characteristic_basin_antiquadratic_cover.holomorphic_square_root
    hopen' hsc' hH hHne
  have h0' : (0 : ℂ) ∈ U' := reciprocalPullback_zero h.zero_mem
  have hH0 : rH c κ 0 = 1 := by
    simp only [rH]
    rw [show reciprocalMap c 0 = 0 by simp [reciprocalMap], h.at_zero]
    simp
  have hs0 : s 0 ^ 2 = 1 := by rw [hs2, hH0]
  set κ' : ℂ → ℂ := fun u => s 0 * s u
  have hκ'2 : ∀ u, κ' u ^ 2 = rH c κ u := by
    intro u; simp only [κ']; rw [mul_pow, hs0, one_mul, hs2]
  have hκ'0 : κ' 0 = 1 := by simp only [κ']; rw [← sq, hs0]
  have hκ'd : DifferentiableOn ℂ κ' U' := (differentiableOn_const _).mul hs
  have hκ'ne : ∀ u ∈ U', κ' u ≠ 0 := by
    intro u hu he
    have := hκ'2 u
    rw [he] at this
    exact hHne u hu (by rw [← this]; ring)
  -- agreement with κ on U
  have hagree : EqOn κ' κ U := by
    have hsq : EqOn (κ' ^ 2) (κ ^ 2) U := by
      intro u hu
      simp only [Pi.pow_apply]
      rw [hκ'2]
      have hr := (hmem u (hsub hu)).2
      have hf := h.feq u hu hr
      simp only [rH]
      rw [hf]
      field_simp [hden u (hsub hu)]
    rcases h.isPreconnected.eq_or_eq_neg_of_sq_eq (hκ'd.mono hsub).continuousOn
      h.diff.continuousOn hsq (fun hu => h.ne_zero _ hu) with he | he
    · exact he
    · exfalso
      have := he h.zero_mem
      rw [hκ'0, Pi.neg_apply, h.at_zero] at this
      norm_num at this
  refine ⟨κ', ⟨hopen', hsc'.isPathConnected.isConnected.isPreconnected, h0', hκ'd, hκ'ne,
    ?_, ?_, ?_⟩, hagree⟩
  · intro u hu _
    have hr := (hmem u hu).2
    rw [hagree hr, hκ'2]
    simp only [rH]
    field_simp [hden u hu]
  · exact (h.near.and (h.isOpen.mem_nhds h.zero_mem)).mono fun u hk => (hagree hk.2).trans hk.1
  · intro u hu hu0
    have hr := (hmem u hu).2
    have hr0 : reciprocalMap c u ≠ 0 := reciprocalMap_ne_zero hu0 (hmem u hu).1
    have hn := h.norm _ hr hr0
    rw [reciprocalMap_eq_inv hu0, inv_inv, green_tantibar] at hn
    rw [← reciprocalMap_eq_inv hu0] at hn
    -- compare squares of norms
    have hsqn : ‖u * κ' u‖ ^ 2 = Real.exp (-green c u⁻¹) ^ 2 := by
      rw [← norm_pow, mul_pow, hκ'2]
      simp only [rH]
      rw [norm_mul, norm_div, Complex.norm_conj, norm_pow]
      have hrm : ‖reciprocalMap c u‖ = ‖u‖ ^ 2 / ‖1 + conj c * u ^ 2‖ := by
        rw [reciprocalMap_eq_conj, Complex.norm_conj, norm_div, norm_pow]
      have hd0 : 0 < ‖1 + conj c * u ^ 2‖ := norm_pos_iff.mpr (hden u hu)
      have hu0' : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hk : ‖κ (reciprocalMap c u)‖ * ‖reciprocalMap c u‖ =
          Real.exp (-(2 * green c u⁻¹)) := by
        rw [← hn, norm_mul, mul_comm]
      rw [hrm] at hk
      have he2 : Real.exp (-green c u⁻¹) ^ 2 = Real.exp (-(2 * green c u⁻¹)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [he2, ← hk]
      field_simp
    have h1 : 0 ≤ ‖u * κ' u‖ := norm_nonneg _
    have h2 : 0 ≤ Real.exp (-green c u⁻¹) := (Real.exp_pos _).le
    nlinarith [sq_nonneg (‖u * κ' u‖ - Real.exp (-green c u⁻¹)),
      sq_nonneg (‖u * κ' u‖ + Real.exp (-green c u⁻¹))]

end Submission.Obl.attachment_periodic_access_height
