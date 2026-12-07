import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.root_essential_loop_component_classification.Sectors_Winding

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The band between a unit-periodic curve and its glide reflection

For a continuous `η : ℝ → ℂ` with `η (s + 1) = η s + 1`, the closed loop `exp (2πi η)` in the
punctured plane gives a winding function `wind η ξ ∈ ℤ` on the complement of `range η`. It is
locally constant, `1` above the curve and `0` below it, and it is compatible with the glide
reflection `τ ξ = conj ξ + 1/2`. The band between `η` and `τ ∘ η` is vertically bounded, and a
connected set whose closure meets both a connected set containing `η` and one containing `τ ∘ η`
lies in the band.
-/

open Set Filter Topology Complex
open scoped ComplexConjugate
open Submission.Obl.root_essential_loop_component_classification.SectorsAux

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The covering map of the cylinder `ℂ / ℤ` onto the punctured plane. -/
noncomputable def cyl (ξ : ℂ) : ℂ := exp (2 * Real.pi * I * ξ)

lemma cyl_ne_zero (ξ : ℂ) : cyl ξ ≠ 0 := exp_ne_zero _

lemma continuous_cyl : Continuous cyl := by unfold cyl; fun_prop

lemma cyl_add_int (ξ : ℂ) (n : ℤ) : cyl (ξ + n) = cyl ξ := by
  unfold cyl
  rw [mul_add, exp_add]
  have : exp (2 * Real.pi * I * (n : ℂ)) = 1 := by
    rw [exp_eq_one_iff]; exact ⟨n, by ring⟩
  rw [this, mul_one]

lemma cyl_eq_cyl_iff {ξ ξ' : ℂ} : cyl ξ = cyl ξ' ↔ ∃ n : ℤ, ξ = ξ' + n := by
  constructor
  · intro h
    have h1 : exp (2 * Real.pi * I * (ξ - ξ')) = 1 := by
      unfold cyl at h
      rw [mul_sub, exp_sub, h, div_self (exp_ne_zero _)]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * I) * (ξ - ξ' - n) = 0 := by rw [mul_sub, hn]; ring
    have h3 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have := (mul_eq_zero.mp h2).resolve_left h3
    linear_combination this
  · rintro ⟨n, rfl⟩
    exact cyl_add_int ξ' n

lemma cyl_conj_add_half (ξ : ℂ) : cyl (conj ξ + 1 / 2) = -(conj (cyl ξ))⁻¹ := by
  unfold cyl
  rw [mul_add, exp_add]
  have h1 : exp (2 * Real.pi * I * (1 / 2)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (1 / 2) = Real.pi * I by ring, exp_pi_mul_I]
  have h2 : exp (2 * Real.pi * I * conj ξ) = conj ((exp (2 * Real.pi * I * ξ))⁻¹) := by
    have he : 2 * (Real.pi : ℂ) * I * conj ξ = conj (-(2 * Real.pi * I * ξ)) := by
      simp only [map_neg, map_mul, map_ofNat, conj_ofReal, conj_I]
      ring
    rw [he, exp_conj, exp_neg]
  rw [h1, h2, map_inv₀]
  ring

/-- A continuous unit-periodic curve. -/
structure UnitCurve (η : ℝ → ℂ) : Prop where
  cont : Continuous η
  shift : ∀ s, η (s + 1) = η s + 1

lemma UnitCurve.shift_nat {η : ℝ → ℂ} (h : UnitCurve η) (s : ℝ) (n : ℕ) :
    η (s + n) = η s + n := by
  induction n generalizing s with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, h.shift, ih]
    ring

lemma UnitCurve.shift_int {η : ℝ → ℂ} (h : UnitCurve η) (s : ℝ) (n : ℤ) :
    η (s + n) = η s + n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · push_cast; exact h.shift_nat s k
  · have h1 := h.shift_nat (s - k) k
    push_cast
    rw [sub_add_cancel] at h1
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    linear_combination -h1

lemma UnitCurve.cyl_comp_periodic {η : ℝ → ℂ} (h : UnitCurve η) (s : ℝ) :
    cyl (η (s + 1)) = cyl (η s) := by
  rw [h.shift]; exact_mod_cast cyl_add_int (η s) 1

lemma UnitCurve.mem_range_iff_cyl {η : ℝ → ℂ} (h : UnitCurve η) (ξ : ℂ) :
    ξ ∈ range η ↔ cyl ξ ∈ range (fun s => cyl (η s)) := by
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s, rfl⟩
  · rintro ⟨s, hs⟩
    obtain ⟨n, hn⟩ := cyl_eq_cyl_iff.mp hs
    exact ⟨s - n, by rw [show s - (n : ℝ) = s + ((-n : ℤ) : ℝ) by push_cast; ring,
      h.shift_int, hn]; push_cast; ring⟩

lemma UnitCurve.isCompact_range_cyl {η : ℝ → ℂ} (h : UnitCurve η) :
    IsCompact (range (fun s => cyl (η s))) := by
  have : range (fun s => cyl (η s)) = (fun s => cyl (η s)) '' Icc 0 1 := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    simp only
    rw [Int.fract, show s - (⌊s⌋ : ℝ) = s + ((-⌊s⌋ : ℤ) : ℝ) by push_cast; ring,
      h.shift_int]
    exact cyl_add_int _ _
  rw [this]
  exact isCompact_Icc.image (continuous_cyl.comp h.cont)

lemma UnitCurve.isClosed_range {η : ℝ → ℂ} (h : UnitCurve η) : IsClosed (range η) := by
  have heq : range η = cyl ⁻¹' range (fun s => cyl (η s)) := by
    ext ξ; exact h.mem_range_iff_cyl ξ
  rw [heq]
  exact h.isCompact_range_cyl.isClosed.preimage continuous_cyl

/-- The winding of the loop `exp (2πi η)` around `exp (2πi ξ)`. -/
noncomputable def wind (η : ℝ → ℂ) (ξ : ℂ) : ℤ :=
  windN (fun s => cyl (η s) - cyl ξ) 0 1

lemma UnitCurve.sub_ne {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∉ range η) (s : ℝ) :
    cyl (η s) - cyl ξ ≠ 0 := by
  intro h0
  apply hξ
  rw [h.mem_range_iff_cyl]
  exact ⟨s, sub_eq_zero.mp h0⟩

lemma UnitCurve.wind_eventually {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∉ range η) :
    ∀ᶠ ξ' in 𝓝 ξ, wind η ξ' = wind η ξ := by
  have hw : cyl ξ ∉ closure (range (fun s => cyl (η s))) := by
    rw [h.isCompact_range_cyl.isClosed.closure_eq, ← h.mem_range_iff_cyl]; exact hξ
  have hev := argCh_sub_eventually (γ := fun s => cyl (η s)) (continuous_cyl.comp h.cont) hw
    (a := 0) (b := 1) (by simpa using (h.cyl_comp_periodic 0).symm)
  have hc := (continuous_cyl.tendsto ξ).eventually hev
  filter_upwards [hc] with ξ' hξ'
  unfold wind windN
  rw [hξ']

lemma UnitCurve.isOpen_compl_range {η : ℝ → ℂ} (h : UnitCurve η) : IsOpen (range η)ᶜ :=
  h.isClosed_range.isOpen_compl

/-- The winding function is constant on preconnected sets avoiding the curve. -/
lemma UnitCurve.wind_const {η : ℝ → ℂ} (h : UnitCurve η) {S : Set ℂ} (hS : IsPreconnected S)
    (hSη : Disjoint S (range η)) {ξ ξ' : ℂ} (hξ : ξ ∈ S) (hξ' : ξ' ∈ S) :
    wind η ξ = wind η ξ' := by
  have hc : ContinuousOn (wind η) S := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, nhds_discrete ℤ, tendsto_pure]
    exact h.wind_eventually (Set.disjoint_left.mp hSη hx)
  exact hS.constant hc hξ hξ'


lemma norm_cyl (ξ : ℂ) : ‖cyl ξ‖ = Real.exp (-(2 * Real.pi * ξ.im)) := by
  unfold cyl
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma UnitCurve.cyl_one {η : ℝ → ℂ} (h : UnitCurve η) : cyl (η 1) = cyl (η 0) := by
  have := h.cyl_comp_periodic 0
  simpa only [zero_add] using this

lemma UnitCurve.argCh_cyl {η : ℝ → ℂ} (h : UnitCurve η) :
    argCh (fun s => cyl (η s)) 0 1 = 2 * Real.pi * I := by
  have hηc : Continuous η := h.cont
  rw [argCh_eq (g := fun s => cyl (η s)) (L := fun s => 2 * Real.pi * I * η s) (by fun_prop)
    (fun s => rfl)]
  have := h.shift 0
  simp only [zero_add] at this
  rw [this]; ring

/-- Above the curve the winding is one. -/
lemma UnitCurve.wind_eq_one {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} {m : ℝ} (hm : m < ξ.im)
    (hη : ∀ s, (η s).im ≤ m) : wind η ξ = 1 := by
  set γ : ℝ → ℂ := fun s => cyl (η s) with hγ
  set w := cyl ξ
  have hγc : Continuous γ := continuous_cyl.comp h.cont
  have hlt : ∀ s, ‖w‖ < ‖γ s‖ := by
    intro s
    simp only [w, hγ, norm_cyl]
    apply Real.exp_lt_exp.mpr
    have := hη s
    nlinarith [Real.pi_pos]
  have hγ0 : ∀ s, γ s ≠ 0 := fun s => cyl_ne_zero _
  set q : ℝ → ℂ := fun s => 1 - w / γ s with hq
  have hq1 : ∀ s, ‖q s - 1‖ < 1 := by
    intro s
    simp only [hq, sub_sub_cancel_left, norm_neg, norm_div]
    rw [div_lt_one (norm_pos_iff.mpr (hγ0 s))]
    exact hlt s
  have hqs : ∀ s, q s ∈ slitPlane := fun s => mem_slitPlane_of_norm_sub_one_lt (hq1 s)
  have hqc : Continuous q := continuous_const.sub (continuous_const.div hγc hγ0)
  have hsplit : (fun s => cyl (η s) - cyl ξ) = fun s => γ s * q s := by
    funext s; simp only [hq, γ, w]; field_simp [cyl_ne_zero (η s)]
  have hq0 : ∀ s, q s ≠ 0 := fun s h0 => slitPlane_ne_zero (hqs s) h0
  have harg : argCh (fun s => cyl (η s) - cyl ξ) 0 1 = 2 * Real.pi * I := by
    rw [hsplit, argCh_mul hγc hγ0 hqc hq0, h.argCh_cyl,
      argCh_eq (hqc.clog hqs) (fun s => exp_log (hq0 s))]
    have hq01 : q 1 = q 0 := by
      simp only [hq, γ]
      rw [show (1 : ℝ) = 0 + 1 by ring, h.cyl_comp_periodic]
    rw [hq01, sub_self, add_zero]
  unfold wind
  exact windN_eq_of_argCh (n := 1) (by rw [harg]; push_cast; ring)

/-- Below the curve the winding is zero. -/
lemma UnitCurve.wind_eq_zero {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} {m : ℝ} (hm : ξ.im < m)
    (hη : ∀ s, m ≤ (η s).im) : wind η ξ = 0 := by
  have hM : ∀ t, ‖cyl (η t)‖ ≤ Real.exp (-(2 * Real.pi * m)) := by
    intro t
    rw [norm_cyl]
    apply Real.exp_le_exp.mpr
    have := hη t
    nlinarith [Real.pi_pos]
  have hw : Real.exp (-(2 * Real.pi * m)) < ‖cyl ξ‖ := by
    rw [norm_cyl]
    apply Real.exp_lt_exp.mpr
    nlinarith [Real.pi_pos]
  have := argCh_sub_eq_zero_of_far (γ := fun s => cyl (η s)) (continuous_cyl.comp h.cont) hM hw
    (a := 0) (b := 1) (by simpa using (h.cyl_comp_periodic 0).symm)
  unfold wind
  exact windN_eq_of_argCh (n := 0) (by rw [this]; simp)

lemma UnitCurve.exists_im_bound {η : ℝ → ℂ} (h : UnitCurve η) :
    ∃ H : ℝ, ∀ s, |(η s).im| ≤ H := by
  have hp : Function.Periodic (fun s : ℝ => η s - (s : ℂ)) 1 := by
    intro s; simp only; rw [h.shift]; push_cast; ring
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous one_ne_zero
    (h.cont.sub Complex.continuous_ofReal)).exists_norm_le
  refine ⟨M, fun s => ?_⟩
  have h1 := (Complex.abs_im_le_norm _).trans (hM _ (mem_range_self s))
  simpa using h1

/-- The glide reflection `τ ξ = conj ξ + 1/2`. -/
noncomputable def glide (ξ : ℂ) : ℂ := conj ξ + 1 / 2

/-- The glide-reflected curve. -/
noncomputable def tauCurve (η : ℝ → ℂ) (s : ℝ) : ℂ := glide (η s)

lemma UnitCurve.tau {η : ℝ → ℂ} (h : UnitCurve η) : UnitCurve (tauCurve η) where
  cont := by have hηc : Continuous η := h.cont; unfold tauCurve glide; fun_prop
  shift s := by unfold tauCurve glide; rw [h.shift]; simp only [map_add, map_one]; ring

lemma range_tauCurve (η : ℝ → ℂ) : range (tauCurve η) = glide '' range η := by
  ext ξ; simp [tauCurve]

lemma glide_glide (ξ : ℂ) : glide (glide ξ) = ξ + 1 := by
  unfold glide; simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]; ring

/-- The winding function under the glide reflection. -/
lemma UnitCurve.wind_tau {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∉ range η) :
    wind (tauCurve η) (glide ξ) = 1 - wind η ξ := by
  have hηc : Continuous η := h.cont
  have hcc : Continuous cyl := continuous_cyl
  set w := cyl ξ
  have hne := h.sub_ne hξ
  have hgc : Continuous (fun s => cyl (η s) - cyl ξ) := (hcc.comp hηc).sub continuous_const
  obtain ⟨L₁, hL₁c, hL₁⟩ := exists_log_real hgc hne
  have hW := argCh_eq_windN hgc hne (a := 0) (b := 1) (by simp only [h.cyl_one])
  rw [argCh_eq hL₁c hL₁] at hW
  set Lτ : ℝ → ℂ := fun s => conj (L₁ s - 2 * Real.pi * I * η s - Complex.log w) with hLτ
  have hLτc : Continuous Lτ := by
    simp only [hLτ]; fun_prop
  have hw0 : w ≠ 0 := cyl_ne_zero ξ
  have hexp : ∀ s, exp (Lτ s) = cyl (tauCurve η s) - cyl (glide ξ) := by
    intro s
    simp only [hLτ, tauCurve, glide, cyl_conj_add_half]
    rw [exp_conj, exp_sub, exp_sub, hL₁, exp_log hw0]
    have h1 : exp (2 * Real.pi * I * η s) = cyl (η s) := rfl
    rw [h1]
    have hγs : conj (cyl (η s)) ≠ 0 := (map_ne_zero _).mpr (cyl_ne_zero _)
    have hws : conj w ≠ 0 := (map_ne_zero _).mpr hw0
    simp only [map_div₀, map_sub]
    have hwξ : conj (cyl ξ) = conj w := rfl
    rw [hwξ]
    field_simp
    ring
  have hargτ := argCh_eq hLτc hexp (a := 0) (b := 1)
  have hτ := h.tau
  have hne' := hτ.sub_ne (ξ := glide ξ) (by
    rw [range_tauCurve]
    rintro ⟨ζ, hζ, hgl⟩
    apply hξ
    have : glide (glide ζ) = glide (glide ξ) := by rw [hgl]
    rw [glide_glide, glide_glide] at this
    have hζξ : ζ = ξ := by linear_combination this
    exact hζξ ▸ hζ)
  unfold wind
  apply windN_eq_of_argCh
  rw [hargτ]
  simp only [hLτ]
  have h01 : η 1 = η 0 + 1 := by simpa using h.shift 0
  rw [← map_sub]
  have : L₁ 1 - 2 * Real.pi * I * η 1 - Complex.log w - (L₁ 0 - 2 * Real.pi * I * η 0 -
      Complex.log w) = (L₁ 1 - L₁ 0) - 2 * Real.pi * I := by rw [h01]; ring
  rw [this, hW]
  simp only [map_sub, map_mul, map_intCast, map_ofNat, conj_ofReal, conj_I]
  push_cast
  ring


lemma wind_add_int (η : ℝ → ℂ) (ξ : ℂ) (n : ℤ) : wind η (ξ + n) = wind η ξ := by
  unfold wind; rw [cyl_add_int]

lemma UnitCurve.add_int_mem_range {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∈ range η)
    (n : ℤ) : ξ + n ∈ range η := by
  obtain ⟨s, rfl⟩ := hξ
  exact ⟨s + n, h.shift_int s n⟩

/-- The winding at a closure point equals the value on the set. -/
lemma UnitCurve.wind_closure {η : ℝ → ℂ} (h : UnitCurve η) {S : Set ℂ} (hS : IsPreconnected S)
    (hSη : Disjoint S (range η)) {ξ p : ℂ} (hξ : ξ ∈ S) (hp : p ∈ closure S)
    (hpη : p ∉ range η) : wind η p = wind η ξ := by
  obtain ⟨ξ', hξ', hS'⟩ := (mem_closure_iff_frequently.mp hp).and_eventually
    (h.wind_eventually hpη) |>.exists
  rw [← hS', h.wind_const hS hSη hξ' hξ]

lemma UnitCurve.wind_tau_base {η : ℝ → ℂ} (h : UnitCurve η)
    (hdisj : Disjoint (range η) (range (tauCurve η))) :
    wind (tauCurve η) (η 0) = 1 - wind η (tauCurve η 0) := by
  have hmem : tauCurve η 0 - 1 ∉ range η := by
    intro hm
    have := h.add_int_mem_range hm 1
    push_cast at this
    rw [sub_add_cancel] at this
    exact Set.disjoint_left.mp hdisj this (mem_range_self 0)
  have hg : glide (tauCurve η 0 - 1) = η 0 := by
    unfold tauCurve glide
    simp only [map_sub, map_add, Complex.conj_conj, map_one, map_div₀, map_ofNat]
    ring
  have := h.wind_tau hmem
  rw [hg] at this
  rw [this]
  have h2 := wind_add_int η (tauCurve η 0) (-1)
  push_cast at h2
  rw [← sub_eq_add_neg] at h2
  rw [h2]

/-- The band between `η` and its glide reflection. -/
def band (η : ℝ → ℂ) : Set ℂ :=
  {ξ | ξ ∉ range η ∧ ξ ∉ range (tauCurve η) ∧
    wind η ξ = wind η (tauCurve η 0) ∧ wind (tauCurve η) ξ = wind (tauCurve η) (η 0)}

/-- **The band is vertically bounded.** -/
lemma UnitCurve.band_im_bound {η : ℝ → ℂ} (h : UnitCurve η)
    (hdisj : Disjoint (range η) (range (tauCurve η))) :
    ∃ H : ℝ, ∀ ξ ∈ band η, |ξ.im| ≤ H := by
  obtain ⟨H₁, hH₁⟩ := h.exists_im_bound
  obtain ⟨H₂, hH₂⟩ := h.tau.exists_im_bound
  refine ⟨max H₁ H₂ + 1, fun ξ hξ => ?_⟩
  obtain ⟨-, -, h1, h2⟩ := hξ
  rw [h.wind_tau_base hdisj] at h2
  by_contra hcon
  rw [not_le, lt_abs] at hcon
  rcases hcon with hup | hdown
  · have e1 := h.wind_eq_one (m := max H₁ H₂) (by linarith)
      (fun s => ((le_abs_self _).trans (hH₁ s)).trans (le_max_left _ _))
    have e2 := h.tau.wind_eq_one (ξ := ξ) (m := max H₁ H₂) (by linarith)
      (fun s => ((le_abs_self _).trans (hH₂ s)).trans (le_max_right _ _))
    rw [e1] at h1; rw [e2] at h2; omega
  · have e1 := h.wind_eq_zero (ξ := ξ) (m := -max H₁ H₂) (by linarith)
      (fun s => by linarith [neg_abs_le (η s).im, hH₁ s, le_max_left H₁ H₂])
    have e2 := h.tau.wind_eq_zero (ξ := ξ) (m := -max H₁ H₂) (by linarith)
      (fun s => by linarith [neg_abs_le (tauCurve η s).im, hH₂ s, le_max_right H₁ H₂])
    rw [e1] at h1; rw [e2] at h2; omega

/-- **Mixed sets lie in the band.** A preconnected set avoiding both curves whose closure meets
the closure of a preconnected set containing `η` (and avoiding the reflected curve) and the
closure of one containing the reflected curve (and avoiding `η`), at points off the curves,
lies in the band. -/
lemma UnitCurve.subset_band_of_mixed {η : ℝ → ℂ} (h : UnitCurve η)
    {A B S : Set ℂ} (hA : IsPreconnected A) (hηA : η 0 ∈ A)
    (hAτ : Disjoint A (range (tauCurve η)))
    (hB : IsPreconnected B) (hτB : tauCurve η 0 ∈ B) (hBη : Disjoint B (range η))
    (hS : IsPreconnected S) (hSη : Disjoint S (range η))
    (hSτ : Disjoint S (range (tauCurve η)))
    (hSA : ∃ p ∈ closure S ∩ closure A, p ∉ range (tauCurve η))
    (hSB : ∃ q ∈ closure S ∩ closure B, q ∉ range η) : S ⊆ band η := by
  intro ξ hξ
  obtain ⟨p, ⟨hpS, hpA⟩, hpτ⟩ := hSA
  obtain ⟨q, ⟨hqS, hqB⟩, hqη⟩ := hSB
  refine ⟨Set.disjoint_left.mp hSη hξ, Set.disjoint_left.mp hSτ hξ, ?_, ?_⟩
  · rw [← h.wind_closure hS hSη hξ hqS hqη, h.wind_closure hB hBη hτB hqB hqη]
  · rw [← h.tau.wind_closure hS hSτ hξ hpS hpτ, h.tau.wind_closure hA hAτ hηA hpA hpτ]


lemma glide_injective : Function.Injective glide := by
  intro a b hab
  have := congrArg glide hab
  rw [glide_glide, glide_glide] at this
  linear_combination this

lemma wind_shift_curve (η : ℝ → ℂ) (ξ : ℂ) : wind (fun s => η s + 1) ξ = wind η ξ := by
  unfold wind
  congr 1
  funext s
  simp only
  rw [show η s + 1 = η s + ((1 : ℤ) : ℂ) by norm_num, cyl_add_int]

lemma UnitCurve.band_add_one {η : ℝ → ℂ} (h : UnitCurve η) {ξ : ℂ} (hξ : ξ ∈ band η) :
    ξ + 1 ∈ band η := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  have hm : ∀ {ζ : ℂ} {γ : ℝ → ℂ}, UnitCurve γ → ζ ∉ range γ → ζ + 1 ∉ range γ := by
    intro ζ γ hγ hζ hm
    have := hγ.add_int_mem_range hm (-1)
    push_cast at this
    rw [add_neg_cancel_right] at this
    exact hζ this
  refine ⟨hm h h1, hm h.tau h2, ?_, ?_⟩
  · have := wind_add_int η ξ 1; push_cast at this; rw [this, h3]
  · have := wind_add_int (tauCurve η) ξ 1; push_cast at this; rw [this, h4]

lemma UnitCurve.band_glide {η : ℝ → ℂ} (h : UnitCurve η)
    (hdisj : Disjoint (range η) (range (tauCurve η))) {ξ : ℂ} (hξ : ξ ∈ band η) :
    glide ξ ∈ band η := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  have hττ : tauCurve (tauCurve η) = fun s => η s + 1 := by
    funext s; exact glide_glide (η s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    apply h2
    have : ξ + 1 = tauCurve η s := by
      rw [← glide_glide ξ, ← hs]; rfl
    have hm := h.tau.add_int_mem_range ⟨s, this.symm⟩ (-1)
    push_cast at hm
    rwa [add_neg_cancel_right] at hm
  · rintro ⟨s, hs⟩
    exact h1 ⟨s, glide_injective hs⟩
  · have := h.tau.wind_tau h2
    rw [hττ, wind_shift_curve] at this
    rw [this, h4, h.wind_tau_base hdisj]
    ring
  · rw [h.wind_tau h1, h3, h.wind_tau_base hdisj]

end Submission.Obl.root_characteristic_loop_common_access
