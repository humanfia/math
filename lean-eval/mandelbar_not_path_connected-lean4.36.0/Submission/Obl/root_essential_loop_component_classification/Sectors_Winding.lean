import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Continuous logarithms along curves (helper for `Sectors.lean`)

For `g : ℝ → ℂ` continuous and nowhere zero, `argCh g a b` is the increment from `a` to `b` of a
continuous logarithm of `g` (the "argument change", up to the real part `log ‖g b‖ - log ‖g a‖`).
For closed curves (`g a = g b`) it is `2πi` times the integer `windN g a b`.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification.SectorsAux

noncomputable section

/-- Continuous logarithms exist on simply connected, locally path-connected spaces. -/
theorem exists_continuous_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {g : A → ℂ} (hg : Continuous g) (h0 : ∀ a, g a ≠ 0) :
    ∃ L : A → ℂ, Continuous L ∧ ∀ a, exp (L a) = g a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g, hg⟩ : C(A, ℂ)) (a₀ := a₀) (e₀ := Complex.log (g a₀)) (Complex.exp_log (h0 a₀))
    (fun a => h0 a)
  exact ⟨F, F.continuous, fun a => congrFun hF a⟩

/-- Two continuous logarithms of the same function on a preconnected set differ by a
constant. -/
theorem log_sub_eq_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {L₁ L₂ : X → ℂ} (h₁ : ContinuousOn L₁ S) (h₂ : ContinuousOn L₂ S)
    (he : ∀ x ∈ S, exp (L₁ x) = exp (L₂ x)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    L₁ y - L₁ x = L₂ y - L₂ x := by
  have hd : IsDiscrete ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I) : AddSubgroup ℂ) : Set ℂ) := by
    rw [isDiscrete_iff_discreteTopology]
    exact NormedSpace.discreteTopology_zmultiples _
  have hm : MapsTo (fun t => L₁ t - L₂ t) S
      ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I) : AddSubgroup ℂ) : Set ℂ) := by
    intro t ht
    have h1 : exp (L₁ t - L₂ t) = 1 := by rw [exp_sub, he t ht, div_self (exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by
      show n • _ = L₁ t - L₂ t
      rw [hn, zsmul_eq_mul]⟩
  have := hS.constant_of_mapsTo hd (h₁.sub h₂) hm hx hy
  simp only [Pi.sub_apply] at this
  linear_combination -this

open Classical in
/-- The increment from `a` to `b` of a continuous logarithm of `g` along `ℝ` (`0` if `g` has no
continuous logarithm). -/
def argCh (g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  if h : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = g t then h.choose b - h.choose a else 0

theorem argCh_eq {g : ℝ → ℂ} {L : ℝ → ℂ} (hL : Continuous L) (hLg : ∀ t, exp (L t) = g t)
    (a b : ℝ) : argCh g a b = L b - L a := by
  have h : ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = g t := ⟨L, hL, hLg⟩
  rw [argCh, dite_cond_eq_true (eq_true h)]
  exact log_sub_eq_of_exp_eq isPreconnected_univ h.choose_spec.1.continuousOn hL.continuousOn
    (fun t _ => by rw [h.choose_spec.2 t, hLg t]) trivial trivial

theorem exists_log_real {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = g t :=
  exists_continuous_log hg h0

theorem argCh_eq_on {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) {a b : ℝ}
    {ℓ : ℝ → ℂ} (hℓ : ContinuousOn ℓ (uIcc a b)) (hℓg : ∀ t ∈ uIcc a b, exp (ℓ t) = g t) :
    argCh g a b = ℓ b - ℓ a := by
  obtain ⟨L, hL, hLg⟩ := exists_log_real hg h0
  rw [argCh_eq hL hLg]
  exact log_sub_eq_of_exp_eq isPreconnected_uIcc hL.continuousOn hℓ
    (fun t ht => by rw [hLg t, hℓg t ht]) left_mem_uIcc right_mem_uIcc

theorem argCh_add (g : ℝ → ℂ) (a b c : ℝ) : argCh g a b + argCh g b c = argCh g a c := by
  unfold argCh; split_ifs <;> ring

theorem argCh_swap (g : ℝ → ℂ) (a b : ℝ) : argCh g b a = - argCh g a b := by
  unfold argCh; split_ifs <;> ring

theorem argCh_comp {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (a b : ℝ) : argCh (fun t => g (φ t)) a b = argCh g (φ a) (φ b) := by
  obtain ⟨L, hL, hLg⟩ := exists_log_real hg h0
  rw [argCh_eq hL hLg, argCh_eq (hL.comp hφ) (fun t => hLg (φ t))]
  rfl

theorem argCh_congr {g₁ g₂ : ℝ → ℂ} (hg₁ : Continuous g₁) (h₁ : ∀ t, g₁ t ≠ 0)
    (hg₂ : Continuous g₂) (h₂ : ∀ t, g₂ t ≠ 0) {a b : ℝ} (h : ∀ t ∈ uIcc a b, g₁ t = g₂ t) :
    argCh g₁ a b = argCh g₂ a b := by
  obtain ⟨L, hL, hLg⟩ := exists_log_real hg₂ h₂
  rw [argCh_eq hL hLg]
  exact argCh_eq_on hg₁ h₁ hL.continuousOn (fun t ht => by rw [hLg t, h t ht])

theorem argCh_mul {g₁ g₂ : ℝ → ℂ} (hg₁ : Continuous g₁) (h₁ : ∀ t, g₁ t ≠ 0)
    (hg₂ : Continuous g₂) (h₂ : ∀ t, g₂ t ≠ 0) (a b : ℝ) :
    argCh (fun t => g₁ t * g₂ t) a b = argCh g₁ a b + argCh g₂ a b := by
  obtain ⟨L₁, hL₁, hLg₁⟩ := exists_log_real hg₁ h₁
  obtain ⟨L₂, hL₂, hLg₂⟩ := exists_log_real hg₂ h₂
  rw [argCh_eq hL₁ hLg₁, argCh_eq hL₂ hLg₂,
    argCh_eq (hL₁.add hL₂) (fun t => by simp only [Pi.add_apply, exp_add, hLg₁, hLg₂])]
  simp only [Pi.add_apply]
  ring

theorem argCh_conj {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) (a b : ℝ) :
    argCh (fun t => conj (g t)) a b = conj (argCh g a b) := by
  obtain ⟨L, hL, hLg⟩ := exists_log_real hg h0
  rw [argCh_eq hL hLg, argCh_eq (Complex.continuous_conj.comp hL)
    (fun t => by simp only [Function.comp_apply, Complex.exp_conj, hLg])]
  simp [map_sub]

theorem exp_argCh {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) (a b : ℝ) :
    exp (argCh g a b) = g b / g a := by
  obtain ⟨L, hL, hLg⟩ := exists_log_real hg h0
  rw [argCh_eq hL hLg, exp_sub, hLg, hLg]

/-- The winding number: the increment divided by `2πi`, rounded. -/
def windN (g : ℝ → ℂ) (a b : ℝ) : ℤ := round ((argCh g a b).im / (2 * Real.pi))

theorem windN_eq_of_argCh {g : ℝ → ℂ} {a b : ℝ} {n : ℤ}
    (h : argCh g a b = (n : ℂ) * (2 * Real.pi * I)) : windN g a b = n := by
  unfold windN
  rw [h]
  have : ((n : ℂ) * (2 * Real.pi * I)).im = n * (2 * Real.pi) := by
    simp [Complex.mul_im]
  rw [this, mul_div_assoc, div_self (by positivity), mul_one, round_intCast]

theorem argCh_eq_windN {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) {a b : ℝ}
    (hab : g a = g b) : argCh g a b = (windN g a b : ℂ) * (2 * Real.pi * I) := by
  have h1 : exp (argCh g a b) = 1 := by rw [exp_argCh hg h0, hab, div_self (h0 b)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  rw [windN_eq_of_argCh hn, hn]

theorem mem_slitPlane_of_norm_sub_one_lt {z : ℂ} (hz : ‖z - 1‖ < 1) : z ∈ slitPlane := by
  have := mem_slitPlane_of_norm_lt_one hz
  simpa using this

/-- Local constancy of the winding number in the base point. -/
theorem argCh_sub_eventually {γ : ℝ → ℂ} (hγ : Continuous γ) {w : ℂ}
    (hw : w ∉ closure (range γ)) {a b : ℝ} (hab : γ a = γ b) :
    ∀ᶠ z in 𝓝 w, argCh (fun t => γ t - z) a b = argCh (fun t => γ t - w) a b := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hw
  have hdist : ∀ t, ε ≤ ‖γ t - w‖ := by
    intro t
    by_contra h
    rw [not_le] at h
    have : γ t ∈ Metric.ball w ε := by rw [Metric.mem_ball, dist_eq_norm]; exact h
    exact hball this (subset_closure (mem_range_self t))
  have hne : ∀ t, γ t - w ≠ 0 := fun t h => by
    have := hdist t; rw [h, norm_zero] at this; linarith
  filter_upwards [Metric.ball_mem_nhds w hε] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  set q : ℝ → ℂ := fun t => (γ t - z) / (γ t - w) with hq
  have hq1 : ∀ t, ‖q t - 1‖ < 1 := by
    intro t
    have : q t - 1 = (w - z) / (γ t - w) := by
      simp only [hq]; field_simp [hne t]; ring
    rw [this, norm_div, div_lt_one (norm_pos_iff.mpr (hne t)), ← norm_neg]
    simp only [neg_sub]
    exact lt_of_lt_of_le hz (hdist t)
  have hqc : Continuous q := (hγ.sub continuous_const).div (hγ.sub continuous_const) hne
  have hqs : ∀ t, q t ∈ slitPlane := fun t => mem_slitPlane_of_norm_sub_one_lt (hq1 t)
  have hq0 : ∀ t, q t ≠ 0 := fun t h => slitPlane_ne_zero (hqs t) h
  have hsplit : (fun t => γ t - z) = fun t => (γ t - w) * q t := by
    funext t; simp only [hq]; field_simp [hne t]
  have hc1 : Continuous (fun t => γ t - w) := hγ.sub continuous_const
  rw [hsplit, argCh_mul (g₁ := fun t => γ t - w) hc1 hne hqc hq0]
  have : argCh q a b = 0 := by
    rw [argCh_eq (hqc.clog hqs) (fun t => exp_log (hq0 t))]
    simp [hq, hab]
  rw [this, add_zero]

/-- The winding number around far away points vanishes. -/
theorem argCh_sub_eq_zero_of_far {γ : ℝ → ℂ} (hγ : Continuous γ) {M : ℝ}
    (hM : ∀ t, ‖γ t‖ ≤ M) {w : ℂ} (hw : M < ‖w‖) {a b : ℝ} (hab : γ a = γ b) :
    argCh (fun t => γ t - w) a b = 0 := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith [le_trans (norm_nonneg _) (hM 0)]
  set q : ℝ → ℂ := fun t => 1 - γ t / w with hq
  have hq1 : ∀ t, ‖q t - 1‖ < 1 := by
    intro t
    simp only [hq, sub_sub_cancel_left, norm_neg, norm_div]
    rw [div_lt_one (norm_pos_iff.mpr hw0)]
    exact lt_of_le_of_lt (hM t) hw
  have hqc : Continuous q := continuous_const.sub (hγ.div_const _)
  have hqs : ∀ t, q t ∈ slitPlane := fun t => mem_slitPlane_of_norm_sub_one_lt (hq1 t)
  have hq0 : ∀ t, q t ≠ 0 := fun t h => slitPlane_ne_zero (hqs t) h
  rw [argCh_eq (L := fun t => Complex.log (-w) + Complex.log (q t))
    (continuous_const.add (hqc.clog hqs))
    (fun t => by
      rw [exp_add, exp_log (neg_ne_zero.mpr hw0), exp_log (hq0 t)]
      simp only [hq]; field_simp; ring)]
  simp [hq, hab]

end

end Submission.Obl.root_essential_loop_component_classification.SectorsAux
