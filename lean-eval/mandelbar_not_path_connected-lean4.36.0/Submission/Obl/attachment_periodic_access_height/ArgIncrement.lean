import Submission.Port.RealIrreducible
import Mathlib

/-!
# Argument increments along paths

For a continuous path `g : ℝ → ℂ` avoiding `x`, `pincr g x` is the increment over `[0, 1]` of a
continuous logarithm of `g - x`; it does not depend on the logarithm (`pincr_eq`). Moving the
path and the base point by less than the distance between them changes the increment by
explicit principal-logarithm terms (`pincr_eq_of_close`). For a closed chain of three paths
(`g₁` followed by `g₂` followed by `g₃` backwards) these terms telescope, so the total increment
is locally constant in `x` off the paths (`chain_eventually_eq`), vanishes far away
(`chain_eq_zero_of_large`), and vanishes at every point that a preconnected set avoiding the
paths joins to far away points (`chain_eq_zero_of_isPreconnected`). This is the winding number,
used without any Jordan curve theorem.
-/

open Complex Set Filter Topology
open scoped Real

namespace Submission.Obl.attachment_periodic_access_height

/-- Continuous logarithms exist along nonvanishing continuous paths. -/
theorem exists_log_lift {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, exp (L t) = g t := by
  obtain ⟨L, hL, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g, hg⟩ : C(ℝ, ℂ)) (a₀ := (0 : ℝ)) (e₀ := Complex.log (g 0)) (Complex.exp_log (h0 0))
    (fun t => h0 t)
  exact ⟨L, L.continuous, fun t => congrFun hL.2 t⟩

/-- Two continuous logarithms of the same path differ by a constant. -/
theorem log_lift_sub_eq {g : ℝ → ℂ} {L₁ L₂ : ℝ → ℂ} (h₁ : Continuous L₁) (h₂ : Continuous L₂)
    (e₁ : ∀ t, exp (L₁ t) = g t) (e₂ : ∀ t, exp (L₂ t) = g t) (a b : ℝ) :
    L₁ b - L₂ b = L₁ a - L₂ a := by
  have hD : ∀ t, ∃ n : ℤ, L₁ t - L₂ t = n * (2 * π * I) := by
    intro t
    apply Complex.exp_eq_one_iff.mp
    rw [Complex.exp_sub, e₁, ← e₂, div_self (Complex.exp_ne_zero _)]
  choose n hn using hD
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have him : ∀ t, (L₁ t - L₂ t).im / (2 * π) = n t := by
    intro t
    rw [hn t]
    simp
  have hre : ∀ t, (L₁ t - L₂ t).re = 0 := by
    intro t
    rw [hn t]
    simp
  have hcont : Continuous fun t => (L₁ t - L₂ t).im / (2 * π) :=
    (continuous_im.comp (h₁.sub h₂)).div_const _
  have key : n a = n b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : ((n a : ℝ) + 1 / 2) ∈ uIcc ((L₁ a - L₂ a).im / (2 * π))
          ((L₁ b - L₂ b).im / (2 * π)) := by
        rw [him, him]
        have : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast hlt
        exact mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn hmem
      have ht' : (L₁ t - L₂ t).im / (2 * π) = (n a : ℝ) + 1 / 2 := ht
      rw [him] at ht'
      have h2 : ((2 * n t : ℤ) : ℝ) = ((2 * n a + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective h2
      omega
    · have hmem : ((n a : ℝ) - 1 / 2) ∈ uIcc ((L₁ a - L₂ a).im / (2 * π))
          ((L₁ b - L₂ b).im / (2 * π)) := by
        rw [him, him]
        have : (n b : ℝ) + 1 ≤ n a := by exact_mod_cast hlt
        exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn hmem
      have ht' : (L₁ t - L₂ t).im / (2 * π) = (n a : ℝ) - 1 / 2 := ht
      rw [him] at ht'
      have h2 : ((2 * n t + 1 : ℤ) : ℝ) = ((2 * n a : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective h2
      omega
  rw [hn a, hn b, key]

/-- The increment of a continuous logarithm does not depend on the logarithm. -/
theorem log_lift_incr_eq {g : ℝ → ℂ} {L₁ L₂ : ℝ → ℂ} (h₁ : Continuous L₁) (h₂ : Continuous L₂)
    (e₁ : ∀ t, exp (L₁ t) = g t) (e₂ : ∀ t, exp (L₂ t) = g t) (a b : ℝ) :
    L₁ b - L₁ a = L₂ b - L₂ a := by
  have := log_lift_sub_eq h₁ h₂ e₁ e₂ a b
  linear_combination this

open scoped Classical in
/-- The increment over `[0, 1]` of a continuous logarithm of `g - x`. -/
noncomputable def pincr (g : ℝ → ℂ) (x : ℂ) : ℂ :=
  if h : Continuous g ∧ ∀ t, g t ≠ x then
    (exists_log_lift (h.1.sub continuous_const) (fun t => sub_ne_zero.mpr (h.2 t))).choose 1 -
      (exists_log_lift (h.1.sub continuous_const) (fun t => sub_ne_zero.mpr (h.2 t))).choose 0
  else 0

theorem pincr_eq {g : ℝ → ℂ} {x : ℂ} (hg : Continuous g) (hx : ∀ t, g t ≠ x) {L : ℝ → ℂ}
    (hL : Continuous L) (hLe : ∀ t, exp (L t) = g t - x) : pincr g x = L 1 - L 0 := by
  have h : Continuous g ∧ ∀ t, g t ≠ x := ⟨hg, hx⟩
  rw [pincr, dite_eq_left h]
  have hL' := (exists_log_lift (h.1.sub continuous_const)
    (fun t => sub_ne_zero.mpr (h.2 t))).choose_spec
  exact log_lift_incr_eq hL'.1 hL hL'.2 hLe 0 1

lemma mem_slitPlane_of_norm_sub_one_lt {q : ℂ} (hq : ‖q - 1‖ < 1) : q ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.abs_re_le_norm (q - 1)
  rw [sub_re, one_re] at h
  have := (abs_le.mp (h.trans hq.le)).1
  rcases (abs_lt.mp (lt_of_le_of_lt h hq)) with ⟨h1, -⟩
  linarith

/-- Moving the path and the base point by less than their distance changes the increment by
principal logarithms of the endpoint ratios. -/
theorem pincr_eq_of_close {g g' : ℝ → ℂ} {x x' : ℂ} (hg : Continuous g) (hg' : Continuous g')
    (hx : ∀ t, g t ≠ x) (hclose : ∀ t, ‖(g' t - x') - (g t - x)‖ < ‖g t - x‖) :
    pincr g' x' = pincr g x + log ((g' 1 - x') / (g 1 - x)) - log ((g' 0 - x') / (g 0 - x)) := by
  obtain ⟨L, hLc, hLe'⟩ :=
    exists_log_lift (hg.sub continuous_const) (fun t => sub_ne_zero.mpr (hx t))
  have hLe : ∀ t, exp (L t) = g t - x := hLe'
  have hne : ∀ t, g t - x ≠ 0 := fun t => sub_ne_zero.mpr (hx t)
  set q : ℝ → ℂ := fun t => (g' t - x') / (g t - x) with hqdef
  have hq : ∀ t, q t ∈ slitPlane := by
    intro t
    apply mem_slitPlane_of_norm_sub_one_lt
    have : q t - 1 = ((g' t - x') - (g t - x)) / (g t - x) := by
      simp only [hqdef]
      field_simp [hne t]
    rw [this, norm_div, div_lt_one (norm_pos_iff.mpr (hne t))]
    exact hclose t
  have hqc : Continuous q := by
    simp only [hqdef]
    exact (hg'.sub continuous_const).div (hg.sub continuous_const) hne
  have hq0 : ∀ t, q t ≠ 0 := fun t => slitPlane_ne_zero (hq t)
  have hx' : ∀ t, g' t ≠ x' := by
    intro t h
    apply hq0 t
    simp only [hqdef, h, sub_self, zero_div]
  have hL'c : Continuous fun t => L t + log (q t) := hLc.add (hqc.clog hq)
  have hL'e : ∀ t, exp (L t + log (q t)) = g' t - x' := by
    intro t
    rw [Complex.exp_add, hLe, Complex.exp_log (hq0 t)]
    simp only [hqdef]
    field_simp [hne t]
  rw [pincr_eq hg' hx' hL'c hL'e, pincr_eq hg hx hLc hLe]
  simp only [hqdef]
  ring

/-- A constant path has no increment. -/
theorem pincr_const {w x : ℂ} (hw : w ≠ x) : pincr (fun _ => w) x = 0 := by
  rw [pincr_eq continuous_const (fun _ => hw) (L := fun _ => log (w - x)) continuous_const
    (fun _ => Complex.exp_log (sub_ne_zero.mpr hw))]
  ring

/-- A function locally constant at every point of a preconnected set is constant on it. -/
theorem eq_of_isPreconnected_of_eventually_eq {X Y : Type*} [TopologicalSpace X] {Z : Set X}
    (hZ : IsPreconnected Z) {φ : X → Y} (hφ : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, φ y = φ z) {a b : X}
    (ha : a ∈ Z) (hb : b ∈ Z) : φ a = φ b := by
  set U := interior {y | φ y = φ a}
  set V := interior {y | φ y ≠ φ a}
  have hZUV : Z ⊆ U ∪ V := by
    intro z hz
    by_cases h : φ z = φ a
    · left
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hφ z hz] with y hy
      rw [hy, h]
    · right
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hφ z hz] with y hy
      rw [hy]
      exact h
  have hdisj : Z ∩ (U ∩ V) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hU hV
    have h1 : y ∈ {y | φ y = φ a} := interior_subset hU
    have h2 : y ∈ {y | φ y ≠ φ a} := interior_subset hV
    exact h2 h1
  rcases isPreconnected_iff_subset_of_disjoint.mp hZ U V isOpen_interior isOpen_interior hZUV
    hdisj with h | h
  · have h1 : b ∈ {y | φ y = φ a} := interior_subset (h hb)
    exact h1.symm
  · have h1 : a ∈ {y | φ y ≠ φ a} := interior_subset (h ha)
    exact absurd rfl h1

/-- The total increment of the closed chain `g₁ · g₂ · g₃⁻¹`. -/
noncomputable def chain (g₁ g₂ g₃ : ℝ → ℂ) (x : ℂ) : ℂ := pincr g₁ x + pincr g₂ x - pincr g₃ x

section chain

variable {g₁ g₂ g₃ : ℝ → ℂ}

/-- Local constancy of the chain increment off the paths. -/
theorem chain_eq_of_dist (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃)
    (e₁₂ : g₁ 1 = g₂ 0) (e₂₃ : g₂ 1 = g₃ 1) (e₃₁ : g₃ 0 = g₁ 0) {x x' : ℂ} {d : ℝ}
    (hd₁ : ∀ t, d ≤ ‖g₁ t - x‖) (hd₂ : ∀ t, d ≤ ‖g₂ t - x‖) (hd₃ : ∀ t, d ≤ ‖g₃ t - x‖)
    (hx' : ‖x' - x‖ < d) : chain g₁ g₂ g₃ x' = chain g₁ g₂ g₃ x := by
  have hd : 0 < d := lt_of_le_of_lt (norm_nonneg _) hx'
  have hne : ∀ {g : ℝ → ℂ}, (∀ t, d ≤ ‖g t - x‖) → ∀ t, g t ≠ x := by
    intro g hg t h
    have := hg t
    rw [h, sub_self, norm_zero] at this
    linarith
  have hcl : ∀ {g : ℝ → ℂ}, (∀ t, d ≤ ‖g t - x‖) → ∀ t, ‖(g t - x') - (g t - x)‖ < ‖g t - x‖ := by
    intro g hg t
    rw [show (g t - x') - (g t - x) = -(x' - x) by ring, norm_neg]
    exact lt_of_lt_of_le hx' (hg t)
  unfold chain
  rw [pincr_eq_of_close h₁ h₁ (hne hd₁) (hcl hd₁), pincr_eq_of_close h₂ h₂ (hne hd₂) (hcl hd₂),
    pincr_eq_of_close h₃ h₃ (hne hd₃) (hcl hd₃), e₁₂, e₂₃, e₃₁]
  ring

/-- The chain increment vanishes outside a disc containing the paths. -/
theorem chain_eq_zero_of_large (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃)
    (e₁₂ : g₁ 1 = g₂ 0) (e₂₃ : g₂ 1 = g₃ 1) (e₃₁ : g₃ 0 = g₁ 0) {R : ℝ}
    (hR₁ : ∀ t, ‖g₁ t‖ ≤ R) (hR₂ : ∀ t, ‖g₂ t‖ ≤ R) (hR₃ : ∀ t, ‖g₃ t‖ ≤ R) {x : ℂ}
    (hx : R < ‖x‖) : chain g₁ g₂ g₃ x = 0 := by
  have hx0 : (0 : ℂ) ≠ x := by
    intro h
    rw [← h, norm_zero] at hx
    linarith [hR₁ 0, norm_nonneg (g₁ 0)]
  have hcl : ∀ {g : ℝ → ℂ}, (∀ t, ‖g t‖ ≤ R) →
      ∀ t, ‖(g t - x) - ((fun _ : ℝ => (0 : ℂ)) t - x)‖ < ‖(fun _ : ℝ => (0 : ℂ)) t - x‖ := by
    intro g hg t
    simp only [zero_sub, norm_neg, sub_neg_eq_add, sub_add_cancel]
    exact lt_of_le_of_lt (hg t) hx
  have key : ∀ {g : ℝ → ℂ}, Continuous g → (∀ t, ‖g t‖ ≤ R) →
      pincr g x = log ((g 1 - x) / (0 - x)) - log ((g 0 - x) / (0 - x)) := by
    intro g hg hgR
    rw [pincr_eq_of_close continuous_const hg (fun _ => hx0) (hcl hgR), pincr_const hx0]
    ring
  unfold chain
  rw [key h₁ hR₁, key h₂ hR₂, key h₃ hR₃, e₁₂, e₂₃, e₃₁]
  ring

/-- Off a compact set containing the paths, the chain increment is locally constant. -/
theorem chain_eventually_eq (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃)
    (e₁₂ : g₁ 1 = g₂ 0) (e₂₃ : g₂ 1 = g₃ 1) (e₃₁ : g₃ 0 = g₁ 0) {K : Set ℂ} (hK : IsClosed K)
    (hK₁ : ∀ t, g₁ t ∈ K) (hK₂ : ∀ t, g₂ t ∈ K) (hK₃ : ∀ t, g₃ t ∈ K) {x : ℂ} (hx : x ∉ K) :
    ∀ᶠ x' in 𝓝 x, chain g₁ g₂ g₃ x' = chain g₁ g₂ g₃ x := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  have hdist : ∀ y ∈ K, d ≤ ‖y - x‖ := by
    intro y hy
    by_contra h
    push Not at h
    exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact h) hy
  filter_upwards [Metric.ball_mem_nhds x hd] with x' hx'
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  exact chain_eq_of_dist h₁ h₂ h₃ e₁₂ e₂₃ e₃₁ (fun t => hdist _ (hK₁ t))
    (fun t => hdist _ (hK₂ t)) (fun t => hdist _ (hK₃ t)) hx'

/-- A point joined to far away points by a preconnected set avoiding the paths has chain
increment zero. -/
theorem chain_eq_zero_of_isPreconnected (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (h₃ : Continuous g₃) (e₁₂ : g₁ 1 = g₂ 0) (e₂₃ : g₂ 1 = g₃ 1) (e₃₁ : g₃ 0 = g₁ 0) {K : Set ℂ}
    (hK : IsClosed K) (hK₁ : ∀ t, g₁ t ∈ K) (hK₂ : ∀ t, g₂ t ∈ K) (hK₃ : ∀ t, g₃ t ∈ K) {R : ℝ}
    (hR : ∀ y ∈ K, ‖y‖ ≤ R) {Z : Set ℂ} (hZ : IsPreconnected Z) (hZK : Disjoint Z K) {x y : ℂ}
    (hx : x ∈ Z) (hy : y ∈ Z) (hyR : R < ‖y‖) : chain g₁ g₂ g₃ x = 0 := by
  rw [eq_of_isPreconnected_of_eventually_eq hZ (fun z hz => chain_eventually_eq h₁ h₂ h₃ e₁₂ e₂₃
    e₃₁ hK hK₁ hK₂ hK₃ (Set.disjoint_left.mp hZK hz)) hx hy]
  exact chain_eq_zero_of_large h₁ h₂ h₃ e₁₂ e₂₃ e₃₁ (fun t => hR _ (hK₁ t))
    (fun t => hR _ (hK₂ t)) (fun t => hR _ (hK₃ t)) hyR

end chain

end Submission.Obl.attachment_periodic_access_height
