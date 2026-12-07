import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingStability

/-!
# Accumulation points of periodic parameter rays: the odd-period case

At a Mandelbar accumulation point `c₀` of the parameter ray of angle `k / 1023`, the dynamic ray
of that angle lands at a fixed point `p` of `f^10` which is not repelling
(`not_repelling_of_accumulation`) and not attracting (it is a limit of escaping points). If `p`
has odd period (`f^5 p = p`) then `(f^10)'(p) = |G'(p)|^2` is a nonnegative real, hence `1`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- The fifth iterate is `conj ∘ G` with `G` holomorphic. -/
lemma iterate_five_eq_conj (c w : ℂ) :
    (Tantibar c)^[5] w = conj ((fun v => v ^ 2 + conj c) ((Tantibar c)^[4] w)) := by
  rw [show 5 = 4 + 1 by rfl, iterate_succ_apply']
  simp [Tantibar, map_add, map_pow]

lemma differentiable_iterate_four (c : ℂ) : Differentiable ℂ ((Tantibar c)^[4]) := by
  simpa using differentiable_iterate_two_mul c 2

/-- At a fixed point of the fifth iterate the multiplier of the tenth iterate is a
nonnegative real. -/
lemma deriv_iterate_ten_of_five {c p : ℂ} (hp : (Tantibar c)^[5] p = p) :
    ∃ d : ℂ, deriv ((Tantibar c)^[10]) p = (‖d‖ ^ 2 : ℝ) := by
  set G : ℂ → ℂ := fun w => ((Tantibar c)^[4] w) ^ 2 + conj c
  have hGd : Differentiable ℂ G :=
    ((differentiable_iterate_four c).pow 2).add_const _
  have hg : ∀ w, (Tantibar c)^[5] w = conj (G w) := fun w => iterate_five_eq_conj c w
  set Ĝ : ℂ → ℂ := fun z => conj (G (conj z))
  have hĜd : Differentiable ℂ Ĝ := fun z => by
    have := (hGd (conj z)).conj_conj
    rw [Complex.conj_conj] at this
    exact this
  have hF : (Tantibar c)^[10] = Ĝ ∘ G := by
    funext w
    rw [show 10 = 5 + 5 by rfl, iterate_add_apply, hg, hg]
    simp [Ĝ]
  have hGp : G p = conj p := by
    have := hg p; rw [hp] at this
    have := congrArg conj this; simpa using this.symm
  have hderĜ : deriv Ĝ (conj p) = conj (deriv G p) := by
    have h := ((hGd p).hasDerivAt).conj_conj
    exact h.deriv
  refine ⟨deriv G p, ?_⟩
  rw [hF, deriv_comp p (hĜd _) (hGd p), hGp, hderĜ, Complex.conj_mul', ← Complex.ofReal_pow]

/-- Points near an attracting fixed point of `f^10` have bounded orbits. -/
lemma bounded_of_attracting {c p : ℂ} (hp : (Tantibar c)^[10] p = p)
    (hatt : ‖deriv ((Tantibar c)^[10]) p‖ < 1) :
    ∀ᶠ w in 𝓝 p, ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M := by
  set F := (Tantibar c)^[10]
  set q := (1 + ‖deriv F p‖) / 2
  have hq : q < 1 := by simp only [q]; linarith
  have hd : HasDerivAt F (deriv F p) p := (differentiable_iterate_ten c p).hasDerivAt
  -- contraction near `p`
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ w ∈ ball p r, ‖F w - p‖ ≤ q * ‖w - p‖ := by
    have hlo := hd.isLittleO
    have hε : 0 < q - ‖deriv F p‖ := by simp only [q]; linarith
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hlo.def hε)
    refine ⟨r, hr, fun w hw => ?_⟩
    have h1 := hr' hw
    simp only [mem_ofPred_eq] at h1
    have h2 : F w - p = (F w - F p - (w - p) • deriv F p) + (w - p) * deriv F p := by
      rw [hp]; simp [smul_eq_mul]
    rw [h2]
    calc ‖(F w - F p - (w - p) • deriv F p) + (w - p) * deriv F p‖
        ≤ ‖F w - F p - (w - p) • deriv F p‖ + ‖(w - p) * deriv F p‖ := norm_add_le _ _
      _ ≤ (q - ‖deriv F p‖) * ‖w - p‖ + ‖w - p‖ * ‖deriv F p‖ := by
          rw [norm_mul]; exact add_le_add h1 le_rfl
      _ = q * ‖w - p‖ := by ring
  filter_upwards [ball_mem_nhds p hr] with w hw
  have hit : ∀ n, F^[n] w ∈ ball p r := by
    intro n
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [iterate_succ_apply']
      have := hball _ ih
      rw [mem_ball, dist_eq_norm] at ih ⊢
      have hq0 : 0 ≤ q := by simp only [q]; positivity
      calc ‖F (F^[n] w) - p‖ ≤ q * ‖F^[n] w - p‖ := this
        _ ≤ 1 * ‖F^[n] w - p‖ := by gcongr
        _ < r := by simpa using ih
  -- the finitely many intermediate maps are bounded on the closed ball
  have hK : IsCompact (closedBall p r) := isCompact_closedBall p r
  have hbd : ∀ j : ℕ, ∃ B : ℝ, ∀ v ∈ closedBall p r, ‖(Tantibar c)^[j] v‖ ≤ B := by
    intro j
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((continuous_iterate_tantibar j).comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨B, hB⟩
  choose B hB using hbd
  refine ⟨(Finset.range 10).sup' ⟨0, by simp⟩ B, fun n => ?_⟩
  have hn : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
  have hmod : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  rw [hn, add_comm, iterate_add_apply, iterate_mul]
  have hmem : ((Tantibar c)^[10])^[n / 10] w ∈ closedBall p r := ball_subset_closedBall (hit _)
  exact (hB _ _ hmem).trans (Finset.le_sup' B (Finset.mem_range.mpr hmod))

/-- The landing point of a ray of a Mandelbar parameter is not attracting. -/
lemma not_attracting_of_landing {c₀ : ℂ} (hc₀ : c₀ ∈ Mandelbar) {k : ℤ} {p : ℂ}
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p) :
    ¬ ‖deriv ((Tantibar c₀)^[10]) p‖ < 1 := by
  intro hatt
  have hev := hland.eventually (bounded_of_attracting hp hatt)
  obtain ⟨s, hs⟩ := hev.exists_forall_of_atBot
  have hb := hs s le_rfl
  have h0 : green c₀ 0 = 0 := (mem_mandelbar_iff_green c₀).mp hc₀
  have hdom : green c₀ 0 < (1024 : ℝ) ^ s := by
    rw [h0]; exact Real.rpow_pos_of_pos (by norm_num) s
  have hmem := bchart_ray_mem_bdom k hdom
  have hpos : 0 < green c₀ (ray (bchart c₀) k s) := by
    have : green c₀ 0 < green c₀ (ray (bchart c₀) k s) := hmem
    linarith
  exact (green_pos_iff c₀ _).mp hpos hb

/-- **IM2016, Lemma 4.1, odd-period case.** At a Mandelbar accumulation point of the parameter
ray of angle `k / 1023`, if the dynamic ray of that angle lands at a point of odd period, the
landing point is parabolic with multiplier `1` for `f^10`. -/
theorem deriv_eq_one_of_accumulation {c₀ : ℂ} (hc₀ : c₀ ∈ Mandelbar) (k : ℤ) {p : ℂ}
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp5 : (Tantibar c₀)^[5] p = p)
    (hacc : ∃ᶠ a in 𝓝 c₀, a ∉ Mandelbar ∧ ∃ s : ℝ, ppar a = rayPoint k s) :
    deriv ((Tantibar c₀)^[10]) p = 1 := by
  have hp10 : (Tantibar c₀)^[10] p = p := by
    rw [show 10 = 5 + 5 by rfl, iterate_add_apply, hp5, hp5]
  obtain ⟨d, hd⟩ := deriv_iterate_ten_of_five hp5
  have h1 := not_repelling_of_accumulation hc₀ k hland hp10 hacc
  have h2 := not_attracting_of_landing hc₀ hland hp10
  rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1 h2
  push Not at h1 h2
  rw [hd]
  have : ‖d‖ ^ 2 = 1 := le_antisymm h1 h2
  rw [this]; simp

end Submission.Obl.attachment_periodic_access_height
