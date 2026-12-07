import Submission.Obl.iharm_barycentric_regular.BarycentricAnalysis

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Continuity of the diagonal barycentric envelope under uniform subquadratic growth. -/

open scoped BigOperators Topology
open Set Filter

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An additive formulation of subquadratic spatial growth, uniform on bounded time intervals. -/
def UniformSubquadratic (f : E × ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ A : ℝ,
    ∀ (y : E) (t : ℝ), |t| ≤ T → |f (y, t)| ≤ A + ε * ‖y‖ ^ 2

lemma slice_quadratic_decay {f : E × ℝ → ℝ} (hg : UniformSubquadratic f)
    {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∃ a b : ℝ, 0 < b ∧ ∀ y, f (y, t) - ‖y‖ ^ 2 / (2 * s) ≤ a - b * ‖y‖ ^ 2 := by
  let ε := 1 / (4 * s)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A, hA⟩ := hg (|t| + 1) (by positivity) ε hε
  refine ⟨A, ε, hε, ?_⟩
  intro y
  have h := (le_abs_self (f (y, t))).trans (hA y t (by linarith))
  have heq : ‖y‖ ^ 2 / (2 * s) = 2 * ε * ‖y‖ ^ 2 := by
    dsimp [ε]
    field_simp <;> ring
  rw [heq]
  linarith

lemma continuous_diagonal_barycentric_subtype {f : E × ℝ → ℝ}
    (hc : Continuous f) (hg : UniformSubquadratic f) :
    Continuous (fun q : {t : ℝ // 0 < t} × E =>
      barycentricEnvelope q.1.val (fun y => f (y, q.1.val)) q.2) := by
  let G : {t : ℝ // 0 < t} → E → ℝ := fun t y => f (y, t.val) - ‖y‖ ^ 2 / (2 * t.val)
  have hden : ∀ q : {t : ℝ // 0 < t} × E, 2 * q.1.val ≠ 0 :=
    fun q => (mul_pos (by norm_num : (0 : ℝ) < 2) q.1.property).ne'
  have hGc : Continuous (Function.uncurry G) := by
    dsimp [G, Function.uncurry]
    exact (hc.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).sub
      (((continuous_norm.comp continuous_snd).pow 2).div
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) hden)
  have heq : (fun q : {t : ℝ // 0 < t} × E =>
      barycentricEnvelope q.1.val (fun y => f (y, q.1.val)) q.2) =
      fun q => dualValue (G q.1) q.2 + ‖q.2‖ ^ 2 / (2 * q.1.val) := by
    funext q
    exact barycentricEnvelope_eq_dualValue (hc.comp (continuous_id.prodMk continuous_const))
      (slice_quadratic_decay hg q.1.property q.1.val) q.2
  rw [heq]
  apply Continuous.add
  · rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    have ht₀ : 0 < t₀.val := t₀.property
    apply continuousAt_dualValue_family hGc t₀ x₀
    let ε := 1 / (8 * t₀.val)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨A, hA⟩ := hg (2 * t₀.val + 1) (by positivity) ε hε
    let U : Set {t : ℝ // 0 < t} := {t | t₀.val / 2 < t.val ∧ t.val < 2 * t₀.val}
    have hU : U ∈ 𝓝 t₀ := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      · exact ⟨by linarith [t₀.property], by linarith [t₀.property]⟩
    refine ⟨U, hU, A, ε, -A - (ε + 1 / t₀.val) * (‖x₀‖ + 2) ^ 2, hε, ?_⟩
    intro t ht
    have ht0 := t.property
    have htlo : t₀.val < 2 * t.val := by linarith [ht.1]
    have hthi : 2 * t.val < 4 * t₀.val := by linarith [ht.2]
    have htT : |t.val| ≤ 2 * t₀.val + 1 := by rw [abs_of_pos ht0]; linarith [ht.2]
    have hcoeflo : 2 * ε ≤ 1 / (2 * t.val) := by
      have h := one_div_le_one_div_of_le (by positivity : 0 < 2 * t.val) hthi.le
      have he : 2 * ε = 1 / (4 * t₀.val) := by dsimp [ε]; field_simp <;> ring
      rwa [← he] at h
    have hcoefhi : 1 / (2 * t.val) ≤ 1 / t₀.val :=
      one_div_le_one_div_of_le t₀.property htlo.le
    constructor
    · intro y
      have hy := (le_abs_self (f (y, t.val))).trans (hA y t.val htT)
      have hp := mul_le_mul_of_nonneg_right hcoeflo (sq_nonneg ‖y‖)
      dsimp [G]
      have he : (1 / (2 * t.val)) * ‖y‖ ^ 2 = ‖y‖ ^ 2 / (2 * t.val) := by ring
      rw [he] at hp
      linarith
    · intro y hy
      have hy2 : ‖y‖ ^ 2 ≤ (‖x₀‖ + 2) ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg x₀]
      have hylow := (neg_le_of_abs_le (hA y t.val htT))
      have hεr := mul_le_mul_of_nonneg_left hy2 hε.le
      have hpr := mul_le_mul hcoefhi hy2 (sq_nonneg _) (by positivity : 0 ≤ 1 / t₀.val)
      have he : (1 / (2 * t.val)) * ‖y‖ ^ 2 = ‖y‖ ^ 2 / (2 * t.val) := by ring
      rw [he] at hpr
      dsimp [G]
      linarith
  · exact ((continuous_norm.comp continuous_snd).pow 2).div
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) hden

lemma continuousOn_diagonal_barycentric {f : E × ℝ → ℝ}
    (hc : Continuous f) (hg : UniformSubquadratic f) :
    ContinuousOn (fun z : E × ℝ => barycentricEnvelope z.2 (fun y => f (y, z.2)) z.1)
      {z | 0 < z.2} := by
  rw [continuousOn_iff_continuous_restrict]
  have h := continuous_diagonal_barycentric_subtype hc hg
  have hmap : Continuous (fun z : {z : E × ℝ // 0 < z.2} =>
      ((⟨z.val.2, z.property⟩ : {t : ℝ // 0 < t}), z.val.1)) := by fun_prop
  exact h.comp hmap

end Submission.Obl.iharm_barycentric_regular
