import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingStability
import Submission.Obl.attachment_periodic_access_height.RootSeparation

/-!
# Multipliers of `f_c^10` along a cycle

`F = f_c^10` commutes with `f_c(w) = conj (w² + c̄)`, so `conj ∘ F ∘ conj` is conjugated to `F` by
the holomorphic map `w ↦ w² + c̄`. Hence at an `F`-fixed point `p ≠ 0` the multiplier at `f_c p`
is the complex conjugate of the multiplier at `p` (`deriv_iterate_ten_tantibar_apply`). Since `F`
is even, `F'(0) = 0` (`deriv_iterate_ten_zero`). Consequently the whole `f_c`-orbit of a repelling
`F`-fixed point consists of repelling `F`-fixed points (`repelling_iterate`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma tantibar_eq_conj (c w : ℂ) : Tantibar c w = conj (w ^ 2 + conj c) := by
  show conj w ^ 2 + c = conj (w ^ 2 + conj c)
  simp [map_pow]

/-- `F = f_c^10` is even. -/
lemma iterate_ten_neg (c w : ℂ) : (Tantibar c)^[10] (-w) = (Tantibar c)^[10] w := by
  conv_lhs => rw [Function.iterate_succ_apply]
  conv_rhs => rw [Function.iterate_succ_apply]
  rw [tantibar_neg]

lemma iterate_ten_tantibar_comm (c x : ℂ) :
    (Tantibar c)^[10] (Tantibar c x) = Tantibar c ((Tantibar c)^[10] x) := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- The critical point is critical for `f_c^10`. -/
lemma deriv_iterate_ten_zero (c : ℂ) : deriv ((Tantibar c)^[10]) 0 = 0 := by
  have h : (fun w => (Tantibar c)^[10] (-w)) = (Tantibar c)^[10] := funext (iterate_ten_neg c)
  have h2 := deriv_comp_neg (f := (Tantibar c)^[10]) (x := (0 : ℂ))
  rw [h, neg_zero] at h2
  linear_combination h2 / 2

/-- At an `F`-fixed point `p ≠ 0`, the multiplier at `f_c p` is the conjugate of the multiplier
at `p`. -/
lemma deriv_iterate_ten_tantibar_apply {c p : ℂ} (hp : (Tantibar c)^[10] p = p) (hp0 : p ≠ 0) :
    deriv ((Tantibar c)^[10]) (Tantibar c p) = conj (deriv ((Tantibar c)^[10]) p) := by
  set F := (Tantibar c)^[10] with hFdef
  have hFd : Differentiable ℂ F := differentiable_iterate_ten c
  set h : ℂ → ℂ := fun w => w ^ 2 + conj c with hhdef
  have hhd : ∀ w, HasDerivAt h (2 * w) w := by
    intro w
    have := ((hasDerivAt_id w).pow 2).add_const (conj c)
    simpa [hhdef] using this
  set Ft : ℂ → ℂ := conj ∘ F ∘ conj with hFtdef
  -- `Ft ∘ h = h ∘ F`
  have hcomm : ∀ w, Ft (h w) = h (F w) := by
    intro w
    simp only [hFtdef, Function.comp_apply]
    have h1 : conj (h w) = Tantibar c w := by rw [tantibar_eq_conj]
    rw [h1]
    have h2 : F (Tantibar c w) = Tantibar c (F w) := by
      simp only [hFdef]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [h2, tantibar_eq_conj, conj_conj]
  -- derivatives of both sides at `p`
  have hFt : HasDerivAt Ft (conj (deriv F (conj (h p)))) (h p) := by
    have := (hFd (conj (h p))).hasDerivAt.conj_conj
    simpa [hFtdef] using this
  have hL : HasDerivAt (Ft ∘ h) (conj (deriv F (conj (h p))) * (2 * p)) p :=
    hFt.comp p (hhd p)
  have hR : HasDerivAt (h ∘ F) (2 * F p * deriv F p) p :=
    (hhd (F p)).comp p (hFd p).hasDerivAt
  have heq : Ft ∘ h = h ∘ F := funext hcomm
  rw [heq] at hL
  have := hL.unique hR
  rw [hp] at this
  have hconj : conj (deriv F (conj (h p))) = deriv F p := by
    have h2p : (2 * p : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hp0
    have := this
    field_simp at this
    linear_combination this
  have hhp : conj (h p) = Tantibar c p := by rw [tantibar_eq_conj]
  rw [hhp] at hconj
  rw [← hconj, conj_conj]

/-- The orbit of a repelling `F`-fixed point consists of repelling `F`-fixed points. -/
lemma repelling_iterate {c p : ℂ} (hp : (Tantibar c)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c)^[10]) p‖) (j : ℕ) :
    (Tantibar c)^[10] ((Tantibar c)^[j] p) = (Tantibar c)^[j] p ∧
      1 < ‖deriv ((Tantibar c)^[10]) ((Tantibar c)^[j] p)‖ := by
  induction j with
  | zero => simpa using ⟨hp, hrep⟩
  | succ j ih =>
    obtain ⟨hfix, hr⟩ := ih
    have hne : (Tantibar c)^[j] p ≠ 0 := by
      intro h0
      rw [h0, deriv_iterate_ten_zero, norm_zero] at hr
      linarith
    have hs : (Tantibar c)^[j + 1] p = Tantibar c ((Tantibar c)^[j] p) :=
      Function.iterate_succ_apply' _ _ _
    refine ⟨?_, ?_⟩
    · rw [hs, iterate_ten_tantibar_comm, hfix]
    · rw [hs, deriv_iterate_ten_tantibar_apply hfix hne, norm_conj]
      exact hr

lemma rpow_1024_tenth : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
  rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma conj_rayPoint_sq (k : ℤ) (s : ℝ) :
    conj (rayPoint k s) ^ 2 = rayPoint (-2 * k) (s + 1 / 10) := by
  rw [rayPoint, rayPoint, ← Complex.exp_conj, ← Complex.exp_nat_mul,
    Real.rpow_add (by norm_num), rpow_1024_tenth]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `f_a` maps the ray of angle `k / 1023` onto the ray of angle `-2k / 1023`, shifting time by
`1/10`, wherever the ray is defined (any parameter `a`). -/
theorem tantibar_ray (a : ℂ) (k : ℤ) {s : ℝ} (hs : green a 0 < (1024 : ℝ) ^ s) :
    Tantibar a (ray (bchart a) k s) = ray (bchart a) (-2 * k) (s + 1 / 10) := by
  have hs1 : green a 0 < (1024 : ℝ) ^ (s + 1 / 10) := by
    rw [Real.rpow_add (by norm_num), rpow_1024_tenth]
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 1024 by norm_num) s
    nlinarith [green_nonneg a 0]
  have hm := bchart_ray_mem_bdom k hs
  have hm1 := bchart_ray_mem_bdom (-2 * k) hs1
  have hF : Tantibar a (ray (bchart a) k s) ∈ bdom a := by
    have := iterate_mem_bdom hm 1
    simpa using this
  apply injOn_bott a hF hm1
  rw [bott_tantibar hm, ← bchart_apply, ← bchart_apply]
  unfold ray
  rw [(bchart a).right_inv (rayPoint_mem_bchart_target k hs),
    (bchart a).right_inv (rayPoint_mem_bchart_target (-2 * k) hs1), conj_rayPoint_sq]

end Submission.Obl.attachment_periodic_access_height
