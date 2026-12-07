import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Periodic dynamic rays as periodic escaping accesses

Given a Böttcher conjugacy `b` of the basin of infinity (`Bottcher c b`, the conclusion of the
accepted obligation `root_parabolic_basin_boettcher`), the dynamic ray of angle `k / 1023`,
parametrized by the logarithm of the potential to base `1024`,
`ray b k s = b⁻¹ (exp (1024 ^ s + 2 π i k / 1023))`, satisfies every requirement of a periodic
escaping access (`Access`) except the landing at `z`: it is continuous and injective, consists of
escaping points, `f_c^10 (ray s) = ray (s + 1)`, and for `31 ∤ k` it never meets its image under
`f_c^5` (which is the ray of angle `-32 k / 1023`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The escaping set of `f_c`. -/
def Escaping (c : ℂ) : Set ℂ := {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M)}

/-- A Böttcher conjugacy of the basin of infinity (the conclusion of o067). -/
def Bottcher (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M)} ∧
    b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧
    AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧
    (∀ w : ℂ, w ∈ b.source → b (Tantibar c w) = (starRingEnd ℂ (b w)) ^ 2) ∧
    Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 (1 : ℂ))

/-- Escaping points stay escaping. -/
theorem escaping_tantibar {c w : ℂ} (hw : w ∈ Escaping c) : Tantibar c w ∈ Escaping c := by
  rintro ⟨M, hM⟩
  apply hw
  refine ⟨max M ‖w‖, fun n => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [iterate_succ_apply]
    exact le_trans (hM n) (le_max_left _ _)

theorem escaping_iterate {c w : ℂ} (hw : w ∈ Escaping c) (n : ℕ) :
    (Tantibar c)^[n] w ∈ Escaping c := by
  induction n with
  | zero => simpa using hw
  | succ n ih => rw [iterate_succ_apply']; exact escaping_tantibar ih

namespace Bottcher

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem source_eq (h : Bottcher c b) : b.source = Escaping c := h.1

theorem conj_two (h : Bottcher c b) {w : ℂ} (hw : w ∈ Escaping c) :
    b ((Tantibar c)^[2] w) = b w ^ 4 := by
  have hw' : w ∈ b.source := by rw [h.source_eq]; exact hw
  have hfw : Tantibar c w ∈ b.source := by rw [h.source_eq]; exact escaping_tantibar hw
  rw [iterate_succ_apply', iterate_one, h.2.2.2.2.1 _ hfw, h.2.2.2.2.1 _ hw']
  simp only [map_pow, conj_conj]
  ring

theorem conj_even (h : Bottcher c b) {w : ℂ} (hw : w ∈ Escaping c) (m : ℕ) :
    b ((Tantibar c)^[2 * m] w) = b w ^ (4 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, iterate_add_apply,
      h.conj_two (escaping_iterate hw _), ih, ← pow_mul, pow_succ]

/-- `b ∘ f_c^10 = b ^ 1024`. -/
theorem conj_ten (h : Bottcher c b) {w : ℂ} (hw : w ∈ Escaping c) :
    b ((Tantibar c)^[10] w) = b w ^ 1024 := by
  have := h.conj_even hw 5
  rwa [show 2 * 5 = 10 from rfl, show (4 : ℕ) ^ 5 = 1024 from rfl] at this

/-- `b ∘ f_c^5 = conj (b) ^ 32`. -/
theorem conj_five (h : Bottcher c b) {w : ℂ} (hw : w ∈ Escaping c) :
    b ((Tantibar c)^[5] w) = conj (b w) ^ 32 := by
  have h4 := h.conj_even hw 2
  rw [show 2 * 2 = 4 from rfl, show (4 : ℕ) ^ 2 = 16 from rfl] at h4
  have hw4 : (Tantibar c)^[4] w ∈ b.source := by rw [h.source_eq]; exact escaping_iterate hw 4
  rw [show (5 : ℕ) = 1 + 4 from rfl, iterate_add_apply, iterate_one, h.2.2.2.2.1 _ hw4, h4]
  simp only [map_pow]
  ring

end Bottcher

/-- The point of potential `1024 ^ s` and angle `k / 1023` in Böttcher coordinates. -/
noncomputable def rayPoint (k : ℤ) (s : ℝ) : ℂ :=
  exp (((1024 : ℝ) ^ s : ℝ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I)

theorem norm_rayPoint (k : ℤ) (s : ℝ) : ‖rayPoint k s‖ = Real.exp ((1024 : ℝ) ^ s) := by
  rw [rayPoint, norm_exp]
  simp

theorem one_lt_norm_rayPoint (k : ℤ) (s : ℝ) : 1 < ‖rayPoint k s‖ := by
  rw [norm_rayPoint]
  exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos (by norm_num) s)

theorem continuous_rayPoint (k : ℤ) : Continuous (rayPoint k) := by
  unfold rayPoint
  apply Complex.continuous_exp.comp
  apply Continuous.add _ continuous_const
  exact Complex.continuous_ofReal.comp
    (Real.continuous_const_rpow (by norm_num : (1024 : ℝ) ≠ 0))

theorem rayPoint_injective (k : ℤ) : Injective (rayPoint k) := by
  intro s t hst
  have h := congrArg norm hst
  rw [norm_rayPoint, norm_rayPoint, Real.exp_eq_exp] at h
  exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1024) (by norm_num)).mp h

theorem rayPoint_pow (k : ℤ) (s : ℝ) : rayPoint k s ^ 1024 = rayPoint k (s + 1) := by
  rw [rayPoint, rayPoint, ← Complex.exp_nat_mul]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1024), Real.rpow_one]
  push_cast
  field_simp
  ring

/-- The dynamic ray of angle `k / 1023`. -/
noncomputable def ray (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) : ℂ :=
  b.symm (rayPoint k s)

namespace Bottcher

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem rayPoint_mem_target (h : Bottcher c b) (k : ℤ) (s : ℝ) : rayPoint k s ∈ b.target := by
  rw [h.2.1]
  exact one_lt_norm_rayPoint k s

theorem ray_mem (h : Bottcher c b) (k : ℤ) (s : ℝ) : ray b k s ∈ Escaping c := by
  rw [← h.source_eq]
  exact b.map_target (h.rayPoint_mem_target k s)

theorem b_ray (h : Bottcher c b) (k : ℤ) (s : ℝ) : b (ray b k s) = rayPoint k s :=
  b.right_inv (h.rayPoint_mem_target k s)

theorem continuous_ray (h : Bottcher c b) (k : ℤ) : Continuous (ray b k) :=
  b.continuousOn_symm.comp_continuous (continuous_rayPoint k) (h.rayPoint_mem_target k)

theorem ray_injective (h : Bottcher c b) (k : ℤ) : Injective (ray b k) := by
  intro s t hst
  apply rayPoint_injective k
  rw [← h.b_ray k s, ← h.b_ray k t, hst]

theorem ray_ten (h : Bottcher c b) (k : ℤ) (s : ℝ) :
    (Tantibar c)^[10] (ray b k s) = ray b k (s + 1) := by
  have h1 : (Tantibar c)^[10] (ray b k s) ∈ b.source := by
    rw [h.source_eq]; exact escaping_iterate (h.ray_mem k s) 10
  have h2 : ray b k (s + 1) ∈ b.source := by rw [h.source_eq]; exact h.ray_mem k (s + 1)
  apply b.injOn h1 h2
  rw [h.conj_ten (h.ray_mem k s), h.b_ray, h.b_ray, rayPoint_pow]

theorem ray_disjoint (h : Bottcher c b) {k : ℤ} (hk : ¬ (31 : ℤ) ∣ k) (s t : ℝ) :
    ray b k s ≠ (Tantibar c)^[5] (ray b k t) := by
  intro he
  have h1 := congrArg b he
  rw [h.conj_five (h.ray_mem k t), h.b_ray, h.b_ray] at h1
  -- compare the arguments
  have h2 : rayPoint k s = exp (32 * conj (((1024 : ℝ) ^ t : ℝ) +
      ((2 * π * k / 1023 : ℝ) : ℂ) * I)) := by
    rw [h1, rayPoint, ← Complex.exp_conj, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [rayPoint, Complex.exp_eq_exp_iff_exists_int] at h2
  obtain ⟨m, hm⟩ := h2
  have him := congrArg Complex.im hm
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, conj_re, conj_im, mul_re,
    intCast_re, intCast_im, re_ofNat, im_ofNat] at him
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hkm : (33 * k : ℝ) = 1023 * m := by
    field_simp at him
    nlinarith [him]
  have hkm' : (33 * k : ℤ) = 1023 * m := by exact_mod_cast hkm
  apply hk
  exact ⟨m, by omega⟩

/-- A periodic dynamic ray landing at `z` is a periodic escaping access. -/
theorem access_of_ray (h : Bottcher c b) {k : ℤ} (hk : ¬ (31 : ℤ) ∣ k) {z : ℂ}
    (hland : Tendsto (ray b k) atBot (𝓝 z)) : Access c z (ray b k) :=
  ⟨h.continuous_ray k, h.ray_injective k, hland, h.ray_ten k, fun s => h.ray_mem k s,
    h.ray_disjoint hk⟩

end Bottcher

end Submission.Obl.attachment_periodic_access_height
