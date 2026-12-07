import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Expansion

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The attracting Fatou coordinate

Under `Good G e R1 R K`, the Fatou coordinate on `petal R` is
`phi u = psi u + ∑ₙ (psi (Fⁿ⁺¹ u) - psi (Fⁿ u) - 1) = lim (psi (Fᴺ u) - N)`, where `F = G ∘ G`.
It is holomorphic, `phi ∘ F = phi + 1` and `phi ∘ G = conj ∘ phi + 1/2`.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- `F = G ∘ G`. -/
def Fmap (G : ℂ → ℂ) (u : ℂ) : ℂ := G (G u)

/-- The `n`-th correction term `psi (Fⁿ⁺¹ u) - psi (Fⁿ u) - 1`. -/
noncomputable def dterm (G : ℂ → ℂ) (e : ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  psi e ((Fmap G)^[n + 1] u) - psi e ((Fmap G)^[n] u) - 1

/-- The Fatou coordinate. -/
noncomputable def phi (G : ℂ → ℂ) (e : ℂ) (u : ℂ) : ℂ :=
  psi e u + ∑' n : ℕ, dterm G e n u

section

variable {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}

theorem Good.iterate_mem (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (n : ℕ) :
    (Fmap G)^[n] u ∈ petal R := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.mapsG (h.mapsG ih)

theorem Good.iterate_rho (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (n : ℕ) :
    rho u + n / 2 ≤ rho ((Fmap G)^[n] u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : rho ((Fmap G)^[n] u) + 1 / 2 ≤ rho (Fmap G ((Fmap G)^[n] u)) :=
      h.stepF _ (h.iterate_mem hu n)
    push_cast
    linarith

theorem Good.iterate_norm (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (n : ℕ) :
    (R + n / 2) / 2 ≤ ‖(Fmap G)^[n] u‖ := by
  have h1 := h.iterate_rho hu n
  have h2 := rho_le_two_mul_norm ((Fmap G)^[n] u)
  have h3 : R < rho u := hu
  linarith

theorem Good.iterate_re (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (n : ℕ) :
    u.re + 3 / 4 * n ≤ ((Fmap G)^[n] u).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : ((Fmap G)^[n] u).re + 3 / 4 ≤ (Fmap G ((Fmap G)^[n] u)).re :=
      h.stepF_re _ (half_lt_norm_of_mem_petal (h.iterate_mem hu n)).le
    push_cast
    linarith

/-- The lower bound `(R + n/2)/2` of `‖Fⁿ u‖` tends to infinity. -/
private theorem tendsto_lower_bound (R : ℝ) :
    Tendsto (fun n : ℕ => (R + n / 2) / 2) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  exact (tendsto_atTop_add_const_left _ R h1).atTop_div_const (by norm_num)

theorem Good.tendsto_iterate (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    Tendsto (fun n : ℕ => (Fmap G)^[n] u) atTop (cocompact ℂ) := by
  apply tendsto_cocompact_of_norm
  exact tendsto_atTop_mono (fun n => h.iterate_norm hu n) (tendsto_lower_bound R)

theorem Good.dterm_le (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (n : ℕ) :
    ‖dterm G e n u‖ ≤ 16 * K / ((n : ℝ) + 1) ^ 2 := by
  have hv := h.iterate_mem hu n
  have h1 : dterm G e n u = psi e (G (G ((Fmap G)^[n] u))) - psi e ((Fmap G)^[n] u) - 1 := by
    rw [dterm, Function.iterate_succ_apply']
    rfl
  rw [h1]
  refine (h.delta _ hv).trans ?_
  have h2 := h.iterate_norm hu n
  have hR := h.eight_le
  have hK := h.K_nonneg
  have h3 : ((n : ℝ) + 1) / 4 ≤ ‖(Fmap G)^[n] u‖ := by linarith
  have h4 : 0 < ((n : ℝ) + 1) / 4 := by positivity
  calc K / ‖(Fmap G)^[n] u‖ ^ 2 ≤ K / (((n : ℝ) + 1) / 4) ^ 2 := by
        apply div_le_div_of_nonneg_left hK (by positivity)
        exact pow_le_pow_left₀ h4.le h3 2
    _ = 16 * K / ((n : ℝ) + 1) ^ 2 := by
        field_simp
        ring

theorem summable_bound (K : ℝ) : Summable (fun n : ℕ => 16 * K / ((n : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr h1
  refine (h2.mul_left (16 * K)).congr (fun n => ?_)
  push_cast
  ring

/-- The uniform bound `M` for `phi - psi`. -/
noncomputable def Mbound (K : ℝ) : ℝ := ∑' n : ℕ, 16 * K / ((n : ℝ) + 1) ^ 2

/-- The series defining `phi` converges on the petal. -/
private theorem Good.summable_dterm (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    Summable (fun n : ℕ => dterm G e n u) :=
  Summable.of_norm_bounded (summable_bound K) (fun n => h.dterm_le hu n)

theorem Good.norm_phi_sub_psi_le (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    ‖phi G e u - psi e u‖ ≤ Mbound K := by
  have h1 : phi G e u - psi e u = ∑' n : ℕ, dterm G e n u := by
    rw [phi]
    ring
  rw [h1, Mbound]
  exact tsum_of_norm_bounded (summable_bound K).hasSum (fun n => h.dterm_le hu n)

theorem Mbound_nonneg (h : Good G e R1 R K) : 0 ≤ Mbound K := by
  have hK := h.K_nonneg
  exact tsum_nonneg (fun n => by positivity)

/-- The petal lies in the slit plane. -/
private theorem Good.mem_slitPlane (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    u ∈ slitPlane := by
  have hR := h.eight_le
  have hu' : u ∈ petal (2 * 0) := petal_anti (by linarith) hu
  exact mem_slitPlane_of_mem_petal le_rfl hu' (by simp)

/-- `psi` is holomorphic on the slit plane. -/
private theorem differentiableAt_psi {u : ℂ} (hu : u ∈ slitPlane) :
    DifferentiableAt ℂ (psi e) u := by
  show DifferentiableAt ℂ (fun v => v - (bcoef e : ℂ) * log v) u
  exact differentiableAt_id.sub ((differentiableAt_const _).mul (Complex.differentiableAt_log hu))

/-- The iterates of `F` are holomorphic on the petal. -/
private theorem Good.differentiableAt_iterate (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R)
    (n : ℕ) : DifferentiableAt ℂ ((Fmap G)^[n]) u := by
  induction n with
  | zero =>
    rw [Function.iterate_zero]
    exact differentiableAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    have hF : DifferentiableAt ℂ (Fmap G) ((Fmap G)^[n] u) := h.diffF _ (h.iterate_mem hu n)
    exact hF.comp u ih

/-- Each correction term is holomorphic on the petal. -/
private theorem Good.differentiableAt_dterm (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R)
    (n : ℕ) : DifferentiableAt ℂ (dterm G e n) u := by
  have h1 : DifferentiableAt ℂ (fun v => psi e ((Fmap G)^[n + 1] v)) u :=
    (differentiableAt_psi (h.mem_slitPlane (h.iterate_mem hu (n + 1)))).comp u
      (h.differentiableAt_iterate hu (n + 1))
  have h2 : DifferentiableAt ℂ (fun v => psi e ((Fmap G)^[n] v)) u :=
    (differentiableAt_psi (h.mem_slitPlane (h.iterate_mem hu n))).comp u
      (h.differentiableAt_iterate hu n)
  show DifferentiableAt ℂ (fun v => psi e ((Fmap G)^[n + 1] v) - psi e ((Fmap G)^[n] v) - 1) u
  exact (h1.sub h2).sub_const 1

private theorem Good.differentiableOn_psi (h : Good G e R1 R K) :
    DifferentiableOn ℂ (psi e) (petal R) :=
  fun _ hw => (differentiableAt_psi (h.mem_slitPlane hw)).differentiableWithinAt

theorem Good.differentiableOn_phi (h : Good G e R1 R K) :
    DifferentiableOn ℂ (phi G e) (petal R) := by
  have h1 : DifferentiableOn ℂ (fun w => ∑' n : ℕ, dterm G e n w) (petal R) :=
    differentiableOn_tsum_of_summable_norm (summable_bound K)
      (fun n w hw => (h.differentiableAt_dterm hw n).differentiableWithinAt) (isOpen_petal R)
      (fun n w hw => h.dterm_le hw n)
  exact h.differentiableOn_psi.add h1

/-- `phi - psi` is holomorphic on the petal. -/
theorem Good.differentiableOn_phi_sub_psi (h : Good G e R1 R K) :
    DifferentiableOn ℂ (fun u => phi G e u - psi e u) (petal R) := by
  exact h.differentiableOn_phi.sub h.differentiableOn_psi

theorem Good.phi_F (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    phi G e (G (G u)) = phi G e u + 1 := by
  have hs := h.summable_dterm hu
  have key : ∀ n : ℕ, dterm G e n (G (G u)) = dterm G e (n + 1) u := fun n => rfl
  have h0 : dterm G e 0 u = psi e (G (G u)) - psi e u - 1 := rfl
  rw [phi, phi, hs.tsum_eq_zero_add, h0]
  simp only [key]
  ring

theorem Good.phi_iterate (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (n : ℕ) :
    phi G e ((Fmap G)^[n] u) = phi G e u + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : phi G e (G (G ((Fmap G)^[n] u))) = phi G e ((Fmap G)^[n] u) + 1 :=
      h.phi_F (h.iterate_mem hu n)
    rw [show Fmap G ((Fmap G)^[n] u) = G (G ((Fmap G)^[n] u)) from rfl, h1, ih]
    push_cast
    ring

theorem Good.tendsto_phi (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    Tendsto (fun N : ℕ => psi e ((Fmap G)^[N] u) - N) atTop (𝓝 (phi G e u)) := by
  have hs := h.summable_dterm hu
  have htel : ∀ N : ℕ,
      psi e u + ∑ n ∈ Finset.range N, dterm G e n u = psi e ((Fmap G)^[N] u) - N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, dterm]
      push_cast
      ring
  have h1 := (hs.hasSum.tendsto_sum_nat).const_add (psi e u)
  rw [phi]
  exact h1.congr htel

theorem Good.phi_G (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) :
    phi G e (G u) = conj (phi G e u) + 1 / 2 := by
  have hcomm : ∀ N : ℕ, (Fmap G)^[N] (G u) = G ((Fmap G)^[N] u) := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  have hA := h.tendsto_phi (h.mapsG hu)
  have hη : Tendsto (fun N : ℕ =>
      psi e (G ((Fmap G)^[N] u)) - conj (psi e ((Fmap G)^[N] u)) - 1 / 2) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun N => h.eta _ (h.iterate_mem hu N))
    exact tendsto_const_nhds.div_atTop (tendsto_norm_of_cocompact (h.tendsto_iterate hu))
  have hB : Tendsto (fun N : ℕ => conj (psi e ((Fmap G)^[N] u) - N)) atTop
      (𝓝 (conj (phi G e u))) :=
    (Complex.continuous_conj.tendsto _).comp (h.tendsto_phi hu)
  have hC := (hB.add_const (1 / 2 : ℂ)).add hη
  rw [add_zero] at hC
  refine tendsto_nhds_unique hA (hC.congr (fun N => ?_))
  rw [hcomm N, map_sub, map_natCast]
  ring

end

end Submission.Obl.normalized_fatou_coordinates_five
