import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.IntBasis

/-!
# The source bound for the differentiated chart equation (helpers for the interior estimates)

For `u` smooth on `Ω` with `|u| ≤ C₀`, `‖Dⁱu‖ ≤ K₀` for `i < m` and `|lapOp u| ≤ Λ` at `z`, the
`m`-th derivative of `V = k + e^{-2u}(lapOp u - κ)` differs from `e^{-2u}` times the principal
part applied to the components of `Dᵐu` by at most `K (1 + ‖Dᵐu‖ + ‖Dᵐ⁺¹u‖)`.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Scalar

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Set E}

theorem int_contDiffOn_dd (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (v : E) :
    ContDiffOn ℝ ∞ (dd f v) Ω :=
  int_contDiffOn_fderiv_apply hΩ hf v

theorem int_norm_iteratedFDeriv_dd (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {z : E} (hz : z ∈ Ω) (v : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (dd f v) z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f z‖ :=
  int_norm_iteratedFDeriv_fderiv_apply hΩ hf hz v n

theorem int_norm_iteratedFDeriv_dd_dd (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {z : E} (hz : z ∈ Ω) (v w : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (dd (dd f v) w) z‖ ≤ ‖w‖ * (‖v‖ * ‖iteratedFDeriv ℝ (n + 2) f z‖) := by
  refine (int_norm_iteratedFDeriv_dd hΩ (int_contDiffOn_dd hΩ hf v) hz w n).trans ?_
  exact mul_le_mul_of_nonneg_left (int_norm_iteratedFDeriv_dd hΩ hf hz v (n + 1)) (norm_nonneg _)

theorem int_iteratedFDeriv_sub (hΩ : IsOpen Ω) {f g : E → G} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f y - g y) z =
      iteratedFDeriv ℝ n f z - iteratedFDeriv ℝ n g z :=
  iteratedFDeriv_sub_apply (int_contDiffAt_of_open hΩ hf hz n) (int_contDiffAt_of_open hΩ hg hz n)

theorem int_iteratedFDeriv_sum {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω) {f : ι → E → G}
    (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => ∑ k ∈ s, f k y) z = ∑ k ∈ s, iteratedFDeriv ℝ n (f k) z :=
  iteratedFDeriv_fun_sum_apply (fun k hk => int_contDiffAt_of_open hΩ (hf k hk) hz n)

theorem int_norm_iteratedFDeriv_sub_le (hΩ : IsOpen Ω) {f g : E → G} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y - g y) z‖ ≤
      ‖iteratedFDeriv ℝ n f z‖ + ‖iteratedFDeriv ℝ n g z‖ := by
  rw [int_iteratedFDeriv_sub hΩ hf hg hz n]
  exact norm_sub_le _ _

theorem int_norm_iteratedFDeriv_sum_le {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω)
    {f : ι → E → G} (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ k ∈ s, f k y) z‖ ≤
      ∑ k ∈ s, ‖iteratedFDeriv ℝ n (f k) z‖ := by
  rw [int_iteratedFDeriv_sum s hΩ hf hz n]
  exact norm_sum_le _ _

theorem int_leibniz_bound_mul (hΩ : IsOpen Ω) {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) (M : ℝ)
    (hM : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n - i) g z‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) z‖ ≤ 2 ^ n * M :=
  int_leibniz_bound hΩ hf hg hz n M hM

theorem int_leibniz_rem_mul (hΩ : IsOpen Ω) {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {z : E} (hz : z ∈ Ω) (n : ℕ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n - i) g z‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) z - f z • iteratedFDeriv ℝ n g z‖ ≤ 2 ^ n * M :=
  int_leibniz_rem hΩ hf hg hz n M hM0 hM

/-! ### The exponential factor `e^{-2u}` -/

theorem int_contDiffOn_exp {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * u y)) Ω :=
  (contDiffOn_const.mul hu).exp

theorem int_fderiv_exp (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {y : E}
    (hy : y ∈ Ω) :
    fderiv ℝ (fun y => Real.exp (-2 * u y)) y = (-2 * Real.exp (-2 * u y)) • fderiv ℝ u y := by
  have hd := int_differentiableAt_of_open hΩ hu hy
  rw [((hd.hasFDerivAt.const_mul (-2 : ℝ)).exp).fderiv, smul_smul, mul_comm]

theorem int_exp_rec (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {z : E} (hz : z ∈ Ω)
    (n : ℕ) (M : ℝ)
    (hM : ∀ i ≤ n, (2 * ‖iteratedFDeriv ℝ i (fun y => Real.exp (-2 * u y)) z‖) *
      ‖iteratedFDeriv ℝ (n - i + 1) u z‖ ≤ M) :
    ‖iteratedFDeriv ℝ (n + 1) (fun y => Real.exp (-2 * u y)) z‖ ≤ 2 ^ n * M := by
  have hF := int_contDiffOn_exp (Ω := Ω) hu
  rw [← norm_iteratedFDeriv_fderiv]
  have hcongr : iteratedFDeriv ℝ n (fderiv ℝ (fun y => Real.exp (-2 * u y))) z =
      iteratedFDeriv ℝ n (fun y => (-2 * Real.exp (-2 * u y)) • fderiv ℝ u y) z :=
    int_iteratedFDeriv_congr hΩ (fun y hy => int_fderiv_exp hΩ hu hy) hz n
  rw [hcongr]
  apply int_leibniz_bound hΩ (contDiffOn_const.mul hF) (int_contDiffOn_fderiv hΩ hu) hz n M
  intro i hi
  have h1 : ‖iteratedFDeriv ℝ i (fun y => -2 * Real.exp (-2 * u y)) z‖ =
      2 * ‖iteratedFDeriv ℝ i (fun y => Real.exp (-2 * u y)) z‖ := by
    have := int_norm_iteratedFDeriv_const_smul hΩ hF hz (-2) i
    simpa using this
  have h2 : ‖iteratedFDeriv ℝ (n - i) (fderiv ℝ u) z‖ = ‖iteratedFDeriv ℝ (n - i + 1) u z‖ :=
    norm_iteratedFDeriv_fderiv
  rw [h1, h2]
  exact hM i hi

theorem int_exp_low (C₀ K : ℝ) (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (Ω : Set E) (u : E → ℝ) (z : E),
    IsOpen Ω → ContDiffOn ℝ ∞ u Ω → z ∈ Ω → |u z| ≤ C₀ →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i u z‖ ≤ K) →
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => Real.exp (-2 * u y)) z‖ ≤ c := by
  induction n with
  | zero =>
    refine ⟨Real.exp (2 * C₀), (Real.exp_pos _).le, ?_⟩
    intro Ω u z hΩ hu hz hu0 hK j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hu0).1
    linarith
  | succ n ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    refine ⟨max c (2 ^ n * (2 * c * K)), le_max_of_le_left hc0, ?_⟩
    intro Ω u z hΩ hu hz hu0 hK j hj
    have hK' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i u z‖ ≤ K := fun i hi => hK i (by omega)
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · exact (hc Ω u z hΩ hu hz hu0 hK' j (by omega)).trans (le_max_left _ _)
    · have hj' : j = n + 1 := by omega
      subst hj'
      refine le_trans ?_ (le_max_right _ _)
      apply int_exp_rec hΩ hu hz n
      intro i hi
      have hci := hc Ω u z hΩ hu hz hu0 hK' i hi
      exact mul_le_mul (by linarith) (hK _ (by omega)) (norm_nonneg _) (by positivity)

theorem int_exp_top (C₀ K : ℝ) (m : ℕ) (hm : 1 ≤ m) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (Ω : Set E) (u : E → ℝ) (z : E), IsOpen Ω → ContDiffOn ℝ ∞ u Ω → z ∈ Ω → |u z| ≤ C₀ →
    (∀ i < m, ‖iteratedFDeriv ℝ i u z‖ ≤ K) →
    ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y)) z‖ ≤
      c * (1 + ‖iteratedFDeriv ℝ m u z‖) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := int_exp_low (E := E) C₀ K n
  refine ⟨2 ^ n * (2 * c) * (|K| + 1), by positivity, ?_⟩
  intro Ω u z hΩ hu hz hu0 hK
  have hK' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i u z‖ ≤ K := fun i hi => hK i (by omega)
  set a := ‖iteratedFDeriv ℝ (n + 1) u z‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hrec := int_exp_rec hΩ hu hz n (2 * c * (|K| + a)) (by
    intro i hi
    have hFi := hc Ω u z hΩ hu hz hu0 hK' i hi
    have hui : ‖iteratedFDeriv ℝ (n - i + 1) u z‖ ≤ |K| + a := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp only [Nat.sub_zero]
        linarith [abs_nonneg K]
      · have := hK (n - i + 1) (by omega)
        linarith [le_abs_self K]
    exact mul_le_mul (by linarith) hui (norm_nonneg _) (by positivity))
  calc ‖iteratedFDeriv ℝ (n + 1) (fun y => Real.exp (-2 * u y)) z‖
      ≤ 2 ^ n * (2 * c * (|K| + a)) := hrec
    _ = (2 ^ n * (2 * c)) * (|K| + a) := by ring
    _ ≤ (2 ^ n * (2 * c)) * ((|K| + 1) * (1 + a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [abs_nonneg K]
    _ = 2 ^ n * (2 * c) * (|K| + 1) * (1 + a) := by ring

end Scalar

/-! ### Commutation identities for components -/

section Comm

variable {Ω : Set E}

theorem int_iteratedFDeriv_dd_dd_apply (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    {z : E} (hz : z ∈ Ω) (m : ℕ) (v w : E) (c : Fin m → E) :
    iteratedFDeriv ℝ m (dd (dd u v) w) z c =
      dd (dd (fun y => iteratedFDeriv ℝ m u y c) v) w z := by
  have h1 : iteratedFDeriv ℝ m (dd (dd u v) w) z = fderiv ℝ (iteratedFDeriv ℝ m (dd u v)) z w :=
    int_iteratedFDeriv_fderiv_apply hΩ (int_contDiffOn_dd hΩ hu v) w m z hz
  have h2 : iteratedFDeriv ℝ m (dd u v) =ᶠ[𝓝 z]
      fun y => fderiv ℝ (iteratedFDeriv ℝ m u) y v :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) (int_iteratedFDeriv_fderiv_apply hΩ hu v m)
  have hD : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m u) Ω := int_contDiffOn_iteratedFDeriv hΩ hu m
  have h3 : (dd (fun y => iteratedFDeriv ℝ m u y c) v) =ᶠ[𝓝 z]
      fun y => fderiv ℝ (iteratedFDeriv ℝ m u) y v c := by
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact fderiv_continuousMultilinear_apply_const_apply
      (int_differentiableAt_of_open hΩ hD hy) c v
  rw [h1, h2.fderiv_eq]
  show _ = fderiv ℝ (dd (fun y => iteratedFDeriv ℝ m u y c) v) z w
  rw [h3.fderiv_eq]
  have hdd : DifferentiableAt ℝ (fun y => fderiv ℝ (iteratedFDeriv ℝ m u) y v) z :=
    (int_differentiableAt_of_open hΩ (int_contDiffOn_fderiv hΩ hD) hz).clm_apply
      (differentiableAt_const _)
  rw [fderiv_continuousMultilinear_apply_const_apply hdd c w]

theorem int_dd_iteratedFDeriv_apply (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    {z : E} (hz : z ∈ Ω) (m : ℕ) (v : E) (c : Fin m → E) :
    dd (fun y => iteratedFDeriv ℝ m u y c) v z = iteratedFDeriv ℝ (m + 1) u z (Fin.cons v c) := by
  have hD := int_contDiffOn_iteratedFDeriv hΩ hu m
  show fderiv ℝ (fun y => iteratedFDeriv ℝ m u y c) z v = _
  rw [fderiv_continuousMultilinear_apply_const_apply (int_differentiableAt_of_open hΩ hD hz) c v,
    iteratedFDeriv_succ_apply_left]
  simp

end Comm

/-! ### The source bound -/

section Source

variable {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
  {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} {κ : E → ℝ}

/-- Pointwise hypotheses at `z` for the source bound of order `m`. -/
structure IntPt (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (κ : E → ℝ) (Ω : Set E) (m : ℕ) (C₀ K₀ K₁ Λ : ℝ)
    (u : E → ℝ) (z : E) : Prop where
  smooth : ContDiffOn ℝ ∞ u Ω
  mem : z ∈ Ω
  val : |u z| ≤ C₀
  low : ∀ i < m, ‖iteratedFDeriv ℝ i u z‖ ≤ K₀
  lap : |lapOp b P Γ u z| ≤ Λ
  coefP : ∀ j ≤ m, ∀ i i', ‖iteratedFDeriv ℝ j (P i i') z‖ ≤ K₁
  coefΓ : ∀ j ≤ m, ∀ i i' l, ‖iteratedFDeriv ℝ j (Γ i i' l) z‖ ≤ K₁
  coefκ : ∀ j ≤ m, ‖iteratedFDeriv ℝ j κ z‖ ≤ K₁

/-- The quantity `1 + ‖Dᵐu‖ + ‖Dᵐ⁺¹u‖`. -/
noncomputable def intY (m : ℕ) (u : E → ℝ) (z : E) : ℝ :=
  1 + ‖iteratedFDeriv ℝ m u z‖ + ‖iteratedFDeriv ℝ (m + 1) u z‖

theorem intY_ge_one (m : ℕ) (u : E → ℝ) (z : E) : 1 ≤ intY m u z := by
  unfold intY
  linarith [norm_nonneg (iteratedFDeriv ℝ m u z), norm_nonneg (iteratedFDeriv ℝ (m + 1) u z)]

/-- Constant for the `Γ`-terms. -/
noncomputable def intKΓ (b : Module.Basis (Fin 2) ℝ E) (m : ℕ) (K₀ K₁ : ℝ) : ℝ :=
  2 ^ m * (K₁ * (intMb b * (K₀ + 1)))

/-- Constant for the bracket `∂ᵢ∂ⱼu - Γ ∂u`. -/
noncomputable def intKg (b : Module.Basis (Fin 2) ℝ E) (m : ℕ) (K₀ K₁ : ℝ) : ℝ :=
  intMb b * (intMb b * (K₀ + 1)) + 2 * intKΓ b m K₀ K₁

/-- Constant for `lapOp u`. -/
noncomputable def intKL (b : Module.Basis (Fin 2) ℝ E) (m : ℕ) (K₀ K₁ : ℝ) : ℝ :=
  4 * (2 ^ m * (K₁ * intKg b m K₀ K₁))

variable {m : ℕ} {C₀ K₀ K₁ Λ : ℝ} {u : E → ℝ} {z : E}

theorem IntPt.K₀_nonneg (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m) : 0 ≤ K₀ :=
  (norm_nonneg _).trans (h.low 0 (by omega))

theorem IntPt.K₁_nonneg (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) : 0 ≤ K₁ :=
  (norm_nonneg _).trans (h.coefκ 0 (by omega))

theorem IntPt.Λ_nonneg (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) : 0 ≤ Λ :=
  (abs_nonneg _).trans h.lap

theorem intKΓ_nonneg (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m) :
    0 ≤ intKΓ b m K₀ K₁ := by
  have := h.K₀_nonneg hm; have := h.K₁_nonneg; have := intMb_nonneg b
  unfold intKΓ; positivity

theorem intKg_nonneg (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m) :
    0 ≤ intKg b m K₀ K₁ := by
  have := h.K₀_nonneg hm; have := intKΓ_nonneg h hm; have := intMb_nonneg b
  unfold intKg; positivity

theorem intKL_nonneg (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m) :
    0 ≤ intKL b m K₀ K₁ := by
  have := intKg_nonneg h hm; have := h.K₁_nonneg
  unfold intKL; positivity

theorem IntPt.du (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m) :
    ∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j u z‖ ≤ (K₀ + 1) * intY m u z := by
  intro j hj
  have hK0 := h.K₀_nonneg hm
  have hY := intY_ge_one m u z
  rcases Nat.lt_or_ge j m with hjm | hjm
  · calc ‖iteratedFDeriv ℝ j u z‖ ≤ K₀ := h.low j hjm
      _ ≤ (K₀ + 1) * 1 := by linarith
      _ ≤ (K₀ + 1) * intY m u z := mul_le_mul_of_nonneg_left hY (by linarith)
  · have hle : ‖iteratedFDeriv ℝ j u z‖ ≤ intY m u z := by
      unfold intY
      rcases Nat.eq_or_lt_of_le hjm with h1 | h1
      · rw [← h1]; linarith [norm_nonneg (iteratedFDeriv ℝ (m + 1) u z)]
      · have h2 : j = m + 1 := by omega
        rw [h2]; linarith [norm_nonneg (iteratedFDeriv ℝ m u z)]
    calc ‖iteratedFDeriv ℝ j u z‖ ≤ intY m u z := hle
      _ = 1 * intY m u z := by ring
      _ ≤ (K₀ + 1) * intY m u z := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem IntPt.gam (hc : CoeffHyp b P Γ Ω) (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m)
    (i i' l : Fin 2) : ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (fun y => Γ i i' l y * dd u (b l) y) z‖ ≤
      intKΓ b m K₀ K₁ * intY m u z := by
  intro j hj
  have hK1 := h.K₁_nonneg
  have hK0 := h.K₀_nonneg hm
  have hY := intY_ge_one m u z
  have hMb := intMb_nonneg b
  have hbnd : ‖iteratedFDeriv ℝ j (fun y => Γ i i' l y * dd u (b l) y) z‖ ≤
      2 ^ j * (K₁ * (intMb b * ((K₀ + 1) * intY m u z))) := by
    apply int_leibniz_bound_mul hc.isOpen (hc.Γ_smooth i i' l)
      (int_contDiffOn_dd hc.isOpen h.smooth (b l)) h.mem j
    intro i₁ hi₁
    apply mul_le_mul (h.coefΓ i₁ (by omega) i i' l) _ (norm_nonneg _) hK1
    calc ‖iteratedFDeriv ℝ (j - i₁) (dd u (b l)) z‖
        ≤ ‖b l‖ * ‖iteratedFDeriv ℝ (j - i₁ + 1) u z‖ :=
          int_norm_iteratedFDeriv_dd hc.isOpen h.smooth h.mem (b l) (j - i₁)
      _ ≤ intMb b * ((K₀ + 1) * intY m u z) :=
          mul_le_mul (int_norm_b_le b l) (h.du hm _ (by omega)) (norm_nonneg _) hMb
  calc ‖iteratedFDeriv ℝ j (fun y => Γ i i' l y * dd u (b l) y) z‖
      ≤ 2 ^ j * (K₁ * (intMb b * ((K₀ + 1) * intY m u z))) := hbnd
    _ ≤ 2 ^ m * (K₁ * (intMb b * ((K₀ + 1) * intY m u z))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = intKΓ b m K₀ K₁ * intY m u z := by unfold intKΓ; ring

theorem int_contDiffOn_gterm (hc : CoeffHyp b P Γ Ω) (hu : ContDiffOn ℝ ∞ u Ω) (i i' : Fin 2) :
    ContDiffOn ℝ ∞ (fun y => ∑ l, Γ i i' l y * dd u (b l) y) Ω :=
  ContDiffOn.sum fun l _ => (hc.Γ_smooth i i' l).mul (int_contDiffOn_dd hc.isOpen hu (b l))

theorem int_contDiffOn_g (hc : CoeffHyp b P Γ Ω) (hu : ContDiffOn ℝ ∞ u Ω) (i i' : Fin 2) :
    ContDiffOn ℝ ∞
      (fun y => dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) Ω :=
  (int_contDiffOn_dd hc.isOpen (int_contDiffOn_dd hc.isOpen hu (b i')) (b i)).sub
    (int_contDiffOn_gterm hc hu i i')

theorem int_contDiffOn_lapOp (hc : CoeffHyp b P Γ Ω) (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (lapOp b P Γ u) Ω :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun i' _ =>
    (hc.P_smooth i i').mul (int_contDiffOn_g hc hu i i')

theorem IntPt.gterm (hc : CoeffHyp b P Γ Ω) (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z)
    (hm : 1 ≤ m) (i i' : Fin 2) : ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (fun y => ∑ l, Γ i i' l y * dd u (b l) y) z‖ ≤
      2 * intKΓ b m K₀ K₁ * intY m u z := by
  intro j hj
  calc ‖iteratedFDeriv ℝ j (fun y => ∑ l, Γ i i' l y * dd u (b l) y) z‖
      ≤ ∑ l, ‖iteratedFDeriv ℝ j (fun y => Γ i i' l y * dd u (b l) y) z‖ :=
        int_norm_iteratedFDeriv_sum_le Finset.univ hc.isOpen
          (fun l _ => (hc.Γ_smooth i i' l).mul (int_contDiffOn_dd hc.isOpen h.smooth (b l)))
          h.mem j
    _ ≤ ∑ _l : Fin 2, intKΓ b m K₀ K₁ * intY m u z :=
        Finset.sum_le_sum fun l _ => h.gam hc hm i i' l j hj
    _ = 2 * intKΓ b m K₀ K₁ * intY m u z := by simp; ring

theorem IntPt.g (hc : CoeffHyp b P Γ Ω) (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m)
    (i i' : Fin 2) : ∀ j, j + 1 ≤ m →
    ‖iteratedFDeriv ℝ j
      (fun y => dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) z‖ ≤
      intKg b m K₀ K₁ * intY m u z := by
  intro j hj
  have hMb := intMb_nonneg b
  have hK0 := h.K₀_nonneg hm
  have hY := intY_ge_one m u z
  have hA : ‖iteratedFDeriv ℝ j (dd (dd u (b i')) (b i)) z‖ ≤
      intMb b * (intMb b * ((K₀ + 1) * intY m u z)) := by
    refine (int_norm_iteratedFDeriv_dd_dd hc.isOpen h.smooth h.mem (b i') (b i) j).trans ?_
    apply mul_le_mul (int_norm_b_le b i) _ (by positivity) hMb
    exact mul_le_mul (int_norm_b_le b i') (h.du hm _ (by omega)) (norm_nonneg _) hMb
  calc ‖iteratedFDeriv ℝ j
        (fun y => dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) z‖
      ≤ ‖iteratedFDeriv ℝ j (dd (dd u (b i')) (b i)) z‖ +
          ‖iteratedFDeriv ℝ j (fun y => ∑ l, Γ i i' l y * dd u (b l) y) z‖ :=
        int_norm_iteratedFDeriv_sub_le hc.isOpen
          (int_contDiffOn_dd hc.isOpen (int_contDiffOn_dd hc.isOpen h.smooth (b i')) (b i))
          (int_contDiffOn_gterm hc h.smooth i i') h.mem j
    _ ≤ intMb b * (intMb b * ((K₀ + 1) * intY m u z)) + 2 * intKΓ b m K₀ K₁ * intY m u z :=
        add_le_add hA (h.gterm hc hm i i' j (by omega))
    _ = intKg b m K₀ K₁ * intY m u z := by unfold intKg; ring

theorem IntPt.L (hc : CoeffHyp b P Γ Ω) (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m) :
    ∀ j, j + 1 ≤ m → ‖iteratedFDeriv ℝ j (lapOp b P Γ u) z‖ ≤ intKL b m K₀ K₁ * intY m u z := by
  intro j hj
  have hK1 := h.K₁_nonneg
  have hKg := intKg_nonneg h hm
  have hY := intY_ge_one m u z
  have hterm : ∀ i i' : Fin 2, ‖iteratedFDeriv ℝ j (fun y => P i i' y *
      (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z‖ ≤
      2 ^ m * (K₁ * (intKg b m K₀ K₁ * intY m u z)) := by
    intro i i'
    refine (int_leibniz_bound_mul hc.isOpen (hc.P_smooth i i') (int_contDiffOn_g hc h.smooth i i')
      h.mem j (K₁ * (intKg b m K₀ K₁ * intY m u z)) ?_).trans ?_
    · intro i₁ hi₁
      exact mul_le_mul (h.coefP i₁ (by omega) i i') (h.g hc hm i i' _ (by omega)) (norm_nonneg _)
        hK1
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity)
  have hsum : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => ∑ i', P i i' y *
      (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) Ω := fun i =>
    ContDiffOn.sum fun i' _ => (hc.P_smooth i i').mul (int_contDiffOn_g hc h.smooth i i')
  calc ‖iteratedFDeriv ℝ j (lapOp b P Γ u) z‖
      ≤ ∑ i, ‖iteratedFDeriv ℝ j (fun y => ∑ i', P i i' y *
          (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z‖ :=
        int_norm_iteratedFDeriv_sum_le Finset.univ hc.isOpen (fun i _ => hsum i) h.mem j
    _ ≤ ∑ i : Fin 2, ∑ i' : Fin 2, ‖iteratedFDeriv ℝ j (fun y => P i i' y *
          (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact int_norm_iteratedFDeriv_sum_le Finset.univ hc.isOpen
          (fun i' _ => (hc.P_smooth i i').mul (int_contDiffOn_g hc h.smooth i i')) h.mem j
    _ ≤ ∑ _i : Fin 2, ∑ _i' : Fin 2, 2 ^ m * (K₁ * (intKg b m K₀ K₁ * intY m u z)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hterm i i'
    _ = intKL b m K₀ K₁ * intY m u z := by simp; unfold intKL; ring

theorem IntPt.FL (hc : CoeffHyp b P Γ Ω) (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (hm : 1 ≤ m)
    {cl ct : ℝ} (hcl0 : 0 ≤ cl) (hct0 : 0 ≤ ct)
    (hFl : ∀ j < m, ‖iteratedFDeriv ℝ j (fun y => Real.exp (-2 * u y)) z‖ ≤ cl)
    (hFt : ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y)) z‖ ≤
      ct * (1 + ‖iteratedFDeriv ℝ m u z‖)) :
    ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y) * lapOp b P Γ u y) z -
      Real.exp (-2 * u z) • iteratedFDeriv ℝ m (lapOp b P Γ u) z‖ ≤
      2 ^ m * ((ct * Λ + cl * intKL b m K₀ K₁) * intY m u z) := by
  have hΛ := h.Λ_nonneg
  have hKL := intKL_nonneg h hm
  have hY := intY_ge_one m u z
  have hYm : 1 + ‖iteratedFDeriv ℝ m u z‖ ≤ intY m u z := by
    unfold intY; linarith [norm_nonneg (iteratedFDeriv ℝ (m + 1) u z)]
  have hY0 : 0 ≤ intY m u z := by linarith
  apply int_leibniz_rem_mul hc.isOpen (int_contDiffOn_exp h.smooth)
    (int_contDiffOn_lapOp hc h.smooth) h.mem m _ (by positivity)
  intro i hi1 him
  rcases Nat.lt_or_ge i m with hlt | hge
  · have h1 := hFl i hlt
    have h2 := h.L hc hm (m - i) (by omega)
    calc ‖iteratedFDeriv ℝ i (fun y => Real.exp (-2 * u y)) z‖ *
          ‖iteratedFDeriv ℝ (m - i) (lapOp b P Γ u) z‖
        ≤ cl * (intKL b m K₀ K₁ * intY m u z) := mul_le_mul h1 h2 (norm_nonneg _) hcl0
      _ = 0 + cl * intKL b m K₀ K₁ * intY m u z := by ring
      _ ≤ ct * Λ * intY m u z + cl * intKL b m K₀ K₁ * intY m u z := by
          gcongr; positivity
      _ = (ct * Λ + cl * intKL b m K₀ K₁) * intY m u z := by ring
  · have hi : i = m := by omega
    rw [hi, Nat.sub_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y)) z‖ * |lapOp b P Γ u z|
        ≤ (ct * (1 + ‖iteratedFDeriv ℝ m u z‖)) * Λ :=
          mul_le_mul hFt h.lap (abs_nonneg _) (by positivity)
      _ ≤ (ct * intY m u z) * Λ := by gcongr
      _ = ct * Λ * intY m u z + 0 := by ring
      _ ≤ ct * Λ * intY m u z + cl * intKL b m K₀ K₁ * intY m u z := by
          gcongr; positivity
      _ = (ct * Λ + cl * intKL b m K₀ K₁) * intY m u z := by ring

theorem IntPt.Fκ (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω)
    (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z) (_hm : 1 ≤ m)
    {cl ct : ℝ} (hcl0 : 0 ≤ cl) (hct0 : 0 ≤ ct)
    (hFl : ∀ j < m, ‖iteratedFDeriv ℝ j (fun y => Real.exp (-2 * u y)) z‖ ≤ cl)
    (hFt : ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y)) z‖ ≤
      ct * (1 + ‖iteratedFDeriv ℝ m u z‖)) :
    ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y) * κ y) z‖ ≤
      2 ^ m * ((cl + ct) * K₁ * intY m u z) := by
  have hK1 := h.K₁_nonneg
  have hY := intY_ge_one m u z
  have hYm : 1 + ‖iteratedFDeriv ℝ m u z‖ ≤ intY m u z := by
    unfold intY; linarith [norm_nonneg (iteratedFDeriv ℝ (m + 1) u z)]
  apply int_leibniz_bound_mul hc.isOpen (int_contDiffOn_exp h.smooth) hκ h.mem m
  intro i hi
  have hF : ‖iteratedFDeriv ℝ i (fun y => Real.exp (-2 * u y)) z‖ ≤ (cl + ct) * intY m u z := by
    rcases Nat.lt_or_ge i m with hlt | hge
    · calc ‖iteratedFDeriv ℝ i (fun y => Real.exp (-2 * u y)) z‖ ≤ cl := hFl i hlt
        _ ≤ (cl + ct) * 1 := by linarith
        _ ≤ (cl + ct) * intY m u z := mul_le_mul_of_nonneg_left hY (by linarith)
    · have hi' : i = m := by omega
      rw [hi']
      calc ‖iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y)) z‖
          ≤ ct * (1 + ‖iteratedFDeriv ℝ m u z‖) := hFt
        _ ≤ ct * intY m u z := mul_le_mul_of_nonneg_left hYm hct0
        _ ≤ (cl + ct) * intY m u z := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc ‖iteratedFDeriv ℝ i (fun y => Real.exp (-2 * u y)) z‖ * ‖iteratedFDeriv ℝ (m - i) κ z‖
      ≤ ((cl + ct) * intY m u z) * K₁ :=
        mul_le_mul hF (h.coefκ _ (by omega)) (norm_nonneg _) (by positivity)
    _ = (cl + ct) * K₁ * intY m u z := by ring

theorem IntPt.principal (hc : CoeffHyp b P Γ Ω) (h : IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z)
    (hm : 1 ≤ m) :
    ‖iteratedFDeriv ℝ m (lapOp b P Γ u) z -
      ∑ i, ∑ i', P i i' z • iteratedFDeriv ℝ m (dd (dd u (b i')) (b i)) z‖ ≤
      4 * (2 ^ m * (K₁ * (intKg b m K₀ K₁ * intY m u z)) +
        K₁ * (2 * intKΓ b m K₀ K₁ * intY m u z)) := by
  have hK1 := h.K₁_nonneg
  have hKg := intKg_nonneg h hm
  have hY := intY_ge_one m u z
  have hgs : ∀ i i' : Fin 2, ContDiffOn ℝ ∞
      (fun y => dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) Ω :=
    fun i i' => int_contDiffOn_g hc h.smooth i i'
  have hsum : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => ∑ i', P i i' y *
      (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) Ω := fun i =>
    ContDiffOn.sum fun i' _ => (hc.P_smooth i i').mul (hgs i i')
  have hL : iteratedFDeriv ℝ m (lapOp b P Γ u) z = ∑ i, ∑ i', iteratedFDeriv ℝ m
      (fun y => P i i' y * (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z := by
    rw [show lapOp b P Γ u = fun y => ∑ i, ∑ i', P i i' y *
      (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) from rfl]
    rw [int_iteratedFDeriv_sum Finset.univ hc.isOpen (fun i _ => hsum i) h.mem m]
    apply Finset.sum_congr rfl
    intro i _
    exact int_iteratedFDeriv_sum Finset.univ hc.isOpen
      (fun i' _ => (hc.P_smooth i i').mul (hgs i i')) h.mem m
  rw [hL, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i i' : Fin 2, ‖iteratedFDeriv ℝ m
      (fun y => P i i' y * (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z -
      P i i' z • iteratedFDeriv ℝ m (dd (dd u (b i')) (b i)) z‖ ≤
      2 ^ m * (K₁ * (intKg b m K₀ K₁ * intY m u z)) +
        K₁ * (2 * intKΓ b m K₀ K₁ * intY m u z) := by
    intro i i'
    have hrem := int_leibniz_rem_mul hc.isOpen (hc.P_smooth i i') (hgs i i') h.mem m
      (K₁ * (intKg b m K₀ K₁ * intY m u z)) (by positivity) (by
        intro i₁ h1 h2
        exact mul_le_mul (h.coefP i₁ h2 i i') (h.g hc hm i i' _ (by omega)) (norm_nonneg _) hK1)
    have hgm : iteratedFDeriv ℝ m
        (fun y => dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) z =
        iteratedFDeriv ℝ m (dd (dd u (b i')) (b i)) z -
          iteratedFDeriv ℝ m (fun y => ∑ l, Γ i i' l y * dd u (b l) y) z :=
      int_iteratedFDeriv_sub hc.isOpen
        (int_contDiffOn_dd hc.isOpen (int_contDiffOn_dd hc.isOpen h.smooth (b i')) (b i))
        (int_contDiffOn_gterm hc h.smooth i i') h.mem m
    have hsplit : iteratedFDeriv ℝ m
        (fun y => P i i' y * (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z -
        P i i' z • iteratedFDeriv ℝ m (dd (dd u (b i')) (b i)) z =
        (iteratedFDeriv ℝ m
          (fun y => P i i' y * (dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y)) z -
          P i i' z • iteratedFDeriv ℝ m
            (fun y => dd (dd u (b i')) (b i) y - ∑ l, Γ i i' l y * dd u (b l) y) z) -
        P i i' z • iteratedFDeriv ℝ m (fun y => ∑ l, Γ i i' l y * dd u (b l) y) z := by
      rw [hgm, smul_sub]; abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add hrem ?_)
    rw [norm_smul]
    have hP0 : ‖P i i' z‖ ≤ K₁ := by
      have := h.coefP 0 (by omega) i i'
      rwa [norm_iteratedFDeriv_zero] at this
    exact mul_le_mul hP0 (h.gterm hc hm i i' m le_rfl) (norm_nonneg _) hK1
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hterm i i').trans ?_
  apply le_of_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The source bound: the `m`-th derivative of the right-hand side of the chart equation
differs from `e^{-2u}` times the principal part applied to the components of `Dᵐu` by at most
`K (1 + ‖Dᵐu‖ + ‖Dᵐ⁺¹u‖)`. -/
theorem int_source_bound (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω) (k : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (C₀ K₀ K₁ Λ : ℝ) :
    ∃ K : ℝ, ∀ (u : E → ℝ) (z : E), IntPt b P Γ κ Ω m C₀ K₀ K₁ Λ u z →
      ∀ ι : Fin m → Fin 2,
        |iteratedFDeriv ℝ m (fun y => k + Real.exp (-2 * u y) * (lapOp b P Γ u y - κ y)) z
            (fun l => b (ι l)) -
          Real.exp (-2 * u z) * ∑ i, ∑ j, P i j z *
            dd (dd (fun y => iteratedFDeriv ℝ m u y (fun l => b (ι l))) (b j)) (b i) z| ≤
        K * intY m u z := by
  obtain ⟨cl, hcl0, hcl⟩ := int_exp_low (E := E) C₀ K₀ (m - 1)
  obtain ⟨ct, hct0, hct⟩ := int_exp_top (E := E) C₀ K₀ m hm
  refine ⟨(2 ^ m * (ct * Λ + cl * intKL b m K₀ K₁) +
    cl * (4 * (2 ^ m * (K₁ * intKg b m K₀ K₁) + K₁ * (2 * intKΓ b m K₀ K₁))) +
    2 ^ m * ((cl + ct) * K₁)) * intMb b ^ m, ?_⟩
  intro u z h ι
  have hΩ := hc.isOpen
  have hu := h.smooth
  have hz := h.mem
  have hFl : ∀ j < m, ‖iteratedFDeriv ℝ j (fun y => Real.exp (-2 * u y)) z‖ ≤ cl := fun j hj =>
    hcl Ω u z hΩ hu hz h.val (fun i hi => h.low i (by omega)) j (by omega)
  have hFt := hct Ω u z hΩ hu hz h.val h.low
  have hFs := int_contDiffOn_exp (Ω := Ω) hu
  have hLs := int_contDiffOn_lapOp hc hu
  have hA : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * u y) * lapOp b P Γ u y) Ω := hFs.mul hLs
  have hB : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * u y) * κ y) Ω := hFs.mul hκ
  have hV : iteratedFDeriv ℝ m (fun y => k + Real.exp (-2 * u y) * (lapOp b P Γ u y - κ y)) z =
      iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y) * lapOp b P Γ u y) z -
        iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y) * κ y) z := by
    have e : (fun y => k + Real.exp (-2 * u y) * (lapOp b P Γ u y - κ y)) =
        (fun _ => k) + ((fun y => Real.exp (-2 * u y) * lapOp b P Γ u y) -
          fun y => Real.exp (-2 * u y) * κ y) := by
      funext y; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hAB : ContDiffAt ℝ m ((fun y => Real.exp (-2 * u y) * lapOp b P Γ u y) -
        fun y => Real.exp (-2 * u y) * κ y) z :=
      (int_contDiffAt_of_open hΩ hA hz m).sub (int_contDiffAt_of_open hΩ hB hz m)
    have hk : ContDiffAt ℝ m (fun _ : E => k) z := contDiffAt_const
    rw [e, iteratedFDeriv_add_apply hk hAB, iteratedFDeriv_const_of_ne (by omega),
      iteratedFDeriv_sub_apply (int_contDiffAt_of_open hΩ hA hz m)
        (int_contDiffAt_of_open hΩ hB hz m)]
    simp
  have hcomm : ∀ i i' : Fin 2, iteratedFDeriv ℝ m (dd (dd u (b i')) (b i)) z (fun l => b (ι l)) =
      dd (dd (fun y => iteratedFDeriv ℝ m u y (fun l => b (ι l))) (b i')) (b i) z :=
    fun i i' => int_iteratedFDeriv_dd_dd_apply hΩ hu hz m (b i') (b i) _
  set Φ1 := iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y) * lapOp b P Γ u y) z -
    Real.exp (-2 * u z) • iteratedFDeriv ℝ m (lapOp b P Γ u) z with hΦ1
  set Φ2 := iteratedFDeriv ℝ m (lapOp b P Γ u) z -
    ∑ i, ∑ i', P i i' z • iteratedFDeriv ℝ m (dd (dd u (b i')) (b i)) z with hΦ2
  set Φ3 := iteratedFDeriv ℝ m (fun y => Real.exp (-2 * u y) * κ y) z with hΦ3
  have key : iteratedFDeriv ℝ m (fun y => k + Real.exp (-2 * u y) * (lapOp b P Γ u y - κ y)) z
        (fun l => b (ι l)) -
      Real.exp (-2 * u z) * ∑ i, ∑ j, P i j z *
        dd (dd (fun y => iteratedFDeriv ℝ m u y (fun l => b (ι l))) (b j)) (b i) z =
      Φ1 (fun l => b (ι l)) + Real.exp (-2 * u z) * Φ2 (fun l => b (ι l)) -
        Φ3 (fun l => b (ι l)) := by
    rw [hV, hΦ1, hΦ2, hΦ3]
    simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul, hcomm]
    ring
  rw [key]
  have hMbm : 0 ≤ intMb b ^ m := pow_nonneg (intMb_nonneg b) m
  have h1 := int_abs_apply_le b Φ1 ι
  have h2 := int_abs_apply_le b Φ2 ι
  have h3 := int_abs_apply_le b Φ3 ι
  have hF0 : |Real.exp (-2 * u z)| ≤ cl := by
    have := hFl 0 (by omega)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hb1 : ‖Φ1‖ ≤ 2 ^ m * ((ct * Λ + cl * intKL b m K₀ K₁) * intY m u z) :=
    h.FL hc hm hcl0 hct0 hFl hFt
  have hb2 : ‖Φ2‖ ≤ 4 * (2 ^ m * (K₁ * (intKg b m K₀ K₁ * intY m u z)) +
      K₁ * (2 * intKΓ b m K₀ K₁ * intY m u z)) := h.principal hc hm
  have hb3 : ‖Φ3‖ ≤ 2 ^ m * ((cl + ct) * K₁ * intY m u z) := h.Fκ hc hκ hm hcl0 hct0 hFl hFt
  have htri : |Φ1 (fun l => b (ι l)) + Real.exp (-2 * u z) * Φ2 (fun l => b (ι l)) -
      Φ3 (fun l => b (ι l))| ≤ |Φ1 (fun l => b (ι l))| +
        |Real.exp (-2 * u z)| * |Φ2 (fun l => b (ι l))| + |Φ3 (fun l => b (ι l))| := by
    rw [← abs_mul]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  refine htri.trans ?_
  calc |Φ1 (fun l => b (ι l))| + |Real.exp (-2 * u z)| * |Φ2 (fun l => b (ι l))| +
        |Φ3 (fun l => b (ι l))|
      ≤ ‖Φ1‖ * intMb b ^ m + cl * (‖Φ2‖ * intMb b ^ m) + ‖Φ3‖ * intMb b ^ m := by
        gcongr
    _ ≤ (2 ^ m * ((ct * Λ + cl * intKL b m K₀ K₁) * intY m u z)) * intMb b ^ m +
        cl * ((4 * (2 ^ m * (K₁ * (intKg b m K₀ K₁ * intY m u z)) +
          K₁ * (2 * intKΓ b m K₀ K₁ * intY m u z))) * intMb b ^ m) +
        (2 ^ m * ((cl + ct) * K₁ * intY m u z)) * intMb b ^ m := by
        gcongr
    _ = _ := by ring

end Source

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
