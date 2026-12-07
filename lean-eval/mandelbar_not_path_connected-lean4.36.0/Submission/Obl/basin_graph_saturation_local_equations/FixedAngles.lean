import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.AccessFixed
import Submission.Obl.basin_graph_saturation_local_equations.Angles

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Every external angle landing at the parabolic point is fixed

x0169's `anglesAt_finite_periodic` shows that the angles landing at `z` are periodic under
`ξ ↦ ξ ^ 1024`. A ray of period `q` is invariant under `F^q`; its lift `η` to the repelling
coordinate (built along backward orbits in the petal of accepted o066) satisfies
`η (s + 1) = η s + q`. By the rotation lemma, `η / q` meets its translate by `1 / q`, so the ray
meets its image under `F = f^10`; hence the angle is fixed.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.periodic_escaping_access_fundamental_loop
  (Petal Outgoing Access exists_lift kext Petal.Works limUnder_eq_of_const tendsto_sub_nat_atBot)

section QLift

variable {g : ℂ → ℂ} {z : ℂ} {q : ℕ} {γ : ℝ → ℂ}

/-- One backward step of length `q` stays in the petal and lowers the coordinate by `q`. -/
theorem qstep (P : Petal g z) {w : ℂ} (hW : (fun v => g (g v))^[q] w ∈ P.W)
    (hnear : ∀ i < q, ‖(fun v => g (g v))^[i] w - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] w) - z‖ < P.ε) :
    w ∈ P.W ∧ P.φ w = P.φ ((fun v => g (g v))^[q] w) - q := by
  -- downward induction on the number of remaining steps
  have key : ∀ m ≤ q, (fun v => g (g v))^[q - m] w ∈ P.W ∧
      P.φ ((fun v => g (g v))^[q - m] w) = P.φ ((fun v => g (g v))^[q] w) - m := by
    intro m
    induction m with
    | zero => intro _; simp [hW]
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      set i := q - (m + 1) with hi
      have hqi : q - m = i + 1 := by omega
      rw [hqi] at h1 h2
      have hiq : i < q := by omega
      have hx : (fun v => g (g v))^[i + 1] w = g (g ((fun v => g (g v))^[i] w)) :=
        iterate_succ_apply' _ _ _
      have hleft := P.left _ (hnear i hiq).1 (hnear i hiq).2
      rw [← hx] at hleft
      obtain ⟨hs1, -, hs2⟩ := P.step _ h1
      rw [hleft] at hs1 hs2
      refine ⟨hs1, ?_⟩
      rw [hs2, h2]
      push_cast; ring
  have := key q le_rfl
  simpa using this

/-- An `F^q`-invariant curve: `γ (s + 1) = (g ∘ g)^[q] (γ s)`. -/
structure QAccess (g : ℂ → ℂ) (z : ℂ) (q : ℕ) (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  inj : Function.Injective γ
  tend : Tendsto γ atBot (𝓝 z)
  feq : ∀ s : ℝ, (fun v => g (g v))^[q] (γ s) = γ (s + 1)
  ne : ∀ s : ℝ, ∀ j ≤ q, (fun v => g (g v))^[j] (γ s) ≠ z

/-- The petal coordinate of a `q`-access, normalized along backward orbits. -/
noncomputable def qtheta (P : Petal g z) (q : ℕ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  limUnder atTop (fun n : ℕ => P.φ (γ (s - n)) + q * n)


theorem QAccess.iterate (hγ : QAccess g z q γ) (s : ℝ) (n : ℕ) :
    (fun v => g (g v))^[q * n] (γ (s - n)) = γ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (fun v => g (g v))^[q] (γ (s - ((n + 1 : ℕ) : ℝ))) = γ (s - n) := by
      rw [hγ.feq]; congr 1; push_cast; ring
    rw [mul_add, mul_one, iterate_add_apply, h1, ih]

/-- Backward chains along the `q`-access, far down and starting in the petal. -/
theorem qchain (P : Petal g z) (hγ : QAccess g z q γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε)
    {t : ℝ} (ht : t ≤ a₁) (hW : γ t ∈ P.W) :
    ∀ j : ℕ, γ (t - j) ∈ P.W ∧ P.φ (γ (t - j)) = P.φ (γ t) - q * j := by
  intro j
  induction j with
  | zero => simp [hW]
  | succ j ih =>
    have e : γ (t - j) = (fun v => g (g v))^[q] (γ (t - ((j + 1 : ℕ) : ℝ))) := by
      rw [hγ.feq]; congr 1; push_cast; ring
    have hle : t - ((j + 1 : ℕ) : ℝ) ≤ a₁ := by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    obtain ⟨h1, h2⟩ := qstep P (q := q) (w := γ (t - ((j + 1 : ℕ) : ℝ))) (by rw [← e]; exact ih.1)
      (ha₁ _ hle)
    refine ⟨h1, ?_⟩
    rw [h2, ← e, ih.2]
    push_cast; ring

/-- `N` is a good backward index for the `q`-access at `s`. -/
def QWorks (P : Petal g z) (γ : ℝ → ℂ) (a₁ : ℝ) (s : ℝ) (N : ℕ) : Prop :=
  s - N ≤ a₁ ∧ γ (s - N) ∈ P.W

theorem qworks_chain (P : Petal g z) (hγ : QAccess g z q γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) {s : ℝ} {N : ℕ}
    (h : QWorks P γ a₁ s N) (j : ℕ) :
    QWorks P γ a₁ s (N + j) ∧ P.φ (γ (s - (N + j : ℕ))) = P.φ (γ (s - N)) - q * j := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h5, h6⟩ := qchain P hγ ha₁ h1 h2 j
  have e : s - ((N + j : ℕ) : ℝ) = s - N - j := by push_cast; ring
  unfold QWorks
  rw [e]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact ⟨⟨by linarith, h5⟩, h6⟩

theorem qworks_mono (P : Petal g z) (hγ : QAccess g z q γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) {s : ℝ} {N n : ℕ}
    (h : QWorks P γ a₁ s N) (hn : N ≤ n) : QWorks P γ a₁ s n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (qworks_chain P hγ ha₁ h j).1

theorem qtheta_eq (P : Petal g z) (hγ : QAccess g z q γ) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) {s : ℝ} {N : ℕ}
    (h : QWorks P γ a₁ s N) : qtheta P q γ s = P.φ (γ (s - N)) + q * N := by
  apply limUnder_eq_of_const
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [(qworks_chain P hγ ha₁ h j).2]
  push_cast
  ring

/-- The backward orbit of a `q`-access refined into single steps of `g ∘ g`. -/
noncomputable def qorbit (g : ℂ → ℂ) (q : ℕ) (γ : ℝ → ℂ) (s : ℝ) (m : ℕ) : ℂ :=
  (fun v => g (g v))^[q - m % q] (γ (s - (m / q : ℕ) - 1))

theorem qorbit_rec (hγ : QAccess g z q γ) (hq : 0 < q) (s : ℝ) (m : ℕ) :
    g (g (qorbit g q γ s (m + 1))) = qorbit g q γ s m := by
  unfold qorbit
  have hlt := Nat.mod_lt m hq
  have hdm := Nat.mod_add_div m q
  rcases Nat.lt_or_ge (m % q + 1) q with h | h
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hq).2 (⟨by linarith, h⟩ :
      m % q + 1 + q * (m / q) = m + 1 ∧ m % q + 1 < q)
    rw [h1, h2]
    have e : q - m % q = (q - (m % q + 1)) + 1 := by omega
    rw [e, iterate_succ_apply']
  · have hr : m % q = q - 1 := by omega
    obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hq).2 (⟨by
        have : q * (m / q + 1) = q * (m / q) + q := by ring
        omega, hq⟩ : 0 + q * (m / q + 1) = m + 1 ∧ 0 < q)
    rw [h1, h2, hr, Nat.sub_zero, show q - (q - 1) = 1 by omega, iterate_one]
    have := hγ.feq (s - ((m / q + 1 : ℕ) : ℝ) - 1)
    rw [show s - ((m / q + 1 : ℕ) : ℝ) - 1 + 1 = s - ((m / q : ℕ) : ℝ) - 1 by push_cast; ring]
      at this
    rw [this]

theorem qorbit_mul (q : ℕ) (hγ : QAccess g z q γ) (hq : 0 < q) (s : ℝ) (n : ℕ) :
    qorbit g q γ s (q * n) = γ (s - n) := by
  unfold qorbit
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left n hq, Nat.sub_zero, hγ.feq]
  congr 1; ring

theorem qorbit_tendsto (hg : Continuous g) (hgz : g z = z) (hγ : QAccess g z q γ)
    (hq : 0 < q) (s : ℝ) : Tendsto (qorbit g q γ s) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- uniform continuity of the finitely many iterates at `z`
  have hcont : ∀ j : ℕ, ContinuousAt (fun v => g (g v))^[j] z := fun j =>
    ((hg.comp hg).iterate j).continuousAt
  have hfix : ∀ j : ℕ, (fun v => g (g v))^[j] z = z := fun j =>
    Function.iterate_fixed (by simp only [hgz]) j
  have hδ : ∀ j : ℕ, ∃ δ > 0, ∀ v, dist v z < δ → dist ((fun v => g (g v))^[j] v) z < ε := by
    intro j
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hcont j) ε hε
    exact ⟨δ, hδ, fun v hv => by have := h hv; rwa [hfix j] at this⟩
  choose δ hδpos hδ using hδ
  have hne : (Finset.range (q + 1)).Nonempty := Finset.nonempty_range_iff.2 (Nat.succ_ne_zero q)
  set δ₀ := (Finset.range (q + 1)).inf' hne δ with hδ₀
  have hδ₀pos : 0 < δ₀ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' hne δ
    rw [hδ₀, hj]; exact hδpos j
  have hδ₀le : ∀ j ≤ q, δ₀ ≤ δ j := fun j hj =>
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  obtain ⟨a, ha⟩ := (Metric.tendsto_nhds.1 hγ.tend δ₀ hδ₀pos).exists_forall_of_atBot
  obtain ⟨N, hN⟩ := exists_nat_gt (s - a)
  refine ⟨q * N, fun m hm => ?_⟩
  unfold qorbit
  have hj : q - m % q ≤ q := Nat.sub_le _ _
  apply hδ _
  apply lt_of_lt_of_le _ (hδ₀le _ hj)
  apply ha
  have : (N : ℝ) ≤ ((m / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le hq).2 (by linarith [Nat.mul_comm q N])
  linarith

theorem qworks_exists (P : Petal g z) (hg : Continuous g) (hgz : g z = z) (hγ : QAccess g z q γ)
    (hq : 0 < q) {a₁ : ℝ} (s : ℝ) : ∃ N : ℕ, QWorks P γ a₁ s N := by
  have habs := P.absorb (qorbit g q γ s) (qorbit_tendsto hg hgz hγ hq s)
    (fun m => hγ.ne _ _ (Nat.sub_le _ _)) (Eventually.of_forall (qorbit_rec hγ hq s))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 habs
  have hle : ∀ᶠ n : ℕ in atTop, s - n ≤ a₁ :=
    (tendsto_sub_nat_atBot s).eventually (eventually_le_atBot a₁)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hle
  refine ⟨max n₀ n₁, hn₁ _ (le_max_right _ _), ?_⟩
  have := hn₀ (q * max n₀ n₁) (by nlinarith [le_max_left n₀ n₁])
  rwa [qorbit_mul q hγ hq] at this

theorem qtheta_add_one (P : Petal g z) (hg : Continuous g) (hgz : g z = z) (hγ : QAccess g z q γ)
    (hq : 0 < q) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) (s : ℝ) :
    qtheta P q γ (s + 1) = qtheta P q γ s + q := by
  obtain ⟨N, hN⟩ := qworks_exists P hg hgz hγ hq (a₁ := a₁) s
  have e : s + 1 - ((N + 1 : ℕ) : ℝ) = s - N := by push_cast; ring
  have hN' : QWorks P γ a₁ (s + 1) (N + 1) := by
    unfold QWorks; rw [e]; exact hN
  rw [qtheta_eq P hγ ha₁ hN', qtheta_eq P hγ ha₁ hN, e]
  push_cast
  ring

theorem qtheta_injective (P : Petal g z) (hg : Continuous g) (hgz : g z = z) (hγ : QAccess g z q γ)
    (hq : 0 < q) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) :
    Function.Injective (qtheta P q γ) := by
  intro s₁ s₂ heq
  obtain ⟨N₁, h₁⟩ := qworks_exists P hg hgz hγ hq (a₁ := a₁) s₁
  obtain ⟨N₂, h₂⟩ := qworks_exists P hg hgz hγ hq (a₁ := a₁) s₂
  have h₁' := qworks_mono P hγ ha₁ h₁ (le_max_left N₁ N₂)
  have h₂' := qworks_mono P hγ ha₁ h₂ (le_max_right N₁ N₂)
  rw [qtheta_eq P hγ ha₁ h₁', qtheta_eq P hγ ha₁ h₂', add_left_inj] at heq
  have h3 := hγ.inj (P.inj h₁'.2 h₂'.2 heq)
  exact sub_left_inj.1 h3

theorem qtheta_continuous (P : Petal g z) (hg : Continuous g) (hgz : g z = z) (hγ : QAccess g z q γ)
    (hq : 0 < q) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) :
    Continuous (qtheta P q γ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨N₀, h₀⟩ := qworks_exists P hg hgz hγ hq (a₁ := a₁) s₀
  obtain ⟨j, hj⟩ := exists_nat_gt (s₀ - a₁ + 1)
  set N := N₀ + j with hNdef
  have hW := qworks_mono P hγ ha₁ h₀ (Nat.le_add_right N₀ j)
  have hN : s₀ - N ≤ a₁ - 1 := by
    rw [hNdef]
    push_cast
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
    linarith
  have hcont : ContinuousAt (fun s : ℝ => γ (s - N)) s₀ :=
    ContinuousAt.comp (f := fun s : ℝ => s - (N : ℝ)) hγ.cont.continuousAt
      (continuous_sub_right _).continuousAt
  have hφc : ContinuousAt P.φ (γ (s₀ - N)) :=
    (P.diff.differentiableAt (P.isOpen.mem_nhds hW.2)).continuousAt
  have hev : ∀ᶠ s in 𝓝 s₀, qtheta P q γ s = P.φ (γ (s - N)) + q * N := by
    filter_upwards [Metric.ball_mem_nhds s₀ one_pos, hcont.preimage_mem_nhds
      (P.isOpen.mem_nhds hW.2)] with s hs hsW
    rw [Metric.mem_ball, Real.dist_eq] at hs
    apply qtheta_eq P hγ ha₁
    refine ⟨?_, hsW⟩
    have := le_abs_self (s - s₀)
    linarith
  have hc : ContinuousAt (fun s : ℝ => P.φ (γ (s - N)) + q * N) s₀ :=
    (ContinuousAt.comp (f := fun s : ℝ => γ (s - N)) hφc hcont).add continuousAt_const
  exact hc.congr (hev.mono fun s hs => hs.symm)

/-- **The lift of a `q`-access through the outgoing coordinate.** -/
theorem exists_qlift (hg : Continuous g) (hgz : g z = z) (P : Petal g z) {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨ : Outgoing g z Ψ R) (hγ : QAccess g z q γ) (hq : 0 < q) {a₁ : ℝ}
    (ha₁ : ∀ t ≤ a₁, ∀ i < q, ‖(fun v => g (g v))^[i] (γ t) - z‖ < P.ε ∧
      ‖g ((fun v => g (g v))^[i] (γ t)) - z‖ < P.ε) :
    ∃ (a : ℝ) (η : ℝ → ℂ), Continuous η ∧ (∀ s, η (s + 1) = η s + q) ∧
      Function.Injective η ∧ ∀ s ≤ a, (η s).re < -R - 2 ∧ Ψ (η s) = γ s := by
  obtain ⟨β, hβ⟩ := P.kext_affine hgz hΨ
  obtain ⟨M, hM⟩ := hΨ.near P.ε_pos
  have hθc := qtheta_continuous P hg hgz hγ hq ha₁
  have hθ1 := qtheta_add_one P hg hgz hγ hq ha₁
  have hθi := qtheta_injective P hg hgz hγ hq ha₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ Icc (-1 : ℝ) 0, (qtheta P q γ s).re ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).bddAbove_image
      (f := fun s => (qtheta P q γ s).re) (Complex.continuous_re.comp hθc).continuousOn
    exact ⟨B, fun s hs => hB ⟨s, hs, rfl⟩⟩
  have hθnat : ∀ (s : ℝ) (n : ℕ), qtheta P q γ (s + n) = qtheta P q γ s + q * n := by
    intro s n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, hθ1, ih]
      ring
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨min (-1) (-R - 4 - B + β.re), fun s => qtheta P q γ s - β,
    hθc.sub continuous_const, fun s => by simp only; rw [hθ1]; ring,
    fun s t h => hθi (sub_left_inj.1 h), ?_⟩
  intro s hs
  have hs1 : s ≤ -1 := hs.trans (min_le_left _ _)
  have hs2 : s ≤ -R - 4 - B + β.re := hs.trans (min_le_right _ _)
  have hre : (qtheta P q γ s - β).re < -R - 2 := by
    set n := ⌊-s⌋₊ with hn
    have hn1 : (n : ℝ) ≤ -s := Nat.floor_le (by linarith)
    have hn2 : -s < n + 1 := Nat.lt_floor_add_one _
    have h1 := hB (s + n) ⟨by linarith, by linarith⟩
    have h3 : (qtheta P q γ s).re = (qtheta P q γ (s + n)).re - q * n := by
      rw [hθnat]; simp
    simp only [Complex.sub_re]
    have h4 : (n : ℝ) ≤ q * n := by nlinarith
    have h5 : -s - 1 < (n : ℝ) := by linarith
    nlinarith
  refine ⟨hre, ?_⟩
  set ζ := qtheta P q γ s - β with hζ
  -- compare along a common backward index `q N`
  obtain ⟨N₁, h₁⟩ := P.works_exists hgz hΨ hM ζ
  obtain ⟨N₂, h₂⟩ := qworks_exists P hg hgz hγ hq (a₁ := a₁) s
  set N := max N₁ N₂ with hNdef
  have h₂' := qworks_mono P hγ ha₁ h₂ (le_max_right N₁ N₂)
  have hqN : N₁ ≤ q * N := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left _ hq)
  have h₁' := P.works_mono hΨ hM h₁ hqN
  have hk : kext P Ψ ζ = qtheta P q γ s := by rw [hβ, hζ, sub_add_cancel]
  rw [P.kext_eq hΨ hM h₁', qtheta_eq P hγ ha₁ h₂', Nat.cast_mul] at hk
  have hk' : P.φ (Ψ (ζ - (q : ℂ) * N)) = P.φ (γ (s - N)) := by
    linear_combination hk
  have hW1 : Ψ (ζ - (q : ℂ) * N) ∈ P.W := by
    have := h₁'.2.2.2; rwa [Nat.cast_mul] at this
  have h3 := P.inj hW1 h₂'.2 hk'
  have h3' : Ψ (ζ - ((q * N : ℕ) : ℂ)) = γ (s - N) := by rw [Nat.cast_mul]; exact h3
  rw [← hΨ.iterate (by linarith) (q * N), h3', hγ.iterate s N]

end QLift

end Submission.Obl.basin_graph_saturation_local_equations

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.periodic_escaping_access_fundamental_loop (Petal Outgoing)

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

lemma rayRadius_add_nat (t : ℝ) (q : ℕ) : rayRadius (t + q) = rayRadius t ^ (1024 ^ q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show t + ((q + 1 : ℕ) : ℝ) = (t + q) + 1 by push_cast; ring, rayRadius_add_one, ih,
      ← pow_mul, pow_succ]

lemma IsBoettcher.ten_iterate_symm (hb : IsBoettcher c b) (q : ℕ) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    (fun v => (Tantibar c)^[5] ((Tantibar c)^[5] v))^[q] (b.symm ζ) =
      b.symm (ζ ^ (1024 ^ q)) := by
  induction q generalizing ζ with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply, show (Tantibar c)^[5] ((Tantibar c)^[5] (b.symm ζ)) =
      (Tantibar c)^[10] (b.symm ζ) by rw [← iterate_add_apply], hb.ten_symm hζ,
      ih (by rw [norm_pow]; exact one_lt_pow₀ hζ (by norm_num)), ← pow_mul]
    congr 2; ring

/-- **Every angle landing at the parabolic point is fixed by `ξ ↦ ξ ^ 1024`.** -/
theorem IsBoettcher.angle_fixed {z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hb : IsBoettcher c b) (hz : ¬ Escapes c z) {ξ : ℂ} (hξ : ξ ∈ anglesAt b z) :
    ξ ^ 1024 = ξ := by
  set T := (Tantibar c)^[5] with hT
  have hTc : Continuous T :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.continuous_tantibar_iterate c 5
  have hF : Differentiable ℂ ((Tantibar c)^[10]) := by
    simpa using Submission.Obl.parabolic_boundary_conjugacy_germs.differentiable_tantibar_ten_mul
      c 1
  obtain ⟨-, hper'⟩ := hb.anglesAt_finite_periodic hinj hfix hper hd1 hd2 hconv hF
  obtain ⟨q, hq, hqξ⟩ := hper' ξ hξ
  have hξ1 := hξ.1
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ1; exact zero_ne_one hξ1
  obtain ⟨P⟩ := nonempty_returnPetal hfix hd1 hd2
  obtain ⟨Ψ, R, hΨ⟩ := exists_outgoing hinj hfix hd1 hd2 hconv
  -- the `F^q`-invariant ray
  set γ : ℝ → ℂ := fun s => rayCurve b ξ (q * s) with hγdef
  have hγn : ∀ s, 1 < ‖(rayRadius (q * s) : ℂ) * ξ‖ := fun s => norm_rayRadius_mul hξ1 _
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hγ : QAccess T z q γ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hb.symm_continuousOn.comp_continuous
        ((Complex.continuous_ofReal.comp (continuous_rayRadius.comp
          (continuous_const.mul continuous_id))).mul continuous_const) hγn
    · intro s t hst
      have h1 := congrArg b hst
      simp only [hγdef, rayCurve] at h1
      rw [hb.apply_symm (hγn s), hb.apply_symm (hγn t)] at h1
      have h2 : (rayRadius (q * s) : ℂ) = rayRadius (q * t) := mul_right_cancel₀ hξ0 h1
      have h3 := strictMono_rayRadius.injective (Complex.ofReal_injective h2)
      exact mul_left_cancel₀ hqpos.ne' h3
    · have h1 : Tendsto (fun s : ℝ => (q : ℝ) * s) atBot atBot :=
        tendsto_id.const_mul_atBot hqpos
      exact (hξ.2.comp tendsto_rayRadius).comp h1
    · intro s
      simp only [hγdef, rayCurve]
      rw [hb.ten_iterate_symm q (hγn s), mul_pow, hqξ, ← Complex.ofReal_pow,
        ← rayRadius_add_nat, show (q : ℝ) * s + q = q * (s + 1) by ring]
    · intro s j _ h
      simp only [hγdef, rayCurve] at h
      rw [hb.ten_iterate_symm j (hγn s)] at h
      exact hz (h ▸ hb.symm_escapes (by rw [norm_pow]; exact one_lt_pow₀ (hγn s) (by
        positivity)))
  -- nearness of the intermediate points, by continuity of the iterates at `z`
  have hTz : T z = z := hfix
  have hnear : ∀ i : ℕ, Tendsto (fun t => (fun v => T (T v))^[i] (γ t)) atBot (𝓝 z) ∧
      Tendsto (fun t => T ((fun v => T (T v))^[i] (γ t))) atBot (𝓝 z) := by
    intro i
    have hfixi : (fun v => T (T v))^[i] z = z :=
      Function.iterate_fixed (by simp only [hTz]) i
    have hTT : Continuous (fun v => T (T v)) := hTc.comp hTc
    have h1 : Tendsto (fun t => (fun v => T (T v))^[i] (γ t)) atBot (𝓝 z) := by
      have := ((hTT.iterate i).tendsto z).comp hγ.tend
      rw [hfixi] at this
      exact this
    refine ⟨h1, ?_⟩
    have := (hTc.tendsto z).comp h1
    rw [hTz] at this
    exact this
  have hev' : ∀ᶠ t in atBot, ∀ i ∈ Finset.range q, ‖(fun v => T (T v))^[i] (γ t) - z‖ < P.ε ∧
      ‖T ((fun v => T (T v))^[i] (γ t)) - z‖ < P.ε := by
    rw [Filter.eventually_all_finset]
    intro i _
    have h1 := (Metric.tendsto_nhds.1 (hnear i).1 P.ε P.ε_pos)
    have h2 := (Metric.tendsto_nhds.1 (hnear i).2 P.ε P.ε_pos)
    filter_upwards [h1, h2] with t ht1 ht2
    rw [dist_eq_norm] at ht1 ht2
    exact ⟨ht1, ht2⟩
  have hev : ∀ᶠ t in atBot, ∀ i < q, ‖(fun v => T (T v))^[i] (γ t) - z‖ < P.ε ∧
      ‖T ((fun v => T (T v))^[i] (γ t)) - z‖ < P.ε :=
    hev'.mono fun t ht i hi => ht i (Finset.mem_range.2 hi)
  obtain ⟨a₁, ha₁⟩ := hev.exists_forall_of_atBot
  obtain ⟨a, η, hηc, hη1, -, hηΨ⟩ := exists_qlift hTc hTz P hΨ hγ hq ha₁
  -- the normalized lift has period one; it meets its translate by `1 / q`
  set η' : ℝ → ℂ := fun s => η s / q with hη'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hη'1 : ∀ s, η' (s + 1) = η' s + 1 := by
    intro s; simp only [hη', hη1]; field_simp
  obtain ⟨s, t, hst⟩ := exists_translate (hηc.div_const _) hη'1 (1 / q)
  have hst' : η s = η t + 1 := by
    have h := hst
    push_cast at h
    field_simp at h
    linear_combination h
  -- shift far down
  obtain ⟨k, hk⟩ := exists_nat_gt (|s| + |t| + |a| + 1)
  have hshift : ∀ u : ℝ, η (u - k) = η u - q * k := by
    intro u
    have h := add_int_of_add_one hη'1 u (-(k : ℤ))
    simp only [hη'] at h
    push_cast at h
    field_simp at h
    rw [sub_eq_add_neg]
    linear_combination h
  have hsk : s - k ≤ a := by
    have := le_abs_self s; have := neg_abs_le a; have := abs_nonneg t; linarith
  have htk : t - k ≤ a := by
    have := le_abs_self t; have := neg_abs_le a; have := abs_nonneg s; linarith
  have e1 : η (s - k) = η (t - k) + 1 := by rw [hshift, hshift, hst']; ring
  have hre : (η (t - k)).re < -R - 3 / 2 := by linarith [(hηΨ _ htk).1]
  have hF1 : γ (s - k) = T (T (γ (t - k))) := by
    rw [← (hηΨ _ hsk).2, e1, ← Outgoing.feq2 hΨ hre, (hηΨ _ htk).2]
  -- compare Böttcher coordinates
  have hL : b (γ (s - k)) = ((rayRadius (q * (s - k)) : ℝ) : ℂ) * ξ := hb.apply_symm (hγn _)
  have hR : b (T (T (γ (t - k)))) = (((rayRadius (q * (t - k)) : ℝ) : ℂ) * ξ) ^ 1024 := by
    have e : T (T (γ (t - k))) = (Tantibar c)^[10] (γ (t - k)) := by
      rw [hT, ← iterate_add_apply]
    rw [e]
    show b ((Tantibar c)^[10] (b.symm (((rayRadius (q * (t - k)) : ℝ) : ℂ) * ξ))) = _
    rw [hb.ten_symm (hγn _), hb.apply_symm]
    rw [norm_pow]; exact one_lt_pow₀ (hγn _) (by norm_num)
  have hb1 : ((rayRadius (q * (s - k)) : ℝ) : ℂ) * ξ =
      (((rayRadius (q * (t - k)) : ℝ) : ℂ) * ξ) ^ 1024 := by
    rw [← hL, ← hR, hF1]
  have hn := congrArg norm hb1
  rw [norm_mul, norm_pow, norm_mul, hξ1, mul_one, mul_one] at hn
  have hne : ((rayRadius (q * (s - k)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans zero_lt_one (one_lt_rayRadius _)).ne'
  have hpos : ∀ u : ℝ, ‖((rayRadius u : ℝ) : ℂ)‖ = rayRadius u := by
    intro u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one (one_lt_rayRadius _))]
  rw [hpos, hpos] at hn
  have : ((rayRadius (q * (s - k)) : ℝ) : ℂ) * ξ =
      ((rayRadius (q * (s - k)) : ℝ) : ℂ) * ξ ^ 1024 := by
    rw [hb1, mul_pow, hn]; push_cast; ring
  exact (mul_left_cancel₀ hne this).symm

end Submission.Obl.basin_graph_saturation_local_equations
