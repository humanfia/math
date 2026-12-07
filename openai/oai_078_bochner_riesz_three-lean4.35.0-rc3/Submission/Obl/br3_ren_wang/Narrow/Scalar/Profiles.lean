-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Scalar/Profiles.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Scalar/Profiles.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Scalar.Costs

/-!
# Continuum and finite scalar gains, and Lipschitz extensions of finite profiles

Own code of session x0827 (o209).

* `CutsIn`: the cut ranges of o005/x0114's `ScalarProfileGain`.
* `ScalarGainS`: x0114's `ScalarProfileGain` (o005/x0114, `ScalarProfileGain.lean`, c19b64ee) with
  coarse exponent `s`; the fine exponent `β ≤ 1` is certified exactly. Coarse `s` is the robust
  choice: it is the frozen Frostman exponent, so it survives every finite perturbation.
* `ContProfile`: the exact continuum profile data that limits of finite profiles satisfy.
* `FinCutsIn`, `FinGain`: the finite version on block arrays, with natural cuts, an exact fine
  certificate on the array, a fine exponent on the grid `ν ℕ`, and a macroscopic chart.
* `lipExt`: the McShane extension `x ↦ min_j (h j / n + L |x - j / n|)` of a grid function.
-/

namespace Submission.Obl.br3_ren_wang.Narrow.Scalar

/-- The cut ranges of the one-ball/one-tube scheme `(a, c)`. -/
def CutsIn (a c oP oQ u v p q r z : ℝ) : Prop :=
  0 ≤ oP ∧ oP ≤ oQ ∧ oQ ≤ a ∧ 0 ≤ u ∧ u ≤ v ∧ v ≤ 1 - a - c ∧
    u ≤ p ∧ p ≤ q ∧ q ≤ u + c ∧ v ≤ r ∧ r ≤ z ∧ z ≤ v + c

/-- A strict continuum gain with coarse exponent `s` and an exact fine certificate `β`. -/
def ScalarGainS (h g : ℝ → ℝ) (s d γ : ℝ) : Prop :=
  ∃ a c β e : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c < 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < e ∧
    (∀ t, 0 ≤ t → t ≤ 1 - a - c → β * t ≤ g (c + t) - g c) ∧
    ∀ oP oQ u v p q r z : ℝ, CutsIn a c oP oQ u v p q r z →
      (d + s) / 2 - γ + e ≤ contCost h (s / 2 - γ) (s / 2 - γ) (β / 2 - γ) a c oP oQ u v p q r z

/-- Exact continuum profiles: what limits of finite original profiles satisfy. -/
structure ContProfile (s d θ : ℝ) (H F : ℝ → ℝ) : Prop where
  h_zero : H 0 = 0
  h_one : H 1 = d
  h_mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → H x ≤ H y
  h_lip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → H y - H x ≤ 2 * (y - x)
  h_lower : ∀ x, 0 ≤ x → x ≤ 1 → d * x ≤ H x
  h_excess : ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ d * x + θ ≤ H x
  f_zero : F 0 = 0
  f_one : F 1 = s
  f_mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → F x ≤ F y
  f_lip : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → F y - F x ≤ y - x
  f_lower : ∀ x, 0 ≤ x → x ≤ 1 → s * x ≤ F x

/-- The finite cut ranges, horizon `n`. -/
def FinCutsIn (n a c oP oQ u v p q r z : ℕ) : Prop :=
  oP ≤ oQ ∧ oQ ≤ a ∧ u ≤ v ∧ a + c + v ≤ n ∧ u ≤ p ∧ p ≤ q ∧ q ≤ u + c ∧
    v ≤ r ∧ r ≤ z ∧ z ≤ v + c

/-- A finite strict gain: natural `a, c`, fine exponent `j ν ∈ [βmin, 1]` certified exactly on
the pencil array, a macroscopic chart `n - a - c ≥ tmin n`, and the gain `e n` at every cut. -/
def FinGain (s d γ e ν βmin tmin : ℝ) (n : ℕ) (h f : ℕ → ℝ) : Prop :=
  ∃ a c j : ℕ, βmin ≤ j * ν ∧ j * ν ≤ 1 ∧ (a : ℝ) + c + tmin * n ≤ n ∧
    (∀ t : ℕ, a + c + t ≤ n → (j * ν) * t ≤ f (c + t) - f c) ∧
    ∀ oP oQ u v p q r z : ℕ, FinCutsIn n a c oP oQ u v p q r z →
      ((d + s) / 2 - γ + e) * n ≤
        finCost n h (s / 2 - γ) (s / 2 - γ) (j * ν / 2 - γ) a c oP oQ u v p q r z

/-! ## The McShane extension of a grid function -/

/-- `lipExt n L h x = min_{j ≤ n} (h j / n + L |x - j / n|)`. -/
noncomputable def lipExt (n : ℕ) (L : ℝ) (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun j => h j / n + L * |x - (j : ℝ) / n|)

theorem lipExt_le (n : ℕ) (L : ℝ) (h : ℕ → ℝ) (x : ℝ) {j : ℕ} (hj : j ≤ n) :
    lipExt n L h x ≤ h j / n + L * |x - (j : ℝ) / n| :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem lipExt_lip (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (h : ℕ → ℝ) (x y : ℝ) :
    lipExt n L h x ≤ lipExt n L h y + L * |x - y| := by
  obtain ⟨j, hj, hjy⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun j => h j / n + L * |y - (j : ℝ) / n|)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := lipExt_le n L h x hjn
  have hy : lipExt n L h y = h j / n + L * |y - (j : ℝ) / n| := hjy
  have htri : |x - (j : ℝ) / n| ≤ |x - y| + |y - (j : ℝ) / n| := by
    have := abs_sub_le x y ((j : ℝ) / n)
    linarith
  have := mul_le_mul_of_nonneg_left htri hL
  rw [hy]
  nlinarith

theorem abs_lipExt_sub_le (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (h : ℕ → ℝ) (x y : ℝ) :
    |lipExt n L h x - lipExt n L h y| ≤ L * |x - y| := by
  rw [abs_le]
  have h1 := lipExt_lip n hL h x y
  have h2 := lipExt_lip n hL h y x
  rw [abs_sub_comm] at h2
  constructor <;> linarith

/-- At a grid point the extension is at most the grid value. -/
theorem lipExt_grid_le {n : ℕ} (L : ℝ) (h : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    lipExt n L h ((i : ℝ) / n) ≤ h i / n := by
  have := lipExt_le n L h ((i : ℝ) / n) hi
  simpa using this

/-- At a grid point the extension is at least the grid value minus `E / n`, when the grid
function is `L`-Lipschitz up to `E`. -/
theorem grid_le_lipExt {n : ℕ} (hn : 0 < n) {L E : ℝ} (h : ℕ → ℝ) {i : ℕ}
    (hlip : ∀ j ≤ n, h i - h j ≤ L * |(i : ℝ) - j| + E) :
    (h i - E) / n ≤ lipExt n L h ((i : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply Finset.le_inf'
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := hlip j hjn
  have habs : |(i : ℝ) / n - (j : ℝ) / n| = |(i : ℝ) - j| / n := by
    rw [← sub_div, abs_div, abs_of_pos hn']
  rw [habs]
  rw [div_le_iff₀ hn']
  have : (h j / n + L * (|(i : ℝ) - j| / n)) * n = h j + L * |(i : ℝ) - j| := by
    field_simp
  rw [this]
  linarith

theorem lipExt_grid_eq {n : ℕ} (hn : 0 < n) {L : ℝ} (h : ℕ → ℝ) {i : ℕ} (hi : i ≤ n)
    (hlip : ∀ j ≤ n, h i - h j ≤ L * |(i : ℝ) - j|) :
    lipExt n L h ((i : ℝ) / n) = h i / n := by
  apply le_antisymm (lipExt_grid_le L h hi)
  have := grid_le_lipExt hn (E := 0) h (fun j hj => by simpa using hlip j hj)
  simpa using this

end Submission.Obl.br3_ren_wang.Narrow.Scalar
