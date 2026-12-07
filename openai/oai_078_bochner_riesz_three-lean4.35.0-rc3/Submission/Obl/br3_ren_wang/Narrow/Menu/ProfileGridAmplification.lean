-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Menu/ProfileGridAmplification.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Menu/ProfileGridAmplification.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
-- Ported (inlined) from this LOT tree: o005, session x0114, branch x0114 at commit a9ada096,
-- file Submission/Obl/br3_ren_wang/ProfileGridAmplification.lean; only the module/namespace prefix Submission.Obl.br3_ren_wang was renamed to
-- Submission.Obl.br3_ren_wang.Narrow.Menu. Its own provenance notes below are kept as they were.
import Mathlib

/-!
A finite amplification alternative for an arbitrary profile excess.
The selected preceding value may be positive. Its cost is paid by a
large enough increase at the next grid point, with a quantitative bound
depending only on the grid length and the amplification factor.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileGridAmplification

/-- A sequence starting at zero and reaching theta has a step that
beats C times its preceding value, with a uniform positive surplus. -/
theorem exists_amplifying_step (E : ℕ → ℝ) {M : ℕ} {C θ : ℝ}
    (hM : 0 < M) (hC : 1 ≤ C) (hθ : 0 < θ) (hzero : E 0 = 0)
    (hexcess : ∃ j : ℕ, j ≤ M ∧ θ ≤ E j) :
    ∃ j : ℕ, j < M ∧ θ / (2 * (M : ℝ) * C ^ M) ≤ E (j + 1) - C * E j := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let δ := θ / (2 * (M : ℝ) * C ^ M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  by_contra! hno
  have hbound (j : ℕ) (hj : j ≤ M) : E j ≤ δ * (j : ℝ) * C ^ j := by
    induction j with
    | zero => simp only [hzero, Nat.cast_zero, mul_zero, zero_mul, le_refl]
    | succ j ih =>
      have hjM : j < M := by omega
      have ih' := ih (Nat.le_of_lt hjM)
      have hstep : E (j + 1) ≤ C * E j + δ := by
        have hh := hno j hjM
        change E (j + 1) - C * E j < δ at hh
        linarith only [hh]
      have hpow : 1 ≤ C ^ (j + 1) := one_le_pow₀ hC
      calc
        E (j + 1) ≤ C * E j + δ := hstep
        _ ≤ C * (δ * (j : ℝ) * C ^ j) + δ := by
          linarith only [mul_le_mul_of_nonneg_left ih' hCpos.le]
        _ = δ * (j : ℝ) * C ^ (j + 1) + δ := by rw [pow_succ]; ring
        _ ≤ δ * (j : ℝ) * C ^ (j + 1) + δ * C ^ (j + 1) := by
          nlinarith only [mul_le_mul_of_nonneg_left hpow hδ.le]
        _ = δ * ((j + 1 : ℕ) : ℝ) * C ^ (j + 1) := by push_cast; ring
  obtain ⟨j, hjM, hθj⟩ := hexcess
  have hpower : C ^ j ≤ C ^ M := pow_le_pow_right₀ hC hjM
  have hjreal : (j : ℝ) ≤ M := Nat.cast_le.mpr hjM
  have hprod : (j : ℝ) * C ^ j ≤ (M : ℝ) * C ^ M :=
    mul_le_mul hjreal hpower (pow_nonneg hCpos.le _) (Nat.cast_nonneg _)
  have hb : E j ≤ δ * (M : ℝ) * C ^ M := by
    calc
      _ ≤ δ * (j : ℝ) * C ^ j := hbound j hjM
      _ = δ * ((j : ℝ) * C ^ j) := by ring
      _ ≤ δ * ((M : ℝ) * C ^ M) := mul_le_mul_of_nonneg_left hprod hδ.le
      _ = _ := by ring
  have hcancel : δ * (M : ℝ) * C ^ M = θ / 2 := by
    dsimp [δ]
    field_simp
  rw [hcancel] at hb
  linarith only [hθj, hb, hθ]

/-- A fine enough grid sees a fixed Lipschitz excess, and hence has
an amplifying step with an explicit surplus. No concavity is assumed. -/
theorem exists_grid_amplification (E : ℝ → ℝ) {c K C θ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hK : 0 ≤ K) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hmesh : K * c ≤ θ / 2) (hzero : E 0 = 0)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |E x - E y| ≤ K * |x - y|)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, θ ≤ E x) :
    ∃ j : ℕ, j < ⌊1 / c⌋₊ ∧ ((j + 1 : ℕ) : ℝ) * c ≤ 1 ∧
      θ / (4 * (⌊1 / c⌋₊ : ℝ) * C ^ ⌊1 / c⌋₊) ≤
        E (((j + 1 : ℕ) : ℝ) * c) - C * E ((j : ℝ) * c) := by
  let M : ℕ := ⌊1 / c⌋₊
  have hM : 0 < M := Nat.floor_pos.mpr ((le_div_iff₀ hc).mpr (by simpa using hc1))
  obtain ⟨x, hx, hθx⟩ := hexcess
  let i : ℕ := ⌊x / c⌋₊
  have hiM : i ≤ M := Nat.floor_le_floor (div_le_div_of_nonneg_right hx.2 hc.le)
  have hfloor : (i : ℝ) * c ≤ x := by
    exact (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hx.1 hc.le))
  have hnear : x - (i : ℝ) * c ≤ c := by
    have hh := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (x / c))
    change x < ((i : ℝ) + 1) * c at hh
    linarith only [hh]
  have hix : (i : ℝ) * c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hc.le, hfloor.trans hx.2⟩
  have hgrid : θ / 2 ≤ E ((i : ℝ) * c) := by
    have hh := (le_abs_self (E x - E ((i : ℝ) * c))).trans (hlip x hx _ hix)
    rw [abs_of_nonneg (sub_nonneg.mpr hfloor)] at hh
    have hm := mul_le_mul_of_nonneg_left hnear hK
    linarith only [hh, hm, hmesh, hθx]
  have he0 : (fun j : ℕ => E ((j : ℝ) * c)) 0 = 0 := by simpa using hzero
  obtain ⟨j, hjM, hj⟩ := exists_amplifying_step (fun j : ℕ => E ((j : ℝ) * c))
    hM hC (half_pos hθ) he0 ⟨i, hiM, hgrid⟩
  have hMbound : (M : ℝ) * c ≤ 1 :=
    (le_div_iff₀ hc).mp (Nat.floor_le (one_div_nonneg.mpr hc.le))
  have hjc : ((j + 1 : ℕ) : ℝ) * c ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_iff.mpr hjM)) hc.le).trans hMbound
  refine ⟨j, hjM, hjc, ?_⟩
  convert hj using 1 <;> dsimp only [M] <;> ring

/-- A lower bound for the mesh gives a single surplus valid for all
larger meshes in the allowed range. -/
theorem exists_grid_amplification_on_meshes (E : ℝ → ℝ) {c₀ c K C θ : ℝ}
    (hc₀ : 0 < c₀) (hcc : c₀ ≤ c) (hc1 : c ≤ 1)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hθ : 0 < θ)
    (hmesh : K * c ≤ θ / 2) (hzero : E 0 = 0)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |E x - E y| ≤ K * |x - y|)
    (hexcess : ∃ x ∈ Set.Icc (0 : ℝ) 1, θ ≤ E x) :
    ∃ j : ℕ, j < ⌊1 / c⌋₊ ∧ ((j + 1 : ℕ) : ℝ) * c ≤ 1 ∧
      θ / (4 * (⌊1 / c₀⌋₊ : ℝ) * C ^ ⌊1 / c₀⌋₊) ≤
        E (((j + 1 : ℕ) : ℝ) * c) - C * E ((j : ℝ) * c) := by
  have hc : 0 < c := hc₀.trans_le hcc
  obtain ⟨j, hj, hjc, hg⟩ := exists_grid_amplification E hc hc1 hK hC hθ
    hmesh hzero hlip hexcess
  have hM : ⌊1 / c⌋₊ ≤ ⌊1 / c₀⌋₊ :=
    Nat.floor_le_floor (one_div_le_one_div_of_le hc₀ hcc)
  have hMpos : 0 < ⌊1 / c⌋₊ :=
    Nat.floor_pos.mpr ((le_div_iff₀ hc).mpr (by simpa using hc1))
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hp := mul_le_mul (Nat.cast_le.mpr hM : (⌊1 / c⌋₊ : ℝ) ≤ ⌊1 / c₀⌋₊)
    (pow_le_pow_right₀ hC hM) (pow_nonneg hCpos.le _) (Nat.cast_nonneg _)
  have hden := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 4 by norm_num)
  have hsmall : θ / (4 * (⌊1 / c₀⌋₊ : ℝ) * C ^ ⌊1 / c₀⌋₊) ≤
      θ / (4 * (⌊1 / c⌋₊ : ℝ) * C ^ ⌊1 / c⌋₊) := by
    apply div_le_div_of_nonneg_left hθ.le (by positivity)
    nlinarith only [hden]
  exact ⟨j, hj, hjc, hsmall.trans hg⟩

end Submission.Obl.br3_ren_wang.Narrow.Menu.ProfileGridAmplification
