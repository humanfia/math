import Mathlib

/-!
# Quadratic approximation from axis and diagonal chord bounds

Step P3 of the broad engine. Let `f` be a function on the cube `[-1,1]³`. Suppose its chords
along the three coordinate axes, and along one diagonal line `t ↦ t • α` with all
`|α i| ≥ α₀ > 0`, deviate from `f` by at most the parabolic amount `K h² θ (1-θ) / 2`. Then `f`
is uniformly close to an explicit quadratic polynomial:

* the trilinear interpolant `trilinear f` of the eight corner values is within `3K/2` of `f`
  (one coordinate at a time, `abs_sub_trilinear_le`);
* its cubic coefficient `tcxyz f` is at most `7K/α₀³` (`abs_tcxyz_le`). This is read off the
  four-point combination `c(1) - c(-1) - 2c(1/2) + 2c(-1/2)` along the diagonal, which kills
  affine functions;
* removing the cubic monomial leaves the quadratic `quadPart f` (`exists_quadratic_of_chords`).
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set

noncomputable section

/-- The closed cube `[-1,1]³` of normalized parameters. -/
def unitCube : Set (Fin 3 → ℝ) := {s | ∀ i, s i ∈ Icc (-1 : ℝ) 1}

theorem update_mem_unitCube {s : Fin 3 → ℝ} (hs : s ∈ unitCube) (i : Fin 3) {c : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) : Function.update s i c ∈ unitCube := by
  intro j
  by_cases hj : j = i
  · rw [hj, Function.update_self]
    exact hc
  · rw [Function.update_of_ne hj]
    exact hs j

theorem vec_mem_unitCube {a b c : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hc : c ∈ Icc (-1 : ℝ) 1) : (![a, b, c] : Fin 3 → ℝ) ∈ unitCube := by
  intro j
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hc

/-- The parabolic chord bound along the three coordinate axes. -/
def AxisChords (f : (Fin 3 → ℝ) → ℝ) (K : ℝ) : Prop :=
  ∀ (i : Fin 3), ∀ x ∈ unitCube, ∀ h : ℝ, x + h • Pi.single i (1 : ℝ) ∈ unitCube →
    ∀ θ ∈ Icc (0 : ℝ) 1,
      |f (x + (θ * h) • Pi.single i (1 : ℝ)) -
          ((1 - θ) * f x + θ * f (x + h • Pi.single i (1 : ℝ)))| ≤
        K * h ^ 2 * (θ * (1 - θ)) / 2

/-- The parabolic chord bound along the diagonal line `t ↦ t • α`. -/
def DiagonalChords (f : (Fin 3 → ℝ) → ℝ) (K : ℝ) (α : Fin 3 → ℝ) : Prop :=
  ∀ t₁ ∈ Icc (-1 : ℝ) 1, ∀ t₂ ∈ Icc (-1 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
    |f (((1 - θ) * t₁ + θ * t₂) • α) - ((1 - θ) * f (t₁ • α) + θ * f (t₂ • α))| ≤
      K * (t₂ - t₁) ^ 2 * (θ * (1 - θ)) / 2

/-- Linear interpolation of `g` in the coordinate `i`, between the faces `s i = ∓1`. -/
def interp (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (s : Fin 3 → ℝ) : ℝ :=
  (1 - s i) / 2 * g (Function.update s i (-1)) + (1 + s i) / 2 * g (Function.update s i 1)

theorem interp_comm {i j : Fin 3} (hij : i ≠ j) (g : (Fin 3 → ℝ) → ℝ) :
    interp i (interp j g) = interp j (interp i g) := by
  funext s
  have h1 (a : ℝ) : Function.update s i a j = s j := Function.update_of_ne hij.symm a s
  have h2 (b : ℝ) : Function.update s j b i = s i := Function.update_of_ne hij b s
  have h3 (a b : ℝ) : Function.update (Function.update s i a) j b =
      Function.update (Function.update s j b) i a := Function.update_comm hij a b s
  simp only [interp, h1, h2, h3]
  ring

/-- Interpolation is a convex combination of two face values. -/
theorem abs_interp_le {i : Fin 3} {g : (Fin 3 → ℝ) → ℝ} {B : ℝ}
    (hg : ∀ y ∈ unitCube, |g y| ≤ B) {s : Fin 3 → ℝ} (hs : s ∈ unitCube) :
    |interp i g s| ≤ B := by
  have hi := hs i
  have hw1 : 0 ≤ (1 - s i) / 2 := by linarith [hi.2]
  have hw2 : 0 ≤ (1 + s i) / 2 := by linarith [hi.1]
  have hA := hg _ (update_mem_unitCube hs i (c := -1) ⟨le_rfl, by norm_num⟩)
  have hB := hg _ (update_mem_unitCube hs i (c := 1) ⟨by norm_num, le_rfl⟩)
  unfold interp
  calc |(1 - s i) / 2 * g (Function.update s i (-1)) + (1 + s i) / 2 * g (Function.update s i 1)|
      ≤ |(1 - s i) / 2 * g (Function.update s i (-1))| +
          |(1 + s i) / 2 * g (Function.update s i 1)| := abs_add_le _ _
    _ = (1 - s i) / 2 * |g (Function.update s i (-1))| +
          (1 + s i) / 2 * |g (Function.update s i 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
    _ ≤ (1 - s i) / 2 * B + (1 + s i) / 2 * B :=
        add_le_add (mul_le_mul_of_nonneg_left hA hw1) (mul_le_mul_of_nonneg_left hB hw2)
    _ = B := by ring

/-- One axis chord: `f` is within `K/2` of its interpolation in any one coordinate. -/
theorem abs_sub_interp_le {f : (Fin 3 → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hax : AxisChords f K)
    (i : Fin 3) {s : Fin 3 → ℝ} (hs : s ∈ unitCube) :
    |f s - interp i f s| ≤ K / 2 := by
  have hi := hs i
  have hxQ : Function.update s i (-1) ∈ unitCube :=
    update_mem_unitCube hs i ⟨le_rfl, by norm_num⟩
  have hend : Function.update s i (-1) + (2 : ℝ) • Pi.single i (1 : ℝ) =
      Function.update s i 1 := by
    funext j
    by_cases hj : j = i
    · simp [hj]
      norm_num
    · simp [hj]
  have hmid : Function.update s i (-1) + ((1 + s i) / 2 * 2) • Pi.single i (1 : ℝ) = s := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj]
  have hθ : (1 + s i) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hendQ : Function.update s i (-1) + (2 : ℝ) • Pi.single i (1 : ℝ) ∈ unitCube := by
    rw [hend]
    exact update_mem_unitCube hs i ⟨by norm_num, le_rfl⟩
  have h := hax i _ hxQ 2 hendQ ((1 + s i) / 2) hθ
  rw [hmid, hend] at h
  have hint : interp i f s = (1 - (1 + s i) / 2) * f (Function.update s i (-1)) +
      (1 + s i) / 2 * f (Function.update s i 1) := by
    simp only [interp]
    ring
  have hsq : (1 + s i) / 2 * (1 - (1 + s i) / 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (s i)]
  rw [hint]
  calc _ ≤ K * 2 ^ 2 * ((1 + s i) / 2 * (1 - (1 + s i) / 2)) / 2 := h
    _ = (2 * K) * ((1 + s i) / 2 * (1 - (1 + s i) / 2)) := by ring
    _ ≤ (2 * K) * (1 / 4) := mul_le_mul_of_nonneg_left hsq (by linarith)
    _ = K / 2 := by ring

/-- The trilinear interpolant of the eight corner values. -/
def trilinear (f : (Fin 3 → ℝ) → ℝ) : (Fin 3 → ℝ) → ℝ := interp 0 (interp 1 (interp 2 f))

/-- The trilinear interpolant is within `3K/2` of `f` on the cube. -/
theorem abs_sub_trilinear_le {f : (Fin 3 → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hax : AxisChords f K) {s : Fin 3 → ℝ} (hs : s ∈ unitCube) :
    |f s - trilinear f s| ≤ 3 * K / 2 := by
  have e0 : ∀ y ∈ unitCube, |f y - interp 0 f y| ≤ K / 2 :=
    fun y hy => abs_sub_interp_le hK hax 0 hy
  have e1 : ∀ y ∈ unitCube, |f y - interp 1 f y| ≤ K / 2 :=
    fun y hy => abs_sub_interp_le hK hax 1 hy
  have e2 : ∀ y ∈ unitCube, |f y - interp 2 f y| ≤ K / 2 :=
    fun y hy => abs_sub_interp_le hK hax 2 hy
  have t2 : |interp 2 f s - interp 1 (interp 2 f) s| ≤ K / 2 := by
    rw [interp_comm (by decide : (1 : Fin 3) ≠ 2) f]
    have hsub : interp 2 f s - interp 2 (interp 1 f) s =
        interp 2 (fun y => f y - interp 1 f y) s := by
      simp only [interp]
      ring
    rw [hsub]
    exact abs_interp_le e1 hs
  have t3 : |interp 1 (interp 2 f) s - trilinear f s| ≤ K / 2 := by
    have hT : trilinear f = interp 1 (interp 2 (interp 0 f)) := by
      unfold trilinear
      rw [interp_comm (by decide : (0 : Fin 3) ≠ 1) (interp 2 f),
        interp_comm (by decide : (0 : Fin 3) ≠ 2) f]
    rw [hT]
    have hsub : interp 1 (interp 2 f) s - interp 1 (interp 2 (interp 0 f)) s =
        interp 1 (interp 2 (fun y => f y - interp 0 f y)) s := by
      simp only [interp]
      ring
    rw [hsub]
    exact abs_interp_le (fun y hy => abs_interp_le e0 hy) hs
  have t1 := e2 s hs
  have hsplit : f s - trilinear f s = (f s - interp 2 f s) +
      (interp 2 f s - interp 1 (interp 2 f) s) + (interp 1 (interp 2 f) s - trilinear f s) := by
    ring
  rw [hsplit]
  calc _ ≤ |f s - interp 2 f s| + |interp 2 f s - interp 1 (interp 2 f) s| +
        |interp 1 (interp 2 f) s - trilinear f s| := abs_add_three _ _ _
    _ ≤ K / 2 + K / 2 + K / 2 := add_le_add (add_le_add t1 t2) t3
    _ = 3 * K / 2 := by ring

/-! ### The coefficients of the trilinear interpolant -/

/-- Constant coefficient. -/
def tc0 (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] + f ![1, 1, -1] + f ![1, -1, 1] + f ![1, -1, -1] +
    f ![-1, 1, 1] + f ![-1, 1, -1] + f ![-1, -1, 1] + f ![-1, -1, -1]) / 8

/-- Coefficient of `s 0`. -/
def tcx (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] + f ![1, 1, -1] + f ![1, -1, 1] + f ![1, -1, -1] -
    f ![-1, 1, 1] - f ![-1, 1, -1] - f ![-1, -1, 1] - f ![-1, -1, -1]) / 8

/-- Coefficient of `s 1`. -/
def tcy (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] + f ![1, 1, -1] - f ![1, -1, 1] - f ![1, -1, -1] +
    f ![-1, 1, 1] + f ![-1, 1, -1] - f ![-1, -1, 1] - f ![-1, -1, -1]) / 8

/-- Coefficient of `s 2`. -/
def tcz (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] - f ![1, 1, -1] + f ![1, -1, 1] - f ![1, -1, -1] +
    f ![-1, 1, 1] - f ![-1, 1, -1] + f ![-1, -1, 1] - f ![-1, -1, -1]) / 8

/-- Coefficient of `s 0 * s 1`. -/
def tcxy (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] + f ![1, 1, -1] - f ![1, -1, 1] - f ![1, -1, -1] -
    f ![-1, 1, 1] - f ![-1, 1, -1] + f ![-1, -1, 1] + f ![-1, -1, -1]) / 8

/-- Coefficient of `s 0 * s 2`. -/
def tcxz (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] - f ![1, 1, -1] + f ![1, -1, 1] - f ![1, -1, -1] -
    f ![-1, 1, 1] + f ![-1, 1, -1] - f ![-1, -1, 1] + f ![-1, -1, -1]) / 8

/-- Coefficient of `s 1 * s 2`. -/
def tcyz (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] - f ![1, 1, -1] - f ![1, -1, 1] + f ![1, -1, -1] +
    f ![-1, 1, 1] - f ![-1, 1, -1] - f ![-1, -1, 1] + f ![-1, -1, -1]) / 8

/-- Coefficient of `s 0 * s 1 * s 2`. -/
def tcxyz (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (f ![1, 1, 1] - f ![1, 1, -1] - f ![1, -1, 1] + f ![1, -1, -1] -
    f ![-1, 1, 1] + f ![-1, 1, -1] + f ![-1, -1, 1] - f ![-1, -1, -1]) / 8

/-- The trilinear interpolant in monomial form. -/
theorem trilinear_eq (f : (Fin 3 → ℝ) → ℝ) (s : Fin 3 → ℝ) :
    trilinear f s = tc0 f + tcx f * s 0 + tcy f * s 1 + tcz f * s 2 +
      tcxy f * (s 0 * s 1) + tcxz f * (s 0 * s 2) + tcyz f * (s 1 * s 2) +
      tcxyz f * (s 0 * s 1 * s 2) := by
  have h01 (a : ℝ) : Function.update s 0 a 1 = s 1 :=
    Function.update_of_ne (by decide) a s
  have h012 (a b : ℝ) : Function.update (Function.update s 0 a) 1 b 2 = s 2 := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hc (a b c : ℝ) :
      Function.update (Function.update (Function.update s 0 a) 1 b) 2 c = ![a, b, c] := by
    funext j
    fin_cases j <;> simp
  simp only [trilinear, interp, h01, h012, hc]
  simp only [tc0, tcx, tcy, tcz, tcxy, tcxz, tcyz, tcxyz]
  ring

/-- Every coefficient of degree at most two is bounded by the corner bound. -/
theorem abs_tc_le {f : (Fin 3 → ℝ) → ℝ} {M : ℝ} (hM : ∀ s ∈ unitCube, |f s| ≤ M) :
    |tc0 f| ≤ M ∧ |tcx f| ≤ M ∧ |tcy f| ≤ M ∧ |tcz f| ≤ M ∧ |tcxy f| ≤ M ∧
      |tcxz f| ≤ M ∧ |tcyz f| ≤ M := by
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨l1, u1⟩ := abs_le.mp (hM _ (vec_mem_unitCube hp hp hp))
  obtain ⟨l2, u2⟩ := abs_le.mp (hM _ (vec_mem_unitCube hp hp hm))
  obtain ⟨l3, u3⟩ := abs_le.mp (hM _ (vec_mem_unitCube hp hm hp))
  obtain ⟨l4, u4⟩ := abs_le.mp (hM _ (vec_mem_unitCube hp hm hm))
  obtain ⟨l5, u5⟩ := abs_le.mp (hM _ (vec_mem_unitCube hm hp hp))
  obtain ⟨l6, u6⟩ := abs_le.mp (hM _ (vec_mem_unitCube hm hp hm))
  obtain ⟨l7, u7⟩ := abs_le.mp (hM _ (vec_mem_unitCube hm hm hp))
  obtain ⟨l8, u8⟩ := abs_le.mp (hM _ (vec_mem_unitCube hm hm hm))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact abs_le.mpr ⟨by simp only [tc0, tcx, tcy, tcz, tcxy, tcxz, tcyz]; linarith,
      by simp only [tc0, tcx, tcy, tcz, tcxy, tcxz, tcyz]; linarith⟩

/-- The cubic coefficient is controlled by the diagonal chords. -/
theorem abs_tcxyz_le {f : (Fin 3 → ℝ) → ℝ} {K α₀ : ℝ} {α : Fin 3 → ℝ}
    (hK : 0 ≤ K) (hα₀ : 0 < α₀) (hα : ∀ i, α₀ ≤ |α i| ∧ |α i| ≤ 1)
    (hax : AxisChords f K) (hdiag : DiagonalChords f K α) :
    |tcxyz f| ≤ 7 * (K / α₀ ^ 3) := by
  have hαQ : ∀ t : ℝ, |t| ≤ 1 → t • α ∈ unitCube := by
    intro t ht i
    have hai := (hα i).2
    have h : |t * α i| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg (α i)]
    simpa [Pi.smul_apply, smul_eq_mul] using abs_le.mp h
  have hP (t : ℝ) : trilinear f (t • α) = tc0 f + tcx f * (t * α 0) + tcy f * (t * α 1) +
      tcz f * (t * α 2) + tcxy f * ((t * α 0) * (t * α 1)) +
      tcxz f * ((t * α 0) * (t * α 2)) + tcyz f * ((t * α 1) * (t * α 2)) +
      tcxyz f * ((t * α 0) * (t * α 1) * (t * α 2)) := by
    rw [trilinear_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hΛP : trilinear f ((1 : ℝ) • α) - trilinear f ((-1 : ℝ) • α) -
      2 * trilinear f ((1 / 2 : ℝ) • α) + 2 * trilinear f ((-1 / 2 : ℝ) • α) =
        3 / 2 * tcxyz f * (α 0 * α 1 * α 2) := by
    rw [hP, hP, hP, hP]
    ring
  have hd (t : ℝ) (ht : |t| ≤ 1) : |f (t • α) - trilinear f (t • α)| ≤ 3 * K / 2 :=
    abs_sub_trilinear_le hK hax (hαQ t ht)
  have d1 := abs_le.mp (hd 1 (by norm_num))
  have d2 := abs_le.mp (hd (-1) (by norm_num))
  have d3 := abs_le.mp (hd (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num))
  have d4 := abs_le.mp (hd (-1 / 2) (by rw [abs_of_neg (by norm_num)]; norm_num))
  have c1 := hdiag (-1) ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ (3 / 4)
    ⟨by norm_num, by norm_num⟩
  have c2 := hdiag (-1) ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ (1 / 4)
    ⟨by norm_num, by norm_num⟩
  have e1 : ((1 : ℝ) - 3 / 4) * -1 + 3 / 4 * 1 = 1 / 2 := by norm_num
  have e2 : ((1 : ℝ) - 1 / 4) * -1 + 1 / 4 * 1 = -1 / 2 := by norm_num
  have b1 : K * (1 - -1) ^ 2 * (3 / 4 * (1 - 3 / 4)) / 2 = 3 * K / 8 := by ring
  have b2 : K * (1 - -1) ^ 2 * (1 / 4 * (1 - 1 / 4)) / 2 = 3 * K / 8 := by ring
  rw [e1, b1] at c1
  rw [e2, b2] at c2
  have c1' := abs_le.mp c1
  have c2' := abs_le.mp c2
  have hΛ : |3 / 2 * tcxyz f * (α 0 * α 1 * α 2)| ≤ 21 * K / 2 := by
    rw [← hΛP, abs_le]
    constructor <;>
      linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2, c1'.1, c1'.2, c2'.1, c2'.2]
  have hprod : α₀ ^ 3 ≤ |α 0 * α 1 * α 2| := by
    rw [abs_mul, abs_mul]
    have h0 := (hα 0).1
    have h1 := (hα 1).1
    have h2 := (hα 2).1
    calc α₀ ^ 3 = α₀ * α₀ * α₀ := by ring
      _ ≤ |α 0| * |α 1| * |α 2| :=
        mul_le_mul (mul_le_mul h0 h1 hα₀.le (abs_nonneg _)) h2 hα₀.le (by positivity)
  have habs : |3 / 2 * tcxyz f * (α 0 * α 1 * α 2)| =
      3 / 2 * (|tcxyz f| * |α 0 * α 1 * α 2|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    ring
  rw [habs] at hΛ
  have hmul : |tcxyz f| * α₀ ^ 3 ≤ 7 * K := by
    have := mul_le_mul_of_nonneg_left hprod (abs_nonneg (tcxyz f))
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-! ### The quadratic part -/

/-- The trilinear interpolant without its cubic monomial. -/
def quadPart (f : (Fin 3 → ℝ) → ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (tc0 f) + C (tcx f) * X 0 + C (tcy f) * X 1 + C (tcz f) * X 2 +
    C (tcxy f) * X 0 * X 1 + C (tcxz f) * X 0 * X 2 + C (tcyz f) * X 1 * X 2

theorem eval_quadPart (f : (Fin 3 → ℝ) → ℝ) (s : Fin 3 → ℝ) :
    eval s (quadPart f) = tc0 f + tcx f * s 0 + tcy f * s 1 + tcz f * s 2 +
      tcxy f * (s 0 * s 1) + tcxz f * (s 0 * s 2) + tcyz f * (s 1 * s 2) := by
  simp only [quadPart, eval_add, eval_mul, eval_C, eval_X]
  ring

theorem totalDegree_C_mul_X_le (c : ℝ) (i : Fin 3) :
    (C c * X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

theorem totalDegree_C_mul_X_mul_X_le (c : ℝ) (i j : Fin 3) :
    (C c * X i * X j : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_C_mul_X_le c i
  have h2 : (X j : MvPolynomial (Fin 3) ℝ).totalDegree = 1 := totalDegree_X j
  omega

theorem totalDegree_quadPart (f : (Fin 3 → ℝ) → ℝ) : (quadPart f).totalDegree ≤ 2 := by
  unfold quadPart
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X_le _ _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X_le _ _ _))
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_C_mul_X_mul_X_le _ _ _))
  refine (totalDegree_add _ _).trans
    (max_le ?_ ((totalDegree_C_mul_X_le _ _).trans (by norm_num)))
  refine (totalDegree_add _ _).trans
    (max_le ?_ ((totalDegree_C_mul_X_le _ _).trans (by norm_num)))
  refine (totalDegree_add _ _).trans
    (max_le ?_ ((totalDegree_C_mul_X_le _ _).trans (by norm_num)))
  rw [totalDegree_C]
  norm_num

theorem abs_coeff_C_le (c : ℝ) (e : Fin 3 →₀ ℕ) :
    |(C c : MvPolynomial (Fin 3) ℝ).coeff e| ≤ |c| := by
  rw [coeff_C]
  split_ifs <;> simp

theorem abs_coeff_C_mul_X_le (c : ℝ) (i : Fin 3) (e : Fin 3 →₀ ℕ) :
    |(C c * X i : MvPolynomial (Fin 3) ℝ).coeff e| ≤ |c| := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem abs_coeff_C_mul_X_mul_X_le (c : ℝ) (i j : Fin 3) (e : Fin 3 →₀ ℕ) :
    |(C c * X i * X j : MvPolynomial (Fin 3) ℝ).coeff e| ≤ |c| := by
  have hX : (X i * X j : MvPolynomial (Fin 3) ℝ) =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [mul_assoc, coeff_C_mul, hX, coeff_monomial]
  split_ifs <;> simp

theorem abs_coeff_quadPart_le (f : (Fin 3 → ℝ) → ℝ) (e : Fin 3 →₀ ℕ) :
    |(quadPart f).coeff e| ≤ |tc0 f| + |tcx f| + |tcy f| + |tcz f| + |tcxy f| + |tcxz f| +
      |tcyz f| := by
  unfold quadPart
  simp only [MvPolynomial.coeff_add]
  have k0 := abs_coeff_C_le (tc0 f) e
  have k1 := abs_coeff_C_mul_X_le (tcx f) 0 e
  have k2 := abs_coeff_C_mul_X_le (tcy f) 1 e
  have k3 := abs_coeff_C_mul_X_le (tcz f) 2 e
  have k4 := abs_coeff_C_mul_X_mul_X_le (tcxy f) 0 1 e
  have k5 := abs_coeff_C_mul_X_mul_X_le (tcxz f) 0 2 e
  have k6 := abs_coeff_C_mul_X_mul_X_le (tcyz f) 1 2 e
  set a0 := (C (tc0 f) : MvPolynomial (Fin 3) ℝ).coeff e
  set a1 := (C (tcx f) * X 0 : MvPolynomial (Fin 3) ℝ).coeff e
  set a2 := (C (tcy f) * X 1 : MvPolynomial (Fin 3) ℝ).coeff e
  set a3 := (C (tcz f) * X 2 : MvPolynomial (Fin 3) ℝ).coeff e
  set a4 := (C (tcxy f) * X 0 * X 1 : MvPolynomial (Fin 3) ℝ).coeff e
  set a5 := (C (tcxz f) * X 0 * X 2 : MvPolynomial (Fin 3) ℝ).coeff e
  set a6 := (C (tcyz f) * X 1 * X 2 : MvPolynomial (Fin 3) ℝ).coeff e
  have t1 := abs_add_le (a0 + a1 + a2 + a3 + a4 + a5) a6
  have t2 := abs_add_le (a0 + a1 + a2 + a3 + a4) a5
  have t3 := abs_add_le (a0 + a1 + a2 + a3) a4
  have t4 := abs_add_le (a0 + a1 + a2) a3
  have t5 := abs_add_le (a0 + a1) a2
  have t6 := abs_add_le a0 a1
  linarith

/-- **Quadratic approximation from chords.** Axis chord bounds on the cube and one diagonal
chord bound along `t ↦ t • α` with `α₀ ≤ |α i| ≤ 1` give a quadratic within `10 K / α₀³` of
`f` on the whole cube. Its coefficients are bounded by `10 (M + K / α₀³)`, where `M` bounds `|f|`
on the cube. -/
theorem exists_quadratic_of_chords (f : (Fin 3 → ℝ) → ℝ) (K M α₀ : ℝ) (α : Fin 3 → ℝ)
    (hK : 0 ≤ K) (hα₀ : 0 < α₀) (hα : ∀ i, α₀ ≤ |α i| ∧ |α i| ≤ 1)
    (hM : ∀ s ∈ unitCube, |f s| ≤ M)
    (hax : AxisChords f K) (hdiag : DiagonalChords f K α) :
    ∃ φ₂ : MvPolynomial (Fin 3) ℝ, φ₂.totalDegree ≤ 2 ∧
      (∀ e, |φ₂.coeff e| ≤ 10 * (M + K / α₀ ^ 3)) ∧
      ∀ s ∈ unitCube, |f s - eval s φ₂| ≤ 10 * K / α₀ ^ 3 := by
  have hα1 : α₀ ≤ 1 := (hα 0).1.trans (hα 0).2
  have hKα : 0 ≤ K / α₀ ^ 3 := div_nonneg hK (by positivity)
  have h0Q : (0 : Fin 3 → ℝ) ∈ unitCube := fun i => ⟨by norm_num, by norm_num⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 h0Q)
  refine ⟨quadPart f, totalDegree_quadPart f, ?_, ?_⟩
  · intro e
    have hcoef := abs_coeff_quadPart_le f e
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := abs_tc_le hM
    linarith
  · intro s hs
    have h1 := abs_sub_trilinear_le hK hax hs
    have h2 := abs_tcxyz_le hK hα₀ hα hax hdiag
    have heq : f s - eval s (quadPart f) =
        (f s - trilinear f s) + tcxyz f * (s 0 * s 1 * s 2) := by
      rw [trilinear_eq, eval_quadPart]
      ring
    have a0 := abs_le.mpr (hs 0)
    have a1 := abs_le.mpr (hs 1)
    have a2 := abs_le.mpr (hs 2)
    have hs3 : |s 0 * s 1 * s 2| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have k := mul_le_mul a0 a1 (abs_nonneg _) zero_le_one
      calc |s 0| * |s 1| * |s 2| ≤ (1 * 1) * 1 :=
            mul_le_mul k a2 (abs_nonneg _) (by norm_num)
        _ = 1 := by ring
    have hKK : K ≤ K / α₀ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : α₀ ^ 3 ≤ 1 := pow_le_one₀ hα₀.le hα1
      nlinarith
    rw [heq]
    have hm : |tcxyz f * (s 0 * s 1 * s 2)| ≤ 7 * (K / α₀ ^ 3) := by
      rw [abs_mul]
      calc |tcxyz f| * |s 0 * s 1 * s 2| ≤ 7 * (K / α₀ ^ 3) * 1 :=
            mul_le_mul h2 hs3 (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have h10 : 10 * K / α₀ ^ 3 = 10 * (K / α₀ ^ 3) := by ring
    rw [h10]
    calc _ ≤ |f s - trilinear f s| + |tcxyz f * (s 0 * s 1 * s 2)| := abs_add_le _ _
      _ ≤ 3 * K / 2 + 7 * (K / α₀ ^ 3) := add_le_add h1 hm
      _ ≤ 10 * (K / α₀ ^ 3) := by linarith

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
