/-
Adapted from: here:o018
Written by x0048 in the o018 desk.
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib

/-! Compactness of relative profiles in the critical-path argument. No bound
on the unnormalized offsets f_n(0) is needed. -/

open Set Filter
open scoped Topology NNReal BoundedContinuousFunction

namespace Submission.Lib.K4Homogenization

/-- Relative one-Lipschitz profiles on a compact depth interval have a uniform
subsequential limit, regardless of the size of their additive offsets. -/
theorem relative_profiles_uniform_subsequence (f : ℕ → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ n, LipschitzOnWith 1 (f n) (Icc 0 L)) :
    ∃ (F : Icc (0 : ℝ) L → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      LipschitzWith 1 F ∧ F ⟨0, le_rfl, hL⟩ = 0 ∧
      TendstoUniformly (fun n (x : Icc (0 : ℝ) L) => f (φ n) x - f (φ n) 0) F atTop := by
  let J := Icc (0 : ℝ) L
  let x₀ : J := ⟨0, le_rfl, hL⟩
  have hLipJ (n : ℕ) : LipschitzWith 1 (fun x : J => f n x - f n 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul,
      Subtype.dist_eq] using (hLip n).dist_le_mul x x.property y y.property
  let g : ℕ → (J →ᵇ ℝ) := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨(fun x => f n x - f n 0), (hLipJ n).continuous⟩
  have hvalues (n : ℕ) (x : J) : g n x ∈ Icc (-L) L := by
    have h := (hLipJ n).dist_le_mul x x₀
    have h' : |g n x| ≤ (x : ℝ) := by
      simpa [g, x₀, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg x.property.1] using h
    exact abs_le.mp (h'.trans x.property.2)
  have hequicont : Equicontinuous ((↑) : Set.range g → J → ℝ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy u
    obtain ⟨n, hn⟩ := u.property
    rw [← hn]
    exact ((hLipJ n).dist_le_mul x y).trans_lt
      (by simpa only [NNReal.coe_one, one_mul, dist_comm] using hy)
  have hcompact : IsCompact (closure (Set.range g)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-L) L) isCompact_Icc (Set.range g)
      (by rintro u x ⟨n, rfl⟩; exact hvalues n x) hequicont
  obtain ⟨F, hF, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hUni := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hpoint (x : J) := hUni.tendsto_at x
  have hFLip : LipschitzWith 1 (F : J → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hpoint x).dist (hpoint y))
      (Eventually.of_forall (fun n => (hLipJ (φ n)).dist_le_mul x y))
  have hzero : F x₀ = 0 := by
    apply tendsto_nhds_unique (hpoint x₀)
    simp [g, x₀]
  exact ⟨F, φ, hφ, hFLip, hzero, hUni⟩

/-- Monotonicity survives the same uniform extraction. The normalized limit has
the full profile bounds `0 ≤ F(x) ≤ x` on the depth interval. -/
theorem monotone_relative_profiles_uniform_subsequence (f : ℕ → ℝ → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ n, LipschitzOnWith 1 (f n) (Icc 0 L))
    (hmono : ∀ n, MonotoneOn (f n) (Icc 0 L)) :
    ∃ (F : Icc (0 : ℝ) L → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      LipschitzWith 1 F ∧ Monotone F ∧ F ⟨0, le_rfl, hL⟩ = 0 ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ (x : ℝ)) ∧
      TendstoUniformly (fun n (x : Icc (0 : ℝ) L) => f (φ n) x - f (φ n) 0) F atTop := by
  obtain ⟨F, φ, hφ, hF, hF0, hlim⟩ := relative_profiles_uniform_subsequence f L hL hLip
  have hMF : Monotone F := by
    intro x y hxy
    exact le_of_tendsto_of_tendsto (hlim.tendsto_at x) (hlim.tendsto_at y)
      (Eventually.of_forall fun n =>
        sub_le_sub_right (hmono (φ n) x.property y.property hxy) _)
  refine ⟨F, φ, hφ, hF, hMF, hF0, ?_, hlim⟩
  intro x
  have hnonneg : 0 ≤ F x := by
    have h := hMF (show (⟨0, le_rfl, hL⟩ : Icc (0 : ℝ) L) ≤ x from x.property.1)
    rwa [hF0] at h
  refine ⟨hnonneg, ?_⟩
  calc
    F x ≤ |F x| := le_abs_self _
    _ = dist (F x) (F ⟨0, le_rfl, hL⟩) := by rw [hF0, Real.dist_eq, sub_zero]
    _ ≤ dist x ⟨0, le_rfl, hL⟩ := by simpa using hF.dist_le_mul x ⟨0, le_rfl, hL⟩
    _ = (x : ℝ) := by simp [Subtype.dist_eq, abs_of_nonneg x.property.1]

/-- A strict secant deficit gives a tilted minimum away from the left endpoint.
It has the desired local slope cap and a strictly subunit GLOBAL terminal cap,
including the earlier part of the depth interval. -/
theorem tilted_minimum_terminal_cap (f : ℝ → ℝ) (a b d gap : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hd0 : 0 ≤ d) (hd1 : d < 1) (hgap : 0 < gap)
    (hLip : LipschitzOnWith 1 f (Icc 0 b))
    (hsec : f b - f a ≤ d * (b - a) - gap) :
    ∃ r d' : ℝ, r ∈ Icc a b ∧ gap / 2 ≤ r - a ∧ 0 ≤ d' ∧ d' < 1 ∧
      d' ≤ 1 - (1 - d) * gap / (2 * b) ∧
      (∀ x ∈ Icc a r, f r - f x ≤ d * (r - x)) ∧
      (∀ x ∈ Icc 0 a, f r - f x ≤ (r - x) - (1 - d) * (r - a)) ∧
      ∀ x ∈ Icc 0 r, f r - f x ≤ d' * (r - x) := by
  have hsub : Icc a b ⊆ Icc 0 b := fun x hx => ⟨ha.trans hx.1, hx.2⟩
  have hcont : ContinuousOn (fun x => f x - d * x) (Icc a b) :=
    (hLip.continuousOn.mono hsub).sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont
  have hfa : a ∈ Icc 0 b := ⟨ha, hab.le⟩
  have hfr : r ∈ Icc 0 b := hsub hr
  have hafr : f a - f r ≤ r - a := by
    calc
      _ ≤ |f a - f r| := le_abs_self _
      _ = dist (f a) (f r) := (Real.dist_eq _ _).symm
      _ ≤ dist a r := by simpa using hLip.dist_le_mul a hfa r hfr
      _ = r - a := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1)]; ring
  have hminb : f r - d * r ≤ f b - d * b := hmin ⟨hab.le, le_rfl⟩
  have hfloor : gap / 2 ≤ r - a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1.le) (sub_nonneg.mpr hr.1)]
  have hlocal : ∀ x ∈ Icc a r, f r - f x ≤ d * (r - x) := by
    intro x hx
    have hm : f r - d * r ≤ f x - d * x := hmin ⟨hx.1, hx.2.trans hr.2⟩
    nlinarith
  have hprefix : ∀ x ∈ Icc 0 a, f r - f x ≤ (r - x) - (1 - d) * (r - a) := by
    intro x hx
    have hax : f a - f x ≤ a - x := by
      calc
        _ ≤ |f a - f x| := le_abs_self _
        _ = dist (f a) (f x) := (Real.dist_eq _ _).symm
        _ ≤ dist a x := by
          simpa using hLip.dist_le_mul a hfa x ⟨hx.1, hx.2.trans hab.le⟩
        _ = a - x := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    have hca := hlocal a ⟨le_rfl, hr.1⟩
    nlinarith
  have hrpos : 0 < r := by nlinarith
  let drop : ℝ := (1 - d) * (r - a)
  have hdrop : 0 < drop := mul_pos (sub_pos.mpr hd1) (by nlinarith)
  have hdrop_le : drop ≤ (1 - d) * r :=
    mul_le_mul_of_nonneg_left (sub_le_self r ha) (sub_nonneg.mpr hd1.le)
  have hglobal_d : d ≤ 1 - drop / r := by
    have hdiv := (div_le_iff₀ hrpos).2 hdrop_le
    linarith
  have hbpos : 0 < b := lt_of_le_of_lt ha hab
  have hquant : (1 - d) * gap / (2 * b) ≤ drop / r := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * b) hrpos).2
    have hgapdrop : (1 - d) * gap ≤ 2 * drop := by
      dsimp [drop]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1.le) (by linarith : 0 ≤ 2 * (r - a) - gap)]
    have h₁ := mul_le_mul_of_nonneg_right hgapdrop hrpos.le
    have h₂ := mul_le_mul_of_nonneg_left hr.2 (show 0 ≤ 2 * drop by positivity)
    nlinarith
  refine ⟨r, 1 - drop / r, hr, hfloor, hd0.trans hglobal_d,
    (by have h := div_pos hdrop hrpos; linarith), (by linarith), hlocal, hprefix, ?_⟩
  intro x hx
  by_cases hxa : x ≤ a
  · have hp := hprefix x ⟨hx.1, hxa⟩
    have hratio : 0 ≤ drop / r := div_nonneg hdrop.le hrpos.le
    have hcancel : drop / r * r = drop := div_mul_cancel₀ drop hrpos.ne'
    have hprod := mul_nonneg hratio hx.1
    change f r - f x ≤ (1 - drop / r) * (r - x)
    change f r - f x ≤ (r - x) - drop at hp
    nlinarith
  · exact (hlocal x ⟨le_of_not_ge hxa, hx.2⟩).trans
      (mul_le_mul_of_nonneg_right hglobal_d (sub_nonneg.mpr hx.2))

end Submission.Lib.K4Homogenization
