import Submission.Parallelogram

open scoped InnerProductSpace
open Set Submodule

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- A complex Hilbert space of rank at least three has a unit vector orthogonal to any
two prescribed vectors. -/
theorem exists_unit_orthogonal_pair_of_rank
    (hdim : 3 ≤ Module.rank ℂ H) (x y : H) :
    ∃ z : H, ‖z‖ = 1 ∧ inner ℂ x z = 0 ∧ inner ℂ y z = 0 := by
  classical
  let s : Finset H := {x, y}
  let K : Submodule ℂ H := span ℂ (s : Set H)
  letI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have hK : K ≠ ⊤ := by
    intro htop
    have hrank : Module.rank ℂ H ≤ 2 := by
      rw [← rank_top ℂ H, ← htop]
      exact (rank_span_finset_le s).trans (by
        simpa [s] using Finset.card_insert_le x ({y} : Finset H))
    have : (3 : Cardinal) ≤ 2 := hdim.trans hrank
    norm_num at this
  have hperp : K.orthogonal ≠ ⊥ := by
    intro hbot
    exact hK ((Submodule.orthogonal_eq_bot_iff (K := K)).mp hbot)
  letI : Nontrivial K.orthogonal := Submodule.nontrivial_iff_ne_bot.mpr hperp
  obtain ⟨w, hw⟩ : ∃ w : K.orthogonal, w ≠ 0 := exists_ne 0
  have hwcoe : (w : H) ≠ 0 := fun h ↦ hw (Submodule.coe_eq_zero.mp h)
  have hwnorm : ‖(w : H)‖ ≠ 0 := norm_ne_zero_iff.mpr hwcoe
  let z : H := ((‖(w : H)‖ : ℂ)⁻¹) • (w : H)
  refine ⟨z, ?_, ?_, ?_⟩
  · simp [z, norm_smul, hwnorm]
  · have hxK : x ∈ K := Submodule.subset_span (by simp [s])
    have hxw : inner ℂ x (w : H) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hxK w.2
    simp [z, hxw]
  · have hyK : y ∈ K := Submodule.subset_span (by simp [s])
    have hyw : inner ℂ y (w : H) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hyK w.2
    simp [z, hyw]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The orthogonal-complement vector can be given any prescribed nonnegative norm. -/
theorem exists_orthogonal_pair_with_norm_of_rank
    (hdim : 3 ≤ Module.rank ℂ H) (x y : H) (r : ℝ) (hr : 0 ≤ r) :
    ∃ z : H, ‖z‖ = r ∧ inner ℂ x z = 0 ∧ inner ℂ y z = 0 := by
  obtain ⟨u, hu, hxu, hyu⟩ := exists_unit_orthogonal_pair_of_rank hdim x y
  refine ⟨(r : ℂ) • u, ?_, ?_, ?_⟩
  · rw [norm_smul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
  · simp [inner_smul_right_eq_smul, hxu]
  · simp [inner_smul_right_eq_smul, hyu]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- A normalized orthogonal pair can be completed to an orthonormal triple. -/
theorem exists_orthonormalTriple_of_pair (hdim : 3 ≤ Module.rank ℂ H)
    {e d : H} (he : ‖e‖ = 1) (hd : ‖d‖ = 1) (hed : inner ℂ e d = 0) :
    ∃ p : Fin 3 → H, Orthonormal ℂ p ∧ p 0 = e ∧ p 1 = d := by
  obtain ⟨z, hz, hez, hdz⟩ := exists_unit_orthogonal_pair_of_rank hdim e d
  let p : Fin 3 → H := ![e, d, z]
  refine ⟨p, ?_, rfl, rfl⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [p, he, hd, hz, hed, hez, hdz, inner_eq_zero_symm.mp hed,
      inner_eq_zero_symm.mp hez, inner_eq_zero_symm.mp hdz,
      inner_self_eq_norm_sq_to_K]

/-- The defect vanishes for orthogonal vectors of the same norm. -/
theorem frameDefect_eq_zero_of_orthogonal_of_norm_eq
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y : H} (hxy : inner ℂ x y = 0) (hnorm : ‖x‖ = ‖y‖) :
    frameDefect f x y = 0 := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst y
    simp
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let r : ℂ := (‖x‖ : ℂ)
  let e : H := r⁻¹ • x
  let d : H := r⁻¹ • y
  have he : ‖e‖ = 1 := by simp [e, r, norm_smul, hr]
  have hd : ‖d‖ = 1 := by
    change ‖r⁻¹ • y‖ = 1
    rw [norm_smul, hnorm.symm]
    simp [r, hr]
  have hed : inner ℂ e d = 0 := by simp [e, d, hxy]
  obtain ⟨p, hp, hp0, hp1⟩ := exists_orthonormalTriple_of_pair hdim he hd hed
  have hpara := frameQuadratic_orthonormalTriple_pair_parallelogram
    f p hp 0 1 (by decide)
  rw [hp0, hp1] at hpara
  have hre : r • e = x := by simp [r, e, hr]
  have hrd : r • d = y := by simp [r, d, hr]
  have hzero : frameDefect f e d = 0 :=
    (frameDefect_eq_zero_iff f e d).2 (by linarith)
  have hscale := frameDefect_smul f r e d
  rw [hre, hrd, hzero, mul_zero] at hscale
  exact hscale

/-- On an orthogonal pair, exchanging the two norms along the normalized rays negates
the defect. -/
theorem frameDefect_swap_orthogonal
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y : H} (hxy : inner ℂ x y = 0) :
    frameDefect f x y =
      -frameDefect f
        ((‖y‖ : ℂ) • ((‖x‖ : ℂ)⁻¹ • x))
        ((‖x‖ : ℂ) • ((‖y‖ : ℂ)⁻¹ • y)) := by
  by_cases hx : x = 0
  · subst x
    simp
  by_cases hy : y = 0
  · subst y
    simp
  let e : H := ((‖x‖ : ℂ)⁻¹) • x
  let d : H := ((‖y‖ : ℂ)⁻¹) • y
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hxnorm]
  have hd : ‖d‖ = 1 := by simp [d, norm_smul, hynorm]
  have hed : inner ℂ e d = 0 := by simp [e, d, hxy]
  obtain ⟨p, hp, hp0, hp1⟩ := exists_orthonormalTriple_of_pair hdim he hd hed
  let b : HilbertBasis (LiftedTripleGSIndex.{u, v} p) ℂ H := hilbertBasisWithTriple p
  let i : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp 0
  let j : LiftedTripleGSIndex.{u, v} p := tripleIndex p hp 1
  have hbi : b i = e := by
    change hilbertBasisWithTriple p (tripleIndex p hp 0) = e
    rw [hilbertBasisWithTriple_tripleIndex, hp0]
  have hbj : b j = d := by
    change hilbertBasisWithTriple p (tripleIndex p hp 1) = d
    rw [hilbertBasisWithTriple_tripleIndex, hp1]
  have hij : i ≠ j := by
    intro hij
    have : e = d := by rw [← hbi, ← hbj, hij]
    rw [this, inner_self_eq_norm_sq_to_K, hd] at hed
    norm_num at hed
  have hswap := frameDefect_rotation_coeff_swap' f b i j hij ‖x‖ ‖y‖
  have hxe : (‖x‖ : ℂ) • e = x := by simp [e, hxnorm]
  have hyd : (‖y‖ : ℂ) • d = y := by simp [d, hynorm]
  rw [hbi, hbj, hxe, hyd] at hswap
  linarith

/-- Norm descent for the defect on an orthogonal pair. The two equal-norm terms on
one side of the fourth-difference identity vanish. -/
theorem frameDefect_orthogonal_norm_descent
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    {x y : H} (hxy : inner ℂ x y = 0) (hnorm : ‖x‖ ≤ ‖y‖) :
    ∃ z : H,
      ‖z‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 ∧
      inner ℂ x z = 0 ∧ inner ℂ y z = 0 ∧
      frameDefect f (x + y) z + frameDefect f (x - y) z -
          2 * frameDefect f x z = -2 * frameDefect f x y := by
  have hsquare : 0 ≤ ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  obtain ⟨z, hz, hxz, hyz⟩ := exists_orthogonal_pair_with_norm_of_rank hdim x y
    (Real.sqrt (‖y‖ ^ 2 - ‖x‖ ^ 2)) (Real.sqrt_nonneg _)
  have hzsquare : ‖z‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    rw [hz, Real.sq_sqrt hsquare]
  have hzy : inner ℂ z y = 0 := inner_eq_zero_symm.mp hyz
  have hplusOrth : inner ℂ (x + z) y = 0 := by
    rw [inner_add_left, hxy, hzy, add_zero]
  have hminusOrth : inner ℂ (x - z) y = 0 := by
    rw [inner_sub_left, hxy, hzy, sub_zero]
  have hplusSquare : ‖x + z‖ ^ 2 = ‖y‖ ^ 2 := by
    calc
      ‖x + z‖ ^ 2 = ‖x‖ ^ 2 + 2 * RCLike.re (inner ℂ x z) + ‖z‖ ^ 2 :=
        norm_add_sq (𝕜 := ℂ) x z
      _ = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by rw [hxz]; norm_num
      _ = ‖y‖ ^ 2 := by linarith
  have hminusSquare : ‖x - z‖ ^ 2 = ‖y‖ ^ 2 := by
    calc
      ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re (inner ℂ x z) + ‖z‖ ^ 2 :=
        norm_sub_sq (𝕜 := ℂ) x z
      _ = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by rw [hxz]; norm_num
      _ = ‖y‖ ^ 2 := by linarith
  have hplusNorm : ‖x + z‖ = ‖y‖ := by
    nlinarith [norm_nonneg (x + z), norm_nonneg y]
  have hminusNorm : ‖x - z‖ = ‖y‖ := by
    nlinarith [norm_nonneg (x - z), norm_nonneg y]
  have hplusZero := frameDefect_eq_zero_of_orthogonal_of_norm_eq
    f hdim hplusOrth hplusNorm
  have hminusZero := frameDefect_eq_zero_of_orthogonal_of_norm_eq
    f hdim hminusOrth hminusNorm
  have hcomm : frameDefect f y z = frameDefect f z y := frameDefect_comm f y z
  have hfour := frameDefect_cocycle f x y z
  refine ⟨z, hzsquare, hxz, hyz, ?_⟩
  rw [hplusZero, hminusZero, hcomm] at hfour
  linarith

omit [TopologicalSpace.SeparableSpace H] in
/-- An exact algebraic decomposition of a defect after adjoining an auxiliary
vector. -/
theorem frameDefect_auxiliary_decomposition
    (f : SphereFrameFunction.{u, v} H) (x y z : H) (c : ℂ) :
    frameDefect f x y =
      (frameDefect f (x + z) (y + c • z) +
          frameDefect f (x - z) (y - c • z) -
          frameDefect f (x + y) ((1 + c) • z) -
          frameDefect f (x - y) ((1 - c) • z)) / 2 +
        frameDefect f x z + frameDefect f y (c • z) -
          frameDefect f z (c • z) := by
  unfold frameDefect
  rw [show x + z + (y + c • z) = (x + y) + (1 + c) • z by module,
    show x + z - (y + c • z) = (x - y) + (1 - c) • z by module,
    show x - z + (y - c • z) = (x + y) - (1 + c) • z by module,
    show x - z - (y - c • z) = (x - y) - (1 - c) • z by module,
    show z + c • z = (1 + c) • z by module,
    show z - c • z = (1 - c) • z by module]
  ring

/-- In rank at least three, a parallelogram law known on orthogonal pairs extends to
all pairs. -/
theorem frameQuadratic_parallelogram_of_orthogonal
    (f : SphereFrameFunction.{u, v} H) (hdim : 3 ≤ Module.rank ℂ H)
    (horth : ∀ x y : H, inner ℂ x y = 0 →
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y)) :
    ∀ x y : H,
      frameQuadratic f (x + y) + frameQuadratic f (x - y) =
        2 * (frameQuadratic f x + frameQuadratic f y) := by
  intro x y
  obtain ⟨z, hz, hxz, hyz⟩ := exists_unit_orthogonal_pair_of_rank hdim x y
  let c : ℂ := -inner ℂ x y
  have hzy : inner ℂ z y = 0 := inner_eq_zero_symm.mp hyz
  have hzz : inner ℂ z z = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hz]
    norm_num
  have huvPlus : inner ℂ (x + z) (y + c • z) = 0 := by
    simp only [inner_add_left, inner_add_right, inner_smul_right, hxz,
      hzy, hzz, mul_one, zero_add, add_zero]
    simp [c]
  have huvMinus : inner ℂ (x - z) (y - c • z) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, hxz,
      hzy, hzz, sub_zero, zero_sub]
    simp [c]
  have hxyPlus : inner ℂ (x + y) ((1 + c) • z) = 0 := by
    simp [hxz, hyz]
  have hxyMinus : inner ℂ (x - y) ((1 - c) • z) = 0 := by
    simp [hxz, hyz]
  have hxc : inner ℂ x z = 0 := hxz
  have hyc : inner ℂ y (c • z) = 0 := by
    simp [hyz]
  have h₁ := horth (x + z) (y + c • z) huvPlus
  have h₂ := horth (x - z) (y - c • z) huvMinus
  have h₃ := horth (x + y) ((1 + c) • z) hxyPlus
  have h₄ := horth (x - y) ((1 - c) • z) hxyMinus
  have h₅ := horth x z hxc
  have h₆ := horth y (c • z) hyc
  have hcol := frameQuadratic_parallelogram_smul f c z
  rw [show x + z + (y + c • z) = (x + y) + (1 + c) • z by module,
    show x + z - (y + c • z) = (x - y) + (1 - c) • z by module] at h₁
  rw [show x - z + (y - c • z) = (x + y) - (1 + c) • z by module,
    show x - z - (y - c • z) = (x - y) - (1 - c) • z by module] at h₂
  rw [show z + c • z = (1 + c) • z by module,
    show z - c • z = (1 - c) • z by module] at hcol
  linarith

/-- A bounded additive real-valued map is determined by its value at one. In
particular, if that value vanishes, then so does the map. -/
theorem AddMonoidHom.eq_zero_of_bounded_Icc (g : ℝ →+ ℝ) (hg_one : g 1 = 0)
    (C : ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C) : g = 0 := by
  have hbound : Bornology.IsBounded (g '' Icc (-1 : ℝ) 1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max C 0, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_cases hx0 : 0 ≤ x
    · exact (hC x ⟨hx0, hx.2⟩).trans (le_max_left _ _)
    · have hneg : -x ∈ Icc (0 : ℝ) 1 :=
        ⟨neg_nonneg.mpr (le_of_not_ge hx0), by linarith [hx.1]⟩
      rw [show x = -(-x) by ring, map_neg, abs_neg]
      exact (hC (-x) hneg).trans (le_max_left _ _)
  have hcont : Continuous g := by
    apply g.continuous_of_isBounded_nhds_zero (s := Icc (-1 : ℝ) 1)
    · exact mem_nhds_iff.mpr
        ⟨Ioo (-1 : ℝ) 1, Ioo_subset_Icc_self, isOpen_Ioo, by simp⟩
    · exact hbound
  ext t
  change g t = 0
  calc
    g t = g (t • (1 : ℝ)) := by norm_num
    _ = t • g 1 := map_real_smul g hcont t 1
    _ = 0 := by simp [hg_one]

end Submission.Helpers
