import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Integral
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Euclid
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC2
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC3
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC4
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE4

/-!
# §4 The mollifier `J` on `M` and the Sobolev toolkit on `M`, in dimension `d`

`d`-dimensional version of o071's `An/CoreA.lean` (same names and statements; the Sobolev
embedding `sup_deriv_le_energy` now costs `d` derivatives instead of `2` and assumes `0 < d`).

The mollifier is `J ε f = ∑_l σ_l T_l (σ_l f)`, where `T_l` is, in chart `l`, the operator
`h ↦ dens_l^{-1/2} (η_ε * (dens_l^{1/2} h))` (see `CoreADefs.lean`; on non-continuous functions
`J` is composed with a linear projection onto the continuous functions, which makes it linear on
all functions).

The proofs are assembled from the helper files `CoreA*.lean`:
* `CoreAE1a`, `CoreAE1b`: derivatives along words, `hs2`, Euclidean Sobolev norms `Nm`;
* `CoreAE2`: convolution with the mollifier;
* `CoreAE3`: differential operators (lists of monomials), the operators `Mop ε a b`, and the
  commutator estimates (Friedrichs);
* `CoreAE4`: Euclidean interpolation and the local Sobolev embedding;
* `CoreAC1a`, `CoreAC1b`: the atlas, cutoffs, chain-rule bounds, integrals, energies, `dpart`;
* `CoreAC2`: comparison of chart Sobolev norms with the energies;
* `CoreAC3`: `dpart i wd` read in another chart is a differential operator;
* `CoreAC4`: the mollifier for a fixed scale.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}

namespace CA

section Assembly

set_option linter.unusedSectionVars false

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

lemma asm_K_compact (l : A.ι) : IsCompact ((A.ch l) '' tsupport (A.σ l)) :=
  isCompact_image_chart A l (isCompact_tsupport_σ A l) (A.σ_supp l)

lemma asm_K_sub (l : A.ι) : (A.ch l) '' tsupport (A.σ l) ⊆ (A.ch l).target :=
  image_chart_subset_target A l (A.σ_supp l)

/-- A cutoff in each chart, equal to `1` near `ch l '' tsupport (σ l)`. -/
lemma asm_cutoff (l : A.ι) : ∃ χ : Rn d → ℝ, SC χ ∧ tsupport χ ⊆ (A.ch l).target ∧
    ∃ V : Set (Rn d), IsOpen V ∧ (A.ch l) '' tsupport (A.σ l) ⊆ V ∧ ∀ z ∈ V, χ z = 1 := by
  obtain ⟨χ, h1, h2, -, V, hV, hKV, hV1⟩ :=
    exists_cutoff (A.ch l).open_target (asm_K_compact A l) (asm_K_sub A l)
  exact ⟨χ, h1, h2, V, hV, hKV, hV1⟩

lemma asm_Fcut_eventually (l : A.ι) {χ : Rn d → ℝ} {V : Set (Rn d)} (hV : IsOpen V)
    (hV1 : ∀ z ∈ V, χ z = 1) (f : M → ℝ) {y : Rn d} (hyV : y ∈ V) (hyt : y ∈ (A.ch l).target) :
    A.ext0 l (fun z => χ z * A.hat l f z) =ᶠ[𝓝 y] A.hat l f := by
  have hopen : IsOpen (V ∩ (A.ch l).target) := hV.inter (A.ch l).open_target
  filter_upwards [hopen.mem_nhds ⟨hyV, hyt⟩] with z hz
  simp only [Atlas.ext0, Set.indicator_of_mem hz.2, hV1 z hz.1, one_mul]

lemma asm_bL_mul_Fcut (l : A.ι) {χ : Rn d → ℝ} {V : Set (Rn d)}
    (hKV : (A.ch l) '' tsupport (A.σ l) ⊆ V) (hV1 : ∀ z ∈ V, χ z = 1) (f : M → ℝ) (y : Rn d) :
    bL A l y * A.ext0 l (fun z => χ z * A.hat l f z) y = bL A l y * A.hat l f y := by
  by_cases hb : bL A l y = 0
  · simp [hb]
  · have hyK : y ∈ (A.ch l) '' tsupport (A.σ l) :=
      tsupport_bL A l (subset_tsupport _ (Function.mem_support.mpr hb))
    have hyt := asm_K_sub A l hyK
    simp only [Atlas.ext0, Set.indicator_of_mem hyt, hV1 y (hKV hyK), one_mul]

lemma asm_Mop_Fcut (l : A.ι) {χ : Rn d → ℝ} {V : Set (Rn d)}
    (hKV : (A.ch l) '' tsupport (A.σ l) ⊆ V) (hV1 : ∀ z ∈ V, χ z = 1) (ε : ℝ) (f : M → ℝ) :
    Mop ε (aL A l) (bL A l) (A.hat l f) =
      Mop ε (aL A l) (bL A l) (A.ext0 l (fun z => χ z * A.hat l f z)) :=
  Mop_congr ε _ _ (fun y => (asm_bL_mul_Fcut A l hKV hV1 f y).symm)

lemma asm_J_eq {ε : ℝ} (hε : 0 < ε) {f : M → ℝ} (hf : Continuous f) :
    A.J ε f = fun x => ∑ l, Jl A ε l f x := by
  rw [J_eq_J0 A hε hf]
  rfl

lemma asm_Jl_symm (ε : ℝ) (l : A.ι) (g : M → ℝ) {y : Rn d} (hy : y ∈ (A.ch l).target) :
    Jl A ε l g ((A.ch l).symm y) = Mop ε (aL A l) (bL A l) (A.hat l g) y := by
  have h := congrFun (ext0_hat_Jl A ε l g) y
  simp only [Atlas.ext0, Set.indicator_of_mem hy] at h
  exact h

/-- The commutator of `dpart i wd` with `J`, decomposed over the charts. -/
lemma asm_comm_eq (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) {ε : ℝ} (hε : 0 < ε) {f : M → ℝ}
    (hf : A.Smooth f) :
    A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f) =
      fun x => ∑ l, (A.dpart i wd (Jl A ε l f) x - Jl A ε l (A.dpart i wd f) x) := by
  have hfc : Continuous f := smooth_continuous A hf
  rw [asm_J_eq A hε hfc, asm_J_eq A hε (dpart_continuous A i wd hf)]
  rw [dpart_sum A i wd Finset.univ (fun l _ => Jl_smooth A hε l hfc)]
  funext x
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]

lemma asm_w_zero (i l : A.ι) {j : ℕ} (wd : Fin j → Fin d) (ε : ℝ) (f : M → ℝ) {x : M}
    (hx : x ∉ tsupport (A.σ l)) :
    A.dpart i wd (Jl A ε l f) x - Jl A ε l (A.dpart i wd f) x = 0 := by
  have h1 : Jl A ε l f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport (A.σ l)).isOpen_compl.mem_nhds hx] with y hy
    exact Jl_eq_zero A ε l f hy
  rw [dpart_eq_zero_of_eventually A i wd h1, Jl_eq_zero A ε l _ hx, sub_zero]

/-- In chart `l`, the `l`-th piece of the commutator is the Euclidean commutator of the operator
representing `dpart i wd` with `Mop`. -/
lemma asm_comm_chart (i l : A.ι) {j : ℕ} (wd : Fin j → Fin d) {Q : List (Mono d)}
    (hQ : ∀ g : M → ℝ, A.Smooth g → ∀ y ∈ (A.ch l) '' tsupport (A.σ l),
        A.dpart i wd g ((A.ch l).symm y) = DOapp Q (A.hat l g) y)
    {χ : Rn d → ℝ} {V : Set (Rn d)} (hV : IsOpen V) (hKV : (A.ch l) '' tsupport (A.σ l) ⊆ V)
    (hV1 : ∀ z ∈ V, χ z = 1) {ε : ℝ} (hε : 0 < ε) {f : M → ℝ} (hf : A.Smooth f) :
    A.ext0 l (A.hat l (fun x => A.dpart i wd (Jl A ε l f) x - Jl A ε l (A.dpart i wd f) x)) =
      fun y => DOapp Q (Mop ε (aL A l) (bL A l) (A.ext0 l (fun z => χ z * A.hat l f z))) y -
        Mop ε (aL A l) (bL A l) (DOapp Q (A.ext0 l (fun z => χ z * A.hat l f z))) y := by
  have hfc : Continuous f := smooth_continuous A hf
  have hJs : A.Smooth (Jl A ε l f) := Jl_smooth A hε l hfc
  funext y
  by_cases hyK : y ∈ (A.ch l) '' tsupport (A.σ l)
  · have hyt : y ∈ (A.ch l).target := asm_K_sub A l hyK
    have e1 : A.ext0 l (A.hat l (fun x => A.dpart i wd (Jl A ε l f) x -
        Jl A ε l (A.dpart i wd f) x)) y =
        A.dpart i wd (Jl A ε l f) ((A.ch l).symm y) -
          Jl A ε l (A.dpart i wd f) ((A.ch l).symm y) := by
      simp only [Atlas.ext0, Set.indicator_of_mem hyt, Atlas.hat, Function.comp]
    have hM : Mop ε (aL A l) (bL A l) (A.hat l (A.dpart i wd f)) =
        Mop ε (aL A l) (bL A l) (DOapp Q (A.ext0 l (fun z => χ z * A.hat l f z))) := by
      apply Mop_congr
      intro y'
      by_cases hb : bL A l y' = 0
      · simp [hb]
      · have hy'K : y' ∈ (A.ch l) '' tsupport (A.σ l) :=
          tsupport_bL A l (subset_tsupport _ (Function.mem_support.mpr hb))
        have hy't := asm_K_sub A l hy'K
        congr 1
        show A.dpart i wd f ((A.ch l).symm y') = _
        rw [hQ f hf y' hy'K]
        exact DOapp_congr Q (asm_Fcut_eventually A l hV hV1 f (hKV hy'K) hy't).symm
    rw [e1, hQ _ hJs y hyK, DOapp_congr Q (hat_Jl_eventually A ε l f hyt),
      asm_Mop_Fcut A l hKV hV1 ε f, asm_Jl_symm A ε l _ hyt, hM]
  · have hya : y ∉ tsupport (aL A l) := fun h => hyK (tsupport_aL A l h)
    have hR1 : DOapp Q (Mop ε (aL A l) (bL A l) (A.ext0 l (fun z => χ z * A.hat l f z))) y = 0 :=
      DOapp_eq_zero_of_eventually Q (Mop_eq_zero_of_not_mem hya)
    have hR2 : Mop ε (aL A l) (bL A l) (DOapp Q (A.ext0 l (fun z => χ z * A.hat l f z))) y = 0 := by
      simp only [Mop, image_eq_zero_of_notMem_tsupport hya, zero_mul]
    rw [hR1, hR2, sub_zero]
    by_cases hyt : y ∈ (A.ch l).target
    · have hx : (A.ch l).symm y ∉ tsupport (A.σ l) := by
        intro hx
        exact hyK ⟨_, hx, (A.ch l).right_inv hyt⟩
      simp only [Atlas.ext0, Set.indicator_of_mem hyt, Atlas.hat, Function.comp]
      exact asm_w_zero A i l wd ε f hx
    · simp only [Atlas.ext0, Set.indicator_of_notMem hyt]

end Assembly

end CA

/-! ## §4 The mollifier on `M` and the Sobolev toolkit on `M` -/

section CoreA

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

theorem J_continuous {ε : ℝ} (hε : 0 < ε) (f : M → ℝ) (hf : Continuous f) :
    Continuous (A.J ε f) := CA.J_continuous' A hε f hf

theorem J_smooth {ε : ℝ} (hε : 0 < ε) (f : M → ℝ) (hf : Continuous f) :
    A.Smooth (A.J ε f) := CA.J_smooth' A hε f hf

theorem J_linear (ε : ℝ) (f g : M → ℝ) (c : ℝ) :
    A.J ε (f + c • g) = A.J ε f + c • A.J ε g := CA.J_linear' A ε f g c

theorem J_symm {ε : ℝ} (hε : 0 < ε) (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g) :
    A.integral (A.J ε f * g) = A.integral (f * A.J ε g) := CA.J_symm' A hε f g hf hg

/-- For a fixed scale, `J` maps bounded functions to functions with all chart derivatives bounded
on the supports of the partition functions (used for the regularized ODE). -/
theorem J_deriv_le {ε : ℝ} (hε : 0 < ε) (m : ℕ) : ∃ C : ℝ, ∀ (f : M → ℝ), Continuous f →
    ∀ B : ℝ, (∀ x, |f x| ≤ B) → ∀ i, ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ m (A.hat i (A.J ε f)) (A.ch i x)‖ ≤ C * B := CA.J_deriv_le' A hε m

/-- Sup bound for `J` uniform in the scale. -/
theorem J_sup_le : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), Continuous f →
    ∀ B : ℝ, (∀ x, |f x| ≤ B) → ∀ x, |A.J ε f x| ≤ C * B := CA.J_sup_le' A

/-- `J_ε f → f` uniformly as `ε → 0`, for continuous `f`. -/
theorem J_tendsto (f : M → ℝ) (hf : Continuous f) :
    TendstoUniformly (fun ε => A.J ε f) f (𝓝[>] 0) := CA.J_tendsto' A f hf

/-- `J_ε f - f = O(ε)` in `L²`. -/
theorem J_sub_sq_le : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
    A.integral ((A.J ε f - f) ^ 2) ≤ C * ε ^ 2 * A.energy 1 f := by
  classical
  choose χ hχSC hχt V hVo hKV hV1 using CA.asm_cutoff A
  choose CL hCL0 hCL using fun l =>
    CA.integral_sq_le_Nm A l (CA.isCompact_tsupport_σ A l) (A.σ_supp l)
  choose Ba hBa using fun l => (CA.SC_aL A l).bounded
  choose Cb hCb0 hCb using fun l => CA.Nm_mul_le (CA.SC_bL A l) 1
  choose CN hCN0 hCN using fun l => CA.Nm_cutoff_le_energy A l (hχSC l) (hχt l) 1
  refine ⟨(Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ba l| ^ 2 * ((d : ℝ) * (Cb l * CN l))),
    fun {ε} hε _ f hf => ?_⟩
  have hfc := CA.smooth_continuous A hf
  have hdec : (A.J ε f - f) ^ 2 =
      fun x => (∑ l, (CA.Jl A ε l f x - A.σ l x ^ 2 * f x)) ^ 2 := by
    rw [CA.asm_J_eq A hε hfc]
    funext x
    simp only [Pi.pow_apply, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, A.σ_sum x,
      one_mul]
  have hucont : ∀ l, Continuous (fun x => CA.Jl A ε l f x - A.σ l x ^ 2 * f x) := fun l =>
    (CA.Jl_continuous A hε l hfc).sub (((CA.σ_continuous A l).pow 2).mul hfc)
  rw [hdec]
  refine (CA.integral_sq_sum_le A Finset.univ (fun l _ => hucont l)).trans ?_
  rw [Finset.card_univ, mul_assoc, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro l _
  have hF : CA.SC (A.ext0 l (fun z => χ l z * A.hat l f z)) :=
    CA.SC_ext0_cutoff A l (hχSC l) (hχt l) (hf l)
  have hG : CA.SC (fun y => CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y) :=
    (CA.SC_bL A l).mul_right hF.1
  have hD : CA.SC (fun y => conv ε (fun y => CA.bL A l y *
      A.ext0 l (fun z => χ l z * A.hat l f z) y) y -
      CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y) :=
    (CA.conv_SC hε hG.continuous hG.hasCompactSupport).sub hG
  have hpt : ∀ y, |A.ext0 l (A.hat l (fun x => CA.Jl A ε l f x - A.σ l x ^ 2 * f x)) y| ≤
      |(fun y => |Ba l| * (conv ε (fun y => CA.bL A l y *
        A.ext0 l (fun z => χ l z * A.hat l f z) y) y -
        CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y)) y| := by
    intro y
    by_cases hyt : y ∈ (A.ch l).target
    · have e1 : A.ext0 l (A.hat l (fun x => CA.Jl A ε l f x - A.σ l x ^ 2 * f x)) y =
          CA.aL A l y * (conv ε (fun y => CA.bL A l y *
            A.ext0 l (fun z => χ l z * A.hat l f z) y) y -
            CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y) := by
        have h1 : A.ext0 l (A.hat l (fun x => CA.Jl A ε l f x - A.σ l x ^ 2 * f x)) y =
            CA.Jl A ε l f ((A.ch l).symm y) - A.σ l ((A.ch l).symm y) ^ 2 * A.hat l f y := by
          simp only [Atlas.ext0, Set.indicator_of_mem hyt, Atlas.hat, Function.comp]
        rw [h1, CA.asm_Jl_symm A ε l f hyt, CA.asm_Mop_Fcut A l (hKV l) (hV1 l) ε f,
          ← CA.aL_mul_bL A l hyt, mul_assoc, ← CA.asm_bL_mul_Fcut A l (hKV l) (hV1 l) f y]
        simp only [CA.Mop]
        ring
      rw [e1, abs_mul, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_right ((hBa l y).trans (le_abs_self _)) (abs_nonneg _)
    · simp only [Atlas.ext0, Set.indicator_of_notMem hyt, abs_zero]
      exact abs_nonneg _
  have hvan : ∀ x ∉ tsupport (A.σ l), CA.Jl A ε l f x - A.σ l x ^ 2 * f x = 0 := by
    intro x hx
    rw [CA.Jl_eq_zero A ε l f hx, image_eq_zero_of_notMem_tsupport hx]
    ring
  have hG1 : ContDiff ℝ 1 (fun y => CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y) :=
    hG.1.of_le (by simp)
  have hfd : ∫ z, ‖fderiv ℝ (fun y => CA.bL A l y *
      A.ext0 l (fun z => χ l z * A.hat l f z) y) z‖ ^ 2 ≤
      (d : ℝ) * CA.Nm 1 (fun y => CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y) := by
    calc _ ≤ ∫ z, (d : ℝ) * hs2 1 (fun y => CA.bL A l y *
          A.ext0 l (fun z => χ l z * A.hat l f z) y) z := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun z => sq_nonneg _)
          · exact (hG.hs2_integrable 1).const_mul (d : ℝ)
          · exact Filter.Eventually.of_forall (fun z => CA.norm_fderiv_sq_le_hs2_one _ z)
      _ = (d : ℝ) * ∫ z, hs2 1 (fun y => CA.bL A l y *
          A.ext0 l (fun z => χ l z * A.hat l f z) y) z := MeasureTheory.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (CA.integral_hs2_le_Nm le_rfl _) (Nat.cast_nonneg d)
  calc A.integral (fun x => (CA.Jl A ε l f x - A.σ l x ^ 2 * f x) ^ 2)
      ≤ CL l * CA.Nm 0 (A.ext0 l (A.hat l (fun x => CA.Jl A ε l f x - A.σ l x ^ 2 * f x))) :=
        hCL l _ (hucont l) hvan
    _ ≤ CL l * CA.Nm 0 (fun y => |Ba l| * (conv ε (fun y => CA.bL A l y *
          A.ext0 l (fun z => χ l z * A.hat l f z) y) y -
          CA.bL A l y * A.ext0 l (fun z => χ l z * A.hat l f z) y)) :=
        mul_le_mul_of_nonneg_left (CA.Nm_zero_mono (hD.const_mul _) hpt) (hCL0 l)
    _ = CL l * (|Ba l| ^ 2 * ∫ z, (conv ε (fun y => CA.bL A l y *
          A.ext0 l (fun z => χ l z * A.hat l f z) y) z -
          CA.bL A l z * A.ext0 l (fun z => χ l z * A.hat l f z) z) ^ 2) := by
        rw [CA.Nm_const_mul 0 _ hD, CA.Nm_zero_eq]
    _ ≤ CL l * (|Ba l| ^ 2 * (ε ^ 2 * ∫ z, ‖fderiv ℝ (fun y => CA.bL A l y *
          A.ext0 l (fun z => χ l z * A.hat l f z) y) z‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (hCL0 l)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact conv_sub_sq_integral_le hε _ hG1 hG.hasCompactSupport
    _ ≤ CL l * (|Ba l| ^ 2 * (ε ^ 2 * ((d : ℝ) * (Cb l * (CN l * A.energy 1 f))))) := by
        apply mul_le_mul_of_nonneg_left _ (hCL0 l)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        refine hfd.trans ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
        refine (hCb l _ hF).trans ?_
        exact mul_le_mul_of_nonneg_left (hCN l f hf) (hCb0 l)
    _ = CL l * (|Ba l| ^ 2 * ((d : ℝ) * (Cb l * CN l))) * (ε ^ 2 * A.energy 1 f) := by ring

/-- `J` is bounded on every energy space, uniformly in the scale. -/
theorem J_energy_le (k : ℕ) : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
    A.energy k (A.J ε f) ≤ C * A.energy k f := by
  classical
  choose χ hχSC hχt V hVo hKV hV1 using CA.asm_cutoff A
  choose CE hCE0 hCE using fun l =>
    CA.energy_le_Nm A l (CA.isCompact_tsupport_σ A l) (A.σ_supp l) k
  choose CM hCM0 hCM using fun l => CA.Nm_Mop_le (CA.SC_aL A l) (CA.SC_bL A l) k
  choose CN hCN0 hCN using fun l => CA.Nm_cutoff_le_energy A l (hχSC l) (hχt l) k
  refine ⟨(Fintype.card A.ι : ℝ) * ∑ l, CE l * (CM l * CN l), fun {ε} hε _ f hf => ?_⟩
  have hfc := CA.smooth_continuous A hf
  rw [CA.asm_J_eq A hε hfc]
  have hsum := CA.energy_sum_le A Finset.univ (g := fun l => CA.Jl A ε l f)
    (fun l _ => CA.Jl_smooth A hε l hfc) k
  rw [Finset.card_univ] at hsum
  refine hsum.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro l _
  have hF : CA.SC (A.ext0 l (fun z => χ l z * A.hat l f z)) :=
    CA.SC_ext0_cutoff A l (hχSC l) (hχt l) (hf l)
  have hext : A.ext0 l (A.hat l (CA.Jl A ε l f)) =
      CA.Mop ε (CA.aL A l) (CA.bL A l) (A.ext0 l (fun z => χ l z * A.hat l f z)) := by
    rw [CA.ext0_hat_Jl, CA.asm_Mop_Fcut A l (hKV l) (hV1 l)]
  have hMSC : CA.SC (CA.Mop ε (CA.aL A l) (CA.bL A l)
      (A.ext0 l (fun z => χ l z * A.hat l f z))) :=
    CA.Mop_SC hε (CA.SC_aL A l) (CA.SC_bL A l) hF.1
  calc A.energy k (CA.Jl A ε l f) ≤ CE l * CA.Nm k (A.ext0 l (A.hat l (CA.Jl A ε l f))) :=
        hCE l _ (fun x hx => CA.Jl_eq_zero A ε l f hx) (by rw [hext]; exact hMSC.1)
    _ = CE l * CA.Nm k (CA.Mop ε (CA.aL A l) (CA.bL A l)
          (A.ext0 l (fun z => χ l z * A.hat l f z))) := by rw [hext]
    _ ≤ CE l * (CM l * CA.Nm k (A.ext0 l (fun z => χ l z * A.hat l f z))) :=
        mul_le_mul_of_nonneg_left (hCM l ε hε _ hF) (hCE0 l)
    _ ≤ CE l * (CM l * (CN l * A.energy k f)) := by
        apply mul_le_mul_of_nonneg_left _ (hCE0 l)
        exact mul_le_mul_of_nonneg_left (hCN l f hf) (hCM0 l)
    _ = CE l * (CM l * CN l) * A.energy k f := by ring

/-- The commutator of `J` with a localized chart derivative of order `j` is of order `j - 1`. -/
theorem J_comm (j : ℕ) : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
    ∀ i (wd : Fin j → Fin d),
    A.integral ((A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f)) ^ 2) ≤
      C * A.energy (j - 1) f := by
  classical
  choose χ hχSC hχt V hVo hKV hV1 using CA.asm_cutoff A
  choose Q hQ using fun (i l : A.ι) (wd : Fin j → Fin d) =>
    CA.dpart_chart A i l wd (CA.asm_K_compact A l) (CA.asm_K_sub A l)
  choose Ccm hCcm using fun (i l : A.ι) (wd : Fin j → Fin d) =>
    CA.comm_L2 (hQ i l wd).1 (CA.SC_aL A l) (CA.SC_bL A l)
  choose CL hCL0 hCL using fun l =>
    CA.integral_sq_le_Nm A l (CA.isCompact_tsupport_σ A l) (A.σ_supp l)
  choose CN hCN0 hCN using fun l => CA.Nm_cutoff_le_energy A l (hχSC l) (hχt l) (j - 1)
  have hB0 : ∀ i (wd : Fin j → Fin d),
      0 ≤ (Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ccm i l wd| * CN l) := fun i wd =>
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun l _ => mul_nonneg (hCL0 l) (mul_nonneg (abs_nonneg _) (hCN0 l))))
  refine ⟨∑ i, ∑ wd : Fin j → Fin d, (Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ccm i l wd| * CN l),
    fun {ε} hε _ f hf i wd => ?_⟩
  have hE0 := CA.energy_nonneg' A (j - 1) f
  have hfc := CA.smooth_continuous A hf
  have hwc : ∀ l, Continuous (fun x => A.dpart i wd (CA.Jl A ε l f) x -
      CA.Jl A ε l (A.dpart i wd f) x) := fun l =>
    (CA.dpart_continuous A i wd (CA.Jl_smooth A hε l hfc)).sub
      (CA.Jl_continuous A hε l (CA.dpart_continuous A i wd hf))
  have hmain : A.integral ((A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f)) ^ 2) ≤
      ((Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ccm i l wd| * CN l)) * A.energy (j - 1) f := by
    have hdec : (A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f)) ^ 2 =
        fun x => (∑ l, (A.dpart i wd (CA.Jl A ε l f) x - CA.Jl A ε l (A.dpart i wd f) x)) ^ 2 := by
      rw [CA.asm_comm_eq A i wd hε hf]
      rfl
    rw [hdec]
    refine (CA.integral_sq_sum_le A Finset.univ (fun l _ => hwc l)).trans ?_
    rw [Finset.card_univ, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro l _
    have hF : CA.SC (A.ext0 l (fun z => χ l z * A.hat l f z)) :=
      CA.SC_ext0_cutoff A l (hχSC l) (hχt l) (hf l)
    have hid := CA.asm_comm_chart A i l wd (hQ i l wd).2 (hVo l) (hKV l) (hV1 l) hε hf
    calc A.integral (fun x => (A.dpart i wd (CA.Jl A ε l f) x -
          CA.Jl A ε l (A.dpart i wd f) x) ^ 2)
        ≤ CL l * CA.Nm 0 (A.ext0 l (A.hat l (fun x => A.dpart i wd (CA.Jl A ε l f) x -
          CA.Jl A ε l (A.dpart i wd f) x))) :=
          hCL l _ (hwc l) (fun x hx => CA.asm_w_zero A i l wd ε f hx)
      _ = CL l * CA.Nm 0 (fun z => CA.DOapp (Q i l wd) (CA.Mop ε (CA.aL A l) (CA.bL A l)
            (A.ext0 l (fun z => χ l z * A.hat l f z))) z -
            CA.Mop ε (CA.aL A l) (CA.bL A l)
              (CA.DOapp (Q i l wd) (A.ext0 l (fun z => χ l z * A.hat l f z))) z) := by
          rw [hid]
      _ ≤ CL l * (Ccm i l wd * CA.Nm (j - 1) (A.ext0 l (fun z => χ l z * A.hat l f z))) :=
          mul_le_mul_of_nonneg_left (hCcm i l wd ε hε _ hF) (hCL0 l)
      _ ≤ CL l * (|Ccm i l wd| * (CN l * A.energy (j - 1) f)) := by
          apply mul_le_mul_of_nonneg_left _ (hCL0 l)
          refine (mul_le_mul_of_nonneg_right (le_abs_self _) (CA.Nm_nonneg _ _)).trans ?_
          exact mul_le_mul_of_nonneg_left (hCN l f hf) (abs_nonneg _)
      _ = CL l * (|Ccm i l wd| * CN l) * A.energy (j - 1) f := by ring
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hE0)
  calc (Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ccm i l wd| * CN l)
      ≤ ∑ wd' : Fin j → Fin d, (Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ccm i l wd'| * CN l) :=
        Finset.single_le_sum (f := fun wd' => (Fintype.card A.ι : ℝ) *
          ∑ l, CL l * (|Ccm i l wd'| * CN l)) (fun wd' _ => hB0 i wd') (Finset.mem_univ wd)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ wd' : Fin j → Fin d,
          (Fintype.card A.ι : ℝ) * ∑ l, CL l * (|Ccm i' l wd'| * CN l))
          (fun i' _ => Finset.sum_nonneg (fun wd' _ => hB0 i' wd')) (Finset.mem_univ i)

/-- One more derivative of the commutator costs one more derivative of `f`. -/
theorem J_comm_energy1 (j : ℕ) : ∃ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ),
    A.Smooth f → ∀ i (wd : Fin j → Fin d),
    A.energy 1 (A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f)) ≤ C * A.energy j f := by
  classical
  choose χ hχSC hχt V hVo hKV hV1 using CA.asm_cutoff A
  choose Q hQ using fun (i l : A.ι) (wd : Fin j → Fin d) =>
    CA.dpart_chart A i l wd (CA.asm_K_compact A l) (CA.asm_K_sub A l)
  choose Ccm hCcm using fun (i l : A.ι) (wd : Fin j → Fin d) =>
    CA.comm_H1 (hQ i l wd).1 (CA.SC_aL A l) (CA.SC_bL A l)
  choose CE hCE0 hCE using fun l =>
    CA.energy_le_Nm A l (CA.isCompact_tsupport_σ A l) (A.σ_supp l) 1
  choose CN hCN0 hCN using fun l => CA.Nm_cutoff_le_energy A l (hχSC l) (hχt l) j
  have hB0 : ∀ i (wd : Fin j → Fin d),
      0 ≤ (Fintype.card A.ι : ℝ) * ∑ l, CE l * (|Ccm i l wd| * CN l) := fun i wd =>
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun l _ => mul_nonneg (hCE0 l) (mul_nonneg (abs_nonneg _) (hCN0 l))))
  refine ⟨∑ i, ∑ wd : Fin j → Fin d, (Fintype.card A.ι : ℝ) * ∑ l, CE l * (|Ccm i l wd| * CN l),
    fun {ε} hε _ f hf i wd => ?_⟩
  have hE0 := CA.energy_nonneg' A j f
  have hfc := CA.smooth_continuous A hf
  have hws : ∀ l, A.Smooth (fun x => A.dpart i wd (CA.Jl A ε l f) x -
      CA.Jl A ε l (A.dpart i wd f) x) := fun l =>
    CA.smooth_sub A (CA.dpart_smooth A i wd (CA.Jl_smooth A hε l hfc))
      (CA.Jl_smooth A hε l (CA.dpart_continuous A i wd hf))
  have hmain : A.energy 1 (A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f)) ≤
      ((Fintype.card A.ι : ℝ) * ∑ l, CE l * (|Ccm i l wd| * CN l)) * A.energy j f := by
    rw [CA.asm_comm_eq A i wd hε hf]
    refine (CA.energy_sum_le A Finset.univ (fun l _ => hws l) 1).trans ?_
    rw [Finset.card_univ, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro l _
    have hF : CA.SC (A.ext0 l (fun z => χ l z * A.hat l f z)) :=
      CA.SC_ext0_cutoff A l (hχSC l) (hχt l) (hf l)
    have hid := CA.asm_comm_chart A i l wd (hQ i l wd).2 (hVo l) (hKV l) (hV1 l) hε hf
    have hQSC : ∀ t ∈ Q i l wd, CA.SC t.c := fun t ht => ((hQ i l wd).1 t ht).2
    have hSC : CA.SC (fun z => CA.DOapp (Q i l wd) (CA.Mop ε (CA.aL A l) (CA.bL A l)
            (A.ext0 l (fun z => χ l z * A.hat l f z))) z -
            CA.Mop ε (CA.aL A l) (CA.bL A l)
              (CA.DOapp (Q i l wd) (A.ext0 l (fun z => χ l z * A.hat l f z))) z) :=
      (CA.DOapp_SC hQSC (CA.Mop_SC hε (CA.SC_aL A l) (CA.SC_bL A l) hF.1).1).sub
        (CA.Mop_SC hε (CA.SC_aL A l) (CA.SC_bL A l) (CA.DOapp_SC hQSC hF.1).1)
    calc A.energy 1 (fun x => A.dpart i wd (CA.Jl A ε l f) x - CA.Jl A ε l (A.dpart i wd f) x)
        ≤ CE l * CA.Nm 1 (A.ext0 l (A.hat l (fun x => A.dpart i wd (CA.Jl A ε l f) x -
          CA.Jl A ε l (A.dpart i wd f) x))) :=
          hCE l _ (fun x hx => CA.asm_w_zero A i l wd ε f hx) (by rw [hid]; exact hSC.1)
      _ = CE l * CA.Nm 1 (fun z => CA.DOapp (Q i l wd) (CA.Mop ε (CA.aL A l) (CA.bL A l)
            (A.ext0 l (fun z => χ l z * A.hat l f z))) z -
            CA.Mop ε (CA.aL A l) (CA.bL A l)
              (CA.DOapp (Q i l wd) (A.ext0 l (fun z => χ l z * A.hat l f z))) z) := by
          rw [hid]
      _ ≤ CE l * (Ccm i l wd * CA.Nm j (A.ext0 l (fun z => χ l z * A.hat l f z))) :=
          mul_le_mul_of_nonneg_left (hCcm i l wd ε hε _ hF) (hCE0 l)
      _ ≤ CE l * (|Ccm i l wd| * (CN l * A.energy j f)) := by
          apply mul_le_mul_of_nonneg_left _ (hCE0 l)
          refine (mul_le_mul_of_nonneg_right (le_abs_self _) (CA.Nm_nonneg _ _)).trans ?_
          exact mul_le_mul_of_nonneg_left (hCN l f hf) (abs_nonneg _)
      _ = CE l * (|Ccm i l wd| * CN l) * A.energy j f := by ring
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hE0)
  calc (Fintype.card A.ι : ℝ) * ∑ l, CE l * (|Ccm i l wd| * CN l)
      ≤ ∑ wd' : Fin j → Fin d, (Fintype.card A.ι : ℝ) * ∑ l, CE l * (|Ccm i l wd'| * CN l) :=
        Finset.single_le_sum (f := fun wd' => (Fintype.card A.ι : ℝ) *
          ∑ l, CE l * (|Ccm i l wd'| * CN l)) (fun wd' _ => hB0 i wd') (Finset.mem_univ wd)
    _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ wd' : Fin j → Fin d,
          (Fintype.card A.ι : ℝ) * ∑ l, CE l * (|Ccm i' l wd'| * CN l))
          (fun i' _ => Finset.sum_nonneg (fun wd' _ => hB0 i' wd')) (Finset.mem_univ i)

/-- The energy is the sum of the squared integrals of the localized chart derivatives. -/
theorem energy_eq (k : ℕ) (f : M → ℝ) (hf : A.Smooth f) :
    A.energy k f = ∑ i, ∑ j ∈ Finset.range (k + 1), ∑ wd : Fin j → Fin d,
      A.integral ((A.dpart i wd f) ^ 2) := CA.energy_eq' A k f hf

theorem energy_nonneg (k : ℕ) (f : M → ℝ) : 0 ≤ A.energy k f := CA.energy_nonneg' A k f

theorem energy_mono {k k' : ℕ} (h : k ≤ k') (f : M → ℝ) (hf : A.Smooth f) :
    A.energy k f ≤ A.energy k' f := CA.energy_mono' A h f hf

/-- Sobolev embedding on `M`: chart derivatives of order `j` are bounded on the supports of the
partition functions by the energy of order `j + d`. -/
theorem sup_deriv_le_energy (hd : 0 < d) (j : ℕ) : ∃ C : ℝ, ∀ (f : M → ℝ), A.Smooth f → ∀ i,
    ∀ x ∈ tsupport (A.σ i),
    ‖iteratedFDeriv ℝ j (A.hat i f) (A.ch i x)‖ ≤ C * Real.sqrt (A.energy (j + d) f) := by
  classical
  choose χ hχSC hχt V hVo hKV hV1 using CA.asm_cutoff A
  choose Cs hCs using fun i => CA.sobolev_local hd j (hχSC i).hasCompactSupport
  choose CN hCN0 hCN using fun i => CA.Nm_cutoff_le_energy A i (hχSC i) (hχt i) (j + d)
  refine ⟨∑ i, |Cs i| * Real.sqrt (CN i), fun f hf i x hx => ?_⟩
  have hu : CA.SC (A.ext0 i (fun z => χ i z * A.hat i f z)) :=
    CA.SC_ext0_cutoff A i (hχSC i) (hχt i) (hf i)
  have hus : tsupport (A.ext0 i (fun z => χ i z * A.hat i f z)) ⊆ tsupport (χ i) := by
    apply closure_mono
    intro z hz
    simp only [Function.mem_support, Atlas.ext0] at hz ⊢
    by_cases ht : z ∈ (A.ch i).target
    · rw [Set.indicator_of_mem ht] at hz
      exact left_ne_zero_of_mul hz
    · rw [Set.indicator_of_notMem ht] at hz
      exact absurd rfl hz
  have hz : A.ch i x ∈ (A.ch i) '' tsupport (A.σ i) := ⟨x, hx, rfl⟩
  have heq : iteratedFDeriv ℝ j (A.hat i f) (A.ch i x) =
      iteratedFDeriv ℝ j (A.ext0 i (fun z => χ i z * A.hat i f z)) (A.ch i x) :=
    ((CA.asm_Fcut_eventually A i (hVo i) (hV1 i) f (hKV i hz)
      (CA.asm_K_sub A i hz)).symm.iteratedFDeriv ℝ j).eq_of_nhds
  rw [heq]
  calc ‖iteratedFDeriv ℝ j (A.ext0 i (fun z => χ i z * A.hat i f z)) (A.ch i x)‖
      ≤ Cs i * Real.sqrt (CA.Nm (j + d) (A.ext0 i (fun z => χ i z * A.hat i f z))) :=
        hCs i _ hu hus _
    _ ≤ |Cs i| * Real.sqrt (CN i * A.energy (j + d) f) :=
        mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt (hCN i f hf)) (Real.sqrt_nonneg _)
          (abs_nonneg _)
    _ = (|Cs i| * Real.sqrt (CN i)) * Real.sqrt (A.energy (j + d) f) := by
        rw [Real.sqrt_mul (hCN0 i)]
        ring
    _ ≤ (∑ i, |Cs i| * Real.sqrt (CN i)) * Real.sqrt (A.energy (j + d) f) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum (f := fun i => |Cs i| * Real.sqrt (CN i))
          (fun i _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ i)

/-- Unweighted chart `L²` norms on the support of a partition function are controlled by the
energy (the other charts cover the region where `σ i` is small). -/
theorem chart_sq_le_energy (j : ℕ) : ∃ C : ℝ, ∀ (f : M → ℝ), A.Smooth f → ∀ i,
    ∫ z, Set.indicator ((A.ch i) '' tsupport (A.σ i)) (fun z => hs2 j (A.hat i f) z) z ≤
      C * A.energy j f := by
  choose C hC0 hC using fun i =>
    CA.chart_int_le_energy A i (CA.asm_K_compact A i) (CA.asm_K_sub A i) j
  refine ⟨∑ i, C i, fun f hf i => ?_⟩
  calc _ ≤ C i * A.energy j f := hC i f hf
    _ ≤ (∑ i, C i) * A.energy j f := by
        apply mul_le_mul_of_nonneg_right _ (CA.energy_nonneg' A j f)
        exact Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)

/-- Interpolation between `L²` and a higher energy. -/
theorem energy_interp (k : ℕ) : ∃ C : ℝ, ∀ (f : M → ℝ), A.Smooth f →
    A.energy k f ≤ C * Real.sqrt (A.energy 0 f) * Real.sqrt (A.energy (2 * k) f) := by
  classical
  choose χ hχSC hχt V hVo hKV hV1 using CA.asm_cutoff A
  obtain ⟨CI, hCI⟩ := CA.interp_euclid k
  choose CN0 hCN00 hCN0 using fun i => CA.Nm_cutoff_le_energy A i (hχSC i) (hχt i) 0
  choose CN2 hCN20 hCN2 using fun i => CA.Nm_cutoff_le_energy A i (hχSC i) (hχt i) (2 * k)
  choose W hW using fun i => (CA.wt_SC A i).bounded
  refine ⟨∑ i, |W i| * (|CI| * (Real.sqrt (CN0 i) * Real.sqrt (CN2 i))), fun f hf => ?_⟩
  have key : ∀ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z ≤
      |W i| * CA.Nm k (A.ext0 i (fun z => χ i z * A.hat i f z)) := by
    intro i
    have hu : CA.SC (A.ext0 i (fun z => χ i z * A.hat i f z)) :=
      CA.SC_ext0_cutoff A i (hχSC i) (hχt i) (hf i)
    have hpt : ∀ z, A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z ≤
        |W i| * ∑ j ∈ Finset.range (k + 1),
          hs2 j (A.ext0 i (fun z => χ i z * A.hat i f z)) z := by
      intro z
      by_cases hz : z ∈ (A.ch i) '' tsupport (A.σ i)
      · have hev := CA.asm_Fcut_eventually A i (hVo i) (hV1 i) f (hKV i hz) (CA.asm_K_sub A i hz)
        rw [Finset.sum_congr rfl (fun j _ => CA.hs2_congr j hev.symm)]
        apply mul_le_mul_of_nonneg_right _
          (Finset.sum_nonneg (fun j _ => CA.hs2_nonneg j _ z))
        exact (le_abs_self _).trans ((hW i z).trans (le_abs_self _))
      · rw [CA.wt_eq_zero A i hz, zero_mul]
        exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun j _ => CA.hs2_nonneg j _ z))
    calc ∫ z, A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z
        ≤ ∫ z, |W i| * ∑ j ∈ Finset.range (k + 1),
            hs2 j (A.ext0 i (fun z => χ i z * A.hat i f z)) z := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun z => mul_nonneg (CA.wt_nonneg A i z)
              (Finset.sum_nonneg (fun j _ => CA.hs2_nonneg j _ z)))
          · exact (MeasureTheory.integrable_finsetSum _
              (fun j _ => hu.hs2_integrable j)).const_mul _
          · exact Filter.Eventually.of_forall hpt
      _ = |W i| * CA.Nm k (A.ext0 i (fun z => χ i z * A.hat i f z)) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ (fun j _ => hu.hs2_integrable j)]
          rfl
  have hE : A.energy k f =
      ∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z := rfl
  rw [hE, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hu : CA.SC (A.ext0 i (fun z => χ i z * A.hat i f z)) :=
    CA.SC_ext0_cutoff A i (hχSC i) (hχt i) (hf i)
  calc _ ≤ |W i| * CA.Nm k (A.ext0 i (fun z => χ i z * A.hat i f z)) := key i
    _ ≤ |W i| * (|CI| * (Real.sqrt (CN0 i * A.energy 0 f) *
          Real.sqrt (CN2 i * A.energy (2 * k) f))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (hCI _ hu).trans ?_
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (Real.sqrt_le_sqrt (hCN0 i f hf)) (Real.sqrt_le_sqrt (hCN2 i f hf))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = |W i| * (|CI| * (Real.sqrt (CN0 i) * Real.sqrt (CN2 i))) *
          Real.sqrt (A.energy 0 f) * Real.sqrt (A.energy (2 * k) f) := by
        rw [Real.sqrt_mul (hCN00 i), Real.sqrt_mul (hCN20 i)]
        ring

/-- The zeroth energy is the `L²` norm for the reference integral. -/
theorem energy_zero (f : M → ℝ) (hf : Continuous f) :
    A.energy 0 f = A.integral (f ^ 2) := CA.energy_zero' A f hf

end CoreA

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
