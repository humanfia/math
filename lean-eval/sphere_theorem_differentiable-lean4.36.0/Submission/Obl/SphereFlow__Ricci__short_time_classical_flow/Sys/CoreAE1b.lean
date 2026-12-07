import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a

/-!
# Group E1b — the class `SC`, Euclidean Sobolev norms `Nm`

Group E1b of the §4 toolkit (assembled in `Sys/CoreA.lean`); `d`-dimensional version of o071's
`An/CoreAE1b.lean`. The statements about `pd`, `dk` and `hs2` of group E1a are used as black
boxes.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### The class `SC` -/

theorem SC.contDiff {g : Rn d → ℝ} (hg : SC g) : ContDiff ℝ ∞ g := hg.1

theorem SC.hasCompactSupport {g : Rn d → ℝ} (hg : SC g) : HasCompactSupport g := hg.2

theorem SC.continuous {g : Rn d → ℝ} (hg : SC g) : Continuous g := hg.1.continuous

theorem SC.integrable {g : Rn d → ℝ} (hg : SC g) : Integrable g :=
  hg.continuous.integrable_of_hasCompactSupport hg.2

theorem SC.bounded {g : Rn d → ℝ} (hg : SC g) : ∃ B, ∀ z, |g z| ≤ B := by
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hg.2
  exact ⟨C, fun z => by simpa [Real.norm_eq_abs] using hC z⟩

theorem SC.deriv_bounded {g : Rn d → ℝ} (hg : SC g) (m : ℕ) :
    ∃ B, ∀ z, ‖iteratedFDeriv ℝ m g z‖ ≤ B :=
  (hg.1.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
    (hg.2.iteratedFDeriv m)

theorem SC.zero : SC (fun _ : Rn d => (0 : ℝ)) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem SC.add {f g : Rn d → ℝ} (hf : SC f) (hg : SC g) : SC (fun z => f z + g z) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem SC.sub {f g : Rn d → ℝ} (hf : SC f) (hg : SC g) : SC (fun z => f z - g z) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem SC.neg {f : Rn d → ℝ} (hf : SC f) : SC (fun z => -f z) :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem SC.const_mul {f : Rn d → ℝ} (c : ℝ) (hf : SC f) : SC (fun z => c * f z) :=
  ⟨contDiff_const.mul hf.1, hf.2.mul_left (f := fun _ => c)⟩

theorem SC.mul_right {a g : Rn d → ℝ} (ha : SC a) (hg : ContDiff ℝ ∞ g) :
    SC (fun z => a z * g z) :=
  ⟨ha.1.mul hg, ha.2.mul_right (f' := g)⟩

theorem SC.mul_left {a g : Rn d → ℝ} (ha : ContDiff ℝ ∞ a) (hg : SC g) :
    SC (fun z => a z * g z) :=
  ⟨ha.mul hg.1, hg.2.mul_left (f := a)⟩

theorem SC.sum {ι : Type*} (s : Finset ι) {f : ι → Rn d → ℝ} (hf : ∀ l ∈ s, SC (f l)) :
    SC (fun z => ∑ l ∈ s, f l z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SC.zero
  | insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun l hl => hf l (Finset.mem_insert_of_mem hl))
    have h3 := h1.add h2
    simpa [Finset.sum_insert has] using h3

theorem SC.pd {n : ℕ} (β : Fin n → Fin d) {g : Rn d → ℝ} (hg : SC g) : SC (pd β g) := by
  refine ⟨pd_contDiff β hg.1, ?_⟩
  have h := hg.2.iteratedFDeriv (𝕜 := ℝ) n
  exact h.comp_left
    (g := fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => Rn d) ℝ => L (fun m => eb (β m)))
    (by simp)

theorem SC.dk (k : Fin d) {g : Rn d → ℝ} (hg : SC g) : SC (dk k g) := by
  refine ⟨dk_contDiff k hg.1, ?_⟩
  have h := hg.2.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : Rn d →L[ℝ] ℝ => L (eb k)) (by simp)

theorem SC.hs2_integrable {g : Rn d → ℝ} (hg : SC g) (j : ℕ) : Integrable (hs2 j g) := by
  refine (continuous_hs2 j hg.1).integrable_of_hasCompactSupport ?_
  refine (hg.2.iteratedFDeriv (𝕜 := ℝ) j).mono ?_
  intro z hz
  simp only [Function.mem_support] at hz ⊢
  intro h0
  apply hz
  simp [hs2, h0]

theorem SC.sq_integrable {g : Rn d → ℝ} (hg : SC g) : Integrable (fun z => (g z) ^ 2) := by
  have h := hg.hs2_integrable 0
  have e : hs2 0 g = fun z => (g z) ^ 2 := funext (hs2_zero g)
  rwa [e] at h

/-! ### Euclidean Sobolev norms -/

theorem Nm_zero_eq (g : Rn d → ℝ) : Nm 0 g = ∫ z, (g z) ^ 2 := by
  simp only [Nm, zero_add, Finset.range_one, Finset.sum_singleton]
  congr 1
  funext z
  exact hs2_zero g z

theorem Nm_nonneg (m : ℕ) (g : Rn d → ℝ) : 0 ≤ Nm m g :=
  Finset.sum_nonneg fun r _ => MeasureTheory.integral_nonneg fun z => hs2_nonneg r g z

theorem Nm_succ (m : ℕ) (g : Rn d → ℝ) : Nm (m + 1) g = Nm m g + ∫ z, hs2 (m + 1) g z := by
  unfold Nm
  rw [Finset.sum_range_succ]

theorem Nm_mono {m m' : ℕ} (h : m ≤ m') (g : Rn d → ℝ) : Nm m g ≤ Nm m' g := by
  unfold Nm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr (by omega)
  · intro r _ _
    exact MeasureTheory.integral_nonneg fun z => hs2_nonneg r g z

theorem integral_hs2_le_Nm {r m : ℕ} (h : r ≤ m) (g : Rn d → ℝ) : ∫ z, hs2 r g z ≤ Nm m g := by
  unfold Nm
  exact Finset.single_le_sum (f := fun r => ∫ z, hs2 r g z)
    (fun i _ => MeasureTheory.integral_nonneg fun z => hs2_nonneg i g z)
    (Finset.mem_range.mpr (by omega))

theorem integral_pd_sq_le_Nm {r m : ℕ} (h : r ≤ m) (β : Fin r → Fin d) {g : Rn d → ℝ}
    (hg : SC g) : ∫ z, (pd β g z) ^ 2 ≤ Nm m g := by
  refine le_trans ?_ (integral_hs2_le_Nm h g)
  exact MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _)
    (hg.hs2_integrable r) (Filter.Eventually.of_forall fun z => pd_sq_le_hs2 β g z)

/-- Pointwise: the `r`-th derivatives of `∂_k g` are among the `(r+1)`-th derivatives of `g`. -/
theorem e1b_hs2_dk_le (r : ℕ) (k : Fin d) {g : Rn d → ℝ} (hg : ContDiff ℝ ∞ g) (z : Rn d) :
    hs2 r (dk k g) z ≤ hs2 (r + 1) g z := by
  have e : ∀ β : Fin r → Fin d, iteratedFDeriv ℝ r (dk k g) z (fun m => eb (β m)) =
      iteratedFDeriv ℝ (r + 1) g z (fun m => eb ((Fin.snoc β k : Fin (r + 1) → Fin d) m)) := by
    intro β
    exact (pd_snoc_on β k isOpen_univ hg.contDiffOn (Set.mem_univ z)).symm
  have hinj : Function.Injective
      (fun β : Fin r → Fin d => (Fin.snoc β k : Fin (r + 1) → Fin d)) := by
    intro β β' h
    have := congrArg Fin.init h
    simpa using this
  unfold hs2
  simp_rw [e]
  rw [← Finset.sum_image (s := Finset.univ)
    (f := fun γ : Fin (r + 1) → Fin d => (iteratedFDeriv ℝ (r + 1) g z (fun m => eb (γ m))) ^ 2)
    (fun x _ y _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem Nm_dk_le (m : ℕ) (k : Fin d) {g : Rn d → ℝ} (hg : SC g) : Nm m (dk k g) ≤ Nm (m + 1) g := by
  unfold Nm
  rw [Finset.sum_range_succ' (fun r => ∫ z, hs2 r g z) (m + 1)]
  have h0 : 0 ≤ ∫ z, hs2 0 g z := MeasureTheory.integral_nonneg fun z => hs2_nonneg 0 g z
  have h1 : ∑ r ∈ Finset.range (m + 1), ∫ z, hs2 r (dk k g) z ≤
      ∑ r ∈ Finset.range (m + 1), ∫ z, hs2 (r + 1) g z := by
    apply Finset.sum_le_sum
    intro r _
    exact MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => hs2_nonneg r _ z)
      (hg.hs2_integrable (r + 1)) (Filter.Eventually.of_forall fun z => e1b_hs2_dk_le r k hg.1 z)
  linarith

theorem Nm_add_le (m : ℕ) {f g : Rn d → ℝ} (hf : SC f) (hg : SC g) :
    Nm m (fun z => f z + g z) ≤ 2 * Nm m f + 2 * Nm m g := by
  unfold Nm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have hfi := hf.hs2_integrable r
  have hgi := hg.hs2_integrable r
  calc ∫ z, hs2 r (fun z => f z + g z) z ≤ ∫ z, (2 * hs2 r f z + 2 * hs2 r g z) :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => hs2_nonneg r _ z)
          ((hfi.const_mul 2).add (hgi.const_mul 2))
          (Filter.Eventually.of_forall fun z =>
            hs2_add_le_on r isOpen_univ hf.1.contDiffOn hg.1.contDiffOn (Set.mem_univ z))
    _ = 2 * (∫ z, hs2 r f z) + 2 * ∫ z, hs2 r g z := by
        rw [MeasureTheory.integral_add (hfi.const_mul 2) (hgi.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

theorem Nm_sub_le (m : ℕ) {f g : Rn d → ℝ} (hf : SC f) (hg : SC g) :
    Nm m (fun z => f z - g z) ≤ 2 * Nm m f + 2 * Nm m g := by
  unfold Nm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have hfi := hf.hs2_integrable r
  have hgi := hg.hs2_integrable r
  calc ∫ z, hs2 r (fun z => f z - g z) z ≤ ∫ z, (2 * hs2 r f z + 2 * hs2 r g z) :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => hs2_nonneg r _ z)
          ((hfi.const_mul 2).add (hgi.const_mul 2))
          (Filter.Eventually.of_forall fun z =>
            hs2_sub_le_on r isOpen_univ hf.1.contDiffOn hg.1.contDiffOn (Set.mem_univ z))
    _ = 2 * (∫ z, hs2 r f z) + 2 * ∫ z, hs2 r g z := by
        rw [MeasureTheory.integral_add (hfi.const_mul 2) (hgi.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

theorem Nm_sum_le {ι : Type*} (s : Finset ι) (m : ℕ) {f : ι → Rn d → ℝ} (hf : ∀ l ∈ s, SC (f l)) :
    Nm m (fun z => ∑ l ∈ s, f l z) ≤ s.card * ∑ l ∈ s, Nm m (f l) := by
  unfold Nm
  calc ∑ r ∈ Finset.range (m + 1), ∫ z, hs2 r (fun z => ∑ l ∈ s, f l z) z
      ≤ ∑ r ∈ Finset.range (m + 1), (s.card : ℝ) * ∑ l ∈ s, ∫ z, hs2 r (f l) z := by
        apply Finset.sum_le_sum
        intro r _
        have hi : ∀ l ∈ s, Integrable (hs2 r (f l)) := fun l hl => (hf l hl).hs2_integrable r
        calc ∫ z, hs2 r (fun z => ∑ l ∈ s, f l z) z
            ≤ ∫ z, (s.card : ℝ) * ∑ l ∈ s, hs2 r (f l) z :=
              MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun z => hs2_nonneg r _ z)
                ((MeasureTheory.integrable_finsetSum s hi).const_mul _)
                (Filter.Eventually.of_forall fun z =>
                  hs2_sum_le_on s r isOpen_univ (fun l hl => (hf l hl).1.contDiffOn)
                    (Set.mem_univ z))
          _ = (s.card : ℝ) * ∑ l ∈ s, ∫ z, hs2 r (f l) z := by
              rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum s hi]
    _ = (s.card : ℝ) * ∑ l ∈ s, ∑ r ∈ Finset.range (m + 1), ∫ z, hs2 r (f l) z := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- `hs2` of a constant multiple. -/
theorem e1b_hs2_const_mul (r : ℕ) (c : ℝ) (f : Rn d → ℝ) (z : Rn d) :
    hs2 r (fun z => c * f z) z = c ^ 2 * hs2 r f z := by
  unfold hs2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro wd _
  have := pd_const_mul wd c f z
  unfold pd at this
  rw [this]
  ring

set_option linter.unusedVariables false in
theorem Nm_const_mul (m : ℕ) (c : ℝ) {f : Rn d → ℝ} (hf : SC f) :
    Nm m (fun z => c * f z) = c ^ 2 * Nm m f := by
  unfold Nm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [e1b_hs2_const_mul]
  exact MeasureTheory.integral_const_mul _ _

theorem Nm_neg (m : ℕ) {f : Rn d → ℝ} (hf : SC f) : Nm m (fun z => -f z) = Nm m f := by
  have e : (fun z => -f z) = fun z => (-1) * f z := by
    funext z
    ring
  rw [e, Nm_const_mul m (-1) hf]
  norm_num

/-- Multiplication by a smooth compactly supported function is bounded on every `H^m`. -/
theorem Nm_mul_le {a : Rn d → ℝ} (ha : SC a) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Rn d → ℝ, SC g → Nm m (fun z => a z * g z) ≤ C * Nm m g := by
  choose C hC0 hC using hs2_mul_le
  choose B hB using ha.deriv_bounded
  set A : ℝ := ∑ r ∈ Finset.range (m + 1), (B r) ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hSa : ∀ r ≤ m, ∀ z,
      ∑ r' ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ r' a z‖ ^ 2 ≤ A := by
    intro r hr z
    calc ∑ r' ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ r' a z‖ ^ 2
        ≤ ∑ r' ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ r' a z‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            (fun _ _ _ => sq_nonneg _)
      _ ≤ A := Finset.sum_le_sum fun r' _ => pow_le_pow_left₀ (norm_nonneg _) (hB r' z) 2
  refine ⟨(∑ r ∈ Finset.range (m + 1), C r) * A,
    mul_nonneg (Finset.sum_nonneg fun r _ => hC0 r) hA0, ?_⟩
  intro g hg
  have hpt : ∀ r ∈ Finset.range (m + 1), ∀ z, hs2 r (fun z => a z * g z) z ≤
      C r * A * ∑ r' ∈ Finset.range (m + 1), hs2 r' g z := by
    intro r hr z
    have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := hC r isOpen_univ ha.1.contDiffOn hg.1.contDiffOn z (Set.mem_univ z)
    have h2 : ∑ r' ∈ Finset.range (r + 1), hs2 r' g z ≤
        ∑ r' ∈ Finset.range (m + 1), hs2 r' g z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => hs2_nonneg _ _ _)
    have h3 : 0 ≤ ∑ r' ∈ Finset.range (r + 1), hs2 r' g z :=
      Finset.sum_nonneg fun _ _ => hs2_nonneg _ _ _
    have h4 : 0 ≤ C r * A := mul_nonneg (hC0 r) hA0
    calc hs2 r (fun z => a z * g z) z
        ≤ C r * (∑ r' ∈ Finset.range (r + 1), ‖iteratedFDeriv ℝ r' a z‖ ^ 2) *
            ∑ r' ∈ Finset.range (r + 1), hs2 r' g z := h1
      _ ≤ C r * A * ∑ r' ∈ Finset.range (r + 1), hs2 r' g z := by
          apply mul_le_mul_of_nonneg_right _ h3
          exact mul_le_mul_of_nonneg_left (hSa r hr' z) (hC0 r)
      _ ≤ C r * A * ∑ r' ∈ Finset.range (m + 1), hs2 r' g z :=
          mul_le_mul_of_nonneg_left h2 h4
  have hi : Integrable (fun z => ∑ r' ∈ Finset.range (m + 1), hs2 r' g z) :=
    MeasureTheory.integrable_finsetSum _ fun r' _ => hg.hs2_integrable r'
  have hint : ∀ r ∈ Finset.range (m + 1),
      ∫ z, hs2 r (fun z => a z * g z) z ≤ C r * A * Nm m g := by
    intro r hr
    calc ∫ z, hs2 r (fun z => a z * g z) z
        ≤ ∫ z, C r * A * ∑ r' ∈ Finset.range (m + 1), hs2 r' g z :=
          MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun z => hs2_nonneg r _ z)
            (hi.const_mul _) (Filter.Eventually.of_forall fun z => hpt r hr z)
      _ = C r * A * Nm m g := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun r' _ => hg.hs2_integrable r']
          rfl
  calc Nm m (fun z => a z * g z)
      = ∑ r ∈ Finset.range (m + 1), ∫ z, hs2 r (fun z => a z * g z) z := rfl
    _ ≤ ∑ r ∈ Finset.range (m + 1), C r * A * Nm m g := Finset.sum_le_sum hint
    _ = (∑ r ∈ Finset.range (m + 1), C r) * A * Nm m g := by
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Pointwise bounds by the `L²` norm of a pointwise-dominated function. -/
theorem Nm_zero_mono {f g : Rn d → ℝ} (hg : SC g) (hfg : ∀ z, |f z| ≤ |g z|) :
    Nm 0 f ≤ Nm 0 g := by
  rw [Nm_zero_eq, Nm_zero_eq]
  exact MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _)
    hg.sq_integrable (Filter.Eventually.of_forall fun z => sq_le_sq.mpr (hfg z))

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
