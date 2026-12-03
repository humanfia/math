/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeSafeCores.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeSafeCores.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeUnitTests
import Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing.StableGrid

/-! Finite stable complex cores from actual native discriminant control. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section

theorem norm_toLp_unit_le_two (x : Fin 3 → ℝ) (hx : x ∈ Icc (0 : Fin 3 → ℝ) 1) :
    ‖WithLp.toLp 2 x‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : Fin 3, ‖x i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin 3,(1 : ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      have hi : |x i| ≤ 1 := by rw [abs_of_nonneg (hx.1 i)]; exact hx.2 i
      simpa only [Real.norm_eq_abs,one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = Real.sqrt (3 : ℝ) := by simp
    _ ≤ Real.sqrt (4 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    _ = 2 := by norm_num

/-- The accepted complex polynomial Lipschitz estimate applies to the
original unit box, whose Euclidean radius is two. -/
theorem exists_unit_complex_core_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ 2 →
      ∀ A F r : ℝ, 0 ≤ A → 0 < F → 0 < r → r ≤ 1 / 16 →
      (∀ n, |P.coeff n| ≤ A) →
      ∀ x c : Base, ‖x‖ ≤ 2 → ‖x-c‖ ≤ r → F ≤ eval (fun j => x j) P →
      9 * C * A * r < F →
      ∀ ζ ∈ ball (emb c) (8 * r),
        0 < (eval (fun j => ζ j) (P.map (algebraMap ℝ ℂ))).re := by
  obtain ⟨C,hC,hLip⟩ :=
    Submission.Obl.k4_paired_sheet_discrepancy_matching.exists_complex_lipschitz_from_coefficients
      3 2 4
  refine ⟨C,hC,?_⟩
  intro P hP A F r hA hF hr hr16 hcoeff x c hx hxc hfloor hsmall ζ hζ
  have hdist : ‖ζ-emb x‖ < 9*r := by
    have hball := mem_ball_iff_norm.mp hζ
    have hemb : ‖emb c-emb x‖ ≤ r := by
      rw [emb_sub,norm_emb,norm_sub_rev]
      exact hxc
    exact (norm_sub_le_norm_sub_add_norm_sub ζ (emb c) (emb x)).trans_lt
      (by linarith only [hball,hemb])
  have hζnorm : ‖ζ‖ ≤ 4 := by
    have hh := norm_le_norm_sub_add ζ (emb x)
    rw [norm_emb] at hh
    linarith only [hh,hdist,hx,hr16]
  have hpi (z : ComplexBase) : ‖(fun j => z j)‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr (PiLp.norm_apply_le z)
  have hxp : ‖(fun j => (emb x) j)‖ ≤ 4 :=
    (hpi _).trans (by rw [norm_emb]; linarith only [hx])
  have hdiff : ‖eval (fun j => ζ j) (P.map (algebraMap ℝ ℂ)) -
      (eval (fun j => x j) P : ℂ)‖ ≤ 9*C*A*r := by
    have heq := eval_complexification P (fun j => x j)
    change eval (fun j => (emb x) j) (P.map (algebraMap ℝ ℂ)) = _ at heq
    rw [← heq]
    simp only [eval_map]
    calc
      _ ≤ C*A*‖(fun j => ζ j)-(fun j => (emb x) j)‖ :=
        hLip P hP A hA hcoeff _ _ ((hpi _).trans hζnorm) hxp
      _ ≤ C*A*‖ζ-emb x‖ :=
        mul_le_mul_of_nonneg_left (hpi (ζ-emb x)) (mul_nonneg hC.le hA)
      _ ≤ C*A*(9*r) :=
        mul_le_mul_of_nonneg_left hdist.le (mul_nonneg hC.le hA)
      _ = _ := by ring
  have hre := Complex.abs_re_le_norm
    (eval (fun j => ζ j) (P.map (algebraMap ℝ ℂ)) - (eval (fun j => x j) P : ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hlo := neg_abs_le
    ((eval (fun j => ζ j) (P.map (algebraMap ℝ ℂ))).re - eval (fun j => x j) P)
  linarith only [hlo,hre,hdiff,hfloor,hsmall]

/-- Safe native cores are selected from a fixed finite grid. The polynomial
and discriminant test do not introduce any extra core labels. -/
def nativeSafeCoreMenu (Q : Poly) (r : ℝ) : Finset (Fin 3 → ℤ) := by
  classical
  exact (gridBox r 2).filter (fun j => DiscPosOn Q (gridCenter r j) (2*r))

theorem nativeSafeCoreMenu_card (Q : Poly) {r : ℝ} (hr : 0 < r) :
    ((nativeSafeCoreMenu Q r).card : ℝ) ≤ (4/r+5)^3 := by
  classical
  apply le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  simpa only [show (2 : ℝ)*2=4 by norm_num] using card_gridBox r 2 (by norm_num) hr

/-- Stable finite native cores follow from the genuine normalized
discriminant. Both linear and quadratic hidden equations are included. -/
theorem exists_unit_native_core_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (B : ℝ),
      (p.test b).totalDegree ≤ 2 → ∀ A F r : ℝ,
      0 ≤ A → 0 < F → 0 < r → r ≤ 1/32 →
      (∀ n, |(unitNativeDiscriminant p b B).coeff n| ≤ A) →
      18*C*A*r < F →
      ∀ x : Fin 3 → ℝ, x ∈ Icc (0 : Fin 3 → ℝ) 1 →
        F ≤ eval x (unitNativeDiscriminant p b B) →
        gridLabel r (WithLp.toLp 2 x) ∈
          nativeSafeCoreMenu (unitNativeTest p b B (p.test b)) r ∧
        ‖WithLp.toLp 2 x - gridCenter r (gridLabel r (WithLp.toLp 2 x))‖ ≤ r := by
  obtain ⟨C,hC,hcore⟩ := exists_unit_complex_core_constant
  refine ⟨C,hC,?_⟩
  intro W p b B hQ A F r hA hF hr hr16 hcoeff hsmall x hx hfloor
  have hnorm := norm_toLp_unit_le_two x hx
  have hnear := norm_sub_gridCenter_le hr (WithLp.toLp 2 x)
  refine ⟨?_,hnear⟩
  classical
  apply Finset.mem_filter.mpr
  refine ⟨gridLabel_mem_gridBox hr hnorm,?_⟩
  intro ζ hζ
  rw [disc_unitNativeTest p b B hQ]
  exact hcore _ (unitNativeDiscriminant_degree p b hQ B) A F (2*r) hA hF
    (by positivity) (by linarith only [hr16]) hcoeff (WithLp.toLp 2 x) _ hnorm
    (hnear.trans (by linarith only [hr])) hfloor
    (by nlinarith only [hsmall]) ζ hζ

/-- Every actual counted low-curvature base is in a stable core. Its
coefficient premise is supplied by the prepared full-reference Remez bound. -/
theorem exists_actual_native_core_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ProblemData} {k m Mp Dp : ℕ}
      {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ},
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp) →
      ∀ (b : Fin p.C), 0 < d.B k (p.world b) →
      |Submission.Obl.k4_quadratic_atlas_normalization.curvature (p.test b) 3| ≤
        d.B k (p.world b)^2 / (8*p.κ^3*delta (d.N k) (p.r (p.lev b))) →
      ∀ A r : ℝ, 0 ≤ A → 0 < r → r ≤ 1/32 →
      (∀ n, |(unitNativeDiscriminant p b (d.B k (p.world b))).coeff n| ≤ A) →
      18*C*A*r < 1/(2*p.κ^2) →
      ∀ z ∈ p.counted b,
        gridLabel r (WithLp.toLp 2 (originalUnitBaseEncoding p b (hp.chart b).1
          (zero_lt_one.trans_le hp.one_le_slack) (basePoint z))) ∈
            nativeSafeCoreMenu (unitNativeTest p b (d.B k (p.world b)) (p.test b)) r := by
  obtain ⟨C,hC,hcore⟩ := exists_unit_native_core_constant
  refine ⟨C,hC,?_⟩
  intro d k m Mp Dp p κ₁ δ₀ σp s hp b hB hcurv A r hA hr hr16 hcoeff hsmall z hz
  apply (hcore p b (d.B k (p.world b)) (hp.chart b).2.2.2.2.1 A (1/(2*p.κ^2)) r
    hA (by have hκ := zero_lt_one.trans_le hp.one_le_slack; positivity)
    hr hr16 hcoeff hsmall _ (original_counted_unit_base_mem hp b z hz) ?_).1
  rw [eval_unitNativeDiscriminant]
  exact original_native_discriminant_floor hp b hB z hz hcurv

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
