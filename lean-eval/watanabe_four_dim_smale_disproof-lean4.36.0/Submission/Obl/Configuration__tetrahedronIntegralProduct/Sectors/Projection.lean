-- Adapted from o003/x0008, ad66f34, Submission/Obl/Disk__nontrivialFundamentalGroup/Projection.lean.
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Submission.Lib.TetrahedronIntegral

/-!
# Simultaneous projection of four-point configurations

A finite collection of scalar projections suffices to order the vertices
of any distinct four-point configuration. On one of these charts, every
projected gap controls the full length of the corresponding chord.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral
open NormedSpace Function Set Polynomial

noncomputable section

/-- Projection along the vector with coordinates one, t, t², t³. -/
def chordProjection (t : ℝ) : E →L[ℝ] ℝ :=
  ∑ j : Fin 4, t ^ j.val • EuclideanSpace.proj j

private def coordinatesPolynomial (x : E) : ℝ[X] :=
  ∑ j : Fin 4, Polynomial.monomial j.val (x j)

private theorem coordinatesPolynomial_eval (t : ℝ) (x : E) :
    (coordinatesPolynomial x).eval t = chordProjection t x := by
  simp [coordinatesPolynomial, chordProjection, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    _root_.sum_apply, _root_.smul_apply, EuclideanSpace.proj, mul_comm]

private theorem coordinatesPolynomial_coeff (x : E) (i : Fin 4) :
    (coordinatesPolynomial x).coeff i.val = x i := by
  classical
  rw [coordinatesPolynomial, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_single i ?_ ?_ |>.trans ?_
  · intro j _ h
    simp [Polynomial.coeff_monomial, show j.val ≠ i.val from fun e ↦ h (Fin.ext e)]
  · simp
  · simp

private theorem exists_separating_projection {n : ℕ} (d : Fin n → E) (hd : ∀ i, d i ≠ 0) :
    ∃ t : ℝ, ∀ i, chordProjection t (d i) ≠ 0 := by
  classical
  have hp (i) : coordinatesPolynomial (d i) ≠ 0 := by
    intro h
    apply hd i
    ext j
    rw [← coordinatesPolynomial_coeff, h]
    rfl
  let p := ∏ i, coordinatesPolynomial (d i)
  have h : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hp i)
  have he : ∃ t : ℝ, p.eval t ≠ 0 := by
    by_contra! he
    exact h (Polynomial.funext fun t ↦ by simp [he t])
  obtain ⟨t, ht⟩ := he
  refine ⟨t, ?_⟩
  intro i
  apply (Finset.prod_ne_zero_iff (f := fun j ↦ chordProjection t (d j))).mp _ i (Finset.mem_univ i)
  simpa [p, Polynomial.eval_prod, coordinatesPolynomial_eval] using ht

/-- Uniform finite choice of a projection and a bound for all chords in a
fixed-size tuple. The second component bounds the chord-to-gap ratio. -/
theorem exists_finite_chord_projections (n : ℕ) : ∃ charts : Finset (ℝ × ℝ),
    ∀ d : Fin n → E, (∀ i, d i ≠ 0) → ∃ s ∈ charts, 0 < s.2 ∧
      ∀ i, ‖d i‖ < s.2 * |chordProjection s.1 (d i)| := by
  classical
  let S := Metric.sphere (0 : E) 1
  let U (s : ℝ × ℝ) : Set (Fin n → S) :=
    {u | 0 < s.2 ∧ ∀ i, 1 < s.2 * |chordProjection s.1 (u i).val|}
  have hopen (s : ℝ × ℝ) : IsOpen (U s) := by
    change IsOpen ({u : Fin n → S | 0 < s.2} ∩ {u : Fin n → S | ∀ i, 1 < s.2 * |chordProjection s.1 (u i).val|})
    apply IsOpen.inter isOpen_const
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const
      (continuous_const.mul (((chordProjection s.1).continuous.comp
        (continuous_subtype_val.comp (continuous_apply i))).abs))
  have hcover : (univ : Set (Fin n → S)) ⊆ ⋃ s, U s := by
    intro u _
    have hn (i) : (u i).val ≠ 0 := by
      have hnorm : ‖(u i).val‖ = 1 := (mem_sphere_zero_iff_norm.mp (u i).prop)
      intro h
      simp [h] at hnorm
    obtain ⟨t, ht⟩ := exists_separating_projection (fun i ↦ (u i).val) hn
    let C := 1 + ∑ i, |chordProjection t (u i).val|⁻¹
    have hC : 0 < C := by dsimp [C]; positivity
    refine mem_iUnion.mpr ⟨(t,C), hC, ?_⟩
    intro i
    have ha := abs_pos.mpr (ht i)
    have hle : |chordProjection t (u i).val|⁻¹ ≤ ∑ j, |chordProjection t (u j).val|⁻¹ :=
      Finset.single_le_sum (f := fun j ↦ |chordProjection t (u j).val|⁻¹) (fun j _ ↦ by positivity) (Finset.mem_univ i)
    have hlt : |chordProjection t (u i).val|⁻¹ < C := by dsimp [C]; linarith
    simpa [ha.ne'] using mul_lt_mul_of_pos_right hlt ha
  obtain ⟨charts,hcharts⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨charts, ?_⟩
  intro d hd
  let u (i : Fin n) : S := ⟨NormedSpace.normalize (d i),
    mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr (hd i))⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp (hcharts (mem_univ u))
  obtain ⟨hsm, hsU⟩ := mem_iUnion.mp hs
  refine ⟨s,hsm,hsU.1,?_⟩
  intro i
  have hu : ‖d i‖ • (u i).val = d i := norm_smul_normalize (d i)
  have h := mul_lt_mul_of_pos_left (hsU.2 i) (norm_pos_iff.mpr (hd i))
  change ‖d i‖ * 1 < ‖d i‖ * (s.2 * |chordProjection s.1 (u i).val|) at h
  nth_rw 2 [← hu]
  simpa [abs_mul, Real.norm_eq_abs, abs_abs, smul_eq_mul, mul_left_comm] using h

/-- Order the vertices by one of the finitely many projections and control
every adjacent displacement, including for configurations approaching any
multiple collision. -/
theorem exists_vertex_order_charts : ∃ charts : Finset (ℝ × ℝ), ∀ x : Fin 4 → E, Injective x →
    ∃ s ∈ charts, ∃ π : Equiv.Perm (Fin 4), 0 < s.2 ∧
      StrictMono (fun j ↦ chordProjection s.1 (x (π j))) ∧
      ∀ j : Fin 3, ‖x (π j.succ) - x (π j.castSucc)‖ <
        s.2 * (chordProjection s.1 (x (π j.succ)) - chordProjection s.1 (x (π j.castSucc))) := by
  obtain ⟨charts,hcover⟩ := exists_finite_chord_projections 16
  refine ⟨charts, ?_⟩
  intro x hx
  let prod : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  let d (ij : Fin 4 × Fin 4) := if ij.1 = ij.2 then x 1 - x 0 else x ij.2 - x ij.1
  have hne (ij : Fin 4 × Fin 4) : d ij ≠ 0 := by
    by_cases h : ij.1 = ij.2
    · simpa only [d, ite_eq_left h] using sub_ne_zero.mpr (hx.ne (by decide : (1 : Fin 4) ≠ 0))
    · simpa only [d, ite_eq_right h] using sub_ne_zero.mpr (hx.ne (Ne.symm h))
  obtain ⟨s,hs,hspos,hp⟩ := hcover (d ∘ prod.symm) (fun k ↦ hne _)
  have hp' {i j : Fin 4} (hij : i ≠ j) : ‖x j - x i‖ <
      s.2 * |chordProjection s.1 (x j) - chordProjection s.1 (x i)| := by
    simpa [d, hij] using hp (prod (i,j))
  let L (i : Fin 4) := chordProjection s.1 (x i)
  have hL : Injective L := by
    intro i j h
    by_contra hij
    have hk := hp' hij
    change chordProjection s.1 (x i) = chordProjection s.1 (x j) at h
    simp only [h, sub_self, abs_zero, mul_zero] at hk
    exact (norm_nonneg _).not_gt hk
  let π := Tuple.sort L
  have hπ := (Tuple.monotone_sort L).strictMono_of_injective (hL.comp π.injective)
  refine ⟨s,hs,π,hspos,hπ,?_⟩
  intro j
  have hj : chordProjection s.1 (x (π j.castSucc)) < chordProjection s.1 (x (π j.succ)) :=
    hπ Fin.castSucc_lt_succ
  exact (hp' (π.injective.ne Fin.castSucc_lt_succ.ne)).trans_eq
    (by rw [abs_of_pos (sub_pos.mpr hj)])

theorem chordProjection_apply (t : ℝ) (x : E) :
    chordProjection t x = x 0 + t * x 1 + t ^ 2 * x 2 + t ^ 3 * x 3 := by
  simp [chordProjection, _root_.smul_apply, Fin.sum_univ_succ,
    EuclideanSpace.proj, smul_eq_mul]
  ring

/-- Three free coordinates on the affine hyperplane L(u)=1. -/
def chordDirection (t : ℝ) (v : Fin 3 → ℝ) : E :=
  WithLp.toLp 2 ![1 - t * v 0 - t ^ 2 * v 1 - t ^ 3 * v 2, v 0, v 1, v 2]

theorem chordProjection_direction (t : ℝ) (v : Fin 3 → ℝ) :
    chordProjection t (chordDirection t v) = 1 := by
  rw [chordProjection_apply]
  simp [chordDirection]
  ring

theorem chordDirection_eq {t : ℝ} {u : E} (hu : chordProjection t u = 1) :
    chordDirection t (fun j ↦ u j.succ) = u := by
  rw [chordProjection_apply] at hu
  ext i
  fin_cases i <;> simp [chordDirection]
  linarith

/-- Reconstruction from a positive largest gap and the two successive
gap ratios. The labels in ρ are arranged in decreasing order of size. -/
def sectorScale (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ![r 0, r 0 * r 1, r 0 * r 1 * r 2] (ρ.symm i)

theorem sorted_gap_ratios {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) :
    ∃ (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ), (∀ i, 0 < r i) ∧ r 1 ≤ 1 ∧ r 2 ≤ 1 ∧
      r 0 = g (ρ 0) ∧ ∀ i, sectorScale ρ r i = g i := by
  let ρ := Tuple.sortDesc g
  let r : Fin 3 → ℝ := ![g (ρ 0), g (ρ 1) / g (ρ 0), g (ρ 2) / g (ρ 1)]
  have hρ : Antitone (g ∘ ρ) := Tuple.antitone_sortDesc g
  refine ⟨ρ,r,?_,(div_le_one (hg _)).mpr (hρ (by decide : (0 : Fin 3) ≤ 1)),
    (div_le_one (hg _)).mpr (hρ (by decide : (1 : Fin 3) ≤ 2)),rfl,?_⟩
  · intro i
    fin_cases i
    · exact hg _
    · exact div_pos (hg _) (hg _)
    · exact div_pos (hg _) (hg _)
  · intro i
    obtain ⟨j,rfl⟩ := ρ.surjective i
    rw [sectorScale, ρ.symm_apply_apply]
    fin_cases j <;> simp [r, (hg _).ne', mul_div_cancel₀]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
