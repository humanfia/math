-- Adapted from o004 x0003, 7507224.
import Mathlib

open Function Metric Set Filter Complex
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageMoves

noncomputable section

/-- The inverses of a jointly continuous family of small Lipschitz perturbations
of the identity depend continuously on the parameter and the target. -/
theorem inverse_family {T : Type*} [TopologicalSpace T] (u : T → ℂ → ℂ)
    (cu : Continuous (fun p : T × ℂ => u p.1 p.2))
    (hu : ∀ t, LipschitzWith (1/2 : ℝ≥0) (u t)) :
    ∃ g : T → ℂ → ℂ, Continuous (fun p : T × ℂ => g p.1 p.2) ∧
      (∀ t, LeftInverse (g t) (fun x => x + u t x)) ∧
      (∀ t, RightInverse (g t) (fun x => x + u t x)) := by
  let C (p : T × ℂ) (x : ℂ) := p.2-u p.1 x
  have lip (p : T × ℂ) : ContractingWith (1/2 : ℝ≥0) (C p) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    dsimp [C]
    rw [dist_sub_left]
    exact (hu p.1).dist_le_mul _ _
  let g (p : T × ℂ) := (lip p).fixedPoint (C p)
  have fix (p : T × ℂ) : C p (g p) = g p := (lip p).fixedPoint_isFixedPt
  refine ⟨fun t x => g (t,x),?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_dist_tendsto_zero.mpr
    have c : Continuous (fun q : T × ℂ => dist (g p) (C q (g p)) / (1-(1/2:ℝ))) :=
      (continuous_const.dist (continuous_snd.sub (cu.comp (continuous_fst.prodMk continuous_const)))).div_const _
    have zero : dist (g p) (C p (g p)) / (1-(1/2:ℝ)) = 0 := by simp [fix]
    apply squeeze_zero (fun _ => dist_nonneg) _ (zero ▸ c.continuousAt.tendsto)
    intro q
    rw [dist_comm (g q)]
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using (lip q).dist_fixedPoint_le (g p)
  · intro t x
    apply ((lip (t,x+u t x)).fixedPoint_unique ?_).symm
    exact add_sub_cancel_right x _
  · intro t y
    have h := fix (t,y)
    change y-u t (g (t,y)) = g (t,y) at h
    exact (sub_eq_iff_eq_add.mp h).symm

/-- The tent centred at one point of a disk page, with slope at most one. -/
def tent (r : ℝ) (center x : ℂ) : ℝ := max (r-dist x center) 0

theorem tent_lip (r : ℝ) (a : ℂ) : LipschitzWith 1 (tent r a) := by
  apply LipschitzWith.max_const (f := fun x => r-dist x a) _ 0
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_sub_left]
  exact (LipschitzWith.dist_left a).dist_le_mul x y

variable {ι : Type*} [Fintype ι]

/-- A perturbation supported in the disks of radius r around the initial
configuration, sending their centres to their corresponding targets. -/
def displacement (r : ℝ) (a b : ι → ℂ) (x : ℂ) : ℂ :=
  ∑ i, tent r (a i) x • (r⁻¹ • (b i-a i))

theorem continuous_displacement {T : Type*} [TopologicalSpace T] (r : ℝ)
    (a b : T → ι → ℂ) (ca : ∀ i, Continuous (fun t => a t i))
    (cb : ∀ i, Continuous (fun t => b t i)) :
    Continuous (fun p : T × ℂ => displacement r (a p.1) (b p.1) p.2) := by
  unfold displacement tent
  apply continuous_finsetSum
  intro i _
  exact ((continuous_const.sub (continuous_snd.dist ((ca i).comp continuous_fst))).max continuous_const).smul
    ((((cb i).comp continuous_fst).sub ((ca i).comp continuous_fst)).const_smul r⁻¹)

theorem displacement_lip {r : ℝ} (a b : ι → ℂ)
    (h : ∑ i, ‖r⁻¹ • (b i-a i)‖ ≤ 1/2) :
    LipschitzWith (1/2 : ℝ≥0) (displacement r a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (displacement r a b x) (displacement r a b y) =
        ‖∑ i, (tent r (a i) x-tent r (a i) y) • (r⁻¹ • (b i-a i))‖ := by
      simp only [dist_eq_norm,displacement,← Finset.sum_sub_distrib,sub_smul]
    _ ≤ ∑ i, dist x y * ‖r⁻¹ • (b i-a i)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,← Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (by simpa using (tent_lip r (a i)).dist_le_mul x y) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm (dist x y)]
      exact mul_le_mul_of_nonneg_right h dist_nonneg

theorem displacement_center {r : ℝ} (hr : 0 < r) (a b : ι → ℂ)
    (sep : Pairwise (fun i j => r ≤ dist (a i) (a j))) (i : ι) :
    displacement r a b (a i) = b i-a i := by
  classical
  unfold displacement
  rw [Finset.sum_eq_single i]
  · simp [tent,hr.le,hr.ne']
  · intro j _ hji
    simp [tent, max_eq_right (sub_nonpos.mpr (sep (Ne.symm hji)))]
  · simp

theorem displacement_support (r : ℝ) (hr : r ≤ 1/2) (a b : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    {w : ℂ} (hw : 3/2 ≤ ‖w‖) : displacement r a b w = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h := norm_le_norm_add_norm_sub (a i) w
  rw [norm_sub_rev] at h
  have hd : r ≤ dist w (a i) := by rw [dist_eq_norm]; linarith [ha i]
  simp [tent,max_eq_right (sub_nonpos.mpr hd)]

theorem displacement_reindex (r : ℝ) (a b : ι → ℂ) (e : Equiv.Perm ι) :
    displacement r (a ∘ e) (b ∘ e) = displacement r a b := by
  funext x
  exact Equiv.sum_comp e (fun i => tent r (a i) x • (r⁻¹ • (b i-a i)))

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageMoves
