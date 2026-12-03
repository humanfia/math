import Submission.Obl.br3_averaged_raw_chart_normalization.Data
import Submission.Obl.br3_averaged_raw_chart_normalization.Finite
import Submission.Obl.br3_averaged_raw_chart_normalization.Frostman

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset
open scoped Classical

/-- The spatial marginal after transport to one representative per old cell.
This estimate charges no conditioning loss yet. -/
theorem spatial_transport {a b g θ t σ : ℝ} (A : RawData a b g θ t)
    (ht : 0 < t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ) (hσ : σ = 1 ∨ σ = -1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (T : Finset Plane)
    (hinj : Set.InjOn (cell t) (T : Set Plane))
    (z R : ℝ) (hR : t/16 ≤ R) (hR1 : R ≤ 1) :
    (∑ x ∈ T.filter (fun x => |chart σ x 0-z| ≤ R),
      br3_weighted_graph_separation.cellWeight A.Y (cell t) A.μ x) ≤
      18*t^(-θ)*R^b := by
  have hμ : ∀ x ∈ A.Y, 0 ≤ A.μ x := fun x hx => (A.hY x hx).1
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity : 0 < t/16) hR
  have hL : 1 ≤ t^(-θ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (show -θ ≤ 0 by linarith)
  let center := σ*(2*z-1)
  have hsub : T.filter (fun x => |chart σ x 0-z| ≤ R) ⊆
      T.filter (fun x => dist (x 0) center ≤ 2*R) := by
    intro x hx
    obtain ⟨hxT, hnear⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxT, ?_⟩
    rw [Real.dist_eq]
    rw [abs_le] at hnear ⊢
    rcases hσ with rfl | rfl <;> dsimp [center, chart] at * <;>
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, one_mul, neg_one_mul] at * <;>
      constructor <;> linarith
  have hbnd := br3_weighted_graph_separation.sum_cellWeight_ball_le
    A.Y T (cell t) (fun x => x 0) A.μ hinj hμ (D := t) (r := 2*R) center (by
      intro x hx y hy hxy
      rw [Real.dist_eq]
      exact (br3_weighted_graph_separation.scalarCell_close ht (congrFun hxy 0)).le)
  calc
    _ ≤ ∑ x ∈ T.filter (fun x => dist (x 0) center ≤ 2*R),
        br3_weighted_graph_separation.cellWeight A.Y (cell t) A.μ x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ =>
        br3_weighted_graph_separation.cellWeight_nonneg A.Y (cell t) A.μ hμ x)
    _ ≤ ∑ x ∈ A.Y.filter (fun x => dist (x 0) center ≤ 2*R+t), A.μ x := hbnd
    _ ≤ 18*t^(-θ)*R^b := by
      simp only [Real.dist_eq]
      exact frostman_enlarge A.Y A.μ (fun x => x 0) ht ht1 hb hb1 hL (by norm_num)
        hμ A.hμsum A.hμF hR0 hR1 (by linarith) (by linarith) center

/-- The signed direction coordinate is reflected, and the smallest new tests
cost at most sixteen in the original direction bound. -/
theorem angular_transport {a b g θ t σ : ℝ} (A : RawData a b g θ t)
    (ht : 0 < t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ) (hσ : σ = 1 ∨ σ = -1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (z R : ℝ) (hR : t/16 ≤ R) (hR1 : R ≤ 1) :
    (∑ k ∈ A.K.filter (fun k =>
      |(direction σ A.u-direction σ (A.v k))/(t/16)-z| ≤ R), A.ω k) ≤
      16*t^(-θ)*R^g := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity : 0 < t/16) hR
  have hL : 1 ≤ t^(-θ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (show -θ ≤ 0 by linarith)
  have hpred (k : ℕ) :
      |(direction σ A.u-direction σ (A.v k))/(t/16)-z| =
        |(A.u-A.v k)/t-σ*z| := by
    rcases hσ with rfl | rfl
    · congr 1
      dsimp [direction]
      field_simp
      <;> ring
    · rw [show (direction (-1) A.u-direction (-1) (A.v k))/(t/16)-z =
          -((A.u-A.v k)/t-(-1)*z) by dsimp [direction]; field_simp; ring, abs_neg]
  simp_rw [hpred]
  exact frostman_enlarge A.K A.ω (fun k => (A.u-A.v k)/t) ht ht1 hg hg1 hL (by norm_num)
    (fun k hk => (A.hK k hk).1) A.hωsum A.hωF hR0 hR1 (by linarith) (by linarith) (σ*z)

end Submission.Obl.br3_averaged_raw_chart_normalization
