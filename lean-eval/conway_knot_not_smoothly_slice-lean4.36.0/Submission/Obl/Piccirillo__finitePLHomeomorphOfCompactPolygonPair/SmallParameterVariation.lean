import Mathlib

open Set Function Filter Metric Topology
open scoped ContDiff Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Substituting a uniformly small Lipschitz parameter into a smooth
variation that starts at zero gives both a uniformly small displacement
and an arbitrarily small Lipschitz constant on the compact convex set. -/
theorem small_parameter_variation {D : V × E → Y} (sD : ContDiff ℝ ∞ D)
    (zero : ∀ x, D (0,x) = 0) {B : Set E} (cB : IsCompact B) (conv : Convex ℝ B)
    {ε : ℝ≥0} (he : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : E → V,
      (∀ x ∈ B, ‖q x‖₊ ≤ δ) → LipschitzOnWith δ q B →
      (∀ x ∈ B, ‖D (q x,x)‖₊ ≤ ε) ∧ LipschitzOnWith ε (fun x => D (q x,x)) B := by
  let L (z : V × E) := fderiv ℝ (fun x => D (z.1,x)) z.2
  let T (z : V × E) := fderiv ℝ (fun t => D (t,z.2)) z.1
  have sL : ContDiff ℝ ∞ L := ContDiff.fderiv (f := fun z x => D (z.1,x)) (g := Prod.snd)
    (sD.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by decide)
  have sT : ContDiff ℝ ∞ T := ContDiff.fderiv (f := fun z t => D (t,z.2)) (g := Prod.fst)
    (sD.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by decide)
  have core (x : E) : L (0,x) = 0 := by simp [L,zero]
  let b : ℝ≥0 := ε/2
  have bp : 0 < b := half_pos he
  have uniform : ∀ᶠ t in 𝓝 (0:V), ∀ x ∈ B, ‖L (t,x)‖₊ < b := by
    apply cB.eventually_forall_of_forall_eventually
    intro x hx
    exact sL.continuous.nnNorm.continuousAt.eventually_lt continuousAt_const
      (by simpa only [core,nnNorm_zero] using bp)
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp uniform
  let C := closedBall (0:V) 1
  obtain ⟨c,hc⟩ := ((isCompact_closedBall (0:V) 1).prod cB).exists_bound_of_continuousOn sT.continuous.continuousOn
  let M : ℝ≥0 := ⟨max 1 c,le_trans zero_le_one (le_max_left ..)⟩
  have posM : 0 < M := (show (0:ℝ) < max 1 c from zero_lt_one.trans_le (le_max_left ..))
  have tLip (x : E) (hx : x ∈ B) : LipschitzOnWith M (fun t => D (t,x)) C := by
    apply (convex_closedBall (0:V) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ => (sD.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y)
    intro t ht
    exact (hc (t,x) ⟨ht,hx⟩).trans (le_max_right ..)
  let δ : ℝ≥0 := min (⟨r/2,(half_pos hr).le⟩ : ℝ≥0) (min 1 (b/M))
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min zero_lt_one (div_pos bp posM))
  have small : (δ:ℝ) < r := (show (δ:ℝ) ≤ r/2 from min_le_left ..).trans_lt (half_lt_self hr)
  have δone : δ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have budget : M*δ ≤ b := by
    rw [mul_comm,←le_div_iff₀ posM]
    exact (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hδ,fun q size hq => ?_⟩
  have inC {x} (hx : x ∈ B) : q x ∈ C := mem_closedBall_zero_iff.mpr ((size _ hx).trans δone)
  have xLip {z} (hz : z ∈ B) : LipschitzOnWith b (fun x => D (q z,x)) B := by
    apply conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => (sD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
    intro x hx
    exact (near (mem_ball_zero_iff.mpr ((show ‖q z‖ ≤ (δ:ℝ) from size _ hz).trans_lt small)) x hx).le
  constructor
  · intro x hx
    have est := (tLip x hx).dist_le_mul (q x) (inC hx) 0 (mem_closedBall_self zero_le_one)
    rw [zero,dist_zero_right,dist_zero_right] at est
    exact (est.trans (mul_le_mul_of_nonneg_left (show ‖q x‖ ≤ (δ:ℝ) from size _ hx) M.coe_nonneg)).trans
      (show (M:ℝ)*δ ≤ ε from budget.trans (half_le_self he.le))
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      dist (D (q x,x)) (D (q y,y)) ≤ dist (D (q x,x)) (D (q y,x)) +
        dist (D (q y,x)) (D (q y,y)) := dist_triangle ..
      _ ≤ (M:ℝ)*dist (q x) (q y) + (b:ℝ)*dist x y :=
        add_le_add ((tLip x hx).dist_le_mul _ (inC hx) _ (inC hy)) ((xLip hy).dist_le_mul x hx y hy)
      _ ≤ (M:ℝ)*((δ:ℝ)*dist x y) + (b:ℝ)*dist x y :=
        add_le_add (mul_le_mul_of_nonneg_left (hq.dist_le_mul x hx y hy) M.coe_nonneg) le_rfl
      _ ≤ (b:ℝ)*dist x y + (b:ℝ)*dist x y := by
        rw [←mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right (show (M:ℝ)*δ ≤ b from budget) dist_nonneg) le_rfl
      _ = (ε:ℝ)*dist x y := by push_cast [b]; ring

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
