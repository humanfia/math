import Submission.Lib.PolygonProductTube.Frames
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling

open LeanEval.KnotTheory Function Set Metric AffineMap
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Lib.PolygonProductTube (index periodic_index)
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

def meshStep (n : ℕ) : ℝ := period / n

theorem meshStep_pos {n : ℕ} (hn : 0 < n) : 0 < meshStep n := div_pos period_pos (by exact_mod_cast hn)

def meshPoint (d : ℝ) (k : ℤ) : ℝ := k * d

theorem meshPoint_succ (d : ℝ) (k : ℤ) : meshPoint d (k+1) = meshPoint d k + d := by
  simp [meshPoint, add_mul]

def gridInterpolation (d : ℝ) (f : ℝ → R3) (s : ℝ) : R3 :=
  let k := ⌊s/d⌋
  lineMap (f (meshPoint d k)) (f (meshPoint d (k+1))) (Int.fract (s/d))

/-- The polygon formed by sampling a periodic curve at equally spaced points. -/
def sampledPolygon (n : ℕ) (hn : 3 ≤ n) (f : ℝ → R3) : PLKnot where
  vertices := List.ofFn fun i : Fin n => f (meshPoint (meshStep n) i.val)
  three_le := by simpa using hn

@[simp] theorem sampled_length (n : ℕ) (hn : 3 ≤ n) (f : ℝ → R3) :
    (sampledPolygon n hn f).vertices.length = n := by simp [sampledPolygon]

theorem sampled_vertex {n : ℕ} (hn : 3 ≤ n) {f : ℝ → R3} (hp : Periodic f period) (k : ℤ) :
    vertex (sampledPolygon n hn f) k = f (meshPoint (meshStep n) k) := by
  let P := sampledPolygon n hn f
  let j := index P k
  have hval : j.val < n := (sampled_length n hn f) ▸ j.isLt
  have hv : vertex P k = f (meshPoint (meshStep n) j.val) := by
    change P.vertices.getD j.val 0 = _
    change (List.ofFn _).getD j.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hval),List.getElem_ofFn]
  rw [hv]
  apply periodic_index (P := P) (f := fun i => f (meshPoint (meshStep n) i)) _ k
  intro i
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : meshPoint (meshStep n) (i + P.vertices.length) = meshPoint (meshStep n) i + period := by
    simp [P,meshPoint,meshStep,add_mul]
    field_simp
  exact (congrArg f he).trans (hp _)

theorem sampled_parameter {n : ℕ} (hn : 3 ≤ n) {f : ℝ → R3} (hp : Periodic f period) :
    parameter (sampledPolygon n hn f) = gridInterpolation (meshStep n) f := by
  funext s
  let P := sampledPolygon n hn f
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : s / period * P.vertices.length = s / meshStep n := by
    rw [show P.vertices.length = n from sampled_length ..]
    dsimp [meshStep]; field_simp [period_pos.ne',hz]
  change plCurve P.vertices _ = _
  rw [show s / (2*Real.pi) * P.vertices.length = s / meshStep n from he, pl_floor]
  simp only [P,edgeVelocity,sampled_vertex hn hp,gridInterpolation,lineMap_apply_module']
  abel

theorem mesh_bracket {d : ℝ} (hd : 0 < d) (s : ℝ) :
    s ∈ Ico (meshPoint d ⌊s/d⌋) (meshPoint d (⌊s/d⌋+1)) := by
  refine ⟨(le_div_iff₀ hd).mp (Int.floor_le _), ?_⟩
  simpa only [meshPoint,Int.cast_add, Int.cast_one] using
    (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (s/d))

private theorem mesh_two_points {d : ℝ} (hd : 0 < d) (s : ℝ) :
    meshPoint d ⌊s/d⌋ ∈ closedBall s d ∧ meshPoint d (⌊s/d⌋+1) ∈ closedBall s d := by
  obtain ⟨hl,hu⟩ := mesh_bracket hd s
  rw [meshPoint_succ] at hu ⊢
  simp only [mem_closedBall,Real.dist_eq,abs_le]
  constructor <;> constructor <;> linarith

theorem gridInterpolation_close {d : ℝ} (hd : 0 < d) (f : ℝ → R3) (s : ℝ)
    {x : R3} {ε : ℝ} (hf : ∀ u ∈ closedBall s d, dist (f u) x ≤ ε) :
    dist (gridInterpolation d f s) x ≤ ε := by
  obtain ⟨hl,hr⟩ := mesh_two_points hd s
  exact (convex_closedBall x ε).segment_subset (hf _ hl) (hf _ hr)
    (lineMap_mem_segment ℝ _ _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)

private theorem meshPoint_strict {d : ℝ} (hd : 0 < d) : StrictMono (meshPoint d) := by
  intro a b hab
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hd

/-- A projected coordinate that increases on an arc still increases on its
inscribed polygon, after removing one mesh interval from both ends. -/
theorem strict_projected_grid {d a x : ℝ} (hd : 0 < d) {f : ℝ → R3} (L : R3 →L[ℝ] ℝ)
    (h : StrictMonoOn (L ∘ f) (ball x (a+d))) :
    StrictMonoOn (L ∘ gridInterpolation d f) (ball x a) := by
  let p := meshPoint d
  let H := L ∘ f ∘ p
  let k (s : ℝ) := ⌊s/d⌋
  let w (s : ℝ) := Int.fract (s/d)
  have form (s : ℝ) : L (gridInterpolation d f s) =
      H (k s) + w s * (H (k s+1) - H (k s)) := by
    simp [H,k,p,w,gridInterpolation,lineMap_apply_module',smul_eq_mul,add_comm]
  have hpoints {s : ℝ} (hs : s ∈ ball x a) :
      p (k s) ∈ ball x (a+d) ∧ p (k s+1) ∈ ball x (a+d) := by
    have hin {q : ℝ} (hq : q ∈ closedBall s d) : q ∈ ball x (a+d) :=
      (dist_triangle q s x).trans_lt ((add_lt_add_of_le_of_lt hq hs).trans_eq (add_comm ..))
    exact (mesh_two_points hd s).imp hin hin
  have rising {s : ℝ} (hs : s ∈ ball x a) : H (k s) < H (k s+1) :=
    h (hpoints hs).1 (hpoints hs).2 (meshPoint_strict hd (by omega))
  intro u hu v hv huv
  change L (gridInterpolation d f u) < L (gridInterpolation d f v)
  rw [form, form]
  have hij : k u ≤ k v := Int.floor_mono (div_le_div_of_nonneg_right huv.le hd.le)
  rcases hij.lt_or_eq with hij | hij
  · have hsep : H (k u+1) ≤ H (k v) := h.monotoneOn (hpoints hu).2 (hpoints hv).1
      ((meshPoint_strict hd).monotone (by omega))
    have h₁ := mul_lt_mul_of_pos_right (Int.fract_lt_one (u/d)) (sub_pos.mpr (rising hu))
    have h₂ := mul_nonneg (Int.fract_nonneg (v/d)) (sub_nonneg.mpr (rising hv).le)
    dsimp [w]
    linarith
  · rw [← hij]
    have hw : w u < w v := by
      change u/d - (k u:ℝ) < v/d - (k v:ℝ)
      rw [hij]
      exact sub_lt_sub_right (div_lt_div_of_pos_right huv hd) _
    linarith only [mul_lt_mul_of_pos_right hw (sub_pos.mpr (rising hu))]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
