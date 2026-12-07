import Submission.Obl.Surgery__localizedTetrahedronTori.PageRetraction
import Mathlib.Topology.MetricSpace.Thickening

/-! Simultaneous smooth homotopies from the physical paired embeddings to
the two round meridians. At each intermediate time the entire images of
the two compact pages remain disjoint. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PagePaths

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits CoreSpheres PageRetraction
open Metric NormedSpace Filter
open scoped ContDiff Topology

noncomputable section

private def clock (k : ℝ) (t : ℝ) : ℝ := endClock (3*t-k)
private theorem smooth_clock (k : ℝ) : ContDiff ℝ ∞ (clock k) :=
  smooth_endClock.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ 3*t-k))
private theorem clock_mem (k t : ℝ) : clock k t ∈ Set.Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem next_clock {k t : ℝ} (h : clock (k+1) t ≠ 0) : clock k t = 1 := by
  apply endClock_one
  by_contra! h'
  exact h (endClock_zero (by linarith))

private def scaleAt (a t : ℝ) := 1-clock 1 t + clock 1 t*a

private theorem smooth_scaleAt (a : ℝ) : ContDiff ℝ ∞ (scaleAt a) :=
  (contDiff_const.sub (smooth_clock 1)).add ((smooth_clock 1).mul contDiff_const)

private theorem scaleAt_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < scaleAt a t := by
  rcases (clock_mem 1 t).1.eq_or_lt with h | h
  · simp [scaleAt,← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (clock_mem 1 t).2) (mul_pos h ha)

private def innerPath (b : Bool) (c : E) (a : ℝ) (t : ℝ) (x : E) : E :=
  mix (clock 0 t) x (core c (scaleAt a t) (direction b c x))

private theorem smooth_long_joint : ContDiff ℝ ∞ (fun z : ℝ × E ↦ long z.1 z.2) := by
  apply contDiff_euclidean.mpr
  intro k
  fin_cases k <;> simp [long,pt] <;> fun_prop

private theorem smooth_mixAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P}
    {t : P → ℝ} {f g : P → E} (ht : ContDiffAt ℝ ∞ t z)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun w ↦ mix (t w) (f w) (g w)) z :=
  ((contDiffAt_const.sub ht).smul hf).add (ht.smul hg)

private theorem smooth_inner {b : Bool} {c : E} {a : ℝ} (ha : 0 < a) {z : ℝ × E} (hx : normal b c z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (innerPath b c a).uncurry z := by
  let d (w : ℝ × E) := direction b c w.2
  have hd : ContDiffAt ℝ ∞ d z := (smooth_direction hx).comp z contDiffAt_snd
  let g (w : ℝ × E) := long (scaleAt a w.1) (d w)
  have hg : ContDiffAt ℝ ∞ g z := smooth_long_joint.contDiffAt.comp z
    ((((smooth_scaleAt a).contDiffAt.comp z contDiffAt_fst)).prodMk hd)
  have hg' : g z ≠ 0 := long_ne (scaleAt_pos ha z.1).ne' (normalize_eq_zero_iff _ |>.not.mpr hx)
  let r (w : ℝ × E) := core c (scaleAt a w.1) (d w)
  have hr : ContDiffAt ℝ ∞ r z := contDiffAt_const.add
    (((Submission.Obl.Configuration__existsClutchingPropagator.smooth_normalize hg').comp z hg).const_smul _)
  change ContDiffAt ℝ ∞ (fun w : ℝ × E ↦ mix (clock 0 w.1) w.2 (r w)) z
  exact smooth_mixAt ((smooth_clock 0).contDiffAt.comp z contDiffAt_fst) contDiffAt_snd hr

private theorem inner_swept {b : Bool} {c : E} {a : ℝ} (ha : 0 < a) {K : Set E} {x : E}
    (hx : x ∈ K) (hk : normal b c x ≠ 0) (t : ℝ) : innerPath b c a t x ∈ swept b c K := by
  by_cases h : clock 1 t = 0
  · apply Or.inl
    refine ⟨(clock 0 t,x),⟨clock_mem 0 t,hx⟩,?_⟩
    have hl (u : E) : long 1 u = u := by ext k; fin_cases k <;> simp [long,pt]
    simp [Function.uncurry_apply_pair,innerPath,shrink,core,scaleAt,h,hl,
      normalize_eq_self_of_norm_eq_one (direction_shell b c x hk).2]
  · have hi := next_clock (k := 0) (by simpa using h : clock (0+1) t ≠ 0)
    apply Or.inr
    simpa only [innerPath,hi,mix,sub_self,zero_smul,one_smul,zero_add] using
      core_mem c (scaleAt_pos ha t).ne' (direction_shell b c x hk)

def path (i : Fin 4) (c : Centers) (j : Fin 3) (n : ℕ) (t : ℝ) (x : E) : E :=
  mix (clock 2 t) ((chart i c (rate_pos n)).chart (innerPath (leaf i j).1 (c j) (rate n) t x))
    (round i j (direction (leaf i j).1 (c j) x))

theorem path_smooth {i : Fin 4} {c : Centers} {j : Fin 3} (n : ℕ) {z : ℝ × E}
    (hx : normal (leaf i j).1 (c j) z.2 ≠ 0) : ContDiffAt ℝ ∞ (path i c j n).uncurry z := by
  let b := (leaf i j).1
  have h₁ := (chart i c (rate_pos n)).smooth.contDiffAt.comp z (smooth_inner (rate_pos n) hx)
  have h₂ := (round_smooth i j).contDiffAt.comp z ((smooth_direction hx).comp z contDiffAt_snd)
  change ContDiffAt ℝ ∞ (fun w : ℝ × E ↦ mix (clock 2 w.1) _ _) z
  exact smooth_mixAt ((smooth_clock 2).contDiffAt.comp z contDiffAt_fst) h₁ h₂

theorem path_start (i : Fin 4) (c : Centers) (j : Fin 3) (n : ℕ) (x : E) :
    path i c j n 0 x = (chart i c (rate_pos n)).chart x := by
  simp [path,innerPath,mix,clock,endClock_zero (by norm_num : (0:ℝ) ≤ 1/4),
    endClock_zero (by norm_num : (-2:ℝ) ≤ 1/4)]

theorem path_finish (i : Fin 4) (c : Centers) (j : Fin 3) (n : ℕ) (x : E) :
    path i c j n 1 x = round i j (direction (leaf i j).1 (c j) x) := by
  have h : clock 2 1 = 1 := endClock_one (by norm_num)
  simp [path,h,mix]

private theorem last_stage (i : Fin 4) (c : Centers) (j : Fin 3) (n : ℕ) {t : ℝ} (ht : clock 2 t ≠ 0) (x : E) :
    path i c j n t x = mix (clock 2 t)
      ((chart i c (rate_pos n)).chart (core (c j) (rate n) (direction (leaf i j).1 (c j) x)))
      (round i j (direction (leaf i j).1 (c j) x)) := by
  have h1 := next_clock (k := 1) (by norm_num; exact ht : clock (1+1) t ≠ 0)
  have h0 := next_clock (k := 0) (by simp [h1] : clock (0+1) t ≠ 0)
  simp only [path,innerPath,h0,mix,sub_self,zero_smul,one_smul,zero_add,scaleAt,h1,one_mul]

private theorem mix_dist_le {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x y : E) :
    dist (mix t x y) y ≤ dist x y := by
  have h : mix t x y-y = (1-t) • (x-y) := by dsimp [mix]; module
  rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht.1])

/-- Agreement of the incidence labels is the only geometric relation
needed on the two compact page bodies. -/
theorem eventually_apart {i i' : Fin 4} {j j' : Fin 3} (hopp : leaf i' j' = other (leaf i j))
    (c c' : Centers) (hc : ∀ k, c k 0 = k.val) (hc' : ∀ k, c' k 0 = k.val)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hk : ∀ x ∈ K, normal (leaf i j).1 (c j) x ≠ 0) (hl : ∀ y ∈ L, normal (leaf i' j').1 (c' j') y ≠ 0) :
    ∀ᶠ n in atTop, ∀ t : ℝ, ∀ x ∈ K, ∀ y ∈ L, path i c j n t x ≠ path i' c' j' n t y := by
  have he : Disjoint (block (leaf i j) false) (block (leaf i' j') false) := hopp.symm ▸ opposite_blocks_disjoint _
  obtain ⟨δ,hδ,hd⟩ := he.exists_thickenings (compact_block ..) (compact_block ..).isClosed
  filter_upwards [eventually_swept hopp c c' hc hc' hK hL hk hl,uniform_core i c hc j hδ,
    uniform_core i' c' hc' j' hδ] with n hsw hu hv
  intro t x hx y hy h
  by_cases ht : clock 2 t = 0
  · simp only [path,ht,mix,sub_zero,one_smul,zero_smul,add_zero] at h
    exact Set.disjoint_left.mp hsw ⟨_,inner_swept (rate_pos n) hx (hk x hx) t,h⟩
      ⟨_,inner_swept (rate_pos n) hy (hl y hy) t,rfl⟩
  · have near (v : Fin 4) (d : Centers) (k : Fin 3) (p : E) (hp : normal (leaf v k).1 (d k) p ≠ 0)
        (H : ∀ u ∈ shell (leaf v k).1, dist ((chart v d (rate_pos n)).chart (core (d k) (rate n) u)) (round v k u) < δ) :
        path v d k n t p ∈ thickening δ (block (leaf v k) false) := by
      have hs := direction_shell _ _ _ hp
      apply mem_thickening_iff.mpr
      refine ⟨_,round_block hs,?_⟩
      rw [last_stage v d k n ht p]
      exact (mix_dist_le (clock_mem 2 t) _ _).trans_lt (H _ hs)
    exact Set.disjoint_left.mp hd (h ▸ near i c j x (hk x hx) hu) (near i' c' j' y (hl y hy) hv)

end
end PagePaths
end Submission.Obl.Surgery__localizedTetrahedronTori
