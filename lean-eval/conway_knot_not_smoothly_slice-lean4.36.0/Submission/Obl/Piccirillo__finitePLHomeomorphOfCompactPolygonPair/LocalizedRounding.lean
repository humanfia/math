import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CurveDisplacements
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CompactPair

open LeanEval.KnotTheory Function Set Metric Filter
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology ContDiff NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Fix an arbitrary obstacle while extending relative chord-Lipschitz
increments. The distance hypothesis bounds the mixed secants between points
moving on the marked family and points fixed in the obstacle. -/
theorem ambient_of_relative_increments {ι : Type*} [Nonempty ι] (F : unitInterval → ι → R3)
    (v : ι → R3) (Z : Set R3) (inc : ∀ a b s, F b s = F a s + ((b:ℝ)-(a:ℝ)) • v s)
    (bound : ∀ t, ∃ k : ℝ≥0, ∀ s u, dist (v s) (v u) ≤ k * dist (F t s) (F t u))
    (apart : ∀ t s z, z ∈ Z → ‖v s‖ ≤ dist (F t s) z) (a b : unitInterval) :
    ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id Z ∧ ∀ s, H.H 1 (F a s) = F b s := by
  let F' (t : unitInterval) : ι ⊕ Z → R3 := Sum.elim (F t) Subtype.val
  let v' : ι ⊕ Z → R3 := Sum.elim v (fun _ => 0)
  have step (c d : unitInterval) (l : ι ⊕ Z) : F' d l = F' c l + ((d:ℝ)-(c:ℝ)) • v' l := by
    cases l with
    | inl i => exact inc c d i
    | inr x => simp [F',v']
  have control (c : unitInterval) : ∃ k : ℝ≥0, ∀ s u, dist (v' s) (v' u) ≤ k * dist (F' c s) (F' c u) := by
    obtain ⟨k,hk⟩ := bound c
    refine ⟨max 1 k,?_⟩
    have cross (s : ι) (z : Z) : ‖v s‖ ≤ ((max 1 k : ℝ≥0) : ℝ)*dist (F c s) z.val :=
      (apart c s z z.2).trans (le_mul_of_one_le_left dist_nonneg (by exact_mod_cast le_max_left 1 k))
    rintro (s|s) (u|u)
    · exact (hk s u).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 k) dist_nonneg)
    · simpa [v',F'] using cross s u
    · simpa [v',F',dist_comm s.val] using cross u s
    · simp [v',F']
  obtain ⟨H,moves⟩ := ambient_of_increment_bounds F' v' step control a b
  exact ⟨H,fun z hz => moves (Sum.inr ⟨z,hz⟩),fun s => moves (Sum.inl s)⟩

/-- Round a marked polygon by an ambient endpoint with compact support in a
prescribed neighborhood. The entire ordered polygon is sent to the chosen
smooth convolution. The straight parameter homotopy retains its uniform
local projected secant bounds, so it can also be sampled by finite polygons. -/
theorem compactly_supported_rounding (P : PLKnot) (simple : P.IsSimple) {W : Set R3}
    (ow : IsOpen W) (pw : P.image ⊆ W) :
    ∃ K : Set R3, IsCompact K ∧ K ⊆ W ∧ ∃ d > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < d →
      ∃ (J : Knot) (H : TopAmbientIsotopy), J.curve = roundedCurve (parameter P) φ ∧
        EqOn (H.H 1) id Kᶜ ∧ (∀ s, H.H 1 (parameter P s) = J.curve s) ∧
        range J.curve ⊆ interior K ∧ P.HasSmoothRepresentative J ∧
        Continuous (uncurry (roundingPath (parameter P) φ)) ∧
        (∀ t, Periodic (roundingPath (parameter P) φ t) period ∧
          InjOn (roundingPath (parameter P) φ t) (Ico 0 period)) ∧
        (∀ t s, roundingPath (parameter P) φ t s ∈ interior K) ∧
        ∃ a > 0, ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (m : ℝ), 0 < m ∧
          ∀ t, ProjectedSecants (roundingPath (parameter P) φ t) L m (ball s a) := by
  let f := parameter P
  have hf := regularParameter_of_simple P simple
  have cp := isCompact_polygon_image P
  obtain ⟨K,ck,inside,kw⟩ := exists_compact_between cp ow pw
  obtain ⟨ε,he,guard⟩ := cp.exists_cthickening_subset_open isOpen_interior inside
  obtain ⟨d,hd,round⟩ := ambient_controlled_rounding P simple
  obtain ⟨b,hb,close⟩ := uniformly_close_rounding hf.cont hf.per (show 0 < ε/3 by linarith)
  refine ⟨K,ck,kw,min d b,lt_min hd hb,fun φ hφ => ?_⟩
  obtain ⟨J,hJ,rep,cf,slices,a,ha,slopes⟩ := round φ (hφ.trans_le (min_le_left ..))
  let F := roundingPath f φ
  let v (s : ℝ) := J.curve s-f s
  have lim (s : ℝ) : ‖v s‖ ≤ ε/3 := by
    simpa only [v,f,hJ,dist_eq_norm] using close φ (hφ.trans_le (min_le_right ..)) s
  have small (t : unitInterval) (s : ℝ) : dist (F t s) (f s) ≤ ε/3 := by
    rw [dist_eq_norm,show F t s-f s = (t:ℝ) • v s by
      dsimp [F,v,roundingPath,f]; rw [hJ]; module,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (lim s)
  have marked (s : ℝ) : f s ∈ P.image := range_polygon_parameter P ▸ mem_range_self s
  have holds (s : ℝ) : J.curve s ∈ interior K := guard
    (mem_cthickening_of_dist_le _ (f s) _ _ (marked s) (by rw [dist_eq_norm]; linarith [lim s]))
  have lip : LocallyLipschitz v := by
    intro s
    obtain ⟨A,U,nu,au⟩ := (J.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).locallyLipschitz s
    obtain ⟨B,V,nv,bv⟩ := locallyLipschitz_regular hf s
    exact ⟨A+B,U ∩ V,inter_mem nu nv,(au.mono inter_subset_left).sub (bv.mono inter_subset_right)⟩
  have per : Periodic v period := fun s => by simp only [v,f,J.periodic s,hf.per s]
  obtain ⟨H,off,moves⟩ := ambient_of_relative_increments F v Kᶜ
    (fun t u s => by dsimp [F,v,roundingPath,f]; rw [hJ]; module)
    (fun t => chord_control (cf.uncurry_left t) (slices t).1 (slices t).2 per lip (fun s => by
      obtain ⟨L,m,hm,h⟩ := slopes s
      exact ⟨L,a,m,ha,hm,h t⟩)) (fun t s z hz => by
        have outside : ε < dist z (f s) := lt_of_not_ge (fun h =>
          hz (interior_subset (guard (mem_cthickening_of_dist_le z (f s) _ _ (marked s) h))))
        linarith [dist_triangle z (F t s) (f s),dist_comm (F t s) z,small t s,lim s]) 0 1
  exact ⟨J,H,hJ,off,fun s => by simpa [F,f,hJ] using moves s,
    range_subset_iff.mpr holds,rep,cf,slices,fun t s => guard
      (mem_cthickening_of_dist_le _ (f s) _ _ (marked s) ((small t s).trans (by linarith))),a,ha,slopes⟩
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
