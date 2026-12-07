import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ProjectedFamilies
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Presentations

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter Metric LeanEval.KnotTheory
open Lib.OrientedPolygonMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (simple_loop loop_range loop_periodic)
open scoped Topology
noncomputable section

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- On a compact family of embedded oriented loops with ordered local projections,
all sufficiently fine inscribed polygons are embedded, with a common mesh bound. -/
theorem simple_samples {f : A → ℝ → R3} (hc : Continuous (uncurry f))
    (per : ∀ a, Periodic (f a) 1) (inj : ∀ a, InjOn (f a) (Ico 0 1))
    (order : LocallyOrdered f) : ∃ d > 0, ∀ (n : ℕ) (hn : 3 ≤ n), 1/(n:ℝ) < d →
      ∀ a, (sample (f a) n hn).IsSimple := by
  obtain ⟨r,hr,charts⟩ := uniform_order order
  obtain ⟨η,hη,gap⟩ := gap_unit hc per inj hr
  obtain ⟨δ,hδ,close⟩ := interpolation_close hc (show 0 < η/3 by positivity)
  refine ⟨min r δ,lt_min hr hδ,fun n hn hd a => (simple_loop _).2 ?_⟩
  have np : 0 < n := by omega
  have mesh := (lt_min_iff.mp hd).1
  have near := close n np (lt_min_iff.mp hd).2 a
  rw [sample_interpolates (per a) hn]
  have local_ne {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (lt : u < v) (diff : v-u ≤ r) :
      interpolate (f a) n u ≠ interpolate (f a) n v := by
    obtain ⟨L,hL⟩ := charts a u hu
    have du : dist u u ≤ r := by simpa using hr.le
    have dv : dist v u ≤ r := by simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lt.le)] using diff
    have h := interpolate_strict hL np lt (times_in_ball np mesh du) (times_in_ball np mesh dv)
    rw [←project_interpolate,←project_interpolate] at h
    exact fun e => h.ne (congrArg L e)
  have ordered {u v : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) (lt : u < v) :
      interpolate (f a) n u ≠ interpolate (f a) n v := by
    have uc := Ico_subset_Icc_self hu
    have vc := Ico_subset_Icc_self hv
    by_cases short : v-u ≤ r
    · exact local_ne uc lt short
    by_cases wrap : u+1-v ≤ r
    · have h := local_ne vc (show v < u+1 by linarith [hv.2,hu.1]) wrap
      have p : Periodic (interpolate (f a) n) 1 :=
        sample_interpolates (per a) hn ▸ loop_periodic (sample (f a) n hn)
      rw [p u] at h
      exact h.symm
    · have sep := gap a u v uc vc ⟨by linarith,by linarith⟩
      intro eq
      have ds := dist_triangle (f a u) (interpolate (f a) n u) (f a v)
      have eu := near u uc
      have ev := near v vc
      rw [dist_comm] at eu
      rw [←eq] at ev
      linarith
  intro u hu v hv e
  exact le_antisymm (le_of_not_gt (fun h => ordered hv hu h e.symm))
    (le_of_not_gt (fun h => ordered hu hv h e))

/-- Disjoint components stay disjoint when sampled independently at any meshes
finer than a single bound that works throughout a compact family. -/
theorem disjoint_samples {f g : A → ℝ → R3} (fc : Continuous (uncurry f)) (gc : Continuous (uncurry g))
    (pf : ∀ a, Periodic (f a) 1) (pg : ∀ a, Periodic (g a) 1)
    (dis : ∀ a, Disjoint (range (f a)) (range (g a))) :
    ∃ d > 0, ∀ (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (hm : 3 ≤ m), 1/(n:ℝ) < d → 1/(m:ℝ) < d → ∀ a,
      Disjoint (sample (f a) n hn).image (sample (g a) m hm).image := by
  obtain ⟨η,hη,gap⟩ := apart_unit fc gc dis
  obtain ⟨δ,hδ,first⟩ := interpolation_close fc (show 0 < η/3 by positivity)
  obtain ⟨ε,hε,second⟩ := interpolation_close gc (show 0 < η/3 by positivity)
  refine ⟨min δ ε,lt_min hδ hε,fun n hn m hm sn sm a => ?_⟩
  let P := sample (f a) n hn
  let Q := sample (g a) m hm
  change Disjoint P.image Q.image
  rw [←loop_range,←loop_range,←(loop_periodic P).image_Icc zero_lt_one 0,
    ←(loop_periodic Q).image_Icc zero_lt_one 0]
  simp only [zero_add,Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
  have sep := gap a s t hs ht
  have es := first n (by omega) (lt_min_iff.mp sn).1 a s hs
  have et := second m (by omega) (lt_min_iff.mp sm).2 a t ht
  change loop (sample (g a) m hm) t = loop (sample (f a) n hn) s at eq
  rw [sample_interpolates (pg a) hm,sample_interpolates (pf a) hn] at eq
  have ds := dist_triangle (f a s) (interpolate (f a) n s) (g a t)
  rw [dist_comm] at es
  rw [eq] at et
  linarith

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
