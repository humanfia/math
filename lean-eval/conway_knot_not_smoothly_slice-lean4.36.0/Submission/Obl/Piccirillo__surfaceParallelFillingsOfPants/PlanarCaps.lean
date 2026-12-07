import Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants.CapTransport

namespace Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants

open Set LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__existsCollaredSliceDisk

noncomputable section

/-- A continuous, nonvanishing field with a planar parameter and a cuff parameter. -/
structure FieldOn (F : Plane × Plane → R3) (D : Set Plane) : Prop where
  cont : ContinuousOn F (D ×ˢ circle1)
  ne_zero : ∀ z ∈ D ×ˢ circle1, F z ≠ 0

/-- Glue a supplied filling into one circular hole. -/
theorem plug_hole {F : Plane × Plane → R3} {D : Set Plane} (c : Plane)
    (h : FieldOn F (D ∩ {x | 1 ≤ radius (x-c)}))
    (hc : HasCap (fun u v => F (c+u,v))) :
    ∃ G : Plane × Plane → R3, FieldOn G D ∧
      ∀ x, 1 ≤ radius (x-c) → ∀ v ∈ circle1, G (x,v) = F (x,v) := by
  obtain ⟨K,cK,nK,k⟩ := hc
  let r (z : Plane × Plane) := radius (z.1-c)
  let translate (z : Plane × Plane) := (z.1-c,z.2)
  let G (z : Plane × Plane) := if r z ≤ 1 then K (translate z) else F z
  have hm : MapsTo translate ((D ×ˢ circle1) ∩ {z | r z ≤ 1}) (disk2 ×ˢ circle1) :=
    fun _ hz => ⟨mem_disk.mpr hz.2,hz.1.2⟩
  have seam (z : Plane × Plane) (hv : z.2 ∈ circle1) (he : r z = 1) :
      K (translate z) = F z := by
    simpa [translate] using k _ (mem_circle.mpr he) _ hv
  refine ⟨G, ⟨?_,?_⟩,?_⟩
  · apply continuousOn_join (radius_cont.comp (continuous_fst.sub continuous_const))
    · exact cK.comp (show Continuous translate by dsimp [translate]; fun_prop).continuousOn hm
    · exact h.cont.mono fun z hz => ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩
    · exact fun z hz he => seam z hz.2 he
  · intro z hz
    dsimp only [G]
    split_ifs with hz'
    · exact nK (translate z) (hm ⟨hz,hz'⟩)
    · exact h.ne_zero _ ⟨⟨hz.1,le_of_not_ge hz'⟩,hz.2⟩
  · intro x hx v hv
    dsimp only [G]
    split_ifs with hle
    · exact seam _ hv (hle.antisymm hx)
    · rfl

def center : Bool → Plane
  | false => (-2,0)
  | true => (2,0)

def label : Bool → Fin 3 | false => 0 | true => 1

theorem radius_center (b : Bool) : radius (center b) = 2 := by
  cases b <;> norm_num [center,radius]

theorem radius_centers (b : Bool) : radius (center b - center (!b)) = 4 := by
  cases b <;> norm_num [center,radius]

/-- Cuffs and parallels parametrized in the plane. The offset is the actual
coordinate distance, positive toward the interior of the pants. -/
def rim (i : Fin 3) (d : ℝ) (u : Plane) : Plane :=
  ![center false + (1+d) • u,center true + (1+d) • u,(4-d) • u] i

theorem rim_inner (b : Bool) (d : ℝ) (u : Plane) :
    rim (label b) d u = center b + (1+d) • u := by cases b <;> rfl

theorem rim_outer (d : ℝ) (u : Plane) : rim 2 d u = (4-d) • u := rfl

theorem tube_at (P : Chart) (i : Fin 3) (u : Plane) (s : ℝ) :
    P.tube i (u,(s,0)) = P.coord (rim i (s/16) u,0) := by
  fin_cases i <;> simp [Chart.tube,collarPoint,rim,center]

/-- Euclidean triangle inequality with an arbitrary intermediate point. -/
theorem radius_via (x y z : Plane) :
    radius (x-z) ≤ radius (x-y) + radius (y-z) := by
  convert radius_triangle (x-y) (y-z) using 1
  abel_nf

theorem radius_diff_comm (x y : Plane) : radius (x-y) = radius (y-x) := by
  simp only [Piccirillo__linearizeBidiskDifference.radius_norm, map_sub,norm_sub_rev]

def ground : Set Plane := {p | radius p ≤ 4 ∧ ∀ b, 1 ≤ radius (p-center b)}

theorem ground_block {p : Plane} (h : p ∈ ground) : (p,0) ∈ block :=
  ⟨h.1.trans (by norm_num),(by norm_num : (1:ℝ)/2 ≤ 1).trans (h.2 false),
    (by norm_num : (1:ℝ)/2 ≤ 1).trans (h.2 true),by norm_num⟩

theorem inner_dist (b : Bool) (r : ℝ) (u : Plane) (hu : u ∈ circle1) :
    radius (center b + r • u - center b) = |r| := by
  rw [add_sub_cancel_left,radius_smul,mem_circle.mp hu,mul_one]

theorem inner_bounds (b : Bool) (r : ℝ) {u : Plane} (hu : u ∈ circle1) :
    radius (center b + r • u) ≤ 2+|r| ∧
    4-|r| ≤ radius (center b + r • u - center (!b)) := by
  constructor
  · simpa [radius_center,radius_smul,mem_circle.mp hu] using radius_triangle (center b) (r • u)
  · have ht := radius_via (center b) (center b + r • u) (center (!b))
    rw [radius_centers,radius_diff_comm (center b),inner_dist _ _ _ hu] at ht
    linarith

theorem outer_dist (b : Bool) (r : ℝ) {u : Plane} (hu : u ∈ circle1) :
    |r|-2 ≤ radius (r • u - center b) := by
  have h := radius_via (r • u) (center b) 0
  simp only [sub_zero,radius_center,radius_smul,mem_circle.mp hu,mul_one] at h
  linarith

theorem inner_ground (b : Bool) (d : ℝ) (hd : d ∈ Icc (0:ℝ) (1/32)) {u : Plane}
    (hu : u ∈ circle1) : rim (label b) d u ∈ ground := by
  rw [rim_inner]
  have h := inner_bounds b (1+d) hu
  have hd' : 0 ≤ 1+d := by linarith [hd.1]
  rw [abs_of_nonneg hd'] at h
  refine ⟨by linarith [h.1,hd.2],?_⟩
  intro a
  by_cases hab : a = b
  · rw [hab,inner_dist _ _ _ hu,abs_of_nonneg hd']; linarith [hd.1]
  · have ha : a = !b := by cases a <;> cases b <;> simp_all
    rw [ha]
    linarith [h.2,hd.2]

theorem outer_ground (d : ℝ) (hd : d ∈ Icc (0:ℝ) (1/32)) {u : Plane}
    (hu : u ∈ circle1) : rim 2 d u ∈ ground := by
  rw [rim_outer]
  have h : 0 ≤ 4-d := by linarith [hd.2]
  refine ⟨?_,fun b => ?_⟩
  · rw [radius_smul,abs_of_nonneg h,mem_circle.mp hu,mul_one]; linarith [hd.1]
  · have hd' := outer_dist b (4-d) hu
    rw [abs_of_nonneg h] at hd'
    linarith [hd.2]

theorem rim_ground (i : Fin 3) (d : ℝ) (hd : d ∈ Icc (0:ℝ) (1/32)) {u : Plane}
    (hu : u ∈ circle1) : rim i d u ∈ ground := by
  fin_cases i
  · exact inner_ground false d hd hu
  · exact inner_ground true d hd hu
  · exact outer_ground d hd hu

def core (P : Chart) (i : Fin 3) (u : Plane) : R3 := P.coord (rim i 0 u,0)
def field (P : Chart) (i : Fin 3) (z : Plane × Plane) : R3 :=
  P.coord (z.1,0) - core P i z.2

theorem core_mem (P : Chart) (i : Fin 3) : MapsTo (core P i) circle1 (range (P.knot i).curve) := by
  intro u hu
  rw [← P.cuff]
  refine ⟨u,hu,?_⟩
  simpa [Chart.tube,core,collarPoint] using tube_at P i u 0

theorem core_cont (P : Chart) (i : Fin 3) : ContinuousOn (core P i) circle1 := by
  apply P.coord.continuousOn.comp
  · fin_cases i <;> simp [rim] <;> fun_prop
  · exact fun u hu => P.definedOn (ground_block (rim_ground i 0 (by constructor <;> norm_num) hu))

theorem continuous_field (P : Chart) (i : Fin 3) {D : Set Plane} (hd : D ⊆ ground)
    (miss : ∀ x ∈ D, ∀ v ∈ circle1, x ≠ rim i 0 v) : FieldOn (field P i) D := by
  constructor
  · exact (P.coord.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun z (hz : z ∈ D ×ˢ circle1) => P.definedOn (ground_block (hd hz.1)))).sub
      ((core_cont P i).comp continuous_snd.continuousOn (fun z hz => hz.2))
  · intro z hz h
    have eq := P.coord.injOn (P.definedOn (ground_block (hd hz.1)))
      (P.definedOn (ground_block (rim_ground i 0 (by constructor <;> norm_num) hz.2))) (sub_eq_zero.mp h)
    exact miss z.1 hz.1 z.2 hz.2 (congrArg Prod.fst eq)

end
end Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants
