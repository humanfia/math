import Mathlib
import ChallengeDeps
import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants.PlanarCaps
set_option linter.unusedVariables false


namespace Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants

open Set LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__existsCollaredSliceDisk

noncomputable section

abbrev PairwiseZero (P : Chart) :=
  ∀ i j : Fin 3, i < j → ZeroLinking (range (P.knot i).curve) (range (P.knot j).curve)

theorem HasCap.congr {f g : Plane → Plane → R3} (h : HasCap f)
    (e : ∀ u ∈ circle1, ∀ v ∈ circle1, f u v = g u v) : HasCap g := by
  obtain ⟨F,cF,nF,hF⟩ := h
  exact ⟨F,cF,nF,fun u hu v hv => (hF u hu v hv).trans (e u hu v hv)⟩

theorem cap_of_pair (P : Chart) (h : PairwiseZero P) {i j : Fin 3} (hne : j ≠ i) :
    HasCap (fun u v => field P i (rim j 0 u,v)) := by
  change FillsDifference (core P j) (core P i)
  rcases lt_or_gt_of_ne hne with hji | hij
  · exact h j i hji _ _ (core_cont P j) (core_cont P i) (core_mem P j) (core_mem P i)
  · exact reverse_filling (core_cont P j) (core_mem P j)
      (h i j hij _ _ (core_cont P i) (core_cont P j) (core_mem P i) (core_mem P j))

theorem inner_cap (P : Chart) (h : PairwiseZero P) {i} (b : Bool) (hne : label b ≠ i) :
    HasCap (fun u v => field P i (center b + u,v)) := by
  simpa [rim_inner] using cap_of_pair P h hne

theorem outer_cap (P : Chart) (h : PairwiseZero P) {i} (hne : 2 ≠ i) :
    HasCap (fun u v => field P i ((4:ℝ) • u,v)) := by
  simpa [rim_outer] using cap_of_pair P h hne

def outsideHole (b : Bool) : Set Plane := {p | 1 ≤ radius (p - center b)}

/-- After trimming the outer cuff, the two inner fillings complete a disk. -/
theorem outer_parallel (P : Chart) (h : PairwiseZero P) :
    HasCap (fun u v => field P 2 (rim 2 (1/32) u,v)) := by
  let R : ℝ := 4-1/32
  let D := {p : Plane | radius p ≤ R}
  have hR : 0 ≤ R := by norm_num [R]
  let f := field P 2
  have good : FieldOn f ((D ∩ outsideHole false) ∩ outsideHole true) := by
    apply continuous_field
    · intro x hx
      refine ⟨hx.1.1.trans (by norm_num [R]),?_⟩
      intro b
      cases b
      · exact hx.1.2
      · exact hx.2
    · rintro x hx v hv rfl
      have hh := hx.1.1
      change radius (rim 2 0 v) ≤ 4-1/32 at hh
      norm_num [rim_outer,radius_smul,mem_circle.mp hv] at hh
  obtain ⟨G,cG,eG⟩ := plug_hole (center true) good (inner_cap P h true (by decide))
  have capL : HasCap (fun u v => G (center false + u,v)) := by
    apply (inner_cap P h false (i := 2) (by decide)).congr
    intro u hu v hv
    apply (eG _ _ v hv).symm
    have hb := (inner_bounds false 1 hu).2
    norm_num at hb
    linarith
  obtain ⟨K,cK,eK⟩ := plug_hole (center false) cG capL
  let scale (z : Plane × Plane) := (R • z.1, z.2)
  have sm : MapsTo scale (disk2 ×ˢ circle1) (D ×ˢ circle1) := by
    intro z hz
    refine ⟨?_,hz.2⟩
    change radius (R • z.1) ≤ R
    rw [radius_smul,abs_of_nonneg hR]
    exact mul_le_of_le_one_right hR (mem_disk.mp hz.1)
  refine ⟨fun z => K (scale z), cK.cont.comp
    (show Continuous scale by dsimp [scale]; fun_prop).continuousOn sm, fun _ hz => cK.ne_zero _ (sm hz),?_⟩
  intro u hu v hv
  have away (b : Bool) : 1 ≤ radius (R • u - center b) := by
    have hb := outer_dist b R hu
    rw [abs_of_nonneg hR] at hb
    exact (by norm_num [R] : 1 ≤ R-2).trans hb
  change K (R • u,v) = _
  rw [eK _ (away false) v hv,eG _ (away true) v hv]
  rfl

/-- Fill the other inner hole. A family of circles interpolates between
the remaining inner rim and the outer rim while staying outside the trimmed hole. -/
theorem inner_parallel (P : Chart) (h : PairwiseZero P) (b : Bool) :
    HasCap (fun u v => field P (label b) (rim (label b) (1/32) u,v)) := by
  let r : ℝ := 1+1/32
  have hr : 0 ≤ r := by norm_num [r]
  let D := {p : Plane | radius p ≤ 4 ∧ r ≤ radius (p-center b)}
  let f := field P (label b)
  have good : FieldOn f (D ∩ outsideHole (!b)) := by
    apply continuous_field
    · intro x hx
      refine ⟨hx.1.1,fun a => ?_⟩
      by_cases he : a = b
      · rw [he]
        exact (by norm_num [r] : 1 ≤ r).trans hx.1.2
      · have ha : a = !b := by cases a <;> cases b <;> simp_all
        rw [ha]
        exact hx.2
    · rintro x hx v hv rfl
      have hh := hx.1.2
      change r ≤ radius (rim (label b) 0 v - center b) at hh
      norm_num [rim_inner,mem_circle.mp hv,r] at hh
  have hother : label (!b) ≠ label b := by cases b <;> decide
  obtain ⟨G,cG,eG⟩ := plug_hole (center (!b)) good (inner_cap P h (!b) hother)
  have cap : HasCap (fun u v => G ((4:ℝ) • u,v)) := by
    apply (outer_cap P h (show 2 ≠ label b by cases b <;> decide)).congr
    intro u hu v hv
    apply (eG _ _ v hv).symm
    have hb := outer_dist (!b) 4 hu
    norm_num at hb
    linarith
  let k (t : ℝ) := (1-t)*4 + t*r
  let move (z : ℝ × Plane × Plane) := (z.1 • center b + k z.1 • z.2.1, z.2.2)
  have hm : MapsTo move Cylinder (D ×ˢ circle1) := by
    rintro ⟨t,u,v⟩ hz
    have ht : t ∈ Icc (0:ℝ) 1 := hz.1
    have hk : 0 ≤ k t := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by norm_num))
      (mul_nonneg ht.1 hr)
    have hu : u ∈ circle1 := hz.2.1
    refine ⟨⟨?_,?_⟩,hz.2.2⟩
    · change radius (t • center b + k t • u) ≤ 4
      apply (radius_triangle _ _).trans
      rw [radius_smul,radius_smul,abs_of_nonneg ht.1,abs_of_nonneg hk,radius_center,
        mem_circle.mp hu,mul_one]
      dsimp [k,r]
      linarith [ht.1]
    · change r ≤ radius (t • center b + k t • u - center b)
      have hx : k t • u = (t • center b + k t • u - center b) + (1-t) • center b := by module
      have hl := radius_triangle (t • center b + k t • u - center b) ((1-t) • center b)
      rw [← hx,radius_smul,radius_smul,abs_of_nonneg hk,abs_of_nonneg (sub_nonneg.mpr ht.2),
        mem_circle.mp hu,radius_center,mul_one] at hl
      dsimp [k,r] at hl ⊢
      linarith [ht.2]
  apply cap.deform (fun z => G (move z))
  · exact cG.cont.comp (show Continuous move by dsimp [move,k]; fun_prop).continuousOn hm
  · exact fun z hz => cG.ne_zero _ (hm hz)
  · intro u hu v hv
    simp [move,k]
  · intro u hu v hv
    simp only [move,k,sub_self,zero_mul,one_mul,zero_add,one_smul,rim_inner]
    apply eG _ _ v hv
    have hb := (inner_bounds b r hu).2
    rw [abs_of_nonneg hr] at hb
    exact (by norm_num [r] : 1 ≤ 4-r).trans hb

end
end Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants

open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__surfaceParallelFillingsOfPants

theorem Submission.Piccirillo.surfaceParallelFillingsOfPants : ∀ P : Submission.Lib.PantsBlock.Chart, (∀ i j : Fin 3, i < j → Submission.Lib.PantsBlock.ZeroLinking (Set.range (P.knot i).curve) (Set.range (P.knot j).curve)) → ∀ i : Fin 3, Submission.Lib.PantsBlock.FillsDifference (fun u => P.tube i (u, 0)) (fun v => P.tube i (v, (1 / 2, 0))) := by
  intro P h i
  have cap : HasCap (fun u v => field P i (rim i (1/32) u,v)) := by
    fin_cases i
    · exact inner_parallel P h false
    · exact inner_parallel P h true
    · exact outer_parallel P h
  have filling : FillsDifference (core P i) (fun v => P.coord (rim i (1/32) v,0)) :=
    reverse_filling (core_cont P i) (core_mem P i) cap
  change FillsDifference (fun u => P.coord (rim i 0 u,0))
    (fun v => P.coord (rim i (1/32) v,0)) at filling
  simpa only [show (0 : Plane) = (0,0) from rfl, tube_at, zero_div,
    show (1/2/16 : ℝ) = 1/32 by norm_num] using filling
