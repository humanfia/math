-- Adapted from o050/x0157 at b5d89f2, ControlApproximation.lean.
import Submission.Obl.Disk__smoothFramedLoopRepresentative.Approximation
import Submission.Obl.Surgery__stationaryMeridianMoment.BallTransport

/-! A continuous cube of point pushes can be smoothed in the finite list of
transport centers, simultaneously relative to the common start and finish.
A zero last center on a marked face stays exactly zero. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.BallMotion
open Set Metric Filter Topology
open scoped ContDiff unitInterval

noncomputable section

abbrev Cube := I × I × I
abbrev Parameters := ℝ × ℝ × ℝ
def coords (p : Cube) : Parameters := (p.1,p.2.1,p.2.2)

theorem continuous_coords : Continuous coords := by unfold coords; fun_prop

theorem injective_coords : Function.Injective coords := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun z : Parameters ↦ z.2.1) h
  have hc := congrArg (fun z : Parameters ↦ z.2.2) h
  exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hc))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth on the ambient parameters, exact wherever the continuous function
already agrees with the chosen smooth reference. -/
theorem approximate_on_cube {f : Cube → E} (hf : Continuous f)
    {l : Parameters → E} (hl : ContDiff ℝ ∞ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Parameters → E, ContDiff ℝ ∞ g ∧ (∀ p, ‖g (coords p) - f p‖ < ε) ∧
      ∀ p, f p = l (coords p) → g (coords p) = f p := by
  let a (p : Cube) := f p - l (coords p)
  obtain ⟨T,w,hw,-,hz,hW⟩ :=
    Submission.Obl.Disk__smoothFramedLoopRepresentative.finiteApproximation
      coords continuous_coords injective_coords a (hf.sub (hl.continuous.comp continuous_coords))
      (ball_mem_nhds (0 : E) hε) (convex_ball 0 ε)
      (fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ trivial)
  let g (z : Parameters) := l z + ∑ i : T, w i z • a i
  refine ⟨g,hl.add (ContDiff.sum fun i _ ↦ (hw i).smul contDiff_const),?_,?_⟩
  · intro p
    have h := mem_ball_zero_iff.mp (hW p)
    convert h using 2
    dsimp [g,a]
    abel
  · intro p hp
    change l (coords p) + _ = _
    rw [hz p (sub_eq_zero.mpr hp), add_zero, ← hp]

/-- A smooth family of permutations with two auxiliary choices and a time.
Only their restrictions to the parameter cube are used for the relative laws. -/
structure CubeMotion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  perm : Parameters → Equiv.Perm E
  smooth : ContDiff ℝ ∞ (fun z : Parameters × E ↦ perm z.1 z.2)
  smooth_inv : ContDiff ℝ ∞ (fun z : Parameters × E ↦ (perm z.1).symm z.2)

theorem Lift.smooth_cube {P : Type*} [TopologicalSpace P] {r d : ℝ} {c : P × I → E}
    (F : Lift c r) (hc : Continuous c) (u : Cube → P × I) (hu : Continuous u)
    (pEnd : P × I) (hd : 0 < d) (base : ∀ p, c (p,0) = 0) (returns : c pEnd = 0)
    (start : ∀ m b s, c ((u (m,b,0)).1, (u (m,b,0)).2*s) = 0)
    (finish : ∀ m b s, c ((u (m,b,1)).1, (u (m,b,1)).2*s) = c (pEnd.1,pEnd.2*s)) :
    ∃ J : CubeMotion E,
      (∀ m b, J.perm (coords (m,b,0)) = Equiv.refl E) ∧
      (∀ m b, J.perm (coords (m,b,1)) = F.move pEnd) ∧
      (∀ p x, (∀ s, 2*r+d ≤ ‖x - c ((u p).1,(u p).2*s)‖) → J.perm (coords p) x = x) ∧
      (∀ p x, c (u p) = 0 → ‖x‖ ≤ r → J.perm (coords p) x = x) ∧
      (∀ p, ∃ a, ∀ x, ‖x‖ ≤ r → J.perm (coords p) x = a + x) := by
  obtain ⟨S,a,N,hF,h₀,hN,hstep⟩ := F.subdivision
  let f (i : ℕ) (p : Cube) := c ((u p).1,(u p).2 * a i)
  let last (i : ℕ) := c (pEnd.1,pEnd.2 * a i)
  let l (i : ℕ) (z : Parameters) := z.2.2 • last i
  have hf (i : ℕ) : Continuous (f i) := hc.comp (hu.fst.prodMk (hu.snd.mul continuous_const))
  have hl (i : ℕ) : ContDiff ℝ ∞ (l i) := (contDiff_snd.comp contDiff_snd).smul contDiff_const
  let ε := min d (S.size/4)
  have hε : 0 < ε := lt_min hd (div_pos S.size_pos (by norm_num))
  choose g hg near keep using fun i ↦ approximate_on_cube (hf i) (hl i) hε
  let J : CubeMotion E := {
    perm p := S.transport (fun i ↦ g i p) N
    smooth := S.contDiff_apply _ (fun i ↦ (hg i).comp contDiff_fst) _ contDiff_snd
    smooth_inv := S.contDiff_symm_apply _ (fun i ↦ (hg i).comp contDiff_fst) _ contDiff_snd }
  have steps (p : Cube) (i : ℕ) : ‖g (i+1) (coords p) - g i (coords p)‖ ≤ S.size := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (g (i+1) (coords p)) (f (i+1) p) (g i (coords p))
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (f (i+1) p) (f i p) (g i (coords p))
    rw [norm_sub_rev (f i p) (g i (coords p))] at h₂
    have h₃ : ‖f (i+1) p - f i p‖ ≤ S.size/2 := hstep _ _
    linarith [near (i+1) p, near i p, min_le_right d (S.size/4)]
  have origin (p : Cube) : g 0 (coords p) = 0 := by
    have h : f 0 p = 0 := by simp [f,h₀,base]
    exact (keep 0 p (by simpa [l,last,h₀,base] using h)).trans h
  have translation (p : Cube) (x : E) (hx : ‖x‖ ≤ r) :
      J.perm (coords p) x = g N (coords p) + x := by
    simpa only [origin p,zero_add] using S.translate_ball (fun i ↦ g i (coords p)) (steps p) N x hx
  refine ⟨J,?_,?_,?_,?_,fun p ↦ ⟨_,translation p⟩⟩
  · intro m b
    have h (i : ℕ) : g i (coords (m,b,0)) = 0 := by
      have hf₀ : f i (m,b,0) = 0 := start .. 
      exact (keep i _ (by simpa [l,coords] using hf₀)).trans hf₀
    exact (congrArg (fun nodes ↦ S.transport nodes N) (funext h)).trans (S.transport_const ..)
  · intro m b
    have h (i : ℕ) : g i (coords (m,b,1)) = last i := by
      have hf₁ : f i (m,b,1) = last i := finish ..
      exact (keep i _ (by simpa [l,coords] using hf₁)).trans hf₁
    exact (congrArg (fun nodes ↦ S.transport nodes N) (funext h)).trans (hF pEnd).symm
  · intro p x hx
    apply S.fixed_outside
    intro i
    have h : 2*r+d ≤ ‖x-f i p‖ := hx (a i)
    have ht := norm_sub_le_norm_sub_add_norm_sub x (g i (coords p)) (f i p)
    linarith [near i p, min_le_left d (S.size/4)]
  · intro p x hp hx
    have hN' : g N (coords p) = 0 := by
      have h : f N p = 0 := by simpa [f,hN] using hp
      exact (keep N p (by simpa [l,last,hN,returns] using h)).trans h
    simpa only [hN',zero_add] using translation p x hx

end
end Submission.Obl.Surgery__stationaryMeridianMoment.BallMotion
