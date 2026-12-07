import Submission.Obl.Piccirillo__traceOfKirbyReductions.ImmersedCurves
import Submission.Obl.Piccirillo__traceOfKirbyReductions.SheetMovie

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Function Set Metric Filter LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep (RegularParameter)
open scoped Topology unitInterval ContDiff

noncomputable section

theorem mollification_close {f : ℝ → R3} (c : Continuous f) (p : Periodic f period)
    {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      ∀ s, dist (mollify φ f s) (f s) ≤ η := by
  obtain ⟨r,hr,close⟩ := mollifier_closeness_radius (q := fun _ : Unit => f) (c.comp continuous_snd) hη
  refine ⟨r,hr,fun φ small s => ?_⟩
  have per : Periodic (fun x => (mollify φ f x,f x)) period := fun x => Prod.ext (mollify_periodic φ p x) (p x)
  obtain ⟨x,hx,eq⟩ := per.exists_mem_Ico₀ (mul_pos two_pos Real.pi_pos) s
  exact (congrArg (fun z : R3 × R3 => dist z.1 z.2) eq).trans_le (close φ small () x (Ico_subset_Icc_self hx))

private theorem disjoint_blends {f g : ℝ → R3} (rf : RegularParameter f) (rg : RegularParameter g)
    (dis : Disjoint (range f) (range g)) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r → ∀ c d : I,
      Disjoint (range (blend c f (mollify φ f))) (range (blend d g (mollify φ g))) := by
  obtain ⟨η,hη,sep⟩ := separation_of_families (f := fun _ : Unit => f) (g := fun _ => g)
    (rf.cont.comp continuous_snd) (rg.cont.comp continuous_snd) (fun _ => dis)
  obtain ⟨r,hr,A⟩ := mollification_close rf.cont rf.per (show 0 < η/3 by positivity)
  obtain ⟨a,ha,B⟩ := mollification_close rg.cont rg.per (show 0 < η/3 by positivity)
  refine ⟨min r a,lt_min hr ha,fun φ small c d => disjoint_left.mpr ?_⟩
  rintro _ ⟨s,rfl⟩ ⟨u,e⟩
  obtain ⟨x,hx,ex⟩ := rf.per.exists_mem_Ico₀ (mul_pos two_pos Real.pi_pos) s
  obtain ⟨y,hy,ey⟩ := rg.per.exists_mem_Ico₀ (mul_pos two_pos Real.pi_pos) u
  have hdist : η ≤ dist (f s) (g u) := by
    rw [ex,ey]; exact sep () x y (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy)
  have ell := (blend_close c f (mollify φ f) s).trans (A φ (small.trans (min_le_left ..)) s)
  have err := (blend_close d g (mollify φ g) u).trans (B φ (small.trans (min_le_right ..)) u)
  have tr := dist_triangle (f s) (blend c f (mollify φ f) s) (g u)
  rw [← e,dist_comm (f s) (blend d g (mollify φ g) u)] at tr
  rw [← e] at ell
  linarith

private theorem blend_knots {f g : ℝ → R3} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (pf : Periodic f period) (pg : Periodic g period)
    (regular : ∀ t : I, InjOn (blend t f g) (Ico 0 period) ∧
      (Differentiable ℝ (blend t f g) → ∀ s, deriv (blend t f g) s ≠ 0)) :
    ∃ J : I → Knot, (∀ t, (J t).curve = blend t f g) ∧
      Continuous (fun z : I × ℝ => (J z.1).curve z.2) ∧
      Continuous (fun z : I × ℝ => deriv (J z.1).curve z.2) := by
  let e := g-f
  have se : ContDiff ℝ ∞ e := sg.sub sf
  have smooth (t : I) : ContDiff ℝ ∞ (blend t f g) := sf.add ((contDiff_const (c := (t:ℝ))).smul se)
  let J (t : I) : Knot := ⟨_,smooth t,blend_periodic pf pg t,(regular t).1,
    (regular t).2 ((smooth t).differentiable (by simp))⟩
  refine ⟨J,fun _ => rfl,(sf.continuous.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul (se.continuous.comp continuous_snd)),?_⟩
  have derivative (t : I) (s) : deriv (blend t f g) s = deriv f s + (t:ℝ) • deriv e s := by
    apply HasDerivAt.deriv
    exact ((sf.differentiable (by simp) s).hasDerivAt).add
      (((se.differentiable (by simp) s).hasDerivAt).const_smul (t:ℝ))
  change Continuous (fun z : I × ℝ => deriv (blend z.1 f g) z.2)
  simp only [derivative]
  exact ((contDiff_infty_iff_deriv.mp sf).2.continuous.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul ((contDiff_infty_iff_deriv.mp se).2.continuous.comp continuous_snd))

/-- Restore the exact smooth cuff images after a common convolution. The
possibly polygonal dotted curve stays at its original convolution. -/
theorem restore_smooth_cuffs {n : ℕ} {red : ℝ → R3} (rr : RegularParameter red) (J : Fin n → Knot)
    (clear : ∀ i, Disjoint (range red) (range (J i).curve))
    (apart : Pairwise fun i j => Disjoint (range (J i).curve) (range (J j).curve)) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      CarriesIn univ (fun i => range (mollify φ (Fin.cons (α := fun _ => ℝ → R3) red (fun i => (J i).curve) i)))
        (Fin.cons (range (mollify φ red)) (fun i => range (J i).curve)) := by
  classical
  let f : Fin (n+1) → ℝ → R3 := Fin.cons red fun i => (J i).curve
  have rf : ∀ i, RegularParameter (f i) := Fin.cases rr (fun i => regular_parameter_of_knot (J i))
  have dis : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    have im (i : Fin (n+1)) : range (f i) = Fin.cons (α := fun _ => Set R3)
        (range red) (fun j => range (J j).curve) i := Fin.cases rfl (fun _ => rfl) i
    intro i j ne; simpa only [im] using disjoint_cons clear apart ne
  choose rad hr act using fun i => regular_mollifier_radius (q := fun _ : Unit => f i)
    ((rf i).cont.comp continuous_snd) (fun _ => (rf i).per) (fun _ => (rf i).inj) (projected_const (rf i))
  obtain ⟨r,hr',le⟩ := common_positive_radius rad hr
  let pair := {a : Fin (n+1) × Fin (n+1) // a.1 ≠ a.2}
  choose safe hs separate using fun a : pair => disjoint_blends (rf a.val.1) (rf a.val.2) (dis a.2)
  obtain ⟨b,hb,bl⟩ := common_positive_radius safe hs
  refine ⟨min r b,lt_min hr' hb,fun φ small => ?_⟩
  have reg (i) (c : I) := act i φ ((small.trans (min_le_left ..)).trans (le i)) () c
  have b1 (p : ℝ → R3) : blend 1 p (mollify φ p) = mollify φ p := by funext s; simp [blend]
  have b0 (p : ℝ → R3) : blend 0 p (mollify φ p) = p := by funext s; simp [blend]
  have redreg := reg 0 1
  dsimp only at redreg
  rw [b1] at redreg
  have sred := mollify_smooth φ rr.cont
  let R : Knot := ⟨mollify φ red,sred,mollify_periodic φ rr.per,redreg.1,
    redreg.2 (sred.differentiable (by simp))⟩
  choose C curve cc cd using fun i : Fin n => blend_knots (J i).smooth (mollify_smooth φ (J i).smooth.continuous)
    (J i).periodic (mollify_periodic φ (J i).periodic) (reg i.succ)
  let A (t : I) : Fin (n+1) → Knot := Fin.cons R (fun i => C i t)
  let w (t : I) : Fin (n+1) → I := Fin.cons 1 (fun _ => t)
  have raw (t : I) (i : Fin (n+1)) : (A t i).curve = blend (w t i) (f i) (mollify φ (f i)) :=
    Fin.cases (b1 red).symm (fun j => curve j t) i
  have apart' (t : I) : Pairwise fun i j => Disjoint (range (A t i).curve) (range (A t j).curve) := by
    intro i j ne
    rw [raw,raw]; let a : pair := ⟨(i,j),ne⟩
    exact separate a φ ((small.trans (min_le_right ..)).trans (bl a)) _ _
  have m := CarriesIn.of_compact_move (compact_link_move_of_family A isOpen_univ (fun _ _ => subset_univ _)
    apart' (Fin.cases (sred.continuous.comp continuous_snd) cc)
    (Fin.cases ((contDiff_infty_iff_deriv.mp sred).2.continuous.comp continuous_snd) cd) 1 0)
  have start : (range ∘ fun i => (A 1 i).curve) = fun i => range (mollify φ (f i)) := by
    funext i; rw [comp_apply,raw,show w 1 i = 1 from Fin.cases rfl (fun _ => rfl) i, b1]
  have last : (range ∘ fun i => (A 0 i).curve) = Fin.cons (range (mollify φ red)) (fun i => range (J i).curve) := by
    funext i
    exact Fin.cases rfl (fun j => congrArg range ((curve j 0).trans (b0 _))) i
  exact start ▸ last ▸ m

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
