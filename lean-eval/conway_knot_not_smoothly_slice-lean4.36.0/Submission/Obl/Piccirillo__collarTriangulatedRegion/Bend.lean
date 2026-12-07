import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Coordinates := Plane × ℝ

/-- Shrinking a half-line and extending the adjoining interval is a one-dimensional
change of parameter after unfolding the two axes. -/
def bendCoord : Coordinates × ℝ ≃ₜ Plane × (ℝ × ℝ) where
  toFun p := (p.1.1, p.1.2 - p.2, min p.1.2 p.2)
  invFun p := ((p.1, p.2.2 + max p.2.1 0), p.2.2 + max (-p.2.1) 0)
  left_inv := by rintro ⟨⟨u,z⟩,t⟩; dsimp; congr <;> grind
  right_inv := by rintro ⟨u,s,q⟩; dsimp; congr <;> grind
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem bendCoord_charts : AffineCharts bendCoord := by
  have f := @Formulas.id (Coordinates × ℝ) _ _
  have g := @Formulas.id (Plane × (ℝ × ℝ)) _ _
  refine ⟨f.fst.fst.pair ((f.fst.snd.sub f.snd).pair (f.fst.snd.min f.snd)), ?_⟩
  have negs : Formulas (fun p : Plane × (ℝ × ℝ) => -p.2.1) := by
    simpa only [zero_sub, id_eq] using (Formulas.const 0).sub g.snd.fst
  exact (g.fst.pair (g.snd.snd.add (g.snd.fst.max (Formulas.const 0)))).pair
    (g.snd.snd.add (negs.max (Formulas.const 0)))

/-- A tent supported in a coordinate box. -/
def tent (r : ℝ) (u : Plane) (q : ℝ) : ℝ :=
  max 0 (r - max (max |u.1| |u.2|) |q|)

theorem tent_cont (r : ℝ) : Continuous (fun p : Coordinates => tent r p.1 p.2) := by
  unfold tent
  fun_prop

theorem tent_formulas (r : ℝ) : Formulas (fun p : Coordinates => tent r p.1 p.2) := by
  have f := @Formulas.id Coordinates _ _
  exact (Formulas.const 0).max ((Formulas.const r).sub
    ((f.fst.fst.abs.max f.fst.snd.abs).max f.snd.abs))

private theorem tent_bounds {r : ℝ} (hr : 0 ≤ r) (u : Plane) (q : ℝ) :
    0 ≤ tent r u q ∧ tent r u q ≤ r := by
  unfold tent
  constructor
  · exact le_max_left ..
  · exact max_le hr (sub_le_self _ ((abs_nonneg q).trans (le_max_right _ _)))

private def shrink (r b s : ℝ) := s - min b (max 0 (r-s))
private def unshrink (r b s : ℝ) := s + min b (max 0 ((r-s)/2))

private theorem shift_laws (r b : ℝ) (hb : 0 ≤ b) :
    Function.LeftInverse (unshrink r b) (shrink r b) ∧
    Function.RightInverse (unshrink r b) (shrink r b) := by
  constructor <;> intro s <;> unfold shrink unshrink <;> grind

/-- Use the crease coordinate q to restrict the support on both sheets. -/
def shift (r : ℝ) : Plane × (ℝ × ℝ) ≃ₜ Plane × (ℝ × ℝ) where
  toFun p := (p.1, shrink r (tent r p.1 p.2.2) p.2.1, p.2.2)
  invFun p := (p.1, unshrink r (tent r p.1 p.2.2) p.2.1, p.2.2)
  left_inv := by
    rintro ⟨u,s,q⟩
    simp only [Prod.mk.injEq, true_and, and_true]
    exact (shift_laws r _ (le_max_left ..)).1 s
  right_inv := by
    rintro ⟨u,s,q⟩
    simp only [Prod.mk.injEq, true_and, and_true]
    exact (shift_laws r _ (le_max_left ..)).2 s
  continuous_toFun := by dsimp [shrink,tent]; fun_prop
  continuous_invFun := by dsimp [unshrink,tent]; fun_prop

private theorem shift_charts (r : ℝ) : AffineCharts (shift r) := by
  have f := @Formulas.id (Plane × (ℝ × ℝ)) _ _
  have b := (tent_formulas r).comp (f.fst.pair f.snd.snd)
  have d := (Formulas.const r).sub f.snd.fst
  have d' : Formulas (fun p : Plane × (ℝ × ℝ) => (r - p.2.1)/2) := by
    simpa only [id_eq, smul_eq_mul, div_eq_inv_mul] using d.smul (2 : ℝ)⁻¹
  exact ⟨f.fst.pair ((f.snd.fst.sub (b.min ((Formulas.const 0).max d))).pair f.snd.snd),
    f.fst.pair ((f.snd.fst.add (b.min ((Formulas.const 0).max d'))).pair f.snd.snd)⟩

/-- The ambient coordinate change inserting one patch of the vertical strip. -/
def bend (r : ℝ) := (bendCoord.trans (shift r)).trans bendCoord.symm

theorem bend_charts (r : ℝ) : AffineCharts (bend r) :=
  (bendCoord_charts.trans (shift_charts r)).trans bendCoord_charts.symm

def patchBox (r : ℝ) : Set Coordinates :=
  {p | |p.1.1| < r ∧ |p.1.2| < r ∧ -r < p.2 ∧ p.2 < 2*r}

private theorem box_of_motion {r : ℝ} (hr : 0 < r) (p : Coordinates × ℝ)
    (hb : 0 < tent r p.1.1 (min p.1.2 p.2)) (hs : p.1.2-p.2 < r) :
    p.1 ∈ patchBox r := by
  change _ ∧ _ ∧ _ ∧ _
  unfold tent at hb
  grind

theorem bend_fixed {r : ℝ} (hr : 0 < r) (p : Coordinates × ℝ)
    (h : p.1 ∉ patchBox r) : bend r p = p := by
  have ht : tent r p.1.1 (min p.1.2 p.2) = 0 ∨ r ≤ p.1.2 - p.2 := by
    have hb := (tent_bounds hr.le p.1.1 (min p.1.2 p.2)).1
    by_cases h' : 0 < tent r p.1.1 (min p.1.2 p.2)
    · exact Or.inr (le_of_not_gt fun hs => h (box_of_motion hr p h' hs))
    · exact Or.inl (le_antisymm (le_of_not_gt h') hb)
  have hb := (tent_bounds hr.le p.1.1 (min p.1.2 p.2)).1
  have he : shift r (bendCoord p) = bendCoord p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    swap
    · rfl
    change shrink r (tent r p.1.1 (min p.1.2 p.2)) (p.1.2 - p.2) = p.1.2 - p.2
    unfold shrink
    rcases ht with hzero | hlarge
    · rw [hzero, min_eq_left (le_max_left ..), sub_zero]
    · rw [max_eq_left (sub_nonpos.mpr hlarge), min_eq_right hb, sub_zero]
  exact (congrArg bendCoord.symm he).trans (bendCoord.symm_apply_apply _)

theorem bend_box {r : ℝ} (hr : 0 < r) (p : Coordinates × ℝ) :
    (bend r p).1 ∈ patchBox r ↔ p.1 ∈ patchBox r := by
  constructor
  · intro hy
    by_contra hx
    exact hx (bend_fixed hr p hx ▸ hy)
  · intro hx
    by_contra hy
    have he := (bend r).injective (bend_fixed hr (bend r p) hy)
    exact hy (he.symm ▸ hx)

theorem tent_of_not_box {r : ℝ} (hr : 0 < r) {p : Coordinates}
    (hp : p ∉ patchBox r) : tent r p.1 p.2 = 0 := by
  unfold tent
  change ¬ (_ ∧ _ ∧ _ ∧ _) at hp
  grind

theorem bend_top {r : ℝ} (hr : 0 < r) (u : Plane) {t : ℝ} (ht : 0 ≤ t) :
    bend r ((u,0),t) = ((u,0), t + tent r u 0) := by
  have hb := tent_bounds hr.le u 0
  change bendCoord.symm (shift r (bendCoord ((u,0),t))) = _
  apply bendCoord.injective
  rw [bendCoord.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · change shrink r (tent r u (min 0 t)) (0 - t) = 0 - (t + tent r u 0)
    rw [min_eq_left ht]
    unfold shrink
    grind
  · change min 0 t = min 0 (t + tent r u 0)
    grind

/-- The joined horizontal and vertical rays are q=0. Their combined interval is
parametrized by s ≥ -h. Bending extends it exactly by the height of the tent. -/
theorem bend_interval {r : ℝ} (hr : 0 < r) (p : Coordinates × ℝ) (h : ℝ) (hh : 0 ≤ h) :
    (min (bend r p).1.2 (bend r p).2 = 0 ∧
      -(h + tent r p.1.1 0) ≤ (bend r p).1.2 - (bend r p).2) ↔
    min p.1.2 p.2 = 0 ∧ -h ≤ p.1.2 - p.2 := by
  have he : bendCoord (bend r p) = shift r (bendCoord p) := bendCoord.apply_symm_apply _
  have eqs := congrArg (fun x : Plane × (ℝ × ℝ) => x.2.1) he
  have eqq := congrArg (fun x : Plane × (ℝ × ℝ) => x.2.2) he
  change (bend r p).1.2 - (bend r p).2 =
    shrink r (tent r p.1.1 (min p.1.2 p.2)) (p.1.2 - p.2) at eqs
  change min (bend r p).1.2 (bend r p).2 = min p.1.2 p.2 at eqq
  rw [eqs, eqq, and_congr_right_iff]
  intro hq
  rw [hq]
  have hb := tent_bounds hr.le p.1.1 0
  unfold shrink
  grind

theorem bend_tangent (r : ℝ) (p : Coordinates × ℝ) :
    (bend r p).1.1 = p.1.1 := rfl

end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
