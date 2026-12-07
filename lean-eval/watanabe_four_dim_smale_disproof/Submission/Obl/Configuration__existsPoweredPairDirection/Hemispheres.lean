import Submission.Obl.Configuration__existsPoweredPairDirection.ProductBall

/-! Antipodal pasting of the two hemispheres. An even map on the boundary of
the parameter disk suffices to give the same values on their intersection. -/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Submission.Lib.FixedDisk Metric Function Set Topology

noncomputable section

variable {n : ℕ}

private def withHeight (s : ℝ) (v : V n) : V (n + 1) :=
  WithLp.toLp 2 (Fin.cons s fun i ↦ v i)

private theorem withHeight_sq (s : ℝ) (v : V n) :
    ‖withHeight s v‖ ^ 2 = s ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem height_sq_nonneg (v : BallOf (V n)) : 0 ≤ 1 - ‖v.val‖ ^ 2 := by
  nlinarith [mem_closedBall_zero_iff.mp v.prop, norm_nonneg v.val,
    sq_le_sq₀ (norm_nonneg v.val) (zero_le_one : (0:ℝ) ≤ 1) |>.2 (mem_closedBall_zero_iff.mp v.prop)]

/-- Parametrize the closed upper hemisphere by its final coordinates. -/
def hemisphere : C(BallOf (V n), SphereOf (V (n + 1))) where
  toFun v := ⟨withHeight √(1 - ‖v.val‖ ^ 2) v.val, mem_sphere_zero_iff_norm.mpr (by
    have h := withHeight_sq √(1 - ‖v.val‖ ^ 2) v.val
    rw [Real.sq_sqrt (height_sq_nonneg v)] at h
    nlinarith [norm_nonneg (withHeight √(1 - ‖v.val‖ ^ 2) v.val)])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (EuclideanSpace.equiv _ ℝ).symm.continuous.comp <|
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_subtype_val.norm.pow 2))).finCons
      ((EuclideanSpace.equiv _ ℝ).continuous.comp continuous_subtype_val)

/-- Include the equator by adjoining a zero coordinate. -/
def equator : C(SphereOf (V n), SphereOf (V (n + 1))) :=
  hemisphere.comp ⟨ballIncl, continuous_subtype_val.subtype_mk _⟩

private theorem hemisphere_zero (v : BallOf (V n)) :
    (hemisphere v).val 0 = √(1 - ‖v.val‖ ^ 2) := rfl

private theorem hemisphere_succ (v : BallOf (V n)) (i : Fin n) :
    (hemisphere v).val i.succ = v.val i := by
  change Fin.cons (α := fun _ ↦ ℝ) √(1 - ‖v.val‖ ^ 2) (fun j ↦ v.val j) i.succ = _
  rw [Fin.cons_succ]

theorem equator_antipode (u : SphereOf (V n)) : equator (antipode u) = antipode (equator u) := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (hemisphere (ballIncl (antipode u))).val 0 = - (hemisphere (ballIncl u)).val 0
    simp only [hemisphere_zero,ballIncl,antipode,norm_neg,mem_sphere_zero_iff_norm.mp u.prop,
      one_pow,sub_self,Real.sqrt_zero,neg_zero]
  · change (hemisphere (ballIncl (antipode u))).val j.succ = - (hemisphere (ballIncl u)).val j.succ
    rw [hemisphere_succ,hemisphere_succ]
    rfl

theorem antipode_twice {W : Type*} [NormedAddCommGroup W] (u : SphereOf W) :
    antipode (antipode u) = u := Subtype.ext (neg_neg u.val)

theorem hemisphere_injective : Injective (hemisphere (n := n)) := by
  intro u v he
  apply Subtype.ext
  ext i
  simpa only [hemisphere_succ] using congrArg (fun x : SphereOf (V (n+1)) ↦ x.val i.succ) he

private theorem belongs_hemisphere (u : SphereOf (V (n + 1))) (hu : 0 ≤ u.val 0) :
    u ∈ range hemisphere := by
  let v : V n := WithLp.toLp 2 (fun i ↦ u.val i.succ)
  have he : withHeight (u.val 0) v = u.val := by
    ext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact Fin.cons_succ (α := fun _ ↦ ℝ) (u.val 0) (fun k ↦ u.val k.succ) j
  have hs := withHeight_sq (u.val 0) v
  rw [he, mem_sphere_zero_iff_norm.mp u.prop,one_pow] at hs
  have hv : ‖v‖ ≤ 1 := by nlinarith [sq_nonneg (u.val 0), norm_nonneg v]
  let d : BallOf (V n) := ⟨v,mem_closedBall_zero_iff.mpr hv⟩
  refine ⟨d, Subtype.ext ?_⟩
  have hh : √(1 - ‖v‖ ^ 2) = u.val 0 := (Real.sqrt_eq_iff_eq_sq (height_sq_nonneg d) hu).mpr (by linarith)
  change withHeight √(1 - ‖v‖ ^ 2) v = u.val
  rwa [hh]

theorem hemisphere_cover (u : SphereOf (V (n + 1))) :
    (∃ v, hemisphere v = u) ∨ ∃ v, antipode (hemisphere v) = u := by
  rcases le_total 0 (u.val 0) with h | h
  · exact Or.inl (belongs_hemisphere u h)
  · obtain ⟨v,hv⟩ := belongs_hemisphere (antipode u) (neg_nonneg.mpr h)
    exact Or.inr ⟨v,(congrArg antipode hv).trans (antipode_twice u)⟩

theorem hemisphere_intersection {a b : BallOf (V n)} (he : hemisphere a = antipode (hemisphere b)) :
    ∃ u : SphereOf (V n), a = ballIncl u ∧ b = ballIncl (antipode u) := by
  have hh := congrArg (fun z : SphereOf (V (n+1)) ↦ z.val 0) he
  change (hemisphere a).val 0 = -(hemisphere b).val 0 at hh
  rw [hemisphere_zero,hemisphere_zero] at hh
  have h0 : √(1 - ‖a.val‖ ^ 2) = 0 :=
    le_antisymm (hh.trans_le (neg_nonpos.mpr (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  have hsq := Real.sq_sqrt (height_sq_nonneg a)
  rw [h0] at hsq
  have ha : ‖a.val‖ = 1 := by nlinarith [norm_nonneg a.val]
  let u : SphereOf (V n) := ⟨a.val,mem_sphere_zero_iff_norm.mpr ha⟩
  refine ⟨u, rfl, hemisphere_injective ?_⟩
  exact ((congrArg antipode he).trans (antipode_twice _)).symm.trans (equator_antipode u).symm

/-- Reflect a map on the upper disk to the lower one by antipodal symmetry.
Its equatorial trace must already be even. -/
theorem extend_hemispheres {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] (p : C(X × BallOf (V n), Y))
    (even : ∀ x u, p (x,ballIncl (antipode u)) = p (x,ballIncl u)) :
    ∃ g : C(X × SphereOf (V (n+1)), Y),
      (∀ x u, g (x,antipode u) = g (x,u)) ∧ ∀ x u, g (x,hemisphere u) = p (x,u) := by
  let i : C(X × BallOf (V n), X × SphereOf (V (n+1))) := (ContinuousMap.id X).prodMap hemisphere
  let neg : C(SphereOf (V (n+1)), SphereOf (V (n+1))) :=
    ⟨antipode, continuous_subtype_val.neg.subtype_mk _⟩
  let j := (ContinuousMap.id X).prodMap (neg.comp hemisphere)
  have hi : Injective i := fun _ _ he ↦
    Prod.ext (congrArg (Prod.fst (β := SphereOf (V (n+1)))) he) (hemisphere_injective (congrArg Prod.snd he))
  have hj : Injective j := by
    intro a b he
    have h := congrArg (fun z : X × SphereOf (V (n+1)) ↦ antipode z.2) he
    change antipode (antipode _) = antipode (antipode _) at h
    rw [antipode_twice,antipode_twice] at h
    exact Prod.ext (congrArg (Prod.fst (β := SphereOf (V (n+1)))) he) (hemisphere_injective h)
  obtain ⟨g,gp,gm⟩ := glue_compact_pair i j hi hj (by
    rintro ⟨x,u⟩
    rcases hemisphere_cover u with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact Or.inl ⟨(x,v),rfl⟩
    · exact Or.inr ⟨(x,v),rfl⟩) p p (by
      rintro ⟨x,a⟩ ⟨y,b⟩ he
      obtain rfl : x = y := congrArg Prod.fst he
      obtain ⟨u,rfl,rfl⟩ := hemisphere_intersection (congrArg Prod.snd he)
      exact (even x u).symm)
  refine ⟨g, ?_, fun x u ↦ gp (x,u)⟩
  intro x u
  rcases hemisphere_cover u with ⟨d,rfl⟩ | ⟨d,rfl⟩
  · exact (gm (x,d)).trans (gp (x,d)).symm
  · rw [antipode_twice]
    exact (gp (x,d)).trans (gm (x,d)).symm

end

end Submission.Obl.Configuration__existsPoweredPairDirection
