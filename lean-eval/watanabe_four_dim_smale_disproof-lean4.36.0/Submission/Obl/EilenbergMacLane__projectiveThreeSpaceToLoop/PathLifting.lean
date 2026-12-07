import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.Extension

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Set Topology Submission.Lib.PathFiber
open scoped unitInterval

noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev PathTotal (f : C(X,Y)) := {z : X × C(I,Y) // z.2 0 = f z.1}

def endpoint (f : C(X,Y)) : C(PathTotal f,Y) := ⟨fun z ↦ z.val.2 1,by fun_prop⟩

def constantSection (f : C(X,Y)) : C(X,PathTotal f) :=
  ⟨fun x ↦ ⟨(x,ContinuousMap.const _ (f x)),rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _⟩

def totalEquiv (f : C(X,Y)) : ContinuousMap.HomotopyEquiv (PathTotal f) X where
  toFun := ⟨fun z ↦ z.val.1,by fun_prop⟩
  invFun := constantSection f
  left_inv := by
    refine ⟨{ toFun := fun z ↦ ⟨(z.2.val.1,⟨fun s ↦ z.2.val.2 (z.1*s),by fun_prop⟩),?_⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · simp [(z.2).2]
    · apply Continuous.subtype_mk
      apply Continuous.prodMk (by fun_prop)
      apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp
      fun_prop
    · intro z
      apply Subtype.ext
      exact Prod.ext rfl (ContinuousMap.ext fun _ ↦ by simp [constantSection, z.2])
    · intro z
      apply Subtype.ext
      exact Prod.ext rfl (ContinuousMap.ext fun _ ↦ by simp)
  right_inv := ContinuousMap.Homotopic.refl _

private abbrev clip (r : ℝ) : I := projIcc 0 1 zero_le_one r

private theorem prolong {Z : Type} [TopologicalSpace Z] (P : C(Z,C(I,Y))) (K : C(I × Z,Y))
    (hk : ∀ z, P z 1 = K (0,z)) :
    ∃ L : C(I × Z,C(I,Y)), (∀ z, L (0,z) = P z) ∧ (∀ t z, L (t,z) 0 = P z 0) ∧
      ∀ t z, L (t,z) 1 = K (t,z) := by
  let u (w : (I × Z) × I) : ℝ := w.2 * (1 + (w.1.1 : ℝ))
  let a (w : (I × Z) × I) := P w.1.2 (clip (u w))
  let b (w : (I × Z) × I) := K (clip (u w - 1),w.1.2)
  let H (w : (I × Z) × I) := if u w ≤ 1 then a w else b w
  have hc : Continuous H := by
    apply Continuous.if_le (by dsimp [a,u,clip]; fun_prop) (by dsimp [b,u,clip]; fun_prop)
      (by dsimp [u]; fun_prop) continuous_const
    intro w hw
    dsimp only [a,b]
    rw [hw,sub_self]
    exact hk _
  refine ⟨(⟨H,hc⟩ : C((I × Z) × I,Y)).curry,?_,?_,?_⟩
  · intro z
    ext s
    simp [H,a,u,clip,s.2.2]
  · intro t z
    simp [H,a,u,clip]
  · intro t z
    change H ((t,z),1) = K (t,z)
    by_cases ht : t = 0
    · subst t
      simpa [H,a,u,clip] using hk z
    · have hp : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (fun he ↦ ht (Subtype.ext he.symm))
      simp [H,b,u,clip,not_le.mpr hp]

/-- A lifting problem over a cube can be transported to the single path fiber
over y. The cap extension transports the filling back and preserves the
original boundary paths exactly. -/
theorem endpoint_lift (f : C(X,Y)) (y : Y) [PathConnectedSpace Y] {n : ℕ}
    (fill : ∀ g : C(Bd n,Space f y), ∃ G : C(Q n,Space f y), ∀ u : Bd n, G u.val = g u)
    (g : C(Bd n,PathTotal f)) (b : C(Q n,Y))
    (h : ∀ u : Bd n, endpoint f (g u) = b u.val) :
    ∃ G : C(Q n,PathTotal f), (∀ u : Bd n, G u.val = g u) ∧ (endpoint f).comp G = b := by
  let k : b.Homotopy (ContinuousMap.const _ (b 0)) := {
    toFun := fun z ↦ b (fun i ↦ unitInterval.symm z.1 * z.2 i)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ ↦ by simp
    map_one_left := fun _ ↦ by simp; rfl }
  let p := PathConnectedSpace.somePath (b 0) y
  let k' : (ContinuousMap.const (Q n) (b 0)).Homotopy (ContinuousMap.const _ y) :=
    { toFun := fun z ↦ p z.1
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ p.source
      map_one_left := fun _ ↦ p.target }
  let K := k.trans k'
  let A : C(Bd n,C(I,Y)) := ⟨fun u ↦ (g u).val.2,by fun_prop⟩
  let B : C(I × Bd n,Y) := ⟨fun z ↦ K (z.1,z.2.val),by fun_prop⟩
  obtain ⟨L,L0,LS,LT⟩ := prolong A B (fun u ↦ (h u).trans (K.apply_zero u.val).symm)
  let s : C(Bd n,Space f y) := ⟨fun u ↦ ⟨((g u).val.1,L (1,u)),
      (LS 1 u).trans (g u).property, (LT 1 u).trans (K.apply_one _)⟩,by fun_prop⟩
  obtain ⟨S,hS⟩ := fill s
  let top : C(Q n,C(I,Y)) := ⟨fun u ↦ (S u).val.2,by fun_prop⟩
  obtain ⟨F,FT,FS⟩ := glue_cap top L (fun u ↦ congrArg (fun v : Space f y ↦ v.val.2) (hS u))
  let a : C(I × Q n,Y) := ⟨fun z ↦ f (S z.2).val.1,by fun_prop⟩
  have starts (z : Submission.Lib.PrincipalDelooping.cap n) : F z 0 = a z.val := by
    rcases z with ⟨⟨t,u⟩,ht | hu⟩
    · change t = 1 at ht
      subst t
      exact (DFunLike.congr_fun (FT u) 0).trans (S u).2.1
    · let w : Bd n := ⟨u,hu⟩
      exact (DFunLike.congr_fun (FS t w) 0).trans ((LS t w).trans
        ((g w).2.trans (congrArg (fun v : Space f y ↦ f v.val.1) (hS w)).symm))
  have ends (z : Submission.Lib.PrincipalDelooping.cap n) : F z 1 = K z.val := by
    rcases z with ⟨⟨t,u⟩,ht | hu⟩
    · change t = 1 at ht
      subst t
      exact (DFunLike.congr_fun (FT u) 1).trans ((S u).2.2.trans (K.apply_one _).symm)
    · exact (DFunLike.congr_fun (FS t ⟨u,hu⟩) 1).trans (LT t ⟨u,hu⟩)
  obtain ⟨P,hP,h₀,h₁⟩ := extend_cap_paths F a K.toContinuousMap starts ends
  let G : C(Q n,PathTotal f) := ⟨fun u ↦ ⟨((S u).val.1,P (0,u)),h₀ _⟩, by fun_prop⟩
  refine ⟨G,fun u ↦ Subtype.ext (Prod.ext (congrArg (fun v : Space f y ↦ v.val.1) (hS u))
    ((hP ⟨(0,u.val),Or.inr u.2⟩).trans ((FS 0 u).trans (L0 u)))),?_⟩
  exact ContinuousMap.ext fun u ↦ (h₁ (0,u)).trans (K.apply_zero u)

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
