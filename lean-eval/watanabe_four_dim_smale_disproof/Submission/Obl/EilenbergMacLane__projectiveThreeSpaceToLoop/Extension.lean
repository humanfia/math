
import Submission.Lib.PrincipalDelooping
import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Cube
import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.SimplexCube

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Set Topology Metric
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private theorem glue_closed {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hA : IsClosed A) (hB : IsClosed B) (hc : ∀ z, z ∈ A ∨ z ∈ B)
    (f : C(A,X)) (g : C(B,X)) (h : ∀ z ha hb, f ⟨z,ha⟩ = g ⟨z,hb⟩) :
    ∃ p : C(Z,X), (∀ z : A, p z.val = f z) ∧ ∀ z : B, p z.val = g z := by
  classical
  let p (z : Z) := if ha : z ∈ A then f ⟨z,ha⟩ else g ⟨z,(hc z).resolve_left ha⟩
  have pa (z : A) : p z.val = f z := by simp [p,z.2]
  have pb (z : B) : p z.val = g z := by
    dsimp [p]
    split_ifs with ha
    · exact h z.val ha z.2
    · rfl
  have cA : ContinuousOn p A :=
    continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun z ↦ (pa z).symm)
  have cB : ContinuousOn p B :=
    continuousOn_iff_continuous_domRestrict.mpr (g.continuous.congr fun z ↦ (pb z).symm)
  have hu : A ∪ B = univ := eq_univ_of_forall hc
  exact ⟨⟨p,continuousOn_univ.mp (hu ▸ cA.union_of_isClosed cB hA hB)⟩,pa,pb⟩

private theorem closed_bd (n : ℕ) : IsClosed (Bd n) := by
  change IsClosed {z : Q n | ∃ i, z i = 0 ∨ z i = 1}
  simp_rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i ↦ (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

private def splitCube (n : ℕ) : Q (n+1) ≃ₜ I × Q n where
  toFun u := (u 0, fun i ↦ u i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv _ := Fin.cons_self_tail _
  right_inv _ := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

open Submission.Lib.PrincipalDelooping (cap retract_cap)

private def shell (n : ℕ) : Set (I × Q n) := {z | z.1 = 0 ∨ z ∈ cap n}

private def splitBoundary (n : ℕ) : Bd (n+1) ≃ₜ shell n :=
  (splitCube n).subtype (fun u ↦ by
    change (∃ i, u i = 0 ∨ u i = 1) ↔ u 0 = 0 ∨ u 0 = 1 ∨ ∃ i : Fin n, u i.succ = 0 ∨ u i.succ = 1
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => exact hi.imp_right Or.inl
      | succ j => exact Or.inr (Or.inr ⟨j,hi⟩)
    · rintro (h | h | ⟨i,hi⟩)
      · exact ⟨0,Or.inl h⟩
      · exact ⟨0,Or.inr h⟩
      · exact ⟨i.succ,hi⟩)

private def bottom {n} (u : Q n) : shell n := ⟨(0,u),Or.inl rfl⟩
private def onCap {n} (z : cap n) : shell n := ⟨z.val, Or.inr z.2⟩

/-- If the n-th homotopy group vanishes, any map on the boundary of the next
cube extends. The top and vertical faces form a retract of the cube. Move their
values to the chosen basepoint, leaving just a based cube on the bottom. -/
theorem extends_cube_boundary {n : ℕ} (x : X) [PathConnectedSpace X]
    [Subsingleton (π_ n X x)] (f : C(Bd (n+1), X)) :
    ∃ F : C(Q (n+1),X), ∀ u : Bd (n+1), F u.val = f u := by
  let d := splitCube n
  let e := splitBoundary n
  let a := f.comp (ContinuousMap.ofClass e.symm)
  let f₀ : C(Q n,X) := a.comp ⟨bottom, by unfold bottom; fun_prop⟩
  obtain ⟨r,hr,hfix⟩ := retract_cap n
  let c : C(I × Q n,X) := a.comp ⟨fun z ↦ onCap ⟨r z,hr z⟩, by dsimp [onCap]; fun_prop⟩
  have hc (z : cap n) : c z.val = a (onCap z) :=
    congrArg a (Subtype.ext (hfix _ z.2))
  let origin : I × Q n := (0,0)
  let contract : c.Homotopy (ContinuousMap.const _ (c origin)) := {
    toFun := fun z ↦ c (unitInterval.symm z.1 * z.2.1, fun i ↦ unitInterval.symm z.1 * z.2.2 i)
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ by simp
    map_one_left := fun z ↦ by simp [origin]; rfl }
  let p := PathConnectedSpace.somePath (c origin) x
  let move : (ContinuousMap.const (I × Q n) (c origin)).Homotopy (ContinuousMap.const _ x) :=
    { toFun := fun z ↦ p z.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ p.source
      map_one_left := fun _ ↦ p.target }
  let K := contract.trans move
  let side : C(I × Bd n,X) := ⟨fun z ↦ K (z.1,0,z.2.val), by fun_prop⟩
  have h0 (u : Bd n) : side (0,u) = f₀ u.val :=
    (K.apply_zero _).trans (hc ⟨(0,u.val),Or.inr u.2⟩)
  obtain ⟨H,H0,HS⟩ := cube_homotopy_extension f₀ side h0
  let q : GenLoop (Fin n) X x :=
    ⟨⟨fun u ↦ H (1,u), by fun_prop⟩, fun u hu ↦ (HS 1 ⟨u,hu⟩).trans (K.apply_one _)⟩
  obtain ⟨L⟩ : GenLoop.Homotopic q GenLoop.const := Quotient.exact
    (@Subsingleton.elim (π_ n X x) inferInstance ⟦q⟧ ⟦GenLoop.const⟧)
  let A : Set (I × shell n) := {z | z.2.val.1 = 0}
  let B : Set (I × shell n) := {z | z.2.val ∈ cap n}
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hB : IsClosed B := (isClosed_eq (by fun_prop) continuous_const).union
    ((closed_bd n).preimage (by fun_prop))
  let bot : C(A,X) := ⟨fun z ↦ H (z.val.1,z.val.2.val.2),by fun_prop⟩
  let top : C(B,X) := ⟨fun z ↦ K (z.val.1,z.val.2.val),by fun_prop⟩
  obtain ⟨J,JA,JB⟩ := glue_closed hA hB (fun z ↦ z.2.property) bot top (by
    rintro ⟨t,⟨⟨s,u⟩,hz⟩⟩ (h : s = 0) (h' : s = 1 ∨ u ∈ Bd n)
    subst s
    exact HS t ⟨u,h'.resolve_left zero_ne_one⟩)
  have J0 (z : shell n) : J (0,z) = a z := by
    rcases z.property with h | h
    · exact (JA ⟨(0,z),h⟩).trans ((H0 _).trans (congrArg a (Subtype.ext (Prod.ext h.symm rfl))))
    · exact (JB ⟨(0,z),h⟩).trans ((K.apply_zero _).trans (hc ⟨z.val,h⟩))
  have J1 (z : shell n) : J (1,z) = L z.val := by
    rcases z.property with h | h
    · exact (JA ⟨(1,z),h⟩).trans ((L.apply_zero _).symm.trans
        (congrArg L (Prod.ext h.symm rfl)))
    · refine (JB ⟨(1,z),h⟩).trans ((K.apply_one _).trans ?_)
      rcases h with (h : z.val.1 = 1) | (h : z.val.2 ∈ Bd n)
      · exact (L.apply_one z.val.2).symm.trans (congrArg L (Prod.ext h.symm rfl))
      · exact ((L.eq_fst z.val.1 h).trans (q.2 _ h)).symm
  let start := L.toContinuousMap.comp (ContinuousMap.ofClass d)
  let rev : C(I × Bd (n+1),X) := ⟨fun z ↦ J (unitInterval.symm z.1,e z.2),by fun_prop⟩
  have hr0 (u : Bd (n+1)) : rev (0,u) = start u.val := by
    change J (unitInterval.symm 0,e u) = L (e u).val
    rw [unitInterval.symm_zero, J1]
  obtain ⟨F,-,hF⟩ := cube_homotopy_extension start rev hr0
  refine ⟨⟨fun u ↦ F (1,u),by fun_prop⟩,fun u ↦ (hF 1 u).trans ?_⟩
  change J (unitInterval.symm 1,e u) = f u
  rw [unitInterval.symm_one, J0]
  exact congrArg f (e.symm_apply_apply u)


/-- Extend a prescribed family of paths on the top and sides of a cube, with
both endpoints specified everywhere. The prescribed values form the top and
sides of a cube with one extra coordinate. -/
theorem extend_cap_paths {n : ℕ} (g : C(cap n, C(I,X))) (a b : C(I × Q n,X))
    (h₀ : ∀ z : cap n, g z 0 = a z.val) (h₁ : ∀ z : cap n, g z 1 = b z.val) :
    ∃ P : C(I × Q n,C(I,X)), (∀ z : cap n, P z.val = g z) ∧
      (∀ z, P z 0 = a z) ∧ (∀ z, P z 1 = b z) := by
  let D := ↥(cap (n+1))
  let base (z : D) : I × Q n := (z.val.1, fun i ↦ z.val.2 i.succ)
  let s (z : D) : I := z.val.2 0
  have hbase : Continuous base := by dsimp [base]; fun_prop
  have hs : Continuous s := by dsimp [s]; fun_prop
  let A : Set D := base ⁻¹' cap n
  let B : Set D := {z | s z = 0 ∨ s z = 1}
  have hA : IsClosed A := ((isClosed_eq continuous_fst continuous_const).union
    ((closed_bd n).preimage continuous_snd)).preimage hbase
  have hB : IsClosed B := (isClosed_eq hs continuous_const).union (isClosed_eq hs continuous_const)
  have cover (z : D) : z ∈ A ∨ z ∈ B := by
    rcases z.property with ht | ⟨i,hi⟩
    · exact Or.inl (Or.inl ht)
    · cases i using Fin.cases with
      | zero => exact Or.inr hi
      | succ j => exact Or.inl (Or.inr ⟨j,hi⟩)
  let F : C(A,X) := ⟨fun z ↦ g ⟨base z.val,z.2⟩ (s z.val),by fun_prop⟩
  let G (z : B) := if (s z.val : ℝ) ≤ 1/2 then a (base z.val) else b (base z.val)
  have cG : Continuous G := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro z hz
    rcases z.property with h | h <;> simp [h] at hz
  have G0 (z : B) (h : s z.val = 0) : G z = a (base z.val) := by simp [G,h]
  have G1 (z : B) (h : s z.val = 1) : G z = b (base z.val) := by norm_num [G,h]
  obtain ⟨L,LA,LB⟩ := glue_closed hA hB cover F ⟨G,cG⟩ (by
    intro z ha hb
    change g ⟨base z,ha⟩ (s z) = G ⟨z,hb⟩
    rcases hb with h | h
    · exact (congrArg (g _) h).trans ((h₀ _).trans (G0 ⟨z,Or.inl h⟩ h).symm)
    · exact (congrArg (g _) h).trans ((h₁ _).trans (G1 ⟨z,Or.inr h⟩ h).symm))
  obtain ⟨r,hr,hfix⟩ := retract_cap (n+1)
  let d (z : (I × Q n) × I) : I × Q (n+1) := (z.1.1,Fin.cons z.2 z.1.2)
  let H : C((I × Q n) × I,X) := ⟨fun z ↦ L ⟨r (d z),hr _⟩, by dsimp [d]; fun_prop⟩
  have Hfix (z) (hz : d z ∈ cap (n+1)) : H z = L ⟨d z,hz⟩ :=
    congrArg L (Subtype.ext (hfix _ hz))
  have hb (z) (hz : d z ∈ cap (n+1)) : base ⟨d z,hz⟩ = z.1 := by simp [base,d]
  have htime (z) (hz : d z ∈ cap (n+1)) : s ⟨d z,hz⟩ = z.2 := by simp [s,d]
  have end_mem (z : I × Q n) (v : I) (hv : v = 0 ∨ v = 1) : d (z,v) ∈ cap (n+1) :=
    Or.inr ⟨0,by simpa [d] using hv⟩
  refine ⟨H.curry,?_,?_,?_⟩
  · intro z
    ext v
    have hm : d (z.val,v) ∈ cap (n+1) := by
      rcases z.2 with h | ⟨i,hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i.succ,by simpa [d] using hi⟩
    let w : D := ⟨d (z.val,v),hm⟩
    have hw : w ∈ A := by change base ⟨d (z.val,v),hm⟩ ∈ cap n; rw [hb]; exact z.2
    refine (Hfix _ hm).trans ((LA ⟨w,hw⟩).trans ?_)
    change g ⟨base w,hw⟩ (s w) = g z v
    rw [show (⟨base w,hw⟩ : cap n) = z from Subtype.ext (hb _ hm), htime _ hm]
  · intro z
    let w : D := ⟨d (z,0),end_mem z 0 (Or.inl rfl)⟩
    have hw : w ∈ B := Or.inl (htime _ w.2)
    exact (Hfix _ w.2).trans ((LB ⟨w,hw⟩).trans ((G0 _ (htime _ w.2)).trans (congrArg a (hb _ w.2))))
  · intro z
    let w : D := ⟨d (z,1),end_mem z 1 (Or.inr rfl)⟩
    have hw : w ∈ B := Or.inr (htime _ w.2)
    exact (Hfix _ w.2).trans ((LB ⟨w,hw⟩).trans ((G1 _ (htime _ w.2)).trans (congrArg b (hb _ w.2))))

/-- The two closed parts of a cubical cap can be specified separately. -/
theorem glue_cap {n : ℕ} (top : C(Q n,X)) (side : C(I × Bd n,X))
    (h : ∀ u : Bd n, top u.val = side (1,u)) :
    ∃ g : C(cap n,X), (∀ u, g ⟨(1,u),Or.inl rfl⟩ = top u) ∧
      ∀ t (u : Bd n), g ⟨(t,u.val),Or.inr u.2⟩ = side (t,u) := by
  let A : Set (cap n) := {z | z.val.1 = 1}
  let B : Set (cap n) := {z | z.val.2 ∈ Bd n}
  let a : C(A,X) := ⟨fun z ↦ top z.val.val.2, by fun_prop⟩
  let b : C(B,X) := ⟨fun z ↦ side (z.val.val.1,⟨z.val.val.2,z.2⟩), by fun_prop⟩
  obtain ⟨g,ha,hb⟩ := glue_closed (A := A) (B := B) (isClosed_eq (by fun_prop) continuous_const)
    ((closed_bd n).preimage (by fun_prop)) (fun z ↦ z.2) a b (by
      intro z hz hw
      exact (h ⟨z.val.2,hw⟩).trans (congrArg (fun t ↦ side (t,⟨z.val.2,hw⟩)) hz.symm))
  exact ⟨g,fun u ↦ ha ⟨⟨(1,u),Or.inl rfl⟩,rfl⟩,fun t u ↦ hb ⟨⟨(t,u.val),Or.inr u.2⟩,u.2⟩⟩

open Submission.Lib.FixedDisk (V)
open Submission.Obl.Disk__framingKernelFromSixthHomotopy (exists_cube_disk)

abbrev Disk (m : ℕ) := ↥(Metric.closedBall (0 : V m) 1)
abbrev Rim (m : ℕ) := ↥(Metric.sphere (0 : V m) 1)

def rimPoint {m} (w : Rim m) : Disk m := ⟨w.val,sphere_subset_closedBall w.2⟩

theorem disk_extension {n : ℕ} (x : X) [PathConnectedSpace X] [Subsingleton (π_ n X x)]
    (f : C(Rim (n+1),X)) : ∃ F : C(Disk (n+1),X), ∀ w, F (rimPoint w) = f w := by
  obtain ⟨e,he⟩ := exists_cube_disk (n+1)
  let b : C(Bd (n+1), Rim (n+1)) :=
    ⟨fun u ↦ ⟨(e u.val).val,mem_sphere_zero_iff_norm.mpr ((he u.val).mp u.2)⟩,by fun_prop⟩
  obtain ⟨p,hp⟩ := extends_cube_boundary x (f.comp b)
  refine ⟨p.comp (ContinuousMap.ofClass e.symm), fun w ↦ ?_⟩
  let u := e.symm (rimPoint w)
  have hu : e u = rimPoint w := e.apply_symm_apply _
  have hub : u ∈ Bd (n+1) := (he u).mpr (hu ▸ mem_sphere_zero_iff_norm.mp w.2)
  exact (hp ⟨u,hub⟩).trans (congrArg f (Subtype.ext (congrArg (fun v : Disk (n+1) ↦ v.val) hu)))

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
