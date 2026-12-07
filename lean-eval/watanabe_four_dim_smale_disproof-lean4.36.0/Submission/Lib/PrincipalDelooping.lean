import Mathlib
import Submission.Lib.PathFiber

/-! # Principal bundles and pointed delooping of topological groups

A principal bundle with contractible total space identifies each positive homotopy
group of its structure group with the next homotopy group of its base. Every
path-connected topological group has a simply connected pointed delooping in
its own universe.

Adapted from: here:o007
The two initial definitions of induced maps on based cubes and homotopy groups
are from o007, Frames__sixthHomotopyViaSpinCover/Homotopy.lean. The path-fiber,
principal-bundle, and delooping results were developed on o013, branch x0033.
-/

namespace Submission.Lib.PrincipalDelooping

open scoped Topology unitInterval
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

def mapLoop {N : Type*} (f : C(X, Y)) (h : f x = y) (a : GenLoop N X x) : GenLoop N Y y :=
  ⟨f.comp a.val, fun z hz ↦ (congrArg f (a.property z hz)).trans h⟩

/-- Postcomposition on based cubes preserves concatenation in any coordinate. -/
def piMap {N : Type*} [DecidableEq N] [Nonempty N] (f : C(X, Y)) (h : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := Quotient.map (mapLoop f h) fun {_ _} e ↦
    ContinuousMap.HomotopicRel.comp_continuousMap e f
  map_one' := congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ ↦ h)
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    let i := Classical.arbitrary N
    refine (congrArg _ (HomotopyGroup.mul_spec (i := i) (p := a) (q := b))).trans ?_
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)
      (p := mapLoop f h a) (q := mapLoop f h b)).symm
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    intro z
    change f (GenLoop.transAt i b a z) = GenLoop.transAt i (mapLoop f h b) (mapLoop f h a) z
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl

end
end Submission.Lib.PrincipalDelooping

/-! Cubical homotopy groups of the based path fiber. -/
namespace Submission.Lib.PrincipalDelooping

open scoped Topology unitInterval
open Submission.Lib.PathFiber

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point in the path fiber specified by a path with the prescribed endpoints. -/
def fiberPoint (f : C(X, Y)) {a : X} {y : Y} (p : Path (f a) y) : Space f y :=
  ⟨(a, p.toContinuousMap), p.source, p.target⟩

/-- A homotopy of the path coordinate joins points of the path fiber. -/
theorem joined_fiberPoint {f : C(X, Y)} {a : X} {y : Y} {p q : Path (f a) y}
    (h : p.Homotopic q) : Joined (fiberPoint f p) (fiberPoint f q) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun t ↦ fiberPoint f (H.eval t)
    continuous_toFun := (continuous_const.prodMk H.toContinuousMap.curry.continuous).subtype_mk _
    source' := congrArg (fiberPoint f) H.eval_zero
    target' := congrArg (fiberPoint f) H.eval_one }⟩

/-- Moving along a path in the domain and retaining its tail contracts its image-lift. -/
theorem joined_image_basepoint (f : C(X, Y)) {a x : X} (p : Path a x) :
    Joined (fiberPoint f (p.map f.continuous)) (basepoint f x) := by
  let tail : C(I × I, Y) := ⟨fun z ↦ f (p (max z.1 z.2)), by fun_prop⟩
  refine ⟨{
    toFun := fun t ↦ ⟨(p t, tail.curry t), ?_, ?_⟩
    continuous_toFun := (p.continuous.prodMk tail.curry.continuous).subtype_mk _
    source' := ?_
    target' := ?_ }⟩
  · change f (p (max t 0)) = f (p t)
    rw [max_eq_left (show 0 ≤ t from bot_le)]
  · change f (p (max t 1)) = f x
    rw [max_eq_right (show t ≤ 1 from le_top), p.target]
  · apply Subtype.ext
    refine Prod.ext p.source (ContinuousMap.ext fun s ↦ ?_)
    change f (p (max 0 s)) = f (p s)
    rw [max_eq_right (show 0 ≤ s from bot_le)]
  · apply Subtype.ext
    refine Prod.ext p.target (ContinuousMap.ext fun s ↦ ?_)
    change f (p (max 1 s)) = f x
    rw [max_eq_left (show s ≤ 1 from le_top), p.target]

/-- If loops at the target basepoint lift up to homotopy, a point over the component
of the source basepoint belongs to the base component of the path fiber. -/
theorem joined_basepoint_of_surjective_loops (f : C(X, Y)) (x : X)
    (hs : ∀ q : Path (f x) (f x), ∃ p : Path x x, (p.map f.continuous).Homotopic q)
    (z : Space f (f x)) (hj : Joined z.val.1 x) : Joined z (basepoint f x) := by
  obtain ⟨a⟩ := hj
  let q : Path (f z.val.1) (f x) := ⟨z.val.2, z.property.1, z.property.2⟩
  let b := a.map f.continuous
  obtain ⟨p, hp⟩ := hs (b.symm.trans q)
  let c := a.trans p
  have hc : (c.map f.continuous).Homotopic q := by
    rw [← Path.Homotopic.Quotient.eq] at hp ⊢
    change Path.Homotopic.Quotient.mk ((a.trans p).map f.continuous) = _
    rw [Path.map_trans]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hp ⊢
    rw [hp]
    simp [b, ← Path.Homotopic.Quotient.trans_assoc]
  exact (joined_fiberPoint hc.symm).trans (joined_image_basepoint f c)

theorem pathConnected_fiber (f : C(X, Y)) (x : X) [PathConnectedSpace X]
    [SimplyConnectedSpace Y] : PathConnectedSpace (Space f (f x)) := by
  have h (z : Space f (f x)) := joined_basepoint_of_surjective_loops f x
    (fun q ↦ ⟨Path.refl x, SimplyConnectedSpace.paths_homotopic _ q⟩) z
    (PathConnectedSpace.joined _ _)
  exact ⟨⟨basepoint f x⟩, fun a b ↦ (h a).trans (h b).symm⟩

variable {n : ℕ} {x : X}

abbrev cubeMap (f : C(X, Y)) (x : X) (n : ℕ) :
    C(GenLoop (Fin n) X x, GenLoop (Fin n) Y (f x)) :=
  ⟨mapLoop f rfl, ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

/-- A based homotopy of cubes is a path in the space of based cubes. -/
theorem homotopic_iff_joined {a b : GenLoop (Fin n) X x} : GenLoop.Homotopic a b ↔ Joined a b := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{
      toFun := fun t ↦ ⟨H.toContinuousMap.curry t, fun z hz ↦ (H.eq_fst t hz).trans (a.2 z hz)⟩
      continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
      source' := GenLoop.ext _ _ H.apply_zero
      target' := GenLoop.ext _ _ H.apply_one }⟩
  · rintro ⟨p⟩
    exact ⟨{
      toFun := fun z ↦ p z.1 z.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ congrArg (fun q : GenLoop (Fin n) X x ↦ q z) p.source
      map_one_left := fun z ↦ congrArg (fun q : GenLoop (Fin n) X x ↦ q z) p.target
      prop' := fun t z hz ↦ ((p t).2 z hz).trans (a.2 z hz).symm }⟩

/-- Taking based cubes commutes with the path-fiber construction by interchanging
the path parameter and the cube coordinates. -/
def cubeFiber (f : C(X, Y)) (x : X) (n : ℕ) :
    GenLoop (Fin n) (Space f (f x)) (basepoint f x) ≃ₜ
      Space (cubeMap f x n) GenLoop.const where
  toFun a := ⟨(mapLoop (⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩ :
        C(Space f (f x), X)) rfl a,
      ⟨fun t ↦ ⟨⟨fun u ↦ (a u).val.2 t, by fun_prop⟩,
          fun u hu ↦ congrArg (fun z : Space f (f x) ↦ z.val.2 t) (a.2 u hu)⟩,
        (ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp; fun_prop)).subtype_mk _⟩),
    GenLoop.ext _ _ fun u ↦ (a u).2.1, GenLoop.ext _ _ fun u ↦ (a u).2.2⟩
  invFun z := ⟨⟨fun u ↦ ⟨(z.val.1 u, ⟨fun t ↦ z.val.2 t u, by fun_prop⟩),
      congrArg (fun a : GenLoop (Fin n) Y (f x) ↦ a u) z.2.1,
      congrArg (fun a : GenLoop (Fin n) Y (f x) ↦ a u) z.2.2⟩,
    ((z.val.1.val.continuous).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp; fun_prop))).subtype_mk _⟩,
    fun u hu ↦ Subtype.ext (Prod.ext (z.val.1.2 u hu)
      (ContinuousMap.ext fun t ↦ (z.val.2 t).2 u hu))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (cubeMap (⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩ :
          C(Space f (f x), X)) (basepoint f x) n).continuous
    · apply ContinuousMap.continuous_of_continuous_uncurry
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp
      fun_prop

/-- A loop of based cubes, written as a cube with one extra coordinate. -/
def packLoop (p : Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const) :
    GenLoop (Fin (n + 1)) X x :=
  ⟨⟨fun u ↦ p (u 0) (fun i ↦ u i.succ), by fun_prop⟩, by
    rintro u ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => rcases hi with h | h <;> simp [h]
    | succ j => exact (p (u 0)).2 _ ⟨j, hi⟩⟩

/-- Regard the first coordinate of a cube as loop time. -/
def unpackCube (a : GenLoop (Fin (n + 1)) X x) :
    Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const where
  toFun t := ⟨⟨fun u ↦ a (Fin.cons t u), by fun_prop⟩, fun u ⟨i, hi⟩ ↦
    a.2 _ ⟨i.succ, by simpa using hi⟩⟩
  continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp; fun_prop)).subtype_mk _
  source' := GenLoop.ext _ _ fun _ ↦ a.2 _ ⟨0, Or.inl (Fin.cons_zero ..)⟩
  target' := GenLoop.ext _ _ fun _ ↦ a.2 _ ⟨0, Or.inr (Fin.cons_zero ..)⟩

theorem unpack_homotopic {a b : GenLoop (Fin (n + 1)) X x} (h : GenLoop.Homotopic a b) :
    (unpackCube a).Homotopic (unpackCube b) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun z ↦ ⟨⟨fun u ↦ H (z.1, Fin.cons z.2 u), by fun_prop⟩, by
      rintro u ⟨i, hi⟩
      have hu : Fin.cons z.2 u ∈ Cube.boundary _ := ⟨i.succ, by simpa using hi⟩
      exact (H.eq_fst z.1 hu).trans (a.2 _ hu)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp
      fun_prop
    map_zero_left := fun t ↦ GenLoop.ext _ _ fun u ↦ H.apply_zero _
    map_one_left := fun t ↦ GenLoop.ext _ _ fun u ↦ H.apply_one _
    prop' := ?_ }⟩
  intro t s hs
  apply GenLoop.ext
  intro u
  apply H.eq_fst
  exact ⟨0, by simpa using hs⟩

theorem cube_loops_surjective (f : C(X, Y)) (x : X) (n : ℕ)
    (hs : Function.Surjective (piMap (N := Fin (n + 1)) f (x := x) rfl))
    (q : Path (GenLoop.const : GenLoop (Fin n) Y (f x)) GenLoop.const) :
    ∃ p : Path (GenLoop.const : GenLoop (Fin n) X x) GenLoop.const,
      (p.map (cubeMap f x n).continuous).Homotopic q := by
  obtain ⟨⟨a⟩, ha⟩ := hs ⟦packLoop q⟧
  refine ⟨unpackCube a, ?_⟩
  have h := unpack_homotopic (a := mapLoop f rfl a) (b := packLoop q) (Quotient.exact ha)
  have hq : unpackCube (packLoop q) = q := by
    ext t u
    change q ((Fin.cons (α := fun _ ↦ I) t u) 0) (fun i ↦ (Fin.cons (α := fun _ ↦ I) t u) i.succ) = q t u
    simp
  exact hq ▸ h

abbrev projection (f : C(X, Y)) (x : X) : C(Space f (f x), X) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- Surjectivity one dimension higher makes projection injective on homotopy groups. -/
theorem injective_projection (f : C(X, Y)) (x : X) (n : ℕ) [NeZero n]
    (hs : Function.Surjective (piMap (N := Fin (n + 1)) f (x := x) rfl)) :
    Function.Injective (piMap (N := Fin n) (projection f x) (x := basepoint f x) rfl) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨a⟩ ha
  apply Quotient.sound
  apply homotopic_iff_joined.mpr
  let e := cubeFiber f x n
  have h := joined_basepoint_of_surjective_loops (cubeMap f x n) GenLoop.const
    (cube_loops_surjective f x n hs) (e a) (homotopic_iff_joined.mp (Quotient.exact ha))
  exact h.map e.symm.continuous

/-- A cube lifts to the path fiber precisely when its image admits a based contraction. -/
theorem range_projection (f : C(X, Y)) (x : X) (n : ℕ) [NeZero n] :
    (piMap (N := Fin n) (projection f x) (x := basepoint f x) rfl).range =
      (piMap (N := Fin n) f (x := x) rfl).ker := by
  ext a
  constructor
  · rintro ⟨⟨b⟩, rfl⟩
    apply Quotient.sound
    apply homotopic_iff_joined.mpr
    let z := cubeFiber f x n b
    exact ⟨⟨z.val.2, z.2.1, z.2.2⟩⟩
  · induction a using Quotient.inductionOn with | _ a =>
    intro ha
    obtain ⟨p⟩ := (homotopic_iff_joined (a := mapLoop f rfl a) (b := GenLoop.const)).mp
      (Quotient.exact ha)
    exact ⟨⟦(cubeFiber f x n).symm (fiberPoint (cubeMap f x n) p)⟧, rfl⟩

/-- Injectivity in degree (n) and surjectivity in degree (n+1) force the (n)-th
homotopy group of the fiber to vanish. -/
theorem subsingleton_pi_fiber (f : C(X, Y)) (x : X) (n : ℕ) [NeZero n]
    (hi : Function.Injective (piMap (N := Fin n) f (x := x) rfl))
    (hs : Function.Surjective (piMap (N := Fin (n+1)) f (x := x) rfl)) :
    Subsingleton (π_ n (Space f (f x)) (basepoint f x)) := by
  let p := piMap (N := Fin n) (projection f x) (x := basepoint f x) rfl
  have h (a) : p a = 1 := by
    have hmem : p a ∈ p.range := ⟨a, rfl⟩
    rw [show p.range = _ from range_projection f x n] at hmem
    exact hi (hmem.trans (map_one _).symm)
  exact ⟨fun a b ↦ injective_projection f x n hs ((h a).trans (h b).symm)⟩

/-- When the two adjacent target groups vanish, projection induces an isomorphism. -/
def piFiberEquiv (f : C(X, Y)) (x : X) (n : ℕ) [NeZero n]
    [Subsingleton (π_ n Y (f x))] [Subsingleton (π_ (n+1) Y (f x))] :
    π_ n (Space f (f x)) (basepoint f x) ≃* π_ n X x := by
  apply MulEquiv.ofBijective (piMap (N := Fin n) (projection f x) (x := basepoint f x) rfl)
  refine ⟨injective_projection f x n (fun a ↦ ⟨1, Subsingleton.elim ..⟩), fun a ↦ ?_⟩
  change a ∈ (piMap (N := Fin n) (projection f x) (x := basepoint f x) rfl).range
  rw [range_projection]
  exact Subsingleton.elim _ _

end
end Submission.Lib.PrincipalDelooping

/-! Lifting compact cubes to a principal bundle by gluing lifts on rectangular boxes. -/
namespace Submission.Lib.PrincipalDelooping
open Set Function Topology BoxIntegral
open scoped unitInterval
noncomputable section

variable {G E B : Type*} [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
variable [Group G] [MulAction G E] [ContinuousSMul G E]

/-- The action, division on pairs in one fiber, and local sections of a principal bundle. -/
structure Principal (G : Type*) [TopologicalSpace G] [Group G] {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] (p : C(E, B)) where
  smul_proj : ∀ g : G, ∀ e, p (g • e) = p e
  div : C({z : E × E // p z.1 = p z.2}, G)
  div_smul : ∀ z, div z • z.val.2 = z.val.1
  free : ∀ (g : G) (e : E), g • e = e → g = 1
  sections : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ s : C(U, E), ∀ u, p (s u) = u.val

variable {p : C(E, B)} (P : Principal G p)

namespace Principal
variable {ι : Type*} [Fintype ι]

private def clamp (l u z : ι → ℝ) (i : ι) := max (l i) (min (u i) (z i))

omit [Fintype ι] in
private theorem continuous_clamp (l u : ι → ℝ) : Continuous (clamp l u) :=
  continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))

/-- A lift on a rectangle, extended constantly in each coordinate beyond its faces. -/
private def LiftBox (p : C(E, B)) (f : C(ι → ℝ, B)) (l u : ι → ℝ) :=
  ∃ g : C(ι → ℝ, E), ∀ z, p (g z) = f (clamp l u z)

include P

omit [Fintype ι] in
private theorem liftBox_glue [DecidableEq ι] (f : C(ι → ℝ, B)) (l u : ι → ℝ)
    (i : ι) (m : ℝ) (hl : l i ≤ m) (hu : m ≤ u i)
    (h₁ : LiftBox p f l (update u i m)) (h₂ : LiftBox p f (update l i m) u) :
    LiftBox p f l u := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  let r (z : ι → ℝ) := update z i m
  have hr : Continuous r := continuous_pi fun j ↦ by
    by_cases h : j = i <;> simp [r, h, continuous_apply, continuous_const]
  have left (z : ι → ℝ) (hz : z i ≤ m) : clamp l (update u i m) z = clamp l u z := by
    funext j
    by_cases h : j = i
    · subst j
      simp [clamp, min_eq_right hz, min_eq_right (hz.trans hu)]
    · simp [clamp, update_of_ne h]
  have right (z : ι → ℝ) (hz : m ≤ z i) : clamp (update l i m) u z = clamp l u z := by
    funext j
    by_cases h : j = i
    · subst j
      simp [clamp, max_eq_right (le_min hu hz), max_eq_right (hl.trans (le_min hu hz))]
    · simp [clamp, update_of_ne h]
  have hpr (z) : p (a (r z)) = p (b (r z)) := by
    rw [ha, hb, left _ (by simp [r]), right _ (by simp [r])]
  let d : C(ι → ℝ, G) := P.div.comp
    ⟨fun z ↦ ⟨(a (r z), b (r z)), hpr z⟩,
      ((a.continuous.comp hr).prodMk (b.continuous.comp hr)).subtype_mk hpr⟩
  let g (z : ι → ℝ) := if z i ≤ m then a z else d z • b z
  have hseam (z : ι → ℝ) (hz : z i = m) : d z • b z = a z := by
    have he : r z = z := by simp [r, ← hz]
    have hf : d z • b (r z) = a (r z) :=
      P.div_smul ⟨(a (r z), b (r z)), hpr z⟩
    rwa [he] at hf
  refine ⟨⟨g, Continuous.if_le a.continuous
    (d.continuous.smul b.continuous) (continuous_apply i) continuous_const (fun z hz ↦ (hseam z hz).symm)⟩, fun z ↦ ?_⟩
  change p (if z i ≤ m then a z else d z • b z) = _
  split_ifs with h
  · rw [ha, left _ h]
  · rw [P.smul_proj, hb, right _ (le_of_not_ge h)]

private theorem liftBox_center (f : C(ι → ℝ, B)) (J : Box ι)
    (hs : ∀ s, LiftBox p f (J.splitCenterBox s).lower (J.splitCenterBox s).upper) :
    LiftBox p f J.lower J.upper := by
  classical
  let mid (i : ι) := (J.lower i + J.upper i) / 2
  let lo (r : Finset ι) (w : Set ι) (i : ι) := if i ∉ r ∧ i ∈ w then mid i else J.lower i
  let hi (r : Finset ι) (w : Set ι) (i : ι) := if i ∉ r ∧ i ∉ w then mid i else J.upper i
  have H (r : Finset ι) (w : Set ι) : LiftBox p f (lo r w) (hi r w) := by
    induction r using Finset.induction_on generalizing w with
    | empty =>
      convert hs w using 2
      · funext i
        by_cases h : i ∈ w <;> simp [lo, Box.splitCenterBox, Set.piecewise, h, mid]
      · funext i
        by_cases h : i ∈ w <;> simp [hi, Box.splitCenterBox, Set.piecewise, h, mid]
    | @insert i r hir ih =>
      have hl : lo (insert i r) w i ≤ mid i := by simp [lo, mid]; linarith [J.lower_le_upper i]
      have hu : mid i ≤ hi (insert i r) w i := by simp [hi, mid]; linarith [J.lower_le_upper i]
      apply liftBox_glue P f _ _ i (mid i) hl hu
      · convert ih (w \ {i}) using 1 <;> funext j <;> by_cases h : j = i <;>
          simp [lo, hi, update, h, hir]
      · convert ih (insert i w) using 1 <;> funext j <;> by_cases h : j = i <;>
          simp [lo, hi, update, h, hir]
  simpa [lo, hi] using H Finset.univ ∅

theorem lift_box (f : C(ι → ℝ, B)) (J : Box ι) :
    ∃ g : C(ι → ℝ, E), ∀ z ∈ Box.Icc J, p (g z) = f z := by
  have H : LiftBox p f J.lower J.upper := by
    induction J using Box.subbox_induction_on' with
    | H_ind J _ ih => exact liftBox_center P f J ih
    | H_nhds z hz =>
      obtain ⟨U, hU, hzU, s, hs⟩ := P.sections (f z)
      refine ⟨f ⁻¹' U, mem_nhdsWithin_of_mem_nhds ((hU.preimage f.continuous).mem_nhds hzU),
        fun K _ _ _ hKU _ ↦ ?_⟩
      let k := clamp K.lower K.upper
      have hk (t) : k t ∈ Box.Icc K := ⟨fun i ↦ le_max_left _ _, fun i ↦
        max_le (K.lower_le_upper i) (min_le_left ..)⟩
      let m : C(ι → ℝ, U) := ⟨fun t ↦ ⟨f (k t), hKU (hk t)⟩,
        (f.continuous.comp (continuous_clamp _ _)).subtype_mk _⟩
      exact ⟨s.comp m, fun t ↦ hs (m t)⟩
  obtain ⟨g, hg⟩ := H
  refine ⟨g, fun z hz ↦ (hg z).trans (congrArg f (funext fun i ↦ ?_))⟩
  exact (congrArg (max (J.lower i)) (min_eq_right (hz.2 i))).trans (max_eq_right (hz.1 i))

theorem lift_cube {n : ℕ} (f : C(Fin n → I, B)) :
    ∃ g : C(Fin n → I, E), ∀ z, p (g z) = f z := by
  let J : Box (Fin n) := ⟨0, 1, by simp⟩
  let c : C((Fin n → ℝ), Fin n → I) :=
    ⟨fun z i ↦ Set.projIcc 0 1 zero_le_one (z i), by fun_prop⟩
  obtain ⟨g, hg⟩ := lift_box P (f.comp c) J
  let k : C((Fin n → I), Fin n → ℝ) := ⟨fun z i ↦ z i, by fun_prop⟩
  refine ⟨g.comp k, fun z ↦ (hg (k z) ⟨fun i ↦ (z i).2.1, fun i ↦ (z i).2.2⟩).trans ?_⟩
  exact congrArg f (funext fun i ↦ Set.projIcc_of_mem zero_le_one (z i).2)

end Principal
end
end Submission.Lib.PrincipalDelooping

/-! A retraction onto the top and the vertical faces of a cube. -/
namespace Submission.Lib.PrincipalDelooping
open scoped unitInterval
open Set
noncomputable section

abbrev Cylinder (n : ℕ) := I × (Fin n → I)

def cap (n : ℕ) : Set (Cylinder n) := {z | z.1 = 1 ∨ z.2 ∈ Cube.boundary (Fin n)}

/-- Radial projection from a point outside the cube onto the top and sides. -/
theorem retract_cap (n : ℕ) : ∃ r : C(Cylinder n, Cylinder n),
    (∀ z, r z ∈ cap n) ∧ ∀ z ∈ cap n, r z = z := by
  let a : Fin (n+1) → Cylinder n → ℝ := Fin.cons (fun z ↦ ((z.1 : ℝ) + 1) / 2)
    (fun i z ↦ |2 * (z.2 i : ℝ) - 1|)
  have ha (i) : Continuous (a i) := by
    cases i using Fin.cases <;> simp [a] <;> fun_prop
  let d (z : Cylinder n) := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i z)
  have hd : Continuous d := Continuous.finset_sup'_apply _ (fun i _ ↦ ha i)
  have le (i) (z : Cylinder n) : a i z ≤ d z := Finset.le_sup' (fun j ↦ a j z) (Finset.mem_univ i)
  have dt (z : Cylinder n) : ((z.1 : ℝ) + 1) / 2 ≤ d z := le 0 z
  have du (z : Cylinder n) (i) : |2 * (z.2 i : ℝ) - 1| ≤ d z := le i.succ z
  have dpos (z) : 0 < d z := by linarith [(z.1).2.1, dt z]
  have done (z) : d z ≤ 1 := by
    apply Finset.sup'_le
    intro i _
    cases i using Fin.cases with
    | zero => change ((z.1 : ℝ) + 1)/2 ≤ 1; linarith [z.1.2.2]
    | succ i =>
      change |2 * (z.2 i : ℝ) - 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith [(z.2 i).2.1, (z.2 i).2.2]
  let t (z : Cylinder n) : I := ⟨((z.1 : ℝ) + 1) / d z - 1, by
    constructor
    · rw [sub_nonneg, le_div_iff₀ (dpos z)]; linarith [done z, z.1.2.1]
    · rw [sub_le_iff_le_add, div_le_iff₀ (dpos z)]; linarith [dt z]⟩
  let u (z : Cylinder n) (i : Fin n) : I := ⟨((2 * (z.2 i : ℝ) - 1) / d z + 1) / 2, by
    have h := abs_le.mp (du z i)
    have l : -1 ≤ (2 * (z.2 i : ℝ) - 1) / d z := (le_div_iff₀ (dpos z)).mpr (by linarith [h.1])
    have r : (2 * (z.2 i : ℝ) - 1) / d z ≤ 1 := (div_le_iff₀ (dpos z)).mpr (by linarith [h.2])
    constructor <;> linarith⟩
  let r : C(Cylinder n, Cylinder n) := ⟨fun z ↦ (t z, u z), by
    dsimp [t, u]
    fun_prop (disch := exact fun z ↦ (dpos z).ne')⟩
  refine ⟨r, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ a i z)
    change d z = a i z at h
    cases i using Fin.cases with
    | zero =>
      left
      apply Subtype.ext
      change ((z.1 : ℝ) + 1) / d z - 1 = 1
      change d z = ((z.1 : ℝ) + 1)/2 at h
      rw [sub_eq_iff_eq_add, div_eq_iff (dpos z).ne']
      linarith
    | succ i =>
      right
      refine ⟨i, ?_⟩
      change d z = |2 * (z.2 i : ℝ) - 1| at h
      rcases le_total (2 * (z.2 i : ℝ) - 1) 0 with hneg | hpos
      · left
        apply Subtype.ext
        change ((2 * (z.2 i : ℝ) - 1) / d z + 1) / 2 = 0
        rw [abs_of_nonpos hneg] at h
        have hq : (2 * (z.2 i : ℝ) - 1) / d z = -1 := (div_eq_iff (dpos z).ne').mpr (by linarith)
        rw [hq]; norm_num
      · right
        apply Subtype.ext
        change ((2 * (z.2 i : ℝ) - 1) / d z + 1) / 2 = 1
        rw [abs_of_nonneg hpos] at h
        rw [← h, div_self (dpos z).ne']; norm_num
  · have hd1 : d z = 1 := by
      apply le_antisymm (done z)
      rcases hz with ht | ⟨i, hi | hi⟩
      · simpa [ht] using dt z
      · have h := du z i; norm_num [hi] at h; exact h
      · have h := du z i; norm_num [hi] at h; exact h
    apply Prod.ext
    · apply Subtype.ext
      simp [r, t, hd1]
    · funext i
      apply Subtype.ext
      simp [r, u, hd1]
end
end Submission.Lib.PrincipalDelooping

namespace Submission.Lib.PrincipalDelooping
open scoped unitInterval Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}

/-- Interchange the path variable and the cube variables of a cube of loops. -/
def loopShift (n : ℕ) (x : X) :
    GenLoop (Fin n) (Path x x) (Path.refl x) ≃ₜ GenLoop (Fin (n+1)) X x where
  toFun a := ⟨⟨fun z ↦ a (fun i ↦ z i.succ) (z 0), by fun_prop⟩, by
    rintro z ⟨i, h⟩
    cases i using Fin.cases with
    | zero => rcases h with h | h <;> simp [h]
    | succ i =>
      exact congrArg (fun p : Path x x ↦ p (z 0)) (a.2 _ ⟨i, h⟩)⟩
  invFun b := ⟨⟨fun u ↦ {
    toFun := fun t ↦ b (Fin.cons t u)
    continuous_toFun := by fun_prop
    source' := b.2 _ ⟨0, Or.inl (Fin.cons_zero ..)⟩
    target' := b.2 _ ⟨0, Or.inr (Fin.cons_zero ..)⟩ },
    Path.continuous_uncurry_iff.mp (by change Continuous fun z : (Fin n → I) × I ↦ b (Fin.cons z.2 z.1); fun_prop)⟩, by
      rintro u ⟨i, hi⟩
      ext t
      exact b.2 _ ⟨i.succ, by simpa using hi⟩⟩
  left_inv a := by
    ext u t
    change a (fun i ↦ Fin.cons (α := fun _ ↦ I) t u i.succ) (Fin.cons (α := fun _ ↦ I) t u 0) = a u t
    simp
  right_inv b := by ext u; exact congrArg b (Fin.cons_self_tail u)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    dsimp
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (GenLoop (Fin (n+1)) X x × (Fin n → I)) × I ↦ z.1.1 (Fin.cons z.2 z.1.2)
    fun_prop

def piLoopShift (n : ℕ) [NeZero n] (x : X) :
    π_ n (Path x x) (Path.refl x) ≃* π_ (n+1) X x where
  toEquiv := Quotient.congr (loopShift n x).toEquiv (fun a b ↦ by
    change GenLoop.Homotopic a b ↔ GenLoop.Homotopic _ _
    rw [homotopic_iff_joined, homotopic_iff_joined]
    exact ⟨fun h ↦ h.map (loopShift n x).continuous,
      fun h ↦ by simpa using h.map (loopShift n x).symm.continuous⟩)
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    refine (congrArg _ (HomotopyGroup.mul_spec (i := (0 : Fin n)) (p := a) (q := b))).trans ?_
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := (0 : Fin n).succ)
      (p := loopShift n x a) (q := loopShift n x b)).symm
    change (⟦loopShift n x (GenLoop.transAt 0 b a)⟧ : π_ (n+1) X x) =
      ⟦GenLoop.transAt (0 : Fin n).succ (loopShift n x b) (loopShift n x a)⟧
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    intro z
    change GenLoop.transAt 0 b a (fun i ↦ z i.succ) (z 0) = _
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    have same (v : GenLoop (Fin n) (Path x x) (Path.refl x)) (t : I) :
        v (Function.update (fun i ↦ z i.succ) 0 t) (z 0) =
          loopShift n x v (Function.update z (0 : Fin n).succ t) := by
      change _ = v (fun i ↦ Function.update z (0 : Fin n).succ t i.succ)
        (Function.update z (0 : Fin n).succ t 0)
      rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
      congr 2
      funext i
      by_cases h : i = 0
      · subst i; simp
      · have h' : i.succ ≠ (0 : Fin n).succ := fun eq ↦ h (Fin.succ_inj.mp eq)
        rw [Function.update_of_ne h, Function.update_of_ne h']
    split_ifs <;> apply same 
end
end Submission.Lib.PrincipalDelooping

/-! Comparison of the fiber of an orbit inclusion with the loop space of the base. -/
namespace Submission.Lib.PrincipalDelooping
open scoped unitInterval Topology
open Submission.Lib.PathFiber

noncomputable section
namespace Principal
variable {G E B : Type*} [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
variable [Group G] [MulAction G E] [ContinuousSMul G E] {p : C(E,B)}
variable (P : Principal G p) (e : E)

def orbit (G : Type*) [TopologicalSpace G] [Group G] {E : Type*} [TopologicalSpace E]
    [MulAction G E] [ContinuousSMul G E] (e : E) : C(G,E) := ⟨fun g ↦ g • e, by fun_prop⟩

abbrev OrbitFiber := Space (orbit G e) (orbit G e 1)
abbrev orbitBase := basepoint (orbit G e) 1

include P in
theorem orbit_injective : Function.Injective (orbit G e) := by
  intro g h eq
  change g • e = h • e at eq
  exact (inv_mul_eq_one.mp (P.free (h⁻¹ * g) e (by rw [mul_smul, eq, inv_smul_smul]))).symm

/-- Projection of a path in the total space with both endpoints in the base orbit. -/
def projectPath : C(OrbitFiber (G := G) e, Path (p e) (p e)) :=
  ⟨fun z ↦ {
    toFun := fun t ↦ p (z.val.2 t)
    continuous_toFun := p.continuous.comp z.val.2.continuous
    source' := (congrArg p z.2.1).trans (P.smul_proj _ _)
    target' := (congrArg p z.2.2).trans (P.smul_proj _ _) },
   Path.continuous_uncurry_iff.mp (by
     change Continuous fun z : OrbitFiber (G := G) e × I ↦ p (z.1.val.2 z.2)
     fun_prop)⟩

theorem projectPath_base : projectPath P e (orbitBase (G := G) e) = Path.refl (p e) := by
  ext t
  exact P.smul_proj 1 e

variable {n : ℕ}

/-- Package a family of lifted paths whose starting points lie in the base orbit. -/
private def makeFamily (L : C(I × Cylinder n, E))
    (h0 : ∀ s u, p (L (s, 0, u)) = p e)
    (hcap : ∀ s z, z ∈ cap n → L (s,z) = orbit G e 1) :
    C(I, GenLoop (Fin n) (OrbitFiber (G := G) e) (orbitBase e)) := by
  let d (s : I) (u : Fin n → I) := P.div ⟨(L (s, 0, u), e), h0 s u⟩
  have hd (s u) : orbit G e (d s u) = L (s, 0, u) := P.div_smul _
  refine ⟨fun s ↦ ⟨⟨fun u ↦ ⟨(d s u, ⟨fun t ↦ L (s,t,u), by fun_prop⟩),
      (hd s u).symm, hcap _ _ (Or.inl rfl)⟩, ?_⟩, ?_⟩, ?_⟩
  · apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact P.div.continuous.comp ((by fun_prop : Continuous fun u : Fin n → I ↦ (L (s,0,u), e)).subtype_mk (h0 s))
    · apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp
      fun_prop
  · intro u hu
    apply Subtype.ext
    exact Prod.ext (orbit_injective P e ((hd s u).trans (hcap _ _ (Or.inr hu))))
      (ContinuousMap.ext fun t ↦ hcap _ _ (Or.inr hu))
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply P.div.continuous.comp
      apply Continuous.subtype_mk
      fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      dsimp
      fun_prop

include P in
private theorem double_lift (f : C(I × Cylinder n, B)) :
    ∃ L : C(I × Cylinder n, E), ∀ z, p (L z) = f z := by
  let cn : C((Fin (n+2) → I), I × Cylinder n) :=
    ⟨fun z ↦ (z 0, z (0 : Fin (n+1)).succ, fun i ↦ z i.succ.succ), by fun_prop⟩
  let un : C(I × Cylinder n, Fin (n+2) → I) :=
    ⟨fun z ↦ Fin.cons z.1 (Fin.cons z.2.1 z.2.2), by fun_prop⟩
  obtain ⟨l, hl⟩ := P.lift_cube (f.comp cn)
  refine ⟨l.comp un, fun z ↦ (hl (un z)).trans (congrArg f ?_)⟩
  rcases z with ⟨s,t,u⟩
  simp only [cn, un, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ]

/-- Any path of cubes of loops in the base lifts to a path of cubes of paths in the total space. -/
theorem lift_family (a : C(I, GenLoop (Fin n) (Path (p e) (p e)) (Path.refl (p e)))) :
    ∃ l : C(I, GenLoop (Fin n) (OrbitFiber (G := G) e) (orbitBase e)),
      ∀ s, mapLoop (projectPath P e) (projectPath_base P e) (l s) = a s := by
  let q : C(I × Cylinder n, B) := ⟨fun z ↦ a z.1 z.2.2 z.2.1, by fun_prop⟩
  have qcap (s z) (hz : z ∈ cap n) : q (s,z) = p e := by
    rcases hz with ht | hu
    · change a s z.2 z.1 = _
      rw [ht, Path.target]
    · exact congrArg (fun v : Path (p e) (p e) ↦ v z.1) ((a s).2 _ hu)
  obtain ⟨l, hl⟩ := double_lift P q
  obtain ⟨r, hr, hfix⟩ := retract_cap n
  have hr' (z : I × Cylinder n) : p (orbit G e 1) = p (l (z.1, r z.2)) :=
    (P.smul_proj _ _).trans ((hl _).trans (qcap _ _ (hr _))).symm
  let corr : C(I × Cylinder n, G) := P.div.comp
    ⟨fun z ↦ ⟨(orbit G e 1, l (z.1, r z.2)), hr' z⟩, by
      apply Continuous.subtype_mk
      fun_prop⟩
  let L : C(I × Cylinder n,E) := ⟨fun z ↦ corr z • l z, corr.continuous.smul l.continuous⟩
  have hL (z) : p (L z) = q z := (P.smul_proj _ _).trans (hl z)
  have hLcap (s z) (h : z ∈ cap n) : L (s,z) = orbit G e 1 := by
    have he : corr (s,z) • l (s,r z) = orbit G e 1 := P.div_smul ⟨_, hr' (s,z)⟩
    rwa [hfix _ h] at he
  let l' := makeFamily P e L (fun s u ↦ (hL _).trans (a s u).source) hLcap
  exact ⟨l', fun s ↦ GenLoop.ext _ _ fun u ↦ Path.ext (funext fun t ↦ hL _)⟩

/-- Two lifts of the same cube of loops are joined through lifts, by contracting the
difference of the lifts to its value at the common endpoint. -/
theorem joined_lifts {a b : GenLoop (Fin n) (OrbitFiber (G := G) e) (orbitBase e)}
    (h : mapLoop (projectPath P e) (projectPath_base P e) a =
      mapLoop (projectPath P e) (projectPath_base P e) b) : Joined a b := by
  let A : C(Cylinder n, E) := ⟨fun z ↦ (a z.2).val.2 z.1, by fun_prop⟩
  let B' : C(Cylinder n, E) := ⟨fun z ↦ (b z.2).val.2 z.1, by fun_prop⟩
  have hab (z) : p (A z) = p (B' z) :=
    congrArg (fun v : GenLoop (Fin n) (Path (p e) (p e)) (Path.refl (p e)) ↦ v z.2 z.1) h
  let d : C(Cylinder n, G) := P.div.comp
    ⟨fun z ↦ ⟨(A z, B' z), hab z⟩, (A.continuous.prodMk B'.continuous).subtype_mk hab⟩
  have hd (z) : d z • B' z = A z := P.div_smul ⟨(A z, B' z), hab z⟩
  have hcap (c : GenLoop (Fin n) (OrbitFiber (G := G) e) (orbitBase e)) (z : Cylinder n)
      (hz : z ∈ cap n) : (c z.2).val.2 z.1 = orbit G e 1 := by
    rcases hz with ht | hu
    · rw [ht]; exact (c _).2.2
    · exact congrArg (fun v : OrbitFiber (G := G) e ↦ v.val.2 z.1) (c.2 _ hu)
  have dcap (z) (hz : z ∈ cap n) : d z = 1 :=
    P.free (d z) (B' z) ((hd z).trans ((hcap a z hz).trans (hcap b z hz).symm))
  let w (s : I) (z : Cylinder n) : Cylinder n := (max s z.1, z.2)
  let L : C(I × Cylinder n,E) := ⟨fun z ↦ d (w z.1 z.2) • B' z.2, by dsimp [w]; fun_prop⟩
  have hLcap (s z) (h : z ∈ cap n) : L (s,z) = orbit G e 1 := by
    have h' : w s z ∈ cap n := h.imp (fun ht ↦ by simp [w, ht, show s ≤ 1 from le_top]) id
    change d _ • B' z = _
    rw [dcap _ h', one_smul]
    exact hcap b z h
  have h0 (s u) : p (L (s,0,u)) = p e :=
    (P.smul_proj _ _).trans ((congrArg p (b u).2.1).trans (P.smul_proj _ _))
  let F := makeFamily P e L h0 hLcap
  have hf (s u t) : (F s u).val.2 t = d (w s (t,u)) • B' (t,u) := rfl
  have ex (s) (c : GenLoop (Fin n) (OrbitFiber (G := G) e) (orbitBase e))
      (hh : ∀ u t, (F s u).val.2 t = (c u).val.2 t) : F s = c := by
    apply GenLoop.ext
    intro u
    apply Subtype.ext
    exact Prod.ext (orbit_injective P e ((F s u).2.1.symm.trans ((hh u 0).trans (c u).2.1)))
      (ContinuousMap.ext (hh u))
  refine ⟨⟨F, ex _ a (fun u t ↦ ?_), ex _ b (fun u t ↦ ?_)⟩⟩
  · simpa [hf, w, A, max_eq_right (show 0 ≤ t from bot_le)] using hd (t,u)
  · rw [hf, dcap _ (Or.inl (max_eq_left (show t ≤ 1 from le_top))), one_smul]
    rfl

/-- Projecting the path induces a bijection on cubical homotopy classes. -/
theorem projectPath_bijective (n : ℕ) [NeZero n] :
    Function.Bijective (piMap (N := Fin n) (projectPath P e) (projectPath_base P e)) := by
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨q⟩ := homotopic_iff_joined.mp (Quotient.exact h)
    obtain ⟨l, hl⟩ := lift_family P e q.toContinuousMap
    apply Quotient.sound
    apply homotopic_iff_joined.mpr
    refine (joined_lifts P e ((hl 0).trans q.source).symm).trans ?_
    exact (show Joined (l 0) (l 1) from ⟨⟨l, rfl, rfl⟩⟩).trans
      (joined_lifts P e ((hl 1).trans q.target))
  · rintro ⟨a⟩
    obtain ⟨l, hl⟩ := lift_family P e (ContinuousMap.const I a)
    exact ⟨⟦l 0⟧, congrArg Quotient.mk'' (hl 0)⟩
end Principal
end
end Submission.Lib.PrincipalDelooping

namespace Submission.Lib.PrincipalDelooping

open scoped unitInterval Topology
open Set Submission.Lib.PathFiber
noncomputable section

/-- An unbased contraction suffices to identify any two based cubical classes. -/
theorem subsingleton_pi_contractible {E : Type*} [TopologicalSpace E] [ContractibleSpace E]
    (n : ℕ) (e : E) : Subsingleton (π_ n E e) := by
  obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic E).mp inferInstance
  obtain ⟨r, hr, hfix⟩ := retract_cap n
  let v (u : Fin n → I) := r (0,u)
  have hv (u) (hu : u ∈ Cube.boundary (Fin n)) : v u = (0,u) := hfix _ (Or.inr hu)
  let b : GenLoop (Fin n) E e := ⟨⟨fun u ↦ H ((v u).1, e), by dsimp [v]; fun_prop⟩,
    fun u hu ↦ (congrArg (fun z : Cylinder n ↦ H (z.1,e)) (hv u hu)).trans (H.apply_zero e)⟩
  have hb (a : GenLoop (Fin n) E e) : GenLoop.Homotopic a b := by
    refine ⟨{
      toFun := fun z ↦ H (Icc.convexComb 0 (v z.2).1 z.1,
        a (fun i ↦ Icc.convexComb (z.2 i) ((v z.2).2 i) z.1))
      continuous_toFun := by dsimp [v]; fun_prop
      map_zero_left := fun u ↦ by simp
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro u
      simp only [Icc.convexComb_one]
      change H ((v u).1, a (v u).2) = H ((v u).1, e)
      rcases hr (0,u) with ht | hu
      · change (v u).1 = 1 at ht
        rw [ht, H.apply_one, H.apply_one]; rfl
      · exact congrArg (fun z ↦ H ((v u).1, z)) (a.2 _ hu)
    · intro t u hu
      dsimp only [ContinuousMap.coe_mk]
      simp only [hv u hu, Icc.convexComb_eq]
      exact H.apply_zero _
  exact ⟨by rintro ⟨a⟩ ⟨a'⟩; exact Quotient.sound ((hb a).trans (hb a').symm)⟩

namespace Principal
variable {G E B : Type*} [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
variable [Group G] [MulAction G E] [ContinuousSMul G E] {p : C(E,B)}
variable (P : Principal G p) (e : E)

include P

omit [ContinuousSMul G E] in
theorem surjective : Function.Surjective p := by
  intro b
  obtain ⟨_, _, hb, s, hs⟩ := P.sections b
  exact ⟨s ⟨b,hb⟩, hs _⟩

theorem projectPath_surjective : Function.Surjective (projectPath P e) := by
  intro q
  let a : GenLoop (Fin 0) (Path (p e) (p e)) (Path.refl (p e)) :=
    ⟨ContinuousMap.const _ q, fun _ ⟨i,_⟩ ↦ i.elim0⟩
  obtain ⟨l, hl⟩ := P.lift_family e (ContinuousMap.const I a)
  exact ⟨l 0 0, congrArg (fun v : GenLoop (Fin 0) _ _ ↦ v 0) (hl 0)⟩

/-- A principal bundle with simply connected total space and path-connected structure
group has simply connected base. -/
theorem simplyConnected_base [PathConnectedSpace G] [SimplyConnectedSpace E] :
    SimplyConnectedSpace B := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨P.surjective.pathConnectedSpace p.continuous, fun b q ↦ ?_⟩
  obtain ⟨e, rfl⟩ := P.surjective b
  have := pathConnected_fiber (orbit G e) 1
  have : PathConnectedSpace (Path (p e) (p e)) :=
    (P.projectPath_surjective e).pathConnectedSpace (P.projectPath e).continuous
  obtain ⟨h⟩ := PathConnectedSpace.joined q (Path.refl (p e))
  exact ⟨{
    toFun := fun z ↦ h z.1 z.2
    continuous_toFun := by fun_prop
    map_zero_left := fun t ↦ congrArg (fun v : Path (p e) (p e) ↦ v t) h.source
    map_one_left := fun t ↦ congrArg (fun v : Path (p e) (p e) ↦ v t) h.target
    prop' := fun s t ht ↦ by rcases ht with ht | ht <;> subst t <;> simp }⟩

/-- Dimension shift for a principal bundle with contractible total space. -/
def piSucc [ContractibleSpace E] (n : ℕ) [NeZero n] :
    π_ (n+1) B (p e) ≃* π_ n G 1 := by
  have := subsingleton_pi_contractible n (orbit G e 1)
  have := subsingleton_pi_contractible (n+1) (orbit G e 1)
  exact (piLoopShift n (p e)).symm.trans
    ((MulEquiv.ofBijective (piMap (P.projectPath e) (P.projectPath_base e))
      (P.projectPath_bijective e n)).symm.trans (piFiberEquiv (orbit G e) 1 n))

end Principal
end
end Submission.Lib.PrincipalDelooping

namespace Submission.Lib.PrincipalDelooping
open Set Topology Filter
noncomputable section

variable (G E : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace E] [MulAction G E]

/-- An equivariant group coordinate on an open invariant part of the total space. -/
structure ActionChart where
  dom : Set E
  isOpen_dom : IsOpen dom
  invariant : ∀ g : G, ∀ x ∈ dom, g • x ∈ dom
  coord : E → G
  continuousOn : ContinuousOn coord dom
  equivariant : ∀ g : G, ∀ x ∈ dom, coord (g • x) = g * coord x

variable {G E} {B : Type*} [TopologicalSpace B] [IsTopologicalGroup G] [ContinuousSMul G E]

/-- An open quotient by orbits is principal when equivariant charts cover the total space. -/
def principalOfCharts (p : C(E,B)) (hp : IsOpenQuotientMap p)
    (orbit_eq : ∀ x y : E, p x = p y ↔ ∃ g : G, g • y = x)
    (cover : ∀ x : E, ∃ c : ActionChart G E, x ∈ c.dom) : Principal G p := by
  classical
  let D := {z : E × E // p z.1 = p z.2}
  let d (z : D) := ((orbit_eq _ _).mp z.property).choose
  have hd (z : D) : d z • z.val.2 = z.val.1 := ((orbit_eq _ _).mp z.property).choose_spec
  have hpact (g : G) (x : E) : p (g • x) = p x := (orbit_eq _ _).mpr ⟨g,rfl⟩
  have hfree (g : G) (x : E) (h : g • x = x) : g = 1 := by
    obtain ⟨c,hx⟩ := cover x
    have h' := c.equivariant g x hx
    rw [h] at h'
    exact mul_right_cancel (h'.symm.trans (one_mul _).symm)
  refine ⟨hpact, ⟨d, ?_⟩, hd, hfree, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨c, hz⟩ := cover z.val.2
    have hz' : z.val.1 ∈ c.dom := hd z ▸ c.invariant _ _ hz
    have h₁ : Continuous (fun w : D ↦ w.val.1) := continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous (fun w : D ↦ w.val.2) := continuous_snd.comp continuous_subtype_val
    have h₁' : ContinuousAt (fun w : D ↦ c.coord w.val.1) z :=
      (c.continuousOn.continuousAt (c.isOpen_dom.mem_nhds hz')).comp
        (f := fun w : D ↦ w.val.1) h₁.continuousAt
    have h₂' : ContinuousAt (fun w : D ↦ c.coord w.val.2) z :=
      (c.continuousOn.continuousAt (c.isOpen_dom.mem_nhds hz)).comp
        (f := fun w : D ↦ w.val.2) h₂.continuousAt
    apply (h₁'.mul h₂'.inv).congr_of_eventuallyEq
    filter_upwards [h₂.continuousAt (c.isOpen_dom.mem_nhds hz)] with w hw
    change d w = c.coord w.val.1 * (c.coord w.val.2)⁻¹
    rw [← hd w, c.equivariant _ _ hw, mul_inv_cancel_right]
  · intro b
    choose pick hpick using hp.surjective
    obtain ⟨c, hc⟩ := cover (pick b)
    let s (v : B) : E := (c.coord (pick v))⁻¹ • pick v
    have hs (x : E) (hx : x ∈ c.dom) : s (p x) = (c.coord x)⁻¹ • x := by
      obtain ⟨g,hg⟩ := (orbit_eq _ _).mp (hpick (p x))
      simp [s, ← hg, c.equivariant g x hx, mul_smul]
    refine ⟨p '' c.dom, hp.isOpenMap _ c.isOpen_dom, ⟨pick b, hc, hpick b⟩,
      ⟨fun v ↦ s v.val, (continuousOn_iff_continuous_domRestrict (f := s) (s := p '' c.dom)).mp ?_⟩, fun v ↦ ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      apply ContinuousAt.continuousWithinAt
      apply hp.continuousAt_comp_iff.mp
      have H := ((c.continuousOn.continuousAt (c.isOpen_dom.mem_nhds hx)).inv).smul
        (continuousAt_id (x := x))
      apply H.congr_of_eventuallyEq
      filter_upwards [c.isOpen_dom.mem_nhds hx] with x hx using hs x hx
    · exact (hpact _ _).trans (hpick _)

end
end Submission.Lib.PrincipalDelooping

namespace Submission.Lib.PrincipalDelooping
open Set Topology Filter
open scoped unitInterval
noncomputable section
namespace Classifying
universe u

/-- A labelled point, or a vertex whose only open neighborhood is the entire cone. -/
inductive Label (G : Type*)
| vertex
| mark (g : G)

variable {G : Type*} [TopologicalSpace G]
open Label
local instance : TopologicalSpace (Label G) :=
  .generateFrom {s | ∃ U : Set G, IsOpen U ∧ s = mark '' U}

private theorem isOpen_marks {U : Set G} (hU : IsOpen U) : IsOpen (mark '' U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U,hU,rfl⟩

private theorem continuous_label {X : Type*} [TopologicalSpace X] (f : X → Label G)
    (h : ∀ U : Set G, IsOpen U → IsOpen (f ⁻¹' (mark '' U))) : Continuous f :=
  continuous_generateFrom_iff.mpr fun _ ⟨U,hU,he⟩ ↦ he ▸ h U hU

variable [Group G] [IsTopologicalGroup G]

private def value : Label G → G
| vertex => 1
| mark g => g

omit [IsTopologicalGroup G] in
private theorem continuousAt_value (g : G) : ContinuousAt value (mark g) := by
  apply tendsto_nhds.mpr
  intro U hU hg
  apply Filter.mem_of_superset ((isOpen_marks hU).mem_nhds (Set.mem_image_of_mem mark hg))
  rintro _ ⟨a,ha,rfl⟩
  exact ha

local instance : MulAction G (Label G) where
  smul g z := match z with
    | vertex => vertex
    | mark k => mark (g*k)
  one_smul z := by cases z with
    | vertex => rfl
    | mark k => exact congrArg mark (one_mul k)
  mul_smul g h z := by cases z with
    | vertex => rfl
    | mark k => exact congrArg mark (mul_assoc _ _ _)

omit [Group G] [IsTopologicalGroup G] in
private theorem marked_open : IsOpen (Set.range (@mark G)) := by
  simpa only [Set.image_univ] using isOpen_marks (G := G) isOpen_univ

local instance : ContinuousSMul G (Label G) where
  continuous_smul := by
    apply continuous_label
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨g,l⟩ ⟨k,hk,h⟩
    cases l with
    | vertex => cases h
    | mark a =>
      change mark k = mark (g*a) at h
      have hg : g*a ∈ U := mark.inj h ▸ hk
      have hv : ContinuousAt (fun z : G × Label G ↦ value z.2) (g,mark a) :=
        (continuousAt_value a).comp (f := (Prod.snd : G × Label G → _))
          (x := (g,mark a)) continuous_snd.continuousAt
      have hp : ContinuousAt (fun z : G × Label G ↦ z.1 * value z.2) (g,mark a) :=
        continuous_fst.continuousAt.mul hv
      filter_upwards [hp (hU.mem_nhds hg),
        continuous_snd.continuousAt (marked_open.mem_nhds ⟨a,rfl⟩)] with z hz hmark
      obtain ⟨b,hb⟩ := hmark
      refine ⟨z.1*b, ?_, ?_⟩
      · change z.1 * value z.2 ∈ U at hz
        simpa only [← hb, value] using hz
      · change mark (z.1*b) = z.1 • z.2
        rw [← hb]
        rfl

private def total (G : Type*) [TopologicalSpace G] [Group G] :
    SubMulAction G (ℕ → Label G) where
  carrier := {z | ∃ i, z i ∈ Set.range mark}
  smul_mem' g := by
    rintro z ⟨i,a,ha⟩
    exact ⟨i,g*a, by change mark (g*a) = g • z i; rw [←ha]; rfl⟩

private abbrev Total (G : Type*) [TopologicalSpace G] [Group G] := ↥(total G)

omit [IsTopologicalGroup G] in
private theorem continuous_coord (i : ℕ) : Continuous (fun z : Total G ↦ z.val i) :=
  (continuous_apply i).comp continuous_subtype_val

local instance : ContinuousSMul G (Total G) where
  continuous_smul := (continuous_pi fun i ↦
    continuous_fst.smul ((continuous_coord (G := G) i).comp continuous_snd)).subtype_mk _

private def coordChart (i : ℕ) : ActionChart G (Total G) where
  dom := (fun z : Total G ↦ z.val i) ⁻¹' Set.range mark
  isOpen_dom := marked_open.preimage (continuous_coord i)
  invariant g x := by
    rintro ⟨a,ha⟩
    change mark a = x.val i at ha
    exact ⟨g*a, by change mark (g*a) = g • x.val i; rw [← ha]; rfl⟩
  coord z := value (z.val i)
  continuousOn := by
    rintro x ⟨a,ha⟩
    have hv := continuousAt_value a
    rw [ha] at hv
    exact (hv.comp (f := fun z : Total G ↦ z.val i) (continuous_coord i).continuousAt).continuousWithinAt
  equivariant g x := by
    rintro ⟨a,ha⟩
    change mark a = x.val i at ha
    change value (g • x.val i) = g * value (x.val i)
    rw [←ha]
    rfl

private def q : C(Total G, MulAction.orbitRel.Quotient G (Total G)) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

private def bundle : Principal G (q (G := G)) :=
  principalOfCharts q MulAction.isOpenQuotientMap_quotientMk
    (fun _ _ ↦ Quotient.eq) (fun z ↦ by
      obtain ⟨i,hi⟩ := z.property
      exact ⟨coordChart i, hi⟩)

/-- Each coordinate forgets the input at its own positive time. These times tend to zero. -/
private def cut (i : ℕ) : ℝ := 1 / ((i : ℝ) + 2)

private theorem cut_pos (i : ℕ) : 0 < cut i := by unfold cut; positivity

private theorem cut_lt_one (i : ℕ) : cut i < 1 := by
  unfold cut
  apply (div_lt_iff₀ (by positivity : 0 < (i:ℝ) + 2)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) i]

private def step (t : I) (z : Total G) (i : ℕ) : Label G :=
  if (t:ℝ) < cut i then z.val i else if cut i < (t:ℝ) then mark 1 else vertex

omit [IsTopologicalGroup G] in
private theorem step_mem (t : I) (z : Total G) : ∃ i, step t z i ∈ Set.range mark := by
  by_cases ht : (t:ℝ) = 0
  · obtain ⟨i,hi⟩ := z.property
    exact ⟨i, by simpa [step, ht, cut_pos] using hi⟩
  · obtain ⟨i,hi⟩ := exists_nat_one_div_lt (lt_of_le_of_ne t.property.1 (Ne.symm ht))
    have h : cut i < (t:ℝ) := lt_of_le_of_lt (by
      unfold cut
      apply one_div_le_one_div_of_le (by positivity)
      linarith) hi
    exact ⟨i, by simp [step, h, not_lt_of_gt h]⟩

omit [IsTopologicalGroup G] in
private theorem continuous_step (i : ℕ) :
    Continuous (fun z : I × Total G ↦ step z.1 z.2 i) := by
  apply continuous_label
  intro U hU
  have h₁ := isOpen_lt (continuous_subtype_val.comp (continuous_fst (X := I) (Y := Total G)))
    (continuous_const (y := cut i))
  have h₂ := isOpen_lt (continuous_const (y := cut i))
    (continuous_subtype_val.comp (continuous_fst (X := I) (Y := Total G)))
  have h₃ := (isOpen_marks hU).preimage ((continuous_coord (G := G) i).comp (continuous_snd (X := I)))
  have h₄ := (isOpen_marks hU).preimage (continuous_const (X := I × Total G) (y := mark (1:G)))
  convert (h₁.inter h₃).union (h₂.inter h₄) using 1
  ext z
  by_cases h : (z.1:ℝ) < cut i
  · simp [step, h, not_lt_of_gt h, Function.comp_def]
  · by_cases h' : cut i < (z.1:ℝ)
    · simp [step, h, h', Function.comp_def]
    · simp [step, h, h', Function.comp_def, Set.mem_image]

private def center : Total G :=
  ⟨fun _ ↦ mark 1, ⟨0,1,rfl⟩⟩

local instance : ContractibleSpace (Total G) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨center, ⟨{
    toFun := fun z ↦ ⟨step z.1 z.2, step_mem z.1 z.2⟩
    continuous_toFun := (continuous_pi continuous_step).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    apply Subtype.ext
    funext i
    exact ite_eq_left (cut_pos i)
  · intro z
    apply Subtype.ext
    funext i
    simp [step, center, cut_lt_one, not_lt_of_gt (cut_lt_one i)]

/-- A pointed delooping of any path-connected topological group, in the same universe. -/
theorem exists_delooping (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PathConnectedSpace G] :
    ∃ (B : TopCat.{u}) (b : B), SimplyConnectedSpace B ∧
      ∀ (n : ℕ) [NeZero n], Nonempty (π_ (n+1) B b ≃* π_ n G (1:G)) := by
  refine ⟨TopCat.of (MulAction.orbitRel.Quotient G (Total G)), q center,
    bundle.simplyConnected_base, fun n _ ↦ ⟨bundle.piSucc center n⟩⟩

end Classifying
end
end Submission.Lib.PrincipalDelooping
