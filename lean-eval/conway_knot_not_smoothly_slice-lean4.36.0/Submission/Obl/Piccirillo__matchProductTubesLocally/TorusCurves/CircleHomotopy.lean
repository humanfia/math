-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CircleHomotopy.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CutCylinder

/-! Contractibility of intersection circles on an incompressible torus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Topology Submission.Lib.SquareTubeGeometry

section
variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_parametrizing_loop, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:16-58, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_pi1_endomorphism_map | section | variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]
/-- Triviality of the image of the parametrizing loop gives a free nullhomotopy
of the whole circle map. -/
private theorem nullhomotopic_of_parametrizing_loop {c : C} (q : Path c c)
    (hq : Function.Surjective q)
    (hfib : ∀ s t : unitInterval, q s = q t →
      s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)
    (f : ContinuousMap C Y)
    (h : FundamentalGroup.map f c
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1) :
    f.Homotopic (ContinuousMap.const C (f c)) := by
  have hloop : (q.map f.continuous).Homotopic (Path.refl (f c)) := by
    apply Path.Homotopic.Quotient.exact
    exact congrArg CategoryTheory.End.asHom h
  obtain ⟨H⟩ := hloop
  let Q : ContinuousMap (unitInterval × unitInterval) (unitInterval × C) :=
    (ContinuousMap.id unitInterval).prodMap q.toContinuousMap
  have hQsurj : Function.Surjective Q := by
    rintro ⟨s, z⟩
    obtain ⟨t, rfl⟩ := hq z
    exact ⟨(s, t), rfl⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hQsurj Q.continuous
  have hrespect : ∀ a b, Q a = Q b → H a = H b := by
    rintro ⟨s, u⟩ ⟨t, v⟩ heq
    have hst : s = t := congrArg Prod.fst heq
    have huv : q u = q v := congrArg Prod.snd heq
    subst t
    rcases hfib u v huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp
    · simp
  let K := hQ.lift H.toContinuousMap hrespect
  have hK (s t : unitInterval) : K (s, q t) = H (s, t) :=
    ContinuousMap.congr_fun (hQ.lift_comp H.toContinuousMap hrespect) (s, t)
  refine ⟨{
    toContinuousMap := K
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    obtain ⟨t, rfl⟩ := hq z
    exact (hK 0 t).trans (H.apply_zero t)
  · intro z
    obtain ⟨t, rfl⟩ := hq z
    exact (hK 1 t).trans (H.apply_one t)

end

/-- Free contraction kills the class of every loop, even if the basepoint
moves during the contraction. -/
private theorem map_loop_one {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (f : C(A,Y)) (hf : f.Nullhomotopic) {a : A} (p : Path a a) :
    FundamentalGroup.map f a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  obtain ⟨y,⟨H⟩⟩ := hf
  let q := Path.Homotopic.Quotient.mk (H.evalAt a)
  have h := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)
  have hp : p.map (ContinuousMap.const A y).continuous = Path.refl ((ContinuousMap.const A y) a) := by
    apply Path.ext; rfl
  rw [hp,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl] at h
  change (Path.Homotopic.Quotient.mk (p.map f.continuous)).trans q = q at h
  have hz := congrArg (fun v => Path.Homotopic.Quotient.trans v q.symm) h
  rw [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at hz
  exact congrArg FundamentalGroup.fromPath hz

/-- A π₁-injective map reflects nullhomotopy for free maps of the square
circle. Thus an intersection loop bounding a disk in a meridian annulus
is nullhomotopic on the incompressible torus. -/
theorem nullhomotopic_circle_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(X,Y)) (hj : ∀ x, Injective (FundamentalGroup.map j x)) (f : C(Square,X)) :
    f.Nullhomotopic ↔ (j.comp f).Nullhomotopic := by
  refine ⟨fun h => h.comp_right j, fun h => ?_⟩
  let a := wrapAngle 0
  refine ⟨f a, nullhomotopic_of_parametrizing_loop squareLoop wrapAngle_surjective squareLoop_fiber f ?_⟩
  apply hj _
  rw [map_one]
  exact map_loop_one (j.comp f) h squareLoop

/-- The identity of the square circle has a loop of winding number one. -/
theorem square_id_not_nullhomotopic : ¬ (ContinuousMap.id Square).Nullhomotopic := by
  intro h
  let e := Submission.Lib.SolidTorusSlopes.squareParam
  let A := AddCircle (1:ℝ)
  have he : (e.symm : C(Square,A)).comp ((ContinuousMap.id Square).comp
      (e : C(A,Square))) = ContinuousMap.id A := ContinuousMap.ext e.symm_apply_apply
  have hn := (h.comp_left (e : C(A,Square))).comp_right (e.symm : C(Square,A))
  rw [he] at hn
  let p := AddCircle.zsmulLoop 1 0 1
  have cl := map_loop_one (ContinuousMap.id A) hn p
  have hw := congrArg (AddCircle.windingNumber (p := (1:ℝ))) cl
  change AddCircle.windingNumber (.of (.mk (AddCircle.zsmulLoop 1 0 1))) =
    AddCircle.windingNumber (1 : FundamentalGroup A ((0:ℝ) : AddCircle (1:ℝ))) at hw
  have hw₁ := AddCircle.windingNumber_zsmulLoop (p := (1:ℝ)) 0 1
  have hw₀ : AddCircle.windingNumber (1 : FundamentalGroup A ((0:ℝ) : AddCircle (1:ℝ))) = 0 := by
    simp [AddCircle.windingNumber]
  exact one_ne_zero (hw₁.symm.trans (hw.trans hw₀))

/-- The whole incompressible torus cannot lie in any contractible subset of
the ambient space. -/
theorem torus_not_subset_contractible {X : Type*} [TopologicalSpace X] {S B : Set X}
    (k : S ≃ₜ Torus) (hπ : ∀ x : S, Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x))
    [ContractibleSpace B] : ¬ S ⊆ B := by
  intro h
  let i : C(Square,S) := (k.symm : C(Torus,S)).comp
    ((ContinuousMap.id Square).prodMk (ContinuousMap.const Square (wrapAngle 0)))
  let r : C(S,Square) := ContinuousMap.fst.comp (k : C(S,Torus))
  let v : C(Square,B) := (ContinuousMap.inclusion h).comp i
  have hn := ((id_nullhomotopic B).comp_left v).comp_right (ContinuousMap.subtypeVal B)
  have hi := (nullhomotopic_circle_iff (ContinuousMap.subtypeVal S) hπ i).mpr hn
  have he : r.comp i = ContinuousMap.id Square := by
    apply ContinuousMap.ext
    intro z
    exact congrArg Prod.fst (k.apply_symm_apply (z,wrapAngle 0))
  exact square_id_not_nullhomotopic (he ▸ hi.comp_right r)

/-- For a pair of disks bounding a ball, the ball meets the moving torus in
its partner disk as soon as the rest of that torus is connected and misses
the sphere. -/
theorem partner_ball_intersection {X : Type*} [TopologicalSpace X] {S B D : Set X}
    (k : S ≃ₜ Torus) (hπ : ∀ x : S, Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x))
    [ContractibleSpace B] (hD : D ⊆ S ∩ B) (hfront : frontier B ∩ S ⊆ D)
    (hc : IsPreconnected (S \ D)) : S ∩ B = D := by
  have side : S \ D ⊆ interior B ∨ S \ D ⊆ interior Bᶜ := by
    apply hc.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_left.mpr (fun _ hi ho => (interior_subset (s := Bᶜ) ho) (interior_subset hi)))
    rw [← compl_frontier_eq_union_interior]
    exact fun _ ⟨hs,hd⟩ hf => hd (hfront ⟨hf,hs⟩)
  have out := side.resolve_left (by
    intro hin
    apply torus_not_subset_contractible k hπ (B := B)
    intro x hx
    by_cases hd : x ∈ D
    · exact (hD hd).2
    · exact interior_subset (hin ⟨hx,hd⟩))
  exact subset_antisymm (fun _ ⟨hs,hb⟩ => by_contra fun hd =>
    (interior_subset (s := Bᶜ) (out ⟨hs,hd⟩)) hb) hD

/-- The meridian annulus of fixed first angle retracts from the cylinder. -/
def meridianInclusion (a : Square) : C(unitInterval × Square,Cylinder) :=
  ⟨fun x => (x.1,a,x.2),continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩

/-- For a loop shared by a meridian annulus and the incompressible surface,
contractibility on the two surfaces agrees. -/
theorem intersection_circle_null_iff (a : Square) (S : Set Cylinder)
    (hπ : ∀ x : S, Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x))
    (f : C(Square,S)) (w : C(Square,unitInterval × Square))
    (hw : ∀ u, (f u).val = meridianInclusion a (w u)) : f.Nullhomotopic ↔ w.Nullhomotopic := by
  let j := ContinuousMap.subtypeVal S
  let r : C(Cylinder,unitInterval × Square) := ⟨fun x => (x.1,x.2.2),continuous_fst.prodMk continuous_snd.snd⟩
  have eq : j.comp f = (meridianInclusion a).comp w := ContinuousMap.ext hw
  rw [nullhomotopic_circle_iff j hπ f,eq]
  refine ⟨fun h => ?_,fun h => h.comp_right _⟩
  exact h.comp_right r

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
