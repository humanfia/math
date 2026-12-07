import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.SourceLift
import Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion.LoopGroups

set_option autoImplicit false

namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

open scoped Topology

noncomputable section

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Loops in the target give points in the fiber with constant source. -/
def loopFiberInclusion (f : C(X, Y)) (x : X) : C(Path (f x) (f x), Fiber f (f x)) where
  toFun p := ⟨(x, p.toContinuousMap), p.source, p.target⟩
  continuous_toFun := (continuous_const.prodMk continuous_induced_dom).subtype_mk _

/-- The final loop-space map obtained after nullhomotoping the source map. -/
def sourceLiftEnd (f : C(X, Y)) (x : X) {N : Type}
    (p : GenLoop N (Fiber f (f x)) (fiberPoint f x))
    (H : ((fiberProjection f (f x)).comp p.val).HomotopyRel
      (ContinuousMap.const _ x) (Cube.boundary N)) :
    GenLoop N (Path (f x) (f x)) (Path.refl (f x)) := by
  let G : C((N → unitInterval), Fiber f (f x)) :=
    (sourceLift p.val H.toHomotopy).comp
      ⟨fun a => (1, a), continuous_const.prodMk continuous_id⟩
  let q (a : N → unitInterval) : Path (f x) (f x) :=
    { toContinuousMap := (G a).1.2
      source' := (G a).2.1.trans (congrArg f (H.apply_one a))
      target' := (G a).2.2 }
  refine ⟨⟨q, Path.continuous_uncurry_iff.mp ?_⟩, ?_⟩
  · change Continuous (fun a : (N → unitInterval) × unitInterval => (G a.1).1.2 a.2)
    exact continuous_eval.comp
      (((continuous_snd.comp (continuous_subtype_val.comp G.continuous)).comp continuous_fst).prodMk
        continuous_snd)
  · intro a ha
    have hH (t : unitInterval) : H (t, a) = x := H.eq_snd t ha
    have he := sourceLift_eq_point x p.val H.toHomotopy (p.property a ha) hH 1
    ext s
    exact congrArg (fun z : Fiber f (f x) => z.1.2 s) he

/-- A nullhomotopy of a fiber loop's source coordinates deforms the loop
into the image of the target loop space. -/
theorem sourceLiftEnd_homotopic (f : C(X, Y)) (x : X) {N : Type}
    (p : GenLoop N (Fiber f (f x)) (fiberPoint f x))
    (H : ((fiberProjection f (f x)).comp p.val).HomotopyRel
      (ContinuousMap.const _ x) (Cube.boundary N)) :
    p.val.HomotopicRel
      ((loopFiberInclusion f x).comp (sourceLiftEnd f x p H).val) (Cube.boundary N) := by
  let d : C((N → unitInterval), Fiber f (f x)) :=
    ⟨fun a => fiberDelay 0 (p a),
      continuous_fiberDelay.comp (continuous_const.prodMk p.val.continuous)⟩
  let D : d.HomotopyRel p.val (Cube.boundary N) :=
    { toFun z := fiberDelay z.1 (p z.2)
      continuous_toFun := continuous_fiberDelay.comp
        (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
      map_zero_left _ := rfl
      map_one_left a := fiberDelay_one (p a)
      prop' t a ha := by
        change fiberDelay t (p a) = fiberDelay 0 (p a)
        have hp : p a = fiberPoint f x := p.property a ha
        rw [hp]
        simp }
  let L : d.HomotopyRel
      ((loopFiberInclusion f x).comp (sourceLiftEnd f x p H).val) (Cube.boundary N) :=
    { toContinuousMap := sourceLift p.val H.toHomotopy
      map_zero_left a := sourceLift_zero p.val H.toHomotopy a
      map_one_left a := by
        apply Subtype.ext
        apply Prod.ext
        · exact H.apply_one a
        · rfl
      prop' t a ha := by
        have he := sourceLift_eq_point x p.val H.toHomotopy (p.property a ha)
          (fun s => H.eq_snd s ha) t
        change sourceLift p.val H.toHomotopy (t, a) = fiberDelay 0 (p a)
        have hp : p a = fiberPoint f x := p.property a ha
        rw [hp, fiberDelay_point]
        exact he }
  exact ⟨D.symm.trans L⟩

/-- A based one-dimensional generalized loop in a simply connected space
admits a homotopy to the constant map relative to the cube boundary. -/
theorem genLoop_one_nullhomotopic [SimplyConnectedSpace X] {x : X}
    (p : GenLoop (Fin 1) X x) : GenLoop.Homotopic p GenLoop.const := by
  have h : (⟦p⟧ : HomotopyGroup.Pi 1 X x) = ⟦GenLoop.const⟧ :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective
      (Subsingleton.elim _ _)
  exact Quotient.eq.mp h

/-- The loop-space inclusion surjects on the fundamental group whenever
the source is simply connected. -/
theorem loopFiberInclusion_pi_one_surjective [SimplyConnectedSpace X]
    (f : C(X, Y)) (x : X) :
    Function.Surjective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom 0 (Path.refl (f x))
        (loopFiberInclusion f x)) := by
  intro a
  refine Quotient.inductionOn a fun p => ?_
  let r := GenLoop.inducedMap 1 (fiberPoint f x) (fiberProjection f (f x)) p
  obtain ⟨H⟩ := genLoop_one_nullhomotopic r
  refine ⟨⟦sourceLiftEnd f x p H⟧, ?_⟩
  apply Quotient.sound
  exact (sourceLiftEnd_homotopic f x p H).symm

/-- The fundamental group of a homotopy fiber of a map between simply
connected spaces is abelian. -/
theorem fiber_pi_one_comm [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (x : X) (z : Fiber f (f x))
    (a b : HomotopyGroup.Pi 1 (Fiber f (f x)) z) : a * b = b * a := by
  let e := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := Fiber f (f x)) (x := z)
  let e' := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z (fiberPoint f x)).trans
    (HomotopyGroup.pi1MulEquivFundamentalGroup
      (X := Fiber f (f x)) (x := fiberPoint f x)).symm
  apply (e.trans e').injective
  let k := Submission.Lib.HS304HomotopyMaps.inducedMapHom 0 (Path.refl (f x))
    (loopFiberInclusion f x)
  obtain ⟨a', ha⟩ := loopFiberInclusion_pi_one_surjective f x ((e.trans e') a)
  obtain ⟨b', hb⟩ := loopFiberInclusion_pi_one_surjective f x ((e.trans e') b)
  let j := HomotopyGroup.pi1MulEquivFundamentalGroup
    (X := Path (f x) (f x)) (x := Path.refl (f x))
  have hc : a' * b' = b' * a' := j.injective (by
    simpa only [map_mul] using loopSpace_fundamentalGroup_comm (f x) (j a') (j b'))
  rw [(e.trans e').map_mul, (e.trans e').map_mul, ← ha, ← hb]
  change k a' * k b' = k b' * k a'
  exact (k.map_mul _ _).symm.trans ((congrArg k hc).trans (k.map_mul _ _))

end
end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
