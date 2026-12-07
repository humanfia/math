-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/CubePrecomposition.lean, DifferentialGeometry/Topology/Homotopy/SpherePrecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.HomotopyGroup
import Submission.DG.Topology.Homotopy.EquivUnder
import Submission.DG.Topology.Homotopy.SphereNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubePrecomposition.lean ======
section


noncomputable section

open scoped Topology unitInterval

namespace DifferentialGeometry.Topology

variable {N X : Type*} [TopologicalSpace X]

def genLoopPrecompose (r : C(I^N, I^N))
    (hr : Set.MapsTo r (Cube.boundary N) (Cube.boundary N))
    {x : X} (p : GenLoop N X x) : GenLoop N X x :=
  ⟨p.val.comp r, fun v hv => p.property (r v) (hr hv)⟩

theorem genLoopPrecompose_homotopic (r : C(I^N, I^N))
    (hr : Set.MapsTo r (Cube.boundary N) (Cube.boundary N))
    {x : X} {p q : GenLoop N X x} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (genLoopPrecompose r hr p) (genLoopPrecompose r hr q) := by
  obtain ⟨H⟩ := h
  exact ⟨Homotopy.HomotopyEquivUnder.precompHomotopyRel H r hr⟩

def homotopyGroupPrecompose (r : C(I^N, I^N))
    (hr : Set.MapsTo r (Cube.boundary N) (Cube.boundary N))
    (x : X) : HomotopyGroup N X x → HomotopyGroup N X x :=
  Quotient.map (genLoopPrecompose r hr) (fun _ _ h => genLoopPrecompose_homotopic r hr h)

@[simp] theorem homotopyGroupPrecompose_mk (r : C(I^N, I^N))
    (hr : Set.MapsTo r (Cube.boundary N) (Cube.boundary N))
    (x : X) (p : GenLoop N X x) :
    homotopyGroupPrecompose r hr x ⟦p⟧ = ⟦genLoopPrecompose r hr p⟧ := rfl

theorem genLoopPrecompose_transAt [DecidableEq N] (i : N)
    (r : C(I^N, I^N)) (hr : Set.MapsTo r (Cube.boundary N) (Cube.boundary N))
    (hu : ∀ v t, r (Function.update v i t) = Function.update (r v) i t)
    {x : X} (p q : GenLoop N X x) :
    genLoopPrecompose r hr (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopPrecompose r hr p) (genLoopPrecompose r hr q) := by
  have hi (v : I^N) : r v i = v i := by
    have h := congrArg (fun w => w i) (hu v (v i))
    simpa only [Function.update_eq_self, Function.update_self] using h
  ext v
  change GenLoop.transAt i p q (r v) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy, hi]
  split_ifs
  · change p _ = p (r _)
    rw [hu]
  · change q _ = q (r _)
    rw [hu]

def homotopyGroupPrecomposeHom [DecidableEq N] [Nonempty N] (i : N)
    (r : C(I^N, I^N)) (hr : Set.MapsTo r (Cube.boundary N) (Cube.boundary N))
    (hu : ∀ v t, r (Function.update v i t) = Function.update (r v) i t)
    (x : X) : HomotopyGroup N X x →* HomotopyGroup N X x where
  toFun := homotopyGroupPrecompose r hr x
  map_one' := rfl
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        have hmul := congrArg (homotopyGroupPrecompose r hr x)
          (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))
        refine hmul.trans ?_
        exact (congrArg (fun v : GenLoop N X x => (⟦v⟧ : HomotopyGroup N X x))
          (genLoopPrecompose_transAt i r hr hu q p)).trans
          (HomotopyGroup.mul_spec (i := i)
            (p := genLoopPrecompose r hr p) (q := genLoopPrecompose r hr q)).symm

end DifferentialGeometry.Topology

namespace Cube

variable {N : Type*} [DecidableEq N]

def suspensionAt (i : N)
    (r : C(I^({j : N // j ≠ i}), I^({j : N // j ≠ i}))) : C(I^N, I^N) :=
  (⟨Cube.insertAt i, (Cube.insertAt i).continuous⟩ : C(_, _)).comp
    (((ContinuousMap.id unitInterval).prodMap r).comp ⟨Cube.splitAt i, (Cube.splitAt i).continuous⟩)

@[simp] theorem suspensionAt_apply_pivot (i : N)
    (r : C(I^({j : N // j ≠ i}), I^({j : N // j ≠ i}))) (v : I^N) :
    suspensionAt i r v i = v i := by
  simp [suspensionAt, Homeomorph.funSplitAt_apply, Homeomorph.funSplitAt_symm_apply]

theorem suspensionAt_update (i : N)
    (r : C(I^({j : N // j ≠ i}), I^({j : N // j ≠ i}))) (v : I^N) (t : unitInterval) :
    suspensionAt i r (Function.update v i t) = Function.update (suspensionAt i r v) i t := by
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp only [suspensionAt, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
      ContinuousMap.coe_mk, Homeomorph.funSplitAt_apply,
      Homeomorph.funSplitAt_symm_apply, dite_eq_right hj, Function.update_of_ne hj]
    have hrestrict : (fun k : {j : N // j ≠ i} => Function.update v i t k) =
        (fun k : {j : N // j ≠ i} => v k) :=
      funext (fun k => Function.update_of_ne k.property t v)
    rw [hrestrict]
    rfl

theorem suspensionAt_mapsTo_boundary (i : N)
    (r : C(I^({j : N // j ≠ i}), I^({j : N // j ≠ i})))
    (hr : Set.MapsTo r (boundary {j : N // j ≠ i}) (boundary {j : N // j ≠ i})) :
    Set.MapsTo (suspensionAt i r) (boundary N) (boundary N) := by
  intro v hv
  rcases hv with ⟨j, hj⟩
  by_cases he : j = i
  · subst j
    exact ⟨i, by simpa only [suspensionAt_apply_pivot] using hj⟩
  · apply Cube.insertAt_boundary
    exact Or.inr (hr ⟨⟨j, he⟩, hj⟩)

end Cube

namespace DifferentialGeometry.Topology

variable {N X : Type*} [DecidableEq N] [TopologicalSpace X]

def homotopyGroupSuspensionPrecomposeHom [Nonempty N] (i : N)
    (r : C(I^({j : N // j ≠ i}), I^({j : N // j ≠ i})))
    (hr : Set.MapsTo r (Cube.boundary {j : N // j ≠ i})
      (Cube.boundary {j : N // j ≠ i})) (x : X) :
    HomotopyGroup N X x →* HomotopyGroup N X x :=
  homotopyGroupPrecomposeHom i (Cube.suspensionAt i r)
    (Cube.suspensionAt_mapsTo_boundary i r hr)
    (Cube.suspensionAt_update i r) x

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubePrecomposition.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/SpherePrecomposition.lean ======
section


noncomputable section

open ContinuousMap

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

def freeSpherePrecompose (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) →
      ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
  ZerothHomotopy.lift (fun g => ZerothHomotopy.mk (g.comp f))
    (fun {_ _} p => ZerothHomotopy.sound (p.map (continuous_precomp f)))

@[simp] theorem freeSpherePrecompose_mk (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X)) :
    freeSpherePrecompose n f (ZerothHomotopy.mk g) = ZerothHomotopy.mk (g.comp f) := rfl

theorem freeSpherePrecompose_eq_of_homotopic (n : ℕ)
    {f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (h : f.Homotopic g) : freeSpherePrecompose (X := X) n f = freeSpherePrecompose n g := by
  funext a
  induction a using ZerothHomotopy.rec with
  | mk a =>
    apply Quotient.sound
    apply (homotopic_iff_joined _ _).mp
    exact (ContinuousMap.Homotopic.refl a).comp h

def homotopyGroupSpherePrecompose [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    HomotopyGroup (Fin (n + 1)) X x → HomotopyGroup (Fin (n + 1)) X x :=
  fun a => (homotopyGroupFreeSphereEquiv n x).symm
    (freeSpherePrecompose n f (homotopyGroupToFreeSphere n x a))

theorem homotopyGroupSpherePrecompose_eq_of_homotopic [SimplyConnectedSpace X] (n : ℕ) (x : X)
    {f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)} (h : f.Homotopic g) :
    homotopyGroupSpherePrecompose n x f = homotopyGroupSpherePrecompose n x g := by
  unfold homotopyGroupSpherePrecompose
  rw [freeSpherePrecompose_eq_of_homotopic n h]

theorem homotopyGroupSpherePrecompose_one [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    homotopyGroupSpherePrecompose n x f 1 = 1 := by
  apply (homotopyGroupFreeSphereEquiv n x).injective
  change homotopyGroupFreeSphereEquiv n x ((homotopyGroupFreeSphereEquiv n x).symm _) = _
  rw [Equiv.apply_symm_apply]
  change freeSpherePrecompose n f (homotopyGroupToFreeSphere n x 1) =
    homotopyGroupToFreeSphere n x 1
  rw [homotopyGroupToFreeSphere_one, freeSpherePrecompose_mk]
  rfl

theorem homotopyGroupSpherePrecompose_id [SimplyConnectedSpace X] (n : ℕ) (x : X) :
    homotopyGroupSpherePrecompose n x (ContinuousMap.id _) = id := by
  funext a
  change (homotopyGroupFreeSphereEquiv n x).symm
    (freeSpherePrecompose n (ContinuousMap.id _) (homotopyGroupFreeSphereEquiv n x a)) = a
  have h : freeSpherePrecompose (X := X) n (ContinuousMap.id _) = id := by
    funext c
    induction c using ZerothHomotopy.rec with
    | mk c => rfl
  rw [h]
  exact (homotopyGroupFreeSphereEquiv n x).symm_apply_apply a

end DifferentialGeometry.Topology

open scoped Topology unitInterval

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

def cubeSphereMap (n : ℕ) (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1)))) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  (genLoopSphereHomeomorph n (cubeSphereBasepoint n)
    ⟨(cubeSphereProjection n).comp r,
      fun v hv => cubeSphereProjection_boundary n (r v) (hr hv)⟩).val

@[simp] theorem cubeSphereMap_projection (n : ℕ)
    (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1))))
    (v : I^(Fin (n + 1))) :
    cubeSphereMap n r hr (cubeSphereProjection n v) = cubeSphereProjection n (r v) :=
  genLoopSphereHomeomorph_projection n (cubeSphereBasepoint n) _ v

@[simp] theorem cubeSphereMap_basepoint (n : ℕ)
    (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1)))) :
    cubeSphereMap n r hr (cubeSphereBasepoint n) = cubeSphereBasepoint n :=
  (genLoopSphereHomeomorph n (cubeSphereBasepoint n) _).property

theorem genLoopSphereHomeomorph_precompose (n : ℕ)
    (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1))))
    (x : X) (p : GenLoop (Fin (n + 1)) X x) :
    (genLoopSphereHomeomorph n x (genLoopPrecompose r hr p)).val =
      (genLoopSphereHomeomorph n x p).val.comp (cubeSphereMap n r hr) := by
  ext z
  obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective n z
  rw [ContinuousMap.comp_apply, cubeSphereMap_projection,
    genLoopSphereHomeomorph_projection, genLoopSphereHomeomorph_projection]
  rfl

theorem homotopyGroupSpherePrecompose_eq_cube [SimplyConnectedSpace X] (n : ℕ)
    (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1))))
    (x : X) :
    homotopyGroupSpherePrecompose n x (cubeSphereMap n r hr) =
      homotopyGroupPrecompose r hr x := by
  funext a
  induction a using Quotient.inductionOn with
  | h p =>
    apply (homotopyGroupFreeSphereEquiv n x).injective
    change (homotopyGroupFreeSphereEquiv n x) ((homotopyGroupFreeSphereEquiv n x).symm _) = _
    rw [Equiv.apply_symm_apply]
    change ZerothHomotopy.mk _ = ZerothHomotopy.mk _
    exact congrArg ZerothHomotopy.mk (genLoopSphereHomeomorph_precompose n r hr x p).symm

def homotopyGroupCubeSpherePrecomposeHom [SimplyConnectedSpace X] (n : ℕ)
    (i : Fin (n + 1)) (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1))))
    (hu : ∀ v t, r (Function.update v i t) = Function.update (r v) i t)
    (x : X) : HomotopyGroup (Fin (n + 1)) X x →* HomotopyGroup (Fin (n + 1)) X x where
  toFun := homotopyGroupSpherePrecompose n x (cubeSphereMap n r hr)
  map_one' := homotopyGroupSpherePrecompose_one n x _
  map_mul' a b := by
    rw [homotopyGroupSpherePrecompose_eq_cube]
    exact (homotopyGroupPrecomposeHom i r hr hu x).map_mul a b

theorem homotopyGroupSpherePrecompose_mul_of_homotopic_cube
    [SimplyConnectedSpace X] (n : ℕ) (i : Fin (n + 1))
    (r : C(I^(Fin (n + 1)), I^(Fin (n + 1))))
    (hr : Set.MapsTo r (Cube.boundary (Fin (n + 1))) (Cube.boundary (Fin (n + 1))))
    (hu : ∀ v t, r (Function.update v i t) = Function.update (r v) i t)
    (x : X)
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (hf : f.Homotopic (cubeSphereMap n r hr))
    (a b : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupSpherePrecompose n x f (a * b) =
      homotopyGroupSpherePrecompose n x f a * homotopyGroupSpherePrecompose n x f b := by
  rw [homotopyGroupSpherePrecompose_eq_of_homotopic n x hf]
  exact (homotopyGroupCubeSpherePrecomposeHom n i r hr hu x).map_mul a b


theorem homotopyGroupSpherePrecompose_mul_of_homotopic_suspension
    [SimplyConnectedSpace X] (n : ℕ) (i : Fin (n + 1))
    (r : C(I^({j : Fin (n + 1) // j ≠ i}), I^({j : Fin (n + 1) // j ≠ i})))
    (hr : Set.MapsTo r (Cube.boundary {j : Fin (n + 1) // j ≠ i})
      (Cube.boundary {j : Fin (n + 1) // j ≠ i}))
    (x : X)
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}
    (hf : f.Homotopic (cubeSphereMap n (Cube.suspensionAt i r)
      (Cube.suspensionAt_mapsTo_boundary i r hr)))
    (a b : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupSpherePrecompose n x f (a * b) =
      homotopyGroupSpherePrecompose n x f a * homotopyGroupSpherePrecompose n x f b :=
  homotopyGroupSpherePrecompose_mul_of_homotopic_cube n i (Cube.suspensionAt i r)
    (Cube.suspensionAt_mapsTo_boundary i r hr) (Cube.suspensionAt_update i r) x hf a b

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem freeSpherePrecompose_comp (n : ℕ)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    freeSpherePrecompose (X := X) n (g.comp f) =
      freeSpherePrecompose n f ∘ freeSpherePrecompose n g := by
  funext a
  induction a using ZerothHomotopy.rec with
  | mk a => rfl

theorem homotopyGroupSpherePrecompose_comp [SimplyConnectedSpace X] (n : ℕ) (x : X)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    homotopyGroupSpherePrecompose n x (g.comp f) =
      homotopyGroupSpherePrecompose n x f ∘ homotopyGroupSpherePrecompose n x g := by
  funext a
  unfold homotopyGroupSpherePrecompose
  change (homotopyGroupFreeSphereEquiv n x).symm _ =
    (homotopyGroupFreeSphereEquiv n x).symm
      (freeSpherePrecompose n f ((homotopyGroupFreeSphereEquiv n x)
        ((homotopyGroupFreeSphereEquiv n x).symm _)))
  rw [Equiv.apply_symm_apply, freeSpherePrecompose_comp]
  rfl

theorem homotopyGroupSpherePrecompose_homotopyEquiv [SimplyConnectedSpace X]
    (n : ℕ) (x : X)
    (e : ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :
    Function.Bijective (homotopyGroupSpherePrecompose n x e.toFun) := by
  let T := homotopyGroupSpherePrecompose n x e.toFun
  let S := homotopyGroupSpherePrecompose n x e.invFun
  have hleft : T ∘ S = id := by
    dsimp [T, S]
    rw [← homotopyGroupSpherePrecompose_comp,
      homotopyGroupSpherePrecompose_eq_of_homotopic n x e.left_inv,
      homotopyGroupSpherePrecompose_id]
  have hright : S ∘ T = id := by
    dsimp [T, S]
    rw [← homotopyGroupSpherePrecompose_comp,
      homotopyGroupSpherePrecompose_eq_of_homotopic n x e.right_inv,
      homotopyGroupSpherePrecompose_id]
  exact ⟨(show Function.LeftInverse S T from congrFun hright).injective,
    (show Function.RightInverse S T from congrFun hleft).surjective⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SpherePrecomposition.lean ======
