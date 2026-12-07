import Mathlib
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.FiberFibration

/-! Topological domination of a homotopy fiber over a contractible domain. -/

noncomputable section

namespace Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

open CategoryTheory AlgebraicTopology
open scoped unitInterval ContinuousMap
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

variable {X K : Type} [TopologicalSpace X] [TopologicalSpace K]

/-- Prepending a fixed path is continuous for the compact-open topology. -/
def prependPath {a b c : X} (p : Path a b) : C(Path b c, Path a c) :=
  ⟨fun q => p.trans q, continuous_const.path_trans continuous_id⟩

/-- Associativity of concatenation as a homotopy of entire path spaces. -/
def prependAssoc {a b c d : X} (p : Path a b) (q : Path b c) :
    (prependPath (c := d) (p.trans q)).Homotopy
      ((prependPath p).comp (prependPath q)) where
  toFun z := (Path.Homotopy.transAssoc p q z.2).eval z.1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (unitInterval × Path c d) × unitInterval =>
      (Path.Homotopy.transAssoc p q z.1.2) (z.1.1, z.2))
    dsimp [Path.Homotopy.transAssoc, Path.Homotopy.reparam,
      Path.Homotopy.symm, ContinuousMap.HomotopyRel.symm,
      ContinuousMap.Homotopy.symm, Path.Homotopy.cast,
      ContinuousMap.HomotopyRel.cast, ContinuousMap.HomotopyWith.cast,
      ContinuousMap.Homotopy.cast]
    change Continuous (fun z : (unitInterval × Path c d) × unitInterval =>
      (p.trans (q.trans z.1.2)) _)
    fun_prop
  map_zero_left z := by exact Path.Homotopy.eval_zero _
  map_one_left z := by exact Path.Homotopy.eval_one _

/-- Concatenation with the constant path is homotopic to the identity,
continuously in the path being concatenated. -/
def prependRefl {a b : X} :
    (prependPath (c := b) (Path.refl a)).Homotopy (ContinuousMap.id (Path a b)) where
  toFun z := (Path.Homotopy.reflTrans z.2).eval z.1
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (unitInterval × Path a b) × unitInterval =>
      (Path.Homotopy.reflTrans z.1.2) (z.1.1, z.2))
    dsimp [Path.Homotopy.reflTrans, Path.Homotopy.transRefl,
      Path.Homotopy.reparam, Path.Homotopy.symm₂,
      Path.Homotopy.symm, ContinuousMap.HomotopyRel.symm,
      ContinuousMap.Homotopy.symm, Path.Homotopy.cast,
      ContinuousMap.HomotopyRel.cast, ContinuousMap.HomotopyWith.cast,
      ContinuousMap.Homotopy.cast]
    change Continuous (fun z : (unitInterval × Path a b) × unitInterval => z.1.2.symm _)
    dsimp only [Path.symm, Path.coe_mk_mk, Prod.fst, Prod.snd]
    fun_prop
  map_zero_left z := by exact Path.Homotopy.eval_zero _
  map_one_left z := by exact Path.Homotopy.eval_one _

/-- A homotopy of prefixes acts continuously on the remaining path. -/
def prependHomotopy {a b c : X} {p q : Path a b} (H : p.Homotopy q) :
    (prependPath (c := c) p).Homotopy (prependPath q) where
  toFun z := (H.eval z.1).trans z.2
  continuous_toFun := by
    apply Continuous.path_trans
    · apply Path.continuous_uncurry_iff.mp
      exact H.continuous.comp (by fun_prop)
    · exact continuous_snd
  map_zero_left z := by simp only [Path.Homotopy.eval_zero]; rfl
  map_one_left z := by simp only [Path.Homotopy.eval_one]; rfl

/-- Moving the starting point along a path does not change the homotopy type
of a compact-open path space. -/
def pathSpaceEquiv {a b c : X} (p : Path a b) : Path b c ≃ₕ Path a c where
  toFun := prependPath p
  invFun := prependPath p.symm
  left_inv := ⟨((prependAssoc p.symm p).symm.trans
    (prependHomotopy (Path.Homotopy.reflSymmTrans p).symm)).trans prependRefl⟩
  right_inv := ⟨((prependAssoc p p.symm).symm.trans
    (prependHomotopy (Path.Homotopy.reflTransSymm p).symm)).trans prependRefl⟩

/-- The strict fiber of a path-model homotopy fiber over a point. -/
def fiberInclusion (f : C(K, X)) (x : X) (k : K) :
    C(Path (f k) x, HomotopyFiber.Fiber f x) where
  toFun p := ⟨(k, p.toContinuousMap), p.source, p.target⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_induced_dom

/-- Contracting the domain moves the homotopy fiber into the strict fiber
over the contraction point. Only homotopy domination is needed. -/
theorem homotopyFiber_dominated (f : C(K, X)) (x : X) (k : K)
    (H : (ContinuousMap.id K).Homotopy (ContinuousMap.const K k)) :
    ∃ r : C(HomotopyFiber.Fiber f x, Path (f k) x),
      ((fiberInclusion f x k).comp r).Homotopic
        (ContinuousMap.id (HomotopyFiber.Fiber f x)) := by
  let B : C(unitInterval × HomotopyFiber.Fiber f x, K) :=
    H.toContinuousMap.comp
      (ContinuousMap.prodMap (ContinuousMap.id _) (HomotopyFiber.projection f x))
  have hB (z : HomotopyFiber.Fiber f x) : B (0, z) =
      HomotopyFiber.projection f x z := H.map_zero_left _
  let L := HomotopyFiber.homotopyLift f x B (ContinuousMap.id _) hB
  have hL (z : HomotopyFiber.Fiber f x) : (L (1, z)).val.1 = k :=
    H.map_one_left _
  let r : C(HomotopyFiber.Fiber f x, Path (f k) x) :=
    ⟨fun z => ⟨(L (1, z)).val.2,
      (L (1, z)).property.1.trans (congrArg f (hL z)),
      (L (1, z)).property.2⟩, by
        apply continuous_induced_rng.mpr
        exact continuous_snd.comp
          (continuous_subtype_val.comp (L.continuous.comp (continuous_const.prodMk continuous_id)))⟩
  refine ⟨r, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  refine { toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_ }
  · exact HomotopyFiber.homotopyLift_initial f x B (ContinuousMap.id _) hB
  · intro z
    apply Subtype.ext
    exact Prod.ext (hL z) rfl

/-- A homotopy fiber over a contractible domain admits a section of its
projection whenever the target is path connected. -/
theorem homotopyFiber_projection_section [ContractibleSpace K] [PathConnectedSpace X]
    (f : C(K, X)) (x : X) :
    ∃ s : C(K, HomotopyFiber.Fiber f x),
      (HomotopyFiber.projection f x).comp s = ContinuousMap.id K := by
  obtain ⟨k, ⟨H⟩⟩ := id_nullhomotopic K
  let p := PathConnectedSpace.somePath (f k) x
  let z : HomotopyFiber.Fiber f x := ⟨(k, p.toContinuousMap), p.source, p.target⟩
  let g : C(K, HomotopyFiber.Fiber f x) := ContinuousMap.const _ z
  have h₀ (t : K) : H.symm (0, t) = HomotopyFiber.projection f x (g t) :=
    H.symm.map_zero_left t
  let L := HomotopyFiber.homotopyLift f x H.symm.toContinuousMap g h₀
  refine ⟨L.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, ?_⟩
  ext t
  change H.symm (1, t) = t
  exact H.symm.map_one_left t

end Submission.Obl.hs304_simply_connected_delooping_rational_acyclic
