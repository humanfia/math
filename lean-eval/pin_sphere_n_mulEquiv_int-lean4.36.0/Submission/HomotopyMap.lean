import Mathlib

noncomputable section

open scoped unitInterval Topology
open Topology.Homotopy

namespace Submission.HomotopyMap

variable {N X Y : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]
variable {x : X} {y : Y}

/-- Postcomposition of a generalized loop by a pointed continuous map. -/
def genLoopMap (f : C(X, Y)) (hf : f x = y) (p : GenLoop N X x) :
    GenLoop N Y y :=
  ⟨f.comp p.1, fun t ht => by rw [ContinuousMap.comp_apply, p.property t ht, hf]⟩

@[simp]
theorem genLoopMap_apply (f : C(X, Y)) (hf : f x = y)
    (p : GenLoop N X x) (t : N → I) :
    genLoopMap f hf p t = f (p t) :=
  rfl

@[simp]
theorem genLoopMap_const (f : C(X, Y)) (hf : f x = y) :
    genLoopMap (N := N) f hf GenLoop.const = GenLoop.const := by
  ext t
  exact hf

theorem genLoopMap_homotopic (f : C(X, Y)) (hf : f x = y)
    {p q : GenLoop N X x} (hpq : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (genLoopMap f hf p) (genLoopMap f hf q) :=
  hpq.comp_continuousMap f

/-- The map on generalized-loop homotopy classes induced by a pointed
continuous map. -/
def homotopyGroupMap (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.map (genLoopMap f hf) (by
    intro p q hpq
    change GenLoop.Homotopic p q at hpq
    change GenLoop.Homotopic (genLoopMap f hf p) (genLoopMap f hf q)
    exact genLoopMap_homotopic f hf hpq)

/-- A generalized loop viewed as its cubical homotopy class. -/
def homotopyClass (p : GenLoop N X x) : HomotopyGroup N X x :=
  Quotient.mk' p

@[simp]
theorem homotopyGroupMap_mk (f : C(X, Y)) (hf : f x = y)
    (p : GenLoop N X x) :
    homotopyGroupMap f hf (Quotient.mk' p) =
      Quotient.mk' (genLoopMap f hf p) :=
  rfl

variable [DecidableEq N]

theorem genLoopMap_transAt (f : C(X, Y)) (hf : f x = y)
    (i : N) (p q : GenLoop N X x) :
    genLoopMap f hf (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f hf p) (genLoopMap f hf q) := by
  ext t
  change f (GenLoop.transAt i p q t) =
    GenLoop.transAt i (genLoopMap f hf p) (genLoopMap f hf q) t
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The homomorphism on positive-dimensional homotopy groups induced by a
pointed continuous map. -/
def homotopyGroupMapMulHom [Nonempty N]
    (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := homotopyGroupMap f hf
  map_one' := by
    change
      homotopyGroupMap f hf (Quotient.mk' (@GenLoop.const N X _ x)) =
        Quotient.mk' (@GenLoop.const N Y _ y)
    exact congrArg Quotient.mk' (genLoopMap_const f hf)
  map_mul' a b := by
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ q =>
        let px : HomotopyGroup N X x := homotopyClass p
        let qx : HomotopyGroup N X x := homotopyClass q
        let py : HomotopyGroup N Y y := homotopyClass (genLoopMap f hf p)
        let qy : HomotopyGroup N Y y := homotopyClass (genLoopMap f hf q)
        change
          homotopyGroupMap f hf (px * qx) = py * qy
        have hsource :
            px * qx =
              homotopyClass
                (GenLoop.transAt (Classical.arbitrary N) q p) := by
          exact HomotopyGroup.mul_spec
            (X := X) (i := Classical.arbitrary N)
        have htarget :
            py * qy =
              homotopyClass
                (GenLoop.transAt (Classical.arbitrary N)
                  (genLoopMap f hf q) (genLoopMap f hf p)) := by
          exact HomotopyGroup.mul_spec
            (X := Y) (i := Classical.arbitrary N)
        rw [hsource, htarget]
        change
          homotopyClass
              (genLoopMap f hf
                (GenLoop.transAt (Classical.arbitrary N) q p)) =
            homotopyClass
              (GenLoop.transAt (Classical.arbitrary N)
                (genLoopMap f hf q) (genLoopMap f hf p))
        exact congrArg homotopyClass
          (genLoopMap_transAt f hf (Classical.arbitrary N) q p)

/-- A pointed homeomorphism induces an equivalence of cubical homotopy
groups. -/
def homotopyGroupEquiv (e : X ≃ₜ Y) (he : e x = y) :
    HomotopyGroup N X x ≃ HomotopyGroup N Y y where
  toFun := homotopyGroupMap e he
  invFun := homotopyGroupMap e.symm (e.symm_apply_eq.2 he.symm)
  left_inv a := Quotient.inductionOn a fun p => by
    apply congrArg Quotient.mk'
    ext t
    exact e.symm_apply_apply (p t)
  right_inv a := Quotient.inductionOn a fun p => by
    apply congrArg Quotient.mk'
    ext t
    exact e.apply_symm_apply (p t)

/-- A pointed homeomorphism induces a multiplicative equivalence of
positive-dimensional homotopy groups. -/
def homotopyGroupMulEquiv [Nonempty N] (e : X ≃ₜ Y) (he : e x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y where
  toEquiv := homotopyGroupEquiv e he
  map_mul' a b := by
    change
      homotopyGroupMap (e : C(X, Y)) he (a * b) =
        homotopyGroupMap (e : C(X, Y)) he a *
          homotopyGroupMap (e : C(X, Y)) he b
    exact
      (homotopyGroupMapMulHom (N := N) (e : C(X, Y)) he).map_mul a b

end Submission.HomotopyMap
