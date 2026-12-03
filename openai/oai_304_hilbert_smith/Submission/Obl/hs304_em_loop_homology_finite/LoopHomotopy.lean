module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic.FunProp

public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_em_loop_homology_finite

open scoped unitInterval

/-- Relative cubical homotopies are paths in the compact-open generalized loop space. -/
theorem genLoop_homotopic_iff_joined {N X : Type} [Fintype N] [TopologicalSpace X]
    {x : X} (p q : GenLoop N X x) : GenLoop.Homotopic p q ↔ Joined p q := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun t => ⟨H.toHomotopy.curry t,
        fun u hu => (H.eq_fst t hu).trans (p.property u hu)⟩
      continuous_toFun := H.toHomotopy.curry.continuous.subtype_mk _
      source' := by ext u; exact H.map_zero_left u
      target' := by ext u; exact H.map_one_left u
    }⟩
  · rintro ⟨P⟩
    refine ⟨{
      toFun := fun z => P z.1 z.2
      continuous_toFun := by fun_prop
      map_zero_left := by intro u; rw [P.source]; rfl
      map_one_left := by intro u; rw [P.target]; rfl
      prop' := fun t u hu => ((P t).property u hu).trans (p.property u hu).symm
    }⟩

/-- Any homeomorphism of generalized loop spaces descends to their homotopy classes. -/
def homotopyGroupEquivOfLoopHomeomorph {N M X Y : Type} [Fintype N] [Fintype M]
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (e : GenLoop N X x ≃ₜ GenLoop M Y y) :
    HomotopyGroup N X x ≃ HomotopyGroup M Y y :=
  Quotient.congr e.toEquiv (fun p q => by
    change GenLoop.Homotopic p q ↔ GenLoop.Homotopic (e p) (e q)
    rw [genLoop_homotopic_iff_joined, genLoop_homotopic_iff_joined]
    exact ⟨fun h => h.map e.continuous, fun h => by
      simpa using h.map e.symm.continuous⟩)

/-- Reading the first coordinate as path time curries a cube into a cube of based loops. -/
def cubeToLoopCube {X : Type} [TopologicalSpace X] {x : X} (n : ℕ)
    (p : GenLoop (Fin (n + 1)) X x) :
    GenLoop (Fin n) (Path x x) (Path.refl x) :=
  ⟨{
    toFun := fun u => {
      toFun := fun t => p (Fin.cons t u)
      continuous_toFun := p.val.continuous.comp (continuous_pi (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_id
        · exact continuous_const))
      source' := p.property _ ⟨0, Or.inl rfl⟩
      target' := p.property _ ⟨0, Or.inr rfl⟩
    }
    continuous_toFun := Path.continuous_uncurry_iff.mp (p.val.continuous.comp
      (continuous_pi (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_snd
        · exact (continuous_apply j).comp continuous_fst)))
  }, by
    rintro u ⟨i, hi⟩
    ext t
    exact p.property _ ⟨i.succ, hi⟩⟩

/-- A cube of based loops gives a cube with one extra coordinate. -/
def loopCubeToCube {X : Type} [TopologicalSpace X] {x : X} (n : ℕ)
    (p : GenLoop (Fin n) (Path x x) (Path.refl x)) :
    GenLoop (Fin (n + 1)) X x :=
  ⟨{
    toFun := fun u => p (Fin.tail u) (u 0)
    continuous_toFun := by
      have ht : Continuous (fun u : Fin (n + 1) → I => Fin.tail u) :=
        continuous_pi (fun j => continuous_apply j.succ)
      exact continuous_eval.comp ((p.val.continuous.comp ht).prodMk (continuous_apply 0))
  }, by
    rintro u ⟨i, hi⟩
    change p (Fin.tail u) (u 0) = x
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · rintro (h | h)
      · rw [h]; exact (p (Fin.tail u)).source
      · rw [h]; exact (p (Fin.tail u)).target
    · exact congrArg (fun q : Path x x => q (u 0)) (p.property (Fin.tail u) ⟨j, hj⟩)⟩

/-- The exponential law for generalized loops, with the actual compact-open path topology. -/
def loopCubeHomeomorph {X : Type} [TopologicalSpace X] (x : X) (n : ℕ) :
    GenLoop (Fin (n + 1)) X x ≃ₜ GenLoop (Fin n) (Path x x) (Path.refl x) where
  toFun := cubeToLoopCube n
  invFun := loopCubeToCube n
  left_inv p := by
    ext u
    change p (Fin.cons (u 0) (Fin.tail u)) = p u
    congr 1
    exact Fin.cons_self_tail u
  right_inv p := by
    ext u t
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (GenLoop (Fin (n + 1)) X x × (Fin n → I)) × I =>
      z.1.1 (Fin.cons z.2 z.1.2))
    have hc : Continuous (fun z : (GenLoop (Fin (n + 1)) X x × (Fin n → I)) × I =>
        (Fin.cons z.2 z.1.2 : Fin (n + 1) → I)) := continuous_pi (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_snd
      · exact (continuous_apply j).comp (continuous_snd.comp continuous_fst))
    exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hc)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : GenLoop (Fin n) (Path x x) (Path.refl x) × (Fin (n + 1) → I) =>
      z.1 (Fin.tail z.2) (z.2 0))
    fun_prop

/-- Loop adjunction on the underlying sets of homotopy classes. -/
def loopPiEquiv {X : Type} [TopologicalSpace X] (x : X) (n : ℕ) :
    HomotopyGroup.Pi (n + 1) X x ≃
      HomotopyGroup.Pi n (Path x x) (Path.refl x) :=
  homotopyGroupEquivOfLoopHomeomorph (loopCubeHomeomorph x n)

/-- Currying preserves concatenation in the remaining cube coordinates. -/
theorem cubeToLoopCube_transAt {X : Type} [TopologicalSpace X] {x : X} (n : ℕ)
    (p q : GenLoop (Fin (n + 2)) X x) :
    cubeToLoopCube (n + 1) (GenLoop.transAt (Fin.succ 0) p q) =
      GenLoop.transAt 0 (cubeToLoopCube (n + 1) p) (cubeToLoopCube (n + 1) q) := by
  ext u t
  simp only [cubeToLoopCube, GenLoop.transAt, GenLoop.coe_copy, GenLoop.mk_apply,
    ContinuousMap.coe_mk, Path.coe_mk_mk, Fin.cons_succ, Fin.cons_update]
  split_ifs <;> rfl

/-- Loop adjunction preserves the positive-degree group structures. -/
def loopPiMulEquiv {X : Type} [TopologicalSpace X] (x : X) (n : ℕ) :
    HomotopyGroup.Pi (n + 2) X x ≃*
      HomotopyGroup.Pi (n + 1) (Path x x) (Path.refl x) where
  toEquiv := loopPiEquiv x (n + 1)
  map_mul' a b := by
    letI : Group (Quotient (GenLoop.Homotopic.setoid (Fin (n + 2)) x)) :=
      HomotopyGroup.group (Fin (n + 2))
    letI : Group (Quotient (GenLoop.Homotopic.setoid (Fin (n + 1)) (Path.refl x))) :=
      HomotopyGroup.group (Fin (n + 1))
    induction a using Quotient.inductionOn with | h p =>
    induction b using Quotient.inductionOn with | h q =>
    have hpq : (⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x) *
        (⟦q⟧ : HomotopyGroup (Fin (n + 2)) X x) =
        ⟦GenLoop.transAt (Fin.succ 0) q p⟧ :=
      HomotopyGroup.mul_spec (i := Fin.succ 0)
    have htarget :
        (⟦cubeToLoopCube (n + 1) p⟧ :
          HomotopyGroup (Fin (n + 1)) (Path x x) (Path.refl x)) *
        (⟦cubeToLoopCube (n + 1) q⟧ :
          HomotopyGroup (Fin (n + 1)) (Path x x) (Path.refl x)) =
        ⟦GenLoop.transAt 0 (cubeToLoopCube (n + 1) q) (cubeToLoopCube (n + 1) p)⟧ :=
      HomotopyGroup.mul_spec (i := 0)
    change loopPiEquiv x (n + 1)
      ((⟦p⟧ : HomotopyGroup (Fin (n + 2)) X x) *
        (⟦q⟧ : HomotopyGroup (Fin (n + 2)) X x)) =
      ((⟦cubeToLoopCube (n + 1) p⟧ :
        HomotopyGroup (Fin (n + 1)) (Path x x) (Path.refl x)) *
        (⟦cubeToLoopCube (n + 1) q⟧ :
        HomotopyGroup (Fin (n + 1)) (Path x x) (Path.refl x)))
    rw [hpq, htarget]
    change Quotient.mk _ (cubeToLoopCube (n + 1) (GenLoop.transAt (Fin.succ 0) q p)) =
      Quotient.mk _ (GenLoop.transAt 0 (cubeToLoopCube (n + 1) q) (cubeToLoopCube (n + 1) p))
    rw [cubeToLoopCube_transAt]

end Submission.Obl.hs304_em_loop_homology_finite
