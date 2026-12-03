import Mathlib

/-!
# Postcomposition and products of cubical loops

Elementary facts about Mathlib's `GenLoop` and `HomotopyGroup`:
postcomposition with a map sending the base point to a given point, pairs of loops in a
product, and the formula `[ν ∘ (α, β)] = [ν(·, y) ∘ α] * [ν(x, ·) ∘ β]` in `π_m`.
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open scoped unitInterval Topology

noncomputable section

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The homotopy class of a loop, as an element of the homotopy group. -/
abbrev loopClass {x : X} (α : GenLoop N X x) : HomotopyGroup N X x := ⟦α⟧

/-- Postcomposition of a loop with a map sending its base point to `y`. -/
def basedLoop {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) (α : GenLoop N X x) :
    GenLoop N Y y :=
  ⟨g.comp α.val, fun u hu => by
    change g (α u) = y
    rw [GenLoop.boundary α u hu, hg]⟩

@[simp]
theorem basedLoop_apply {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) (α : GenLoop N X x)
    (u : N → I) : basedLoop g hg α u = g (α u) := rfl

theorem basedLoop_homotopic {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y)
    {α β : GenLoop N X x} (h : GenLoop.Homotopic α β) :
    GenLoop.Homotopic (basedLoop g hg α) (basedLoop g hg β) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toContinuousMap := g.comp H.toHomotopy.toContinuousMap
    map_zero_left := fun u => by
      change g (H (0, u)) = g (α u)
      rw [H.apply_zero]
      rfl
    map_one_left := fun u => by
      change g (H (1, u)) = g (β u)
      rw [H.apply_one]
      rfl
    prop' := fun t u hu => by
      change g (H (t, u)) = g (α u)
      rw [H.eq_fst t hu]
      rfl }⟩

theorem basedLoop_transAt [DecidableEq N] {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) (i : N)
    (α β : GenLoop N X x) :
    basedLoop g hg (GenLoop.transAt i α β) =
      GenLoop.transAt i (basedLoop g hg α) (basedLoop g hg β) := by
  apply Subtype.ext
  ext u
  change g (GenLoop.transAt i α β u) = GenLoop.transAt i (basedLoop g hg α) (basedLoop g hg β) u
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

theorem basedLoop_const {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) :
    basedLoop g hg (GenLoop.const : GenLoop N X x) = GenLoop.const := by
  apply Subtype.ext
  ext u
  exact hg

theorem basedLoop_comp {x : X} {y : Y} {z : Z} (g : C(X, Y)) (hg : g x = y) (g' : C(Y, Z))
    (hg' : g' y = z) (α : GenLoop N X x) :
    basedLoop g' hg' (basedLoop g hg α) =
      basedLoop (g'.comp g) (by rw [ContinuousMap.comp_apply, hg, hg']) α :=
  rfl

/-- The class of a postcomposed loop. -/
def basedClass {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.lift (fun α => (⟦basedLoop g hg α⟧ : HomotopyGroup N Y y))
    (fun _ _ h => Quotient.sound (basedLoop_homotopic g hg h))

@[simp]
theorem basedClass_mk {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) (α : GenLoop N X x) :
    basedClass g hg (⟦α⟧ : HomotopyGroup N X x) = ⟦basedLoop g hg α⟧ := rfl

/-- Postcomposition is a homomorphism of homotopy groups. -/
def basedHom (m : ℕ) {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y) :
    HomotopyGroup.Pi (m + 1) X x →* HomotopyGroup.Pi (m + 1) Y y where
  toFun := basedClass g hg
  map_one' := by
    change basedClass g hg ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧
    rw [basedClass_mk, basedLoop_const]
  map_mul' := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q => ?_
    have hsource := HomotopyGroup.mul_spec (i := (0 : Fin (m + 1))) (p := p) (q := q)
    have htarget := HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))
      (p := basedLoop g hg p) (q := basedLoop g hg q)
    refine (congrArg (basedClass g hg) hsource).trans ?_
    exact (congrArg Quotient.mk' (basedLoop_transAt g hg 0 q p)).trans htarget.symm

@[simp]
theorem basedHom_mk (m : ℕ) {x : X} {y : Y} (g : C(X, Y)) (hg : g x = y)
    (α : GenLoop (Fin (m + 1)) X x) :
    basedHom m g hg (⟦α⟧ : HomotopyGroup.Pi (m + 1) X x) = ⟦basedLoop g hg α⟧ := rfl

/-- Based homotopic maps act equally on loops. -/
theorem basedLoop_homotopic_of_homotopyRel {x : X} {y : Y} {g g' : C(X, Y)} (hg : g x = y)
    (hg' : g' x = y) (H : g.HomotopyRel g' {x}) (α : GenLoop N X x) :
    GenLoop.Homotopic (basedLoop g hg α) (basedLoop g' hg' α) := by
  refine ⟨{
    toContinuousMap := H.toHomotopy.toContinuousMap.comp
      ((ContinuousMap.id I).prodMap α.val)
    map_zero_left := fun u => H.apply_zero _
    map_one_left := fun u => H.apply_one _
    prop' := fun t u hu => by
      change H (t, α u) = g (α u)
      rw [GenLoop.boundary α u hu, H.eq_fst t (Set.mem_singleton x)] }⟩

/-! ### Pairs of loops -/

/-- A pair of loops is a loop in the product. -/
def pairLoop {x : X} {y : Y} (α : GenLoop N X x) (β : GenLoop N Y y) :
    GenLoop N (X × Y) (x, y) :=
  ⟨α.val.prodMk β.val, fun u hu => by
    change (α u, β u) = (x, y)
    rw [GenLoop.boundary α u hu, GenLoop.boundary β u hu]⟩

@[simp]
theorem pairLoop_apply {x : X} {y : Y} (α : GenLoop N X x) (β : GenLoop N Y y) (u : N → I) :
    pairLoop α β u = (α u, β u) := rfl

theorem pairLoop_homotopic {x : X} {y : Y} {α α' : GenLoop N X x} {β β' : GenLoop N Y y}
    (hα : GenLoop.Homotopic α α') (hβ : GenLoop.Homotopic β β') :
    GenLoop.Homotopic (pairLoop α β) (pairLoop α' β') := by
  obtain ⟨H⟩ := hα
  obtain ⟨K⟩ := hβ
  refine ⟨{
    toContinuousMap := H.toHomotopy.toContinuousMap.prodMk K.toHomotopy.toContinuousMap
    map_zero_left := fun u => by
      change (H (0, u), K (0, u)) = (α u, β u)
      rw [H.apply_zero, K.apply_zero]
      rfl
    map_one_left := fun u => by
      change (H (1, u), K (1, u)) = (α' u, β' u)
      rw [H.apply_one, K.apply_one]
      rfl
    prop' := fun t u hu => by
      change (H (t, u), K (t, u)) = (α u, β u)
      rw [H.eq_fst t hu, K.eq_fst t hu]
      rfl }⟩

theorem pairLoop_transAt [DecidableEq N] {x : X} {y : Y} (i : N) (α α' : GenLoop N X x)
    (β β' : GenLoop N Y y) :
    pairLoop (GenLoop.transAt i α α') (GenLoop.transAt i β β') =
      GenLoop.transAt i (pairLoop α β) (pairLoop α' β') := by
  apply Subtype.ext
  ext u
  · change (GenLoop.transAt i α α' u) = (GenLoop.transAt i (pairLoop α β) (pairLoop α' β') u).1
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl
  · change (GenLoop.transAt i β β' u) = (GenLoop.transAt i (pairLoop α β) (pairLoop α' β') u).2
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl

theorem homotopic_transAt_const_left [DecidableEq N] [Nonempty N] {x : X} (i : N)
    (α : GenLoop N X x) : GenLoop.Homotopic (GenLoop.transAt i GenLoop.const α) α := by
  apply Quotient.exact (s := GenLoop.Homotopic.setoid N x)
  change loopClass (GenLoop.transAt i GenLoop.const α) = loopClass α
  rw [loopClass, ← HomotopyGroup.mul_spec]
  exact mul_one (loopClass α)

theorem homotopic_transAt_const_right [DecidableEq N] [Nonempty N] {x : X} (i : N)
    (α : GenLoop N X x) : GenLoop.Homotopic (GenLoop.transAt i α GenLoop.const) α := by
  apply Quotient.exact (s := GenLoop.Homotopic.setoid N x)
  change loopClass (GenLoop.transAt i α GenLoop.const) = loopClass α
  rw [loopClass, ← HomotopyGroup.mul_spec]
  exact one_mul (loopClass α)

/-- **Product formula**: for `ν : X × Y → Z` with `ν (x, y) = z`,
`[ν ∘ (α, β)] = [ν(·, y) ∘ α] * [ν(x, ·) ∘ β]` in `π_(m+1)(Z, z)`. -/
theorem class_pairLoop (m : ℕ) {x : X} {y : Y} {z : Z} (ν : C(X × Y, Z)) (hν : ν (x, y) = z)
    (α : GenLoop (Fin (m + 1)) X x) (β : GenLoop (Fin (m + 1)) Y y) :
    loopClass (basedLoop ν hν (pairLoop α β)) =
      loopClass (basedLoop (ν.comp ⟨fun a => (a, y), by fun_prop⟩) hν α) *
        loopClass (basedLoop (ν.comp ⟨fun b => (x, b), by fun_prop⟩) hν β) := by
  have h1 : GenLoop.Homotopic (pairLoop α β)
      (pairLoop (GenLoop.transAt 0 GenLoop.const α) (GenLoop.transAt 0 β GenLoop.const)) :=
    pairLoop_homotopic (GenLoop.Homotopic.symm (homotopic_transAt_const_left 0 α))
      (GenLoop.Homotopic.symm (homotopic_transAt_const_right 0 β))
  calc loopClass (basedLoop ν hν (pairLoop α β))
      = loopClass (basedLoop ν hν
          (pairLoop (GenLoop.transAt 0 GenLoop.const α) (GenLoop.transAt 0 β GenLoop.const))) :=
        Quotient.sound (basedLoop_homotopic ν hν h1)
    _ = loopClass (GenLoop.transAt 0 (basedLoop ν hν (pairLoop GenLoop.const β))
          (basedLoop ν hν (pairLoop α GenLoop.const))) := by
        rw [pairLoop_transAt, basedLoop_transAt]
    _ = loopClass (basedLoop ν hν (pairLoop α GenLoop.const)) *
          loopClass (basedLoop ν hν (pairLoop GenLoop.const β)) :=
        (HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))).symm
    _ = _ := rfl

end

end Submission.Obl.hs304_odd_sphere_telescope_groups
