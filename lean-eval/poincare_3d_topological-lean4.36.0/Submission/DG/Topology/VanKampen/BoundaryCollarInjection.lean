-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/FundamentalGroup/SimplyConnectedComponents.lean, DifferentialGeometry/Topology/VanKampen/TorsionFreeCover.lean, DifferentialGeometry/Topology/VanKampen/BoundaryCollarInjection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Submission.DG.Topology.VanKampen.FullGroupoid
import Mathlib.Analysis.Convex.Contractible
import Submission.DG.Topology.VanKampen.TwoSidedCollarSeparation
import Submission.DG.Topology.FundamentalGroup.Retraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/FundamentalGroup/SimplyConnectedComponents.lean ======
section


open scoped ContinuousMap

namespace DifferentialGeometry.Topology

theorem subsingleton_pathHomotopicQuotient_of_totallyDisconnected
    {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X] (x y : X) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      congr 1
      ext t
      exact ((isPreconnected_range p.continuous).subsingleton
        ⟨t, rfl⟩ ⟨0, p.source⟩).trans
        ((isPreconnected_range q.continuous).subsingleton ⟨t, rfl⟩ ⟨0, q.source⟩).symm

theorem subsingleton_pathHomotopicQuotient_prod
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ x y : X, Subsingleton (Path.Homotopic.Quotient x y))
    (hY : ∀ x y : Y, Subsingleton (Path.Homotopic.Quotient x y)) (x y : X × Y) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  have hleft := (hX x.1 y.1).elim (Path.Homotopic.projLeft p) (Path.Homotopic.projLeft q)
  have hright := (hY x.2 y.2).elim (Path.Homotopic.projRight p) (Path.Homotopic.projRight q)
  rw [← Path.Homotopic.prod_projLeft_projRight p, ← Path.Homotopic.prod_projLeft_projRight q]
  exact congrArg₂ Path.Homotopic.prod hleft hright

theorem subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (hY : ∀ x y : Y, Subsingleton (Path.Homotopic.Quotient x y)) (x y : X) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact ⟨fun p q ↦ E.functor.map_injective
    ((hY (e x) (e y)).elim
      (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y) p)
      (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y) q))⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/FundamentalGroup/SimplyConnectedComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/TorsionFreeCover.lean ======
section


noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set

namespace DifferentialGeometry.Topology.VanKampen

private theorem exists_coherent_connectors
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(Y, X)) (x₀ : X)
    (hY : ∀ y z : Y, Subsingleton (Path.Homotopic.Quotient y z)) :
    ∃ q : ∀ y : Y, FundamentalGroupoid.mk x₀ ⟶
        (FundamentalGroupoid.map f).obj (FundamentalGroupoid.mk y),
      ∀ (y z : Y) (p : Path.Homotopic.Quotient y z),
        q y ≫ (FundamentalGroupoid.map f).map
          (X := FundamentalGroupoid.mk y) (Y := FundamentalGroupoid.mk z) p = q z := by
  classical
  let r : ZerothHomotopy Y → Y := Quotient.out
  have hr (y : Y) : Joined (r (ZerothHomotopy.mk y)) y :=
    Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk y))
  let a (y : Y) : FundamentalGroupoid.mk (r (ZerothHomotopy.mk y)) ⟶
      FundamentalGroupoid.mk y :=
    ⟦(hr y).somePath⟧
  let b (c : ZerothHomotopy Y) :
      FundamentalGroupoid.mk x₀ ⟶
        (FundamentalGroupoid.map f).obj (FundamentalGroupoid.mk (r c)) :=
    ⟦PathConnectedSpace.somePath x₀ (f (r c))⟧
  refine ⟨fun y ↦ b (ZerothHomotopy.mk y) ≫ (FundamentalGroupoid.map f).map (a y), ?_⟩
  intro y z p
  have hc : ZerothHomotopy.mk y = ZerothHomotopy.mk z :=
    ZerothHomotopy.sound p.out
  let e := congrArg (fun c ↦ FundamentalGroupoid.mk (r c)) hc
  have ha : a y ≫ (show FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z from p) =
      eqToHom e ≫ a z := (hY _ _).elim _ _
  have hb : b (ZerothHomotopy.mk y) ≫ (FundamentalGroupoid.map f).map (eqToHom e) =
      b (ZerothHomotopy.mk z) := by
    have transport {c d : ZerothHomotopy Y} (h : c = d) :
        b c ≫ (FundamentalGroupoid.map f).map
          (eqToHom (congrArg (fun t ↦ FundamentalGroupoid.mk (r t)) h)) = b d := by
      cases h
      change b c ≫ (FundamentalGroupoid.map f).map
        (𝟙 (FundamentalGroupoid.mk (r c))) = b c
      rw [(FundamentalGroupoid.map f).map_id, Category.comp_id]
    exact transport hc
  dsimp only
  rw [Category.assoc, ← Functor.map_comp, ha, Functor.map_comp, ← Category.assoc, hb]

private def conjugationFunctor
    {C : Type*} [Groupoid C] (b : C) (q : ∀ x : C, b ⟶ x) :
    C ⥤ SingleObj (End b) where
  obj _ := SingleObj.star _
  map {x y} f := End.of (q x ≫ f ≫ Groupoid.inv (q y))
  map_id x := by
    apply End.ext
    change q x ≫ 𝟙 x ≫ Groupoid.inv (q x) = 𝟙 b
    simp
  map_comp {x y z} f g := by
    apply End.ext
    change q x ≫ (f ≫ g) ≫ Groupoid.inv (q z) =
      (q x ≫ f ≫ Groupoid.inv (q y)) ≫ (q y ≫ g ≫ Groupoid.inv (q z))
    simp [Category.assoc]

private def coboundaryFunctor
    {C G : Type*} [Category C] [Group G] (d : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map {x y} _ := (d y)⁻¹ * d x
  map_id x := by simp; rfl
  map_comp {x y z} f g := by
    change (d z)⁻¹ * d x = ((d z)⁻¹ * d y) * ((d y)⁻¹ * d x)
    simp [mul_assoc]

private def coverComponentWeight
    {X : Type*} [TopologicalSpace X] (U V : Set X) (x : FundamentalGroupoid V) :
    FreeGroup (ZerothHomotopy (↑(U ∩ V))) := by
  classical
  exact if hx : x.as.val ∈ U then
    FreeGroup.of (ZerothHomotopy.mk ⟨x.as.val, hx, x.as.property⟩) else 1

private def coverComponentFunctorData
    {X : Type*} [TopologicalSpace X] (U V : Set X) :
    LocalFunctorData U V (SingleObj (FreeGroup (ZerothHomotopy (↑(U ∩ V))))) where
  left := (Functor.const _).obj (SingleObj.star _)
  right := coboundaryFunctor (coverComponentWeight U V)
  compatibility := by
    classical
    apply Functor.hext
    · intro z
      rfl
    · intro x y p
      apply heq_of_eq
      change (1 : FreeGroup (ZerothHomotopy (↑(U ∩ V)))) =
        (coverComponentWeight U V ((FundamentalGroupoid.map (interToRight U V)).obj y))⁻¹ *
          coverComponentWeight U V ((FundamentalGroupoid.map (interToRight U V)).obj x)
      have hx : x.as.val ∈ U := x.as.property.1
      have hy : y.as.val ∈ U := y.as.property.1
      have he : ZerothHomotopy.mk x.as = ZerothHomotopy.mk y.as :=
        ZerothHomotopy.sound p.out
      change 1 =
        (if h : y.as.val ∈ U then
          FreeGroup.of (ZerothHomotopy.mk
            (⟨y.as.val, h, y.as.property.2⟩ : ↑(U ∩ V))) else 1)⁻¹ *
        (if h : x.as.val ∈ U then
          FreeGroup.of (ZerothHomotopy.mk
            (⟨x.as.val, h, x.as.property.2⟩ : ↑(U ∩ V))) else 1)
      rw [dite_eq_left hy, dite_eq_left hx]
      change 1 = (FreeGroup.of (ZerothHomotopy.mk y.as))⁻¹ *
        FreeGroup.of (ZerothHomotopy.mk x.as)
      rw [he, inv_mul_cancel]

private structure CoverConnectors
    {X : Type*} [TopologicalSpace X] (U V : Set X) (x₀ : X) where
  left : ∀ x : U, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val
  right : ∀ x : V, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x.val
  left_comp : ∀ (x y : U) (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
    left x ≫ (FundamentalGroupoid.map (subsetToAmbient U)).map p = left y
  right_comp : ∀ (x y : V) (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
    right x ≫ (FundamentalGroupoid.map (subsetToAmbient V)).map p = right y

private def CoverConnectors.overlapLoop
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (x : ↑(U ∩ V)) : FundamentalGroup X x₀ :=
  End.of (q.left ⟨x.val, x.property.1⟩ ≫ Groupoid.inv (q.right ⟨x.val, x.property.2⟩))

private theorem CoverConnectors.overlapLoop_eq
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) {x y : ↑(U ∩ V)} (p : Path x y) :
    q.overlapLoop x = q.overlapLoop y := by
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  have hU := q.left_comp _ _ ((FundamentalGroupoid.map (interToLeft U V)).map a)
  have hV := q.right_comp _ _ ((FundamentalGroupoid.map (interToRight U V)).map a)
  let r : FundamentalGroupoid.mk x.val ⟶ FundamentalGroupoid.mk y.val :=
    (FundamentalGroupoid.map (subsetToAmbient (U ∩ V))).map a
  change q.left ⟨x.val, x.property.1⟩ ≫ r = q.left ⟨y.val, y.property.1⟩ at hU
  change q.right ⟨x.val, x.property.2⟩ ≫ r = q.right ⟨y.val, y.property.2⟩ at hV
  dsimp only [overlapLoop]
  rw [← hU, ← hV]
  simp [Category.assoc]

private def CoverConnectors.realization
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) :
    FreeGroup (ZerothHomotopy (↑(U ∩ V))) →* FundamentalGroup X x₀ :=
  FreeGroup.lift (ZerothHomotopy.lift q.overlapLoop (fun {_ _} p ↦ q.overlapLoop_eq p))

private def CoverConnectors.glued
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (hcover : U ∪ V = univ)
    (x : FundamentalGroupoid X) : FundamentalGroupoid.mk x₀ ⟶ x := by
  classical
  by_cases hx : x.as ∈ U
  · exact q.left ⟨x.as, hx⟩
  · have hxV : x.as ∈ V := by
      have : x.as ∈ U ∪ V := by rw [hcover]; trivial
      exact this.resolve_left hx
    exact q.right ⟨x.as, hxV⟩

private theorem CoverConnectors.glued_left
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (hcover : U ∪ V = univ) (x : U) :
    q.glued hcover (FundamentalGroupoid.mk x.val) = q.left x := by
  classical
  simp only [glued, x.property, ↓reduceDIte]

private theorem CoverConnectors.realization_weight
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (hcover : U ∪ V = univ) (x : V) :
    q.realization (coverComponentWeight U V (FundamentalGroupoid.mk x)) =
      End.of (q.glued hcover (FundamentalGroupoid.mk x.val) ≫ Groupoid.inv (q.right x)) := by
  classical
  apply End.ext
  by_cases hx : x.val ∈ U
  · simp [coverComponentWeight, realization, overlapLoop, glued, hx]
  · simp [coverComponentWeight, glued, hx]

private theorem CoverConnectors.reconstruction_left
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (hcover : U ∪ V = univ) :
    FundamentalGroupoid.map (subsetToAmbient U) ⋙
        conjugationFunctor (FundamentalGroupoid.mk x₀) (q.glued hcover) =
      (coverComponentFunctorData U V).left ⋙ q.realization.toFunctor := by
  apply Functor.hext
  · intro x; rfl
  · intro x y p
    apply heq_of_eq
    apply End.ext
    change q.glued hcover (FundamentalGroupoid.mk x.as.val) ≫
        (FundamentalGroupoid.map (subsetToAmbient U)).map p ≫
          Groupoid.inv (q.glued hcover (FundamentalGroupoid.mk y.as.val)) =
      (q.realization 1).asHom
    rw [map_one, q.glued_left, q.glued_left, ← Category.assoc, q.left_comp]
    exact Groupoid.comp_inv _

private theorem CoverConnectors.reconstruction_right
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (hcover : U ∪ V = univ) :
    FundamentalGroupoid.map (subsetToAmbient V) ⋙
        conjugationFunctor (FundamentalGroupoid.mk x₀) (q.glued hcover) =
      (coverComponentFunctorData U V).right ⋙ q.realization.toFunctor := by
  apply Functor.hext
  · intro x; rfl
  · intro x y p
    apply heq_of_eq
    apply End.ext
    change q.glued hcover (FundamentalGroupoid.mk x.as.val) ≫
        (FundamentalGroupoid.map (subsetToAmbient V)).map p ≫
          Groupoid.inv (q.glued hcover (FundamentalGroupoid.mk y.as.val)) =
      (q.realization ((coverComponentWeight U V y)⁻¹ * coverComponentWeight U V x)).asHom
    rw [map_mul, map_inv, q.realization_weight hcover y.as,
      q.realization_weight hcover x.as]
    change q.glued hcover (FundamentalGroupoid.mk x.as.val) ≫
        (FundamentalGroupoid.map (subsetToAmbient V)).map p ≫
          Groupoid.inv (q.glued hcover (FundamentalGroupoid.mk y.as.val)) =
      (q.glued hcover (FundamentalGroupoid.mk x.as.val) ≫ Groupoid.inv (q.right x.as)) ≫
        Groupoid.inv
          (q.glued hcover (FundamentalGroupoid.mk y.as.val) ≫ Groupoid.inv (q.right y.as))
    rw [← q.right_comp x.as y.as p]
    simp [Category.assoc]

private theorem CoverConnectors.reconstruction
    {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}
    (q : CoverConnectors U V x₀) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) :
    (coverComponentFunctorData U V).extension hU hV hcover ⋙ q.realization.toFunctor =
      conjugationFunctor (FundamentalGroupoid.mk x₀) (q.glued hcover) := by
  let F := coverComponentFunctorData U V
  let H : LocalFunctorData U V (SingleObj (FundamentalGroup X x₀)) :=
    { left := F.left ⋙ q.realization.toFunctor
      right := F.right ⋙ q.realization.toFunctor
      compatibility := by rw [← Functor.assoc, ← Functor.assoc, F.compatibility] }
  have h₁ := H.extension_unique hU hV hcover
    (F.extension hU hV hcover ⋙ q.realization.toFunctor)
    (by dsimp only [H]; rw [← Functor.assoc, F.extension_comp_left])
    (by dsimp only [H]; rw [← Functor.assoc, F.extension_comp_right])
  have h₂ := H.extension_unique hU hV hcover
    (conjugationFunctor (FundamentalGroupoid.mk x₀) (q.glued hcover))
    (q.reconstruction_left hcover) (q.reconstruction_right hcover)
  exact h₁.trans h₂.symm

theorem exists_injective_fundamentalGroup_hom_freeGroup_of_open_cover
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hUsc : ∀ x y : U, Subsingleton (Path.Homotopic.Quotient x y))
    (hVsc : ∀ x y : V, Subsingleton (Path.Homotopic.Quotient x y)) (x₀ : X) :
    ∃ f : FundamentalGroup X x₀ →* FreeGroup (ZerothHomotopy (↑(U ∩ V))),
      Function.Injective f := by
  obtain ⟨qU, hqU⟩ := exists_coherent_connectors (subsetToAmbient U) x₀ hUsc
  obtain ⟨qV, hqV⟩ := exists_coherent_connectors (subsetToAmbient V) x₀ hVsc
  let q : CoverConnectors U V x₀ := ⟨qU, qV, hqU, hqV⟩
  let F := (coverComponentFunctorData U V).extension hU hV hcover
  let f : FundamentalGroup X x₀ →* FreeGroup (ZerothHomotopy (↑(U ∩ V))) :=
    (SingleObj.toEnd (FreeGroup (ZerothHomotopy (↑(U ∩ V))))).symm.toMonoidHom.comp
      (F.mapEnd (FundamentalGroupoid.mk x₀))
  have hf (p : FundamentalGroup X x₀) :
      q.realization (f p) = End.of (q.glued hcover (FundamentalGroupoid.mk x₀) ≫ p.asHom ≫
        Groupoid.inv (q.glued hcover (FundamentalGroupoid.mk x₀))) :=
    eq_of_heq (Functor.hcongr_hom (q.reconstruction hU hV hcover) p.asHom)
  refine ⟨f, fun p r h ↦ ?_⟩
  have he := congrArg q.realization h
  rw [hf, hf] at he
  have he' := congrArg
    (fun s : FundamentalGroup X x₀ ↦
      Groupoid.inv (q.glued hcover (FundamentalGroupoid.mk x₀)) ≫ s.asHom ≫
        q.glued hcover (FundamentalGroupoid.mk x₀)) he
  apply End.ext
  simpa [Category.assoc] using he'

theorem isMulTorsionFree_fundamentalGroup_of_open_cover
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hUsc : ∀ x y : U, Subsingleton (Path.Homotopic.Quotient x y))
    (hVsc : ∀ x y : V, Subsingleton (Path.Homotopic.Quotient x y)) (x₀ : X) :
    IsMulTorsionFree (FundamentalGroup X x₀) := by
  obtain ⟨f, hf⟩ := exists_injective_fundamentalGroup_hom_freeGroup_of_open_cover
    U V hU hV hcover hUsc hVsc x₀
  exact hf.isMulTorsionFree f

private def overlapRetractionWeight
    {X : Type*} [TopologicalSpace X] {U V : Set X} (x₀ : U)
    (q : ∀ x : FundamentalGroupoid U, FundamentalGroupoid.mk x₀ ⟶ x)
    (k : ∀ x : ↑(U ∩ V), FundamentalGroupoid.mk x₀ ⟶
      FundamentalGroupoid.mk (⟨x.val, x.property.1⟩ : U))
    (y : FundamentalGroupoid V) : FundamentalGroup U x₀ := by
  classical
  exact if hy : y.as.val ∈ U then
    End.of (q (FundamentalGroupoid.mk ⟨y.as.val, hy⟩) ≫
      Groupoid.inv (k ⟨y.as.val, hy, y.as.property⟩))
  else 1

private def overlapRetractionData
    {X : Type*} [TopologicalSpace X] {U V : Set X} (x₀ : U)
    (q : ∀ x : FundamentalGroupoid U, FundamentalGroupoid.mk x₀ ⟶ x)
    (k : ∀ x : ↑(U ∩ V), FundamentalGroupoid.mk x₀ ⟶
      FundamentalGroupoid.mk (⟨x.val, x.property.1⟩ : U))
    (hk : ∀ (x y : ↑(U ∩ V)) (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y),
      k x ≫ (FundamentalGroupoid.map (interToLeft U V)).map p = k y) :
    LocalFunctorData U V (SingleObj (FundamentalGroup U x₀)) where
  left := conjugationFunctor (FundamentalGroupoid.mk x₀) q
  right := coboundaryFunctor (overlapRetractionWeight x₀ q k)
  compatibility := by
    classical
    apply Functor.hext
    · intro x; rfl
    · intro x y p
      apply heq_of_eq
      apply End.ext
      change q ((FundamentalGroupoid.map (interToLeft U V)).obj x) ≫
          (FundamentalGroupoid.map (interToLeft U V)).map p ≫
            Groupoid.inv (q ((FundamentalGroupoid.map (interToLeft U V)).obj y)) =
        ((overlapRetractionWeight x₀ q k
          ((FundamentalGroupoid.map (interToRight U V)).obj y))⁻¹ *
        overlapRetractionWeight x₀ q k
          ((FundamentalGroupoid.map (interToRight U V)).obj x)).asHom
      have hx : x.as.val ∈ U := x.as.property.1
      have hy : y.as.val ∈ U := y.as.property.1
      simp only [overlapRetractionWeight, FundamentalGroupoid.map, interToRight,
        ContinuousMap.coe_mk, hy, hx, ↓reduceDIte]
      change q (FundamentalGroupoid.mk (⟨x.as.val, hx⟩ : U)) ≫
          (FundamentalGroupoid.map (interToLeft U V)).map p ≫
            Groupoid.inv (q (FundamentalGroupoid.mk (⟨y.as.val, hy⟩ : U))) =
        (q (FundamentalGroupoid.mk (⟨x.as.val, hx⟩ : U)) ≫ Groupoid.inv (k x.as)) ≫
          Groupoid.inv
            (q (FundamentalGroupoid.mk (⟨y.as.val, hy⟩ : U)) ≫ Groupoid.inv (k y.as))
      rw [← hk x.as y.as p]
      simp [Category.assoc]

theorem injective_fundamentalGroup_map_of_open_cover_of_overlap_components
    {X : Type*} [TopologicalSpace X] (U V : Set X) [PathConnectedSpace U]
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hsc : ∀ x y : ↑(U ∩ V), Subsingleton (Path.Homotopic.Quotient x y)) (x₀ : U) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient U) x₀) := by
  obtain ⟨k, hk⟩ := exists_coherent_connectors (interToLeft U V) x₀ hsc
  let q (x : FundamentalGroupoid U) : FundamentalGroupoid.mk x₀ ⟶ x :=
    ⟦PathConnectedSpace.somePath x₀ x.as⟧
  let F := overlapRetractionData x₀ q k hk
  let L := F.extension hU hV hcover
  have hL (p : FundamentalGroup U x₀) :
      L.map ((FundamentalGroupoid.map (subsetToAmbient U)).map p.asHom) =
        End.of (q (FundamentalGroupoid.mk x₀) ≫ p.asHom ≫
          Groupoid.inv (q (FundamentalGroupoid.mk x₀))) :=
    eq_of_heq (Functor.hcongr_hom (F.extension_comp_left hU hV hcover) p.asHom)
  intro p r h
  have he := congrArg
    (fun a : FundamentalGroup X x₀.val ↦ L.map a.asHom) h
  change L.map ((FundamentalGroupoid.map (subsetToAmbient U)).map p.asHom) =
    L.map ((FundamentalGroupoid.map (subsetToAmbient U)).map r.asHom) at he
  rw [hL, hL] at he
  have he' := congrArg (fun s : FundamentalGroup U x₀ ↦
    Groupoid.inv (q (FundamentalGroupoid.mk x₀)) ≫ s.asHom ≫ q (FundamentalGroupoid.mk x₀)) he
  apply End.ext
  simpa [Category.assoc] using he'

end DifferentialGeometry.Topology.VanKampen
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/TorsionFreeCover.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/BoundaryCollarInjection.lean ======
section


noncomputable section

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

def domainNeighborhood (K : Set X) : Set X := interior K ∪ c.range

theorem isOpen_domainNeighborhood (K : Set X) : IsOpen (c.domainNeighborhood K) :=
  isOpen_interior.union c.isOpen_range

theorem subset_domainNeighborhood {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e) : K ⊆ c.domainNeighborhood K := by
  intro x hx
  by_cases hi : x ∈ interior K
  · exact Or.inl hi
  · obtain ⟨b, hb⟩ := hfront ⟨hK.closure_eq.symm ▸ hx, hi⟩
    exact Or.inr ⟨(b, 0), (c.zero_eq b).trans hb⟩

def domainInclusion {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e) : C(K, c.domainNeighborhood K) :=
  ⟨fun x ↦ ⟨x.val, c.subset_domainNeighborhood hK hfront x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private def domainRetractionValue (K : Set X) (x : c.domainNeighborhood K) : X := by
  classical
  exact if hx : x.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨x.val, hx⟩
    c.toFun (p.1, min p.2 0)
  else x.val

private theorem domainRetractionValue_eq_of_mem {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (x : c.domainNeighborhood K) (hx : x.val ∈ K) :
    c.domainRetractionValue K x = x.val := by
  classical
  unfold domainRetractionValue
  split_ifs with hxc
  · let p := c.homeomorphRange.symm ⟨x.val, hxc⟩
    have hp : c.toFun p = x.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hxc⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ hx)
    change c.toFun (p.1, min p.2 0) = x.val
    rw [min_eq_left ht]
    exact hp
  · rfl

private theorem domainRetractionValue_mem {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (x : c.domainNeighborhood K) : c.domainRetractionValue K x ∈ K := by
  classical
  unfold domainRetractionValue
  split_ifs with hx
  · exact (hside _).mpr (min_le_right _ _)
  · exact interior_subset (x.property.resolve_right hx)

private theorem continuous_domainRetractionValue {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Continuous (c.domainRetractionValue K) := by
  let A : Set (c.domainNeighborhood K) := Subtype.val ⁻¹' interior K
  let C : Set (c.domainNeighborhood K) := Subtype.val ⁻¹' c.range
  have hA : IsOpen A := isOpen_interior.preimage continuous_subtype_val
  have hC : IsOpen C := c.isOpen_range.preimage continuous_subtype_val
  have hcover : A ∪ C = univ := eq_univ_of_forall fun x ↦ x.property
  rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hA hC]
  constructor
  · exact continuous_subtype_val.continuousOn.congr
      (fun x hx ↦ c.domainRetractionValue_eq_of_mem hside x (interior_subset hx))
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : C → c.range := fun x ↦ ⟨x.val.val, x.property⟩
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hp := c.homeomorphRange.symm.continuous.comp hj
    have hg : Continuous (fun x : C ↦ c.toFun
        ((c.homeomorphRange.symm (j x)).1, min (c.homeomorphRange.symm (j x)).2 0)) :=
      c.isOpenEmbedding_toFun.continuous.comp
        ((continuous_fst.comp hp).prodMk ((continuous_snd.comp hp).min continuous_const))
    exact hg.congr (fun x ↦ by
      classical
      change c.toFun ((c.homeomorphRange.symm (j x)).1,
        min (c.homeomorphRange.symm (j x)).2 0) = c.domainRetractionValue K x.val
      unfold domainRetractionValue
      rw [dite_eq_left (show x.val.val ∈ c.range from x.property)])

def domainRetraction {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    C(c.domainNeighborhood K, K) :=
  ⟨fun x ↦ ⟨c.domainRetractionValue K x, c.domainRetractionValue_mem hside x⟩,
    (c.continuous_domainRetractionValue hside).subtype_mk _⟩

theorem domainRetraction_leftInverse {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Function.LeftInverse (c.domainRetraction hside) (c.domainInclusion hK hfront) := by
  intro x
  exact Subtype.ext (c.domainRetractionValue_eq_of_mem hside _ x.property)

theorem pathConnectedSpace_domainNeighborhood {K : Set X} [PathConnectedSpace K]
    (hK : IsClosed K) (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    PathConnectedSpace (c.domainNeighborhood K) := by
  let i := c.domainInclusion hK hfront
  have hpoint (x : c.domainNeighborhood K) : ∃ k : K, Joined x (i k) := by
    by_cases hx : x.val ∈ K
    · exact ⟨⟨x.val, hx⟩, Joined.refl x⟩
    · have hxc : x.val ∈ c.range := x.property.resolve_left (fun hi ↦ hx (interior_subset hi))
      let p := c.homeomorphRange.symm ⟨x.val, hxc⟩
      have hp : c.toFun p = x.val :=
        congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hxc⟩)
      let k : K := ⟨c.toFun (p.1, 0), (hside (p.1, 0)).mpr le_rfl⟩
      refine ⟨k, ⟨{
        toFun := fun t ↦ ⟨c.toFun (p.1, (1 - t.val) * p.2),
          Or.inr ⟨(p.1, (1 - t.val) * p.2), rfl⟩⟩
        continuous_toFun :=
          (c.isOpenEmbedding_toFun.continuous.comp
            (continuous_const.prodMk
              ((continuous_const.sub continuous_subtype_val).mul continuous_const))).subtype_mk _
        source' := ?_
        target' := ?_ }⟩⟩
      · apply Subtype.ext
        simpa using hp
      · apply Subtype.ext
        simp [i, k, domainInclusion]
  refine { nonempty := Nonempty.map i inferInstance, joined := ?_ }
  intro x y
  obtain ⟨kx, hx⟩ := hpoint x
  obtain ⟨ky, hy⟩ := hpoint y
  exact Joined.trans hx (Joined.trans
    ⟨(PathConnectedSpace.somePath kx ky).map i.continuous⟩ hy.symm)

theorem domainNeighborhood_inter_compl {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    c.domainNeighborhood K ∩ Kᶜ = c.toFun '' ((univ : Set B) ×ˢ Ioi 0) := by
  ext x
  constructor
  · rintro ⟨hxA, hxK⟩
    have hxC : x ∈ c.range := hxA.resolve_left (fun hi ↦ hxK (interior_subset hi))
    obtain ⟨p, rfl⟩ := hxC
    exact ⟨p, ⟨mem_univ _, lt_of_not_ge (fun hp ↦ hxK ((hside p).mpr hp))⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Or.inr ⟨p, rfl⟩, fun h ↦ (not_le_of_gt hp.2) ((hside p).mp h)⟩

private theorem subsingleton_overlap_paths {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hB : ∀ x y : B, Subsingleton (Path.Homotopic.Quotient x y))
    (x y : ↑(c.domainNeighborhood K ∩ Kᶜ)) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  let E₁ : ↑(c.domainNeighborhood K ∩ Kᶜ) ≃ₜ B × Ioi (0 : ℝ) :=
    (Homeomorph.setCongr (c.domainNeighborhood_inter_compl hside)).trans
      ((c.isOpenEmbedding_toFun.toIsEmbedding.homeomorphImage
        ((univ : Set B) ×ˢ Ioi (0 : ℝ))).symm.trans
        ((Homeomorph.Set.prod univ (Ioi (0 : ℝ))).trans
          ((Homeomorph.Set.univ B).prodCongr (Homeomorph.refl _))))
  let _ : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, by norm_num⟩
  let E₂ : B × Ioi (0 : ℝ) ≃ₕ B :=
    ((ContinuousMap.HomotopyEquiv.refl B).prodCongr
      (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some).trans
        (Homeomorph.prodUnique B Unit).toHomotopyEquiv
  exact DifferentialGeometry.Topology.subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    (E₁.toHomotopyEquiv.trans E₂) hB x y

theorem injective_fundamentalGroup_map_domain {K : Set X} [PathConnectedSpace K]
    (hK : IsClosed K) (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hB : ∀ x y : B, Subsingleton (Path.Homotopic.Quotient x y)) (x₀ : K) :
    Function.Injective (FundamentalGroup.map (VanKampen.subsetToAmbient K) x₀) := by
  let _ := c.pathConnectedSpace_domainNeighborhood hK hfront hside
  let i := c.domainInclusion hK hfront
  have hi := DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse
    i (c.domainRetraction hside) (c.domainRetraction_leftInverse hK hfront hside) x₀
  have hcover : c.domainNeighborhood K ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (c.subset_domainNeighborhood hK hfront hx)
    · exact Or.inr hx
  have hA := VanKampen.injective_fundamentalGroup_map_of_open_cover_of_overlap_components
    (c.domainNeighborhood K) Kᶜ (c.isOpen_domainNeighborhood K) hK.isOpen_compl hcover
    (c.subsingleton_overlap_paths hside hB) (i x₀)
  have hcomp := hA.comp hi
  intro p q hpq
  apply hcomp
  change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.map p.asHom i).map
      (VanKampen.subsetToAmbient (c.domainNeighborhood K))) =
    FundamentalGroup.fromPath ((Path.Homotopic.Quotient.map q.asHom i).map
      (VanKampen.subsetToAmbient (c.domainNeighborhood K)))
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/BoundaryCollarInjection.lean ======
