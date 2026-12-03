import Submission.Obl.hs304_localization_cone_pullback.Enriched.Lower
import Submission.Obl.hs304_localization_cone_pullback.UnimodularCone

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]

/-- Rotate the dual of the cone of a map into a nonsingular form, using
that form to identify the dual middle object. -/
theorem unimodular_dualCone_distinguished (D : Duality K) (hD : D.IsExact)
    (B : D.Form) {X L : K} (f : X ⟶ B.obj) (a : B.obj ⟶ L)
    (b : L ⟶ X⟦(1 : ℤ)⟧) (hT : Triangle.mk f a b ∈ distTriang K) :
    Triangle.mk (B.pairing.hom ≫ D.map f)
      (-((dualConnectingIso D).hom.app (op X) ≫ (D.map b)⟦(1 : ℤ)⟧'))
      ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') ∈ distTriang K := by
  have hd := rot_of_distTriang _ (hD.1 _ hT)
  let n : (D.obj L)⟦(1 : ℤ)⟧ ≅ (D.obj L)⟦(1 : ℤ)⟧ :=
    ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
  refine isomorphic_distinguished _ hd _
    (Triangle.isoMk _ _ B.pairing (Iso.refl _) n ?_ ?_ ?_)
  · change (B.pairing.hom ≫ D.map f) ≫ 𝟙 _ = B.pairing.hom ≫ D.map f
    simp
  · change (-((dualConnectingIso D).hom.app (op X) ≫ (D.map b)⟦(1 : ℤ)⟧')) ≫ n.hom =
      𝟙 _ ≫ (D.dualTriangle (Triangle.mk f a b)).mor₃
    rw [dualTriangle_mor₃]
    simp [n]
  · change ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') ≫ B.pairing.hom⟦(1 : ℤ)⟧' =
      n.hom ≫ (-((D.map a)⟦(1 : ℤ)⟧'))
    simp [n, Functor.map_comp, ← Functor.map_comp_assoc]

/-- The inverse pairing is symmetric in the direction from the dual. -/
theorem inverse_pairing_coform (D : Duality K) (B : D.Form) :
    B.pairing.inv ≫ (D.eta B.obj).hom = D.map B.pairing.inv := by
  have h : B.pairing.hom ≫ D.map B.pairing.inv = (D.eta B.obj).hom := by
    rw [B.symmetric, Category.assoc, ← D.map_comp, Iso.inv_hom_id,
      D.map_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

/-- The surgery connecting coform is the pullback of the inverse pairing. -/
theorem unimodular_connecting_coform (D : Duality K) (B : D.Form)
    {L : K} (a : B.obj ⟶ L) :
    (D.map a ≫ B.pairing.inv ≫ a) ≫ (D.eta L).hom =
      D.map (D.map a ≫ B.pairing.inv ≫ a) := by
  rw [Category.assoc, Category.assoc,
    show a ≫ (D.eta L).hom = (D.eta B.obj).hom ≫ D.map (D.map a) from
      D.bidual.hom.naturality a,
    ← Category.assoc B.pairing.inv, inverse_pairing_coform]
  simp only [D.map_comp, Category.assoc]

-- The sign calculation is adapted from the accepted
-- HS304TranslatedDuality/SymmetricCone.lean, coneLagrangianTriangle_selfdual.
/-- A symmetric coform gives the exact neighboring connecting square. -/
theorem neighbor_connecting_selfdual_of_coform (D : Duality K) (hD : D.IsExact)
    {L Z : K} (t : D.obj L ⟶ L)
    (ht : t ≫ (D.eta L).hom = D.map t)
    (i : L ⟶ Z) (p : Z ⟶ (neighborDuality D hD).obj L) :
    (-t⟦(1 : ℤ)⟧') ≫ (((neighborDuality D hD).eta L).hom)⟦(1 : ℤ)⟧' =
      ((neighborDuality D hD).dualTriangle
        (Triangle.mk i p (-t⟦(1 : ℤ)⟧'))).mor₃ := by
  letI := D.additive
  have hv : D.map t ≫ (dualConnectingIso D).hom.app (op (D.obj L)) =
      (dualConnectingIso D).hom.app (op L) ≫
        (D.map (t⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
    (dualConnectingIso D).hom.naturality t.op
  rw [dualTriangle_mor₃]
  change (-t⟦(1 : ℤ)⟧') ≫
      (-((D.eta L).hom ≫ (dualConnectingIso D).hom.app (op (D.obj L))))⟦(1 : ℤ)⟧' =
    (dualConnectingIso (neighborDuality D hD)).hom.app (op L) ≫
      ((D.map (-t⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
  rw [neighborDuality_connecting]
  have hneg : D.map (-t⟦(1 : ℤ)⟧') = -D.map (t⟦(1 : ℤ)⟧') := by
    simp [Duality.map]
  simp only [hneg, Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
  calc
    _ = ((t ≫ (D.eta L).hom) ≫
        (dualConnectingIso D).hom.app (op (D.obj L)))⟦(1 : ℤ)⟧' := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (D.map t ≫ (dualConnectingIso D).hom.app (op (D.obj L)))⟦(1 : ℤ)⟧' := by rw [ht]
    _ = _ := by
      simpa only [Functor.map_comp] using congrArg (shiftFunctor K (1 : ℤ)).map hv

/-- The positive cone square determines its transposed square, with the
minus sign of the neighboring biduality. -/
theorem positiveCone_leftSquare (D : Duality K) (hD : D.IsExact)
    {X : K} (A : (neighborDuality D hD).Form)
    (c : D.obj X ⟶ A.obj) (e : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map c =
      e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') :
    c ≫ A.pairing.hom =
      -((dualConnectingIso D).hom.app (op X) ≫ (D.map e)⟦(1 : ℤ)⟧') := by
  letI := D.additive
  have h := (parentDuality (neighborDuality D hD)).transpose_left_square
    c (e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') A.pairing.hom hA
  change c ≫ (((neighborDuality D hD).eta A.obj).hom ≫
    (neighborDuality D hD).map A.pairing.hom) = _ at h
  rw [← A.symmetric] at h
  rw [h]
  change (-((D.eta (D.obj X)).hom ≫
      (dualConnectingIso D).hom.app (op (D.obj (D.obj X))))) ≫
    (D.map (e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' = _
  rw [D.map_comp, Functor.map_comp]
  simp only [Preadditive.neg_comp, Category.assoc]
  congr 1
  have hn : D.map (D.eta X).hom ≫ (dualConnectingIso D).hom.app (op X) =
      (dualConnectingIso D).hom.app (op (D.obj (D.obj X))) ≫
        (D.map (((D.eta X).hom)⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
    (dualConnectingIso D).hom.naturality (D.eta X).hom.op
  rw [← reassoc_of% hn, ← Category.assoc, D.coherence]
  change 𝟙 (D.obj X) ≫ _ = _
  simp

/-- The two exterior squares make the projection defect vanish on the
original cone inclusion and on the dual of the cone-of-`f` inclusion. -/
theorem unimodular_projection_defect (D : Duality K) (hD : D.IsExact)
    (B : D.Form) {X L : K} (f : X ⟶ B.obj) (a : B.obj ⟶ L)
    (b : L ⟶ X⟦(1 : ℤ)⟧) (A : (neighborDuality D hD).Form)
    (c : D.obj X ⟶ A.obj) (e : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hS : Triangle.mk (f ≫ B.pairing.hom ≫ D.map f) c e ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map c =
      e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧')
    (i : L ⟶ A.obj) (p : A.obj ⟶ (neighborDuality D hD).obj L)
    (hai : a ≫ i = B.pairing.hom ≫ D.map f ≫ c) (hie : i ≫ e = b)
    (hcp : c ≫ p = -((dualConnectingIso D).hom.app (op X) ≫ (D.map b)⟦(1 : ℤ)⟧'))
    (hpe : e ≫ f⟦(1 : ℤ)⟧' = p ≫ ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧')) :
    ∃ t : X⟦(1 : ℤ)⟧ ⟶ (neighborDuality D hD).obj L,
      p - A.pairing.hom ≫ (neighborDuality D hD).map i = e ≫ t ∧
      (p - A.pairing.hom ≫ (neighborDuality D hD).map i) ≫
        (neighborDuality D hD).map a = 0 := by
  letI := (neighborDuality D hD).additive
  have hc : c ≫ (A.pairing.hom ≫ (neighborDuality D hD).map i) = c ≫ p := by
    rw [← Category.assoc, positiveCone_leftSquare D hD A c e hA,
      Preadditive.neg_comp, Category.assoc]
    change -((dualConnectingIso D).hom.app (op X) ≫
      (D.map e)⟦(1 : ℤ)⟧' ≫ (D.map i)⟦(1 : ℤ)⟧') = _
    rw [← Functor.map_comp, ← D.map_comp, hie, hcp]
  obtain ⟨t, ht⟩ :=
    (Triangle.mk (f ≫ B.pairing.hom ≫ D.map f) c e).yoneda_exact₃ hS
      (p - A.pairing.hom ≫ (neighborDuality D hD).map i) (by
        change c ≫ (p - A.pairing.hom ≫ (neighborDuality D hD).map i) = 0
        rw [Preadditive.comp_sub, hc, sub_self])
  refine ⟨t, ht, ?_⟩
  have hp : p ≫ (D.map a)⟦(1 : ℤ)⟧' =
      e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧' := by
    calc
      _ = p ≫ ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') ≫
          B.pairing.hom⟦(1 : ℤ)⟧' := by
        simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by rw [← Category.assoc, ← hpe, Category.assoc]
  have hg : (D.eta X).hom ≫ D.map (B.pairing.hom ≫ D.map f) = f ≫ B.pairing.hom := by
    have hn : f ≫ (D.eta B.obj).hom = (D.eta X).hom ≫ D.map (D.map f) :=
      D.bidual.hom.naturality f
    rw [D.map_comp, ← Category.assoc, ← hn, Category.assoc,
      ← B.symmetric]
  rw [Preadditive.sub_comp]
  apply sub_eq_zero.mpr
  change p ≫ (D.map a)⟦(1 : ℤ)⟧' =
    (A.pairing.hom ≫ (neighborDuality D hD).map i) ≫ (neighborDuality D hD).map a
  calc
    _ = e ≫ f⟦(1 : ℤ)⟧' ≫ B.pairing.hom⟦(1 : ℤ)⟧' := hp
    _ = (e ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') ≫
        (D.map (B.pairing.hom ≫ D.map f))⟦(1 : ℤ)⟧' := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun z => e ≫ z⟦(1 : ℤ)⟧') hg.symm
    _ = (A.pairing.hom ≫ (neighborDuality D hD).map c) ≫
        (neighborDuality D hD).map (B.pairing.hom ≫ D.map f) := by rw [hA]; rfl
    _ = A.pairing.hom ≫ (neighborDuality D hD).map (a ≫ i) := by
      rw [hai]
      simp only [Duality.map_comp, Category.assoc]
    _ = _ := by rw [Duality.map_comp, Category.assoc]

variable [HasBinaryBiproducts K]

/-- The enriched octahedron supplies the candidate surgery triangle,
including its actual self-dual connecting map and all exterior squares.
Compatibility of `p` with the prescribed pairing on `M` is not asserted. -/
theorem exists_unimodular_cone_diagram (D : Duality K) (hD : D.IsExact)
    (hE : Enriched.EnrichedOctahedra K) (B : D.Form) {X L M : K}
    (f : X ⟶ B.obj) (a : B.obj ⟶ L) (b : L ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f a b ∈ distTriang K)
    (c : D.obj X ⟶ M) (e : M ⟶ X⟦(1 : ℤ)⟧)
    (hS : Triangle.mk (f ≫ B.pairing.hom ≫ D.map f) c e ∈ distTriang K) :
    ∃ (i : L ⟶ M) (p : M ⟶ (neighborDuality D hD).obj L),
      Triangle.mk i p ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧') ∈ distTriang K ∧
      a ≫ i = B.pairing.hom ≫ D.map f ≫ c ∧ i ≫ e = b ∧
      c ≫ p = -((dualConnectingIso D).hom.app (op X) ≫ (D.map b)⟦(1 : ℤ)⟧') ∧
      e ≫ f⟦(1 : ℤ)⟧' = p ≫ ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') ∧
      Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
        (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧') ∈ distTriang K := by
  obtain ⟨O, hO⟩ := hE (show f ≫ (B.pairing.hom ≫ D.map f) =
      f ≫ B.pairing.hom ≫ D.map f from rfl) hT
    (unimodular_dualCone_distinguished D hD B f a b hT) hS
  refine ⟨O.m₁, O.m₃, ?_, ?_, O.comm₂, O.comm₃, O.comm₄, hO⟩
  · simpa only [← Functor.map_comp, Category.assoc] using O.mem
  · simpa only [Category.assoc] using O.comm₁

/-- The same native diagram can retain both homotopy cartesian squares of
one octahedron. In particular, the lower square uses the same `i` and `p`. -/
theorem exists_biUnimodular_cone_diagram (D : Duality K) (hD : D.IsExact)
    (hE : Enriched.BiEnrichedOctahedra K) (B : D.Form) {X L M : K}
    (f : X ⟶ B.obj) (a : B.obj ⟶ L) (b : L ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f a b ∈ distTriang K)
    (c : D.obj X ⟶ M) (e : M ⟶ X⟦(1 : ℤ)⟧)
    (hS : Triangle.mk (f ≫ B.pairing.hom ≫ D.map f) c e ∈ distTriang K) :
    ∃ (i : L ⟶ M) (p : M ⟶ (neighborDuality D hD).obj L),
      Triangle.mk i p ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧') ∈ distTriang K ∧
      a ≫ i = B.pairing.hom ≫ D.map f ≫ c ∧ i ≫ e = b ∧
      c ≫ p = -((dualConnectingIso D).hom.app (op X) ≫ (D.map b)⟦(1 : ℤ)⟧') ∧
      e ≫ f⟦(1 : ℤ)⟧' = p ≫ ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') ∧
      Triangle.mk (biprod.lift (B.pairing.hom ≫ D.map f) a)
        (biprod.desc c (-i)) (e ≫ f⟦(1 : ℤ)⟧') ∈ distTriang K ∧
      Triangle.mk (biprod.lift p e)
        (biprod.desc ((D.map a ≫ B.pairing.inv)⟦(1 : ℤ)⟧') (-f⟦(1 : ℤ)⟧'))
        (-(((B.pairing.hom ≫ D.map f) ≫ c)⟦(1 : ℤ)⟧')) ∈ distTriang K := by
  obtain ⟨O, hO, hO'⟩ := hE (show f ≫ (B.pairing.hom ≫ D.map f) =
      f ≫ B.pairing.hom ≫ D.map f from rfl) hT
    (unimodular_dualCone_distinguished D hD B f a b hT) hS
  refine ⟨O.m₁, O.m₃, ?_, ?_, O.comm₂, O.comm₃, O.comm₄, hO, ?_⟩
  · simpa only [← Functor.map_comp, Category.assoc] using O.mem
  · simpa only [Category.assoc] using O.comm₁
  · exact hO'

/-- The positive sign of the connecting map in the native Core diagram
has precisely the neighboring self-duality square. -/
theorem unimodular_connecting_selfdual (D : Duality K) (hD : D.IsExact)
    (B : D.Form) {L M : K} (a : B.obj ⟶ L)
    (i : L ⟶ M) (p : M ⟶ (neighborDuality D hD).obj L) :
    ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧') ≫
        (((neighborDuality D hD).eta L).hom)⟦(1 : ℤ)⟧' =
      ((neighborDuality D hD).dualTriangle
        (Triangle.mk i p ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧'))).mor₃ := by
  letI := D.additive
  have ht : (-(D.map a ≫ B.pairing.inv ≫ a)) ≫ (D.eta L).hom =
      D.map (-(D.map a ≫ B.pairing.inv ≫ a)) := by
    simpa only [Preadditive.neg_comp, Functor.map_neg, Duality.map, op_neg] using
      congrArg Neg.neg (unimodular_connecting_coform D B a)
  have h := neighbor_connecting_selfdual_of_coform D hD _ ht i p
  have hneg : -((-(D.map a ≫ B.pairing.inv ≫ a))⟦(1 : ℤ)⟧') =
      (D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧' := by
    rw [Functor.map_neg, neg_neg]
  rw [hneg] at h
  exact h

variable [Linear ℚ K]

/-- The candidate triangle has some actual neutral pairing, with precisely
the candidate lagrangian object. Identification with the prescribed cone
pairing remains a separate issue. -/
theorem unimodular_diagram_neutral_completion (D : Duality K) (hD : D.IsExact)
    (B : D.Form) {L M : K} (a : B.obj ⟶ L)
    (i : L ⟶ M) (p : M ⟶ (neighborDuality D hD).obj L)
    (hT : Triangle.mk i p ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧') ∈ distTriang K) :
    ∃ A : (neighborDuality D hD).Form, A.obj = M ∧
      ∃ Λ : A.Lagrangian, Λ.obj = L := by
  obtain ⟨q, hq, hqi⟩ := exists_native_symmetric_completion (neighborDuality D hD)
    (neighborDuality_exact D hD) i p _ hT (unimodular_connecting_selfdual D hD B a i p)
  refine ⟨⟨M, q, hq⟩, rfl, ?_⟩
  refine ⟨{
    obj := L
    inclusion := i
    connecting := (D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧'
    distinguished := ?_
    selfdual := ?_ }, rfl⟩
  · change Triangle.mk i (q.hom ≫ (neighborDuality D hD).map i)
      ((D.map a ≫ B.pairing.inv ≫ a)⟦(1 : ℤ)⟧') ∈ distTriang K
    rw [hqi]
    exact hT
  · exact unimodular_connecting_selfdual D hD B a i _

end Submission.Obl.hs304_localization_cone_pullback
