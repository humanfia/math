import Submission.Obl.hs304_compact_witt_homotopy.Data
import Submission.Obl.hs304_compact_witt_homotopy.Descent
import Submission.Obl.hs304_compact_witt_homotopy.Cylinder
import Submission.Obl.hs304_compact_witt_homotopy.WittPresentation
import Submission.Obl.hs304_compact_form_lift
import Submission.Obl.hs304_compact_cylinder_neutral

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_witt_homotopy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

section Relations

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] {D : Duality C}

theorem class_eq_of_isometry {A B : D.Form} (e : A.Isometry B) :
    wittClass D A = wittClass D B := by
  apply sub_eq_zero.mp
  simpa only [wittClass, map_sub] using
    wittRelation_zero D _ (WittRelation.isometry A B e)

/-- The three literal relations of a neutral endpoint boundary identify
the two endpoint classes. -/
theorem class_eq_of_neutral_boundary (A₀ A₁ B E : D.Form)
    (hopp : A₁.IsOpposite B) (hsum : A₀.IsOrthogonalSum B E)
    (hneutral : E.IsNeutral) : wittClass D A₀ = wittClass D A₁ := by
  have ho : wittClass D A₁ + wittClass D B = 0 := by
    simpa only [wittClass, map_add] using
      wittRelation_zero D _ (WittRelation.opposite A₁ B hopp)
  have hs : wittClass D E - wittClass D A₀ - wittClass D B = 0 := by
    simpa only [wittClass, map_sub] using
      wittRelation_zero D _ (WittRelation.orthogonal A₀ B E hsum)
  have hn : wittClass D E = 0 :=
    wittRelation_zero D _ (WittRelation.neutral E hneutral)
  apply add_left_cancel (a := wittClass D B)
  calc
    wittClass D B + wittClass D A₀ = wittClass D E :=
      (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hs)).symm
    _ = 0 := hn
    _ = wittClass D B + wittClass D A₁ := by simpa only [add_comm] using ho.symm

end Relations

/-- Compact lifting and the actual compact-cylinder lagrangian suffice
for arbitrary-source homotopy invariance of the specified Witt maps. -/
theorem homotopy_of_compact_presentations
    (d : ∀ X : TestSpace, Duality (TestCategory X.top))
    (F : ∀ (X Y : TestSpace), C(X.top, Y.top) → ExactDualityFunctor (d X) (d Y))
    (hlift : ∀ (X : TestSpace) (A : (d X).Form),
      ∃ (K : TestSpace) (_hK : CompactSpace K.top) (c : C(K.top, X.top)),
        Topology.IsClosedEmbedding c ∧ ∃ B : (d K).Form,
          Nonempty (A.Isometry ((F K X c).mapForm B)))
    (hboundary : ∀ (K : TestSpace), CompactSpace K.top → ∀ A : (d K).Form,
      ∃ B E : (d (cylinderSpace K)).Form,
        ((F K (cylinderSpace K) (cylinderSlice K 1)).mapForm A).IsOpposite B ∧
        ((F K (cylinderSpace K) (cylinderSlice K 0)).mapForm A).IsOrthogonalSum B E ∧
        E.IsNeutral)
    (w : ∀ (X Y : TestSpace), C(X.top, Y.top) →
      (WittGroup (d X) →+ WittGroup (d Y)))
    (hclass : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (A : (d X).Form),
      w X Y f (wittClass (d X) A) =
        wittClass (d Y) ((F X Y f).toDualityFunctor.mapForm A))
    (hcomp : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
      w X Z (g.comp f) = (w Y Z g).comp (w X Y f))
    (X Y : TestSpace) (f g : C(X.top, Y.top)) (hfg : f.Homotopic g) :
    w X Y f = w X Y g := by
  apply wittHom_ext (d X)
  intro A
  obtain ⟨K, hK, c, _hc, B, ⟨e⟩⟩ :=
    hlift X A
  have hA : wittClass (d X) A = w K X c (wittClass (d K) B) := by
    exact (class_eq_of_isometry e).trans (hclass K X c B).symm
  obtain ⟨B₁, E, hopp, hsum, hneutral⟩ :=
    hboundary K hK B
  have hend : w K (cylinderSpace K) (cylinderSlice K 0) (wittClass (d K) B) =
      w K (cylinderSpace K) (cylinderSlice K 1) (wittClass (d K) B) := by
    exact (hclass K (cylinderSpace K) (cylinderSlice K 0) B).trans
      ((class_eq_of_neutral_boundary _ _ B₁ E hopp hsum hneutral).trans
        (hclass K (cylinderSpace K) (cylinderSlice K 1) B).symm)
  obtain ⟨H⟩ := hfg
  let Hc : C((cylinderSpace K).top, Y.top) :=
    ⟨fun q => H (q.1, c q.2),
      H.continuous.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))⟩
  have h₀ : Hc.comp (cylinderSlice K 0) = f.comp c := by
    ext x
    exact H.apply_zero (c x)
  have h₁ : Hc.comp (cylinderSlice K 1) = g.comp c := by
    ext x
    exact H.apply_one (c x)
  have hcomp₀ : w K Y (f.comp c) =
      (w (cylinderSpace K) Y Hc).comp (w K (cylinderSpace K) (cylinderSlice K 0)) :=
    (congrArg (w K Y) h₀).symm.trans
      (hcomp K (cylinderSpace K) Y (cylinderSlice K 0) Hc)
  have hcomp₁ : w K Y (g.comp c) =
      (w (cylinderSpace K) Y Hc).comp (w K (cylinderSpace K) (cylinderSlice K 1)) :=
    (congrArg (w K Y) h₁).symm.trans
      (hcomp K (cylinderSpace K) Y (cylinderSlice K 1) Hc)
  calc
    w X Y f (wittClass (d X) A) =
        w X Y f (w K X c (wittClass (d K) B)) := congrArg (w X Y f) hA
    _ = w K Y (f.comp c) (wittClass (d K) B) :=
      (DFunLike.congr_fun (hcomp K X Y c f) _).symm
    _ = w (cylinderSpace K) Y Hc
        (w K (cylinderSpace K) (cylinderSlice K 0) (wittClass (d K) B)) :=
      DFunLike.congr_fun hcomp₀ _
    _ = w (cylinderSpace K) Y Hc
        (w K (cylinderSpace K) (cylinderSlice K 1) (wittClass (d K) B)) :=
      congrArg (w (cylinderSpace K) Y Hc) hend
    _ = w K Y (g.comp c) (wittClass (d K) B) :=
      (DFunLike.congr_fun hcomp₁ _).symm
    _ = w X Y g (w K X c (wittClass (d K) B)) :=
      DFunLike.congr_fun (hcomp K X Y c g) _
    _ = w X Y g (wittClass (d X) A) := congrArg (w X Y g) hA.symm

/-- Apply the two geometric children to the given normalized system. -/
theorem homotopy_from_compact_boundary {j : ℕ} (S : Data.System j)
    (N : Data.Models S) (P : Data.CompactImages S)
    (w : ∀ (X Y : TestSpace), C(X.top, Y.top) →
      (WittGroup (S.1 X) →+ WittGroup (S.1 Y)))
    (hclass : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (A : (S.1 X).Form),
      w X Y f (wittClass (S.1 X) A) =
        wittClass (S.1 Y) ((P.1 X Y f).mapForm A))
    (hcomp : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
      w X Z (g.comp f) = (w Y Z g).comp (w X Y f))
    (X Y : TestSpace) (f g : C(X.top, Y.top)) (hfg : f.Homotopic g) :
    w X Y f = w X Y g := by
  exact homotopy_of_compact_presentations S.1 P.1
    (Submission.hs304_compact_form_lift S.1 P.1 P.2.1)
    (fun K hK A => Submission.hs304_compact_cylinder_neutral j S N P K (cylinderSpace K)
      hK (Homeomorph.refl (unitInterval × K.top)) (cylinderSlice K 0) (cylinderSlice K 1)
      (fun _ => rfl) (fun _ => rfl) A)
    w hclass hcomp X Y f g hfg

/-- The specified exact image functors descend to the actual Witt quotient,
and the two geometric children give their homotopy law. -/
theorem assemble {j : ℕ} (S : Data.System j) (N : Data.Models S)
    (P : Data.CompactImages S) : Nonempty (Data.WittHomotopy S P) := by
  let w : ∀ (X Y : TestSpace), C(X.top, Y.top) →
      (WittGroup (S.1 X) →+ WittGroup (S.1 Y)) :=
    fun X Y f => Descent.wittMap (P.1 X Y f)
  have hclass : ∀ (X Y : TestSpace) (f : C(X.top, Y.top)) (A : (S.1 X).Form),
      w X Y f (wittClass (S.1 X) A) =
        wittClass (S.1 Y) ((P.1 X Y f).mapForm A) :=
    fun X Y f A => Descent.wittMap_wittClass (P.1 X Y f) A
  have hcomp : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
      w X Z (g.comp f) = (w Y Z g).comp (w X Y f) := by
    intro X Y Z f g
    obtain ⟨I⟩ := P.2.2.2.1 X Y Z f g
    exact Descent.wittMap_composition _ _ _ I
  refine ⟨⟨w, hclass, ?_, hcomp, ?_⟩⟩
  · intro X
    obtain ⟨I⟩ := P.2.2.1 X
    exact Descent.wittMap_identity _ I
  · exact homotopy_from_compact_boundary S N P w hclass hcomp

end

end Submission.Obl.hs304_compact_witt_homotopy
