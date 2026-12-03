import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf

/-!
# Sheaf properties detected on a cover by open embeddings

The cover is a family of open embeddings into `X` whose ranges cover `X`.
Vanishing, equality of morphisms and invertibility of a morphism of real
module sheaves can be checked after the naive pullback along each member.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

section Restriction

variable {X U : TopCat.{0}} {ι : U ⟶ X} (hι : IsOpenEmbedding ι)

/-- Naive restriction is a right adjoint, hence preserves limits. -/
theorem sheafPullback_preservesLimits :
    PreservesLimitsOfSize.{0, 0} (hι.sheafPullback (ModuleCat.{0} ℝ)) :=
  (Submission.Lib.HS304TestTopology.openExtensionRestrictionAdjunction ℝ ι hι).rightAdjoint_preservesLimits

/-- Naive restriction is a left adjoint, hence preserves colimits. -/
theorem sheafPullback_preservesColimits :
    PreservesColimitsOfSize.{0, 0} (hι.sheafPullback (ModuleCat.{0} ℝ)) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) ι).ofNatIsoLeft
    (hι.sheafPullbackIso (ModuleCat.{0} ℝ))).leftAdjoint_preservesColimits

/-- The image of the preimage of `V` under an open embedding. -/
abbrev piece (V : Opens X) : Opens X := hι.functor.obj ((Opens.map ι).obj V)

theorem piece_le (V : Opens X) : piece hι V ≤ V := by
  rintro _ ⟨u, hu, rfl⟩
  exact hu

end Restriction

variable {X : TopCat.{0}} {K : Type} {U : K → TopCat.{0}} {ι : ∀ k, U k ⟶ X}
  (hι : ∀ k, IsOpenEmbedding (ι k)) (hcov : ∀ x : X, ∃ k, x ∈ Set.range (ι k))

include hcov in
theorem le_iSup_piece (V : Opens X) : V ≤ ⨆ k, piece (hι k) V := by
  intro x hx
  obtain ⟨k, u, rfl⟩ := hcov x
  exact Opens.mem_iSup.mpr ⟨k, ⟨u, hx, rfl⟩⟩

include hcov in
/-- Sections are equal when their restrictions to all pieces agree. -/
theorem section_ext_of_pieces {G : RealSheaf X} {V : Opens X} (s t : G.obj.obj (op V))
    (h : ∀ k, (G.obj.map (homOfLE (piece_le (hι k) V)).op).hom s =
      (G.obj.map (homOfLE (piece_le (hι k) V)).op).hom t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' G (fun k => piece (hι k) V) V
    (fun k => homOfLE (piece_le (hι k) V)) (le_iSup_piece hι hcov V) s t h

include hcov in
/-- A sheaf vanishing after every restriction vanishes. -/
theorem isZero_of_pullbacks {G : RealSheaf X}
    (h : ∀ k, IsZero (((hι k).sheafPullback (ModuleCat.{0} ℝ)).obj G)) : IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  ext V s
  change s = 0
  apply section_ext_of_pieces hι hcov
  intro k
  have hz := congrArg (fun f => ((f.hom.app (op ((Opens.map (ι k)).obj V.unop))).hom
    ((G.obj.map (homOfLE (piece_le (hι k) V.unop)).op).hom s)))
    ((IsZero.iff_id_eq_zero _).mp (h k))
  change _ = (G.obj.map (homOfLE (piece_le (hι k) V.unop)).op).hom 0
  rw [map_zero]
  exact hz

include hcov in
/-- Two morphisms agreeing after every restriction agree. -/
theorem hom_ext_of_pullbacks {G H : RealSheaf X} {f g : G ⟶ H}
    (h : ∀ k, ((hι k).sheafPullback (ModuleCat.{0} ℝ)).map f =
      ((hι k).sheafPullback (ModuleCat.{0} ℝ)).map g) : f = g := by
  apply ObjectProperty.hom_ext
  ext V s
  apply section_ext_of_pieces hι hcov
  intro k
  have hk := congrArg (fun φ => ((φ.hom.app (op ((Opens.map (ι k)).obj V.unop))).hom
    ((G.obj.map (homOfLE (piece_le (hι k) V.unop)).op).hom s))) (h k)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← f.hom.naturality,
    ← g.hom.naturality]
  exact hk

include hcov in
/-- A morphism invertible after every restriction is invertible. -/
theorem isIso_of_pullbacks {G H : RealSheaf X} (f : G ⟶ H)
    (h : ∀ k, IsIso (((hι k).sheafPullback (ModuleCat.{0} ℝ)).map f)) : IsIso f := by
  have hker : IsZero (kernel f) := by
    apply isZero_of_pullbacks hι hcov
    intro k
    have := sheafPullback_preservesLimits (hι k)
    have : IsZero (kernel (((hι k).sheafPullback (ModuleCat.{0} ℝ)).map f)) :=
      isZero_kernel_of_mono _
    exact this.of_iso (PreservesKernel.iso _ f)
  have hcok : IsZero (cokernel f) := by
    apply isZero_of_pullbacks hι hcov
    intro k
    have := sheafPullback_preservesColimits (hι k)
    have : IsZero (cokernel (((hι k).sheafPullback (ModuleCat.{0} ℝ)).map f)) :=
      isZero_cokernel_of_epi _
    exact this.of_iso (PreservesCokernel.iso _ f)
  have : Mono f := Preadditive.mono_of_isZero_kernel' _ (kernelIsKernel f) hker
  have : Epi f := Preadditive.epi_of_isZero_cokernel' _ (cokernelIsCokernel f) hcok
  exact isIso_of_mono_of_epi f

end

end Submission.Obl.hs304_verdier_sphere_line
