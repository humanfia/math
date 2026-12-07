-- Adapted from this LOT tree, obligation o238, session x0851,
-- commit 1c0dd9ac26bc37f9075242a29b5c56c8be225161, file Submission/Obl/hs304_localization_sublagrangian_reduction/Surgery.lean.
-- Original provenance comments are retained below.
import Submission.Lib.HS304WittKernel
import Submission.Obl.hs304_localization_witt_kernel_forms.Surgery.HalfCorrection
import Submission.Obl.hs304_localization_witt_kernel_forms.Surgery.LocalCorrection
import Submission.Obl.hs304_localization_witt_kernel_forms.Surgery.SplitTriangles
import Submission.Obl.hs304_localization_witt_kernel_forms.Surgery.ConnectingSurgery

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.Surgery

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Lib.HS304WittKernel
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] [Linear ℚ C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

/-- Correct a neutral comparison to an actual isometric embedding and take
its killed orthogonal complement. The negative complement represents A. -/
theorem killed_form_of_neutral_diagram (F : ExactDualityFunctor D E)
    (A N : D.Form) (hN : N.IsNeutral)
    {L M : C} (i : L ⟶ A.obj) (j : A.obj ⟶ M) (k : M ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i j k ∈ distTriang C)
    (a : L ⟶ D.obj M) (r : D.obj M ⟶ N.obj) (f : A.obj ⟶ N.obj)
    [IsIso (F.functor.map a)] [IsIso (F.functor.map f)]
    (hif : i ≫ f = a ≫ r)
    (hfr : f ≫ N.pairing.hom ≫ D.map r = j ≫ (D.eta M).hom)
    (ha : a ≫ D.map j = i ≫ A.pairing.hom)
    (hrr : r ≫ N.pairing.hom ≫ D.map r = 0)
    (hL : (F.toDualityFunctor.mapForm A).lagrangianTriangle
      (F.functor.obj L) (F.functor.map i) 0 ∈ distTriang B) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  let := F.commShift
  let : F.functor.Additive := F.additive
  let T := Triangle.mk i j k
  let FT := F.functor.mapTriangle.obj T
  have hFT : FT ∈ distTriang B := F.distinguished T hT
  have hm : Mono (F.functor.map i) :=
    (Triangle.mk (F.functor.map i)
      ((F.toDualityFunctor.mapForm A).pairing.hom ≫ E.map (F.functor.map i)) 0).mono₁ hL rfl
  have hδ : FT.mor₃ = 0 := FT.mor₃_eq_zero_of_mono₁ hFT hm
  letI : Epi (F.functor.map j) := FT.epi₂ hFT hδ
  let u := f ≫ N.pairing.hom ≫ D.map f - A.pairing.hom
  have hus : u = (D.eta A.obj).hom ≫ D.map u := pairing_defect_symmetric A N f
  have hiu : i ≫ u = 0 := pairing_defect_on_inclusion A N i a f r j hif hfr ha
  obtain ⟨h, hu⟩ := T.yoneda_exact₂ hT u hiu
  change M ⟶ D.obj A.obj at h
  have hju : j ≫ h = u := hu.symm
  let g := (-1 / 2 : ℚ) • ((D.eta A.obj).hom ≫ D.map h)
  let f' := f + g ≫ r
  have hpair : f' ≫ N.pairing.hom ≫ D.map f' = A.pairing.hom :=
    half_correction_pairing A N f r j h hju (comparison_other_square N f r j hfr) hfr hrr
  have hF : IsIso (F.functor.map f') :=
    map_half_correction_isIso F.toDualityFunctor i j a r f hif.symm h u hju hiu hus
  obtain ⟨Q, hQ, hclass⟩ := killedComplement_of_isometric_map D F A N f' hpair hF
  refine ⟨negativeForm D Q, hQ, ?_⟩
  rw [negativeForm_class]
  have hzero : wittClass D A + wittClass D Q = 0 := by
    rw [← hclass]
    exact shared_class_neutral D hN
  exact (eq_neg_of_add_eq_zero_left hzero).symm

/-- A full symmetric triangle morphism with the original nonsingular middle
pairing gives the required killed representative whenever its image is a split
lagrangian triangle. -/
theorem killed_form_of_symmetric_triangle (F : ExactDualityFunctor D E)
    (hD : D.IsExact) (A : D.Form)
    {L M : C} (i : L ⟶ A.obj) (j : A.obj ⟶ M) (k : M ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i j k ∈ distTriang C)
    (s : Triangle.mk i j k ⟶ D.dualTriangle (Triangle.mk i j k))
    (hs₂ : s.hom₂ = A.pairing.hom)
    (hs₃ : s.hom₃ = (D.eta M).hom ≫ D.map s.hom₁)
    (hL : (F.toDualityFunctor.mapForm A).lagrangianTriangle
      (F.functor.obj L) (F.functor.map i) 0 ∈ distTriang B) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  let := F.commShift
  let : F.functor.Additive := F.additive
  let T := Triangle.mk i j k
  have hc : j ≫ s.hom₃ = A.pairing.hom ≫ D.map i := by
    have h := s.comm₂
    change j ≫ s.hom₃ = s.hom₂ ≫ D.map i at h
    simpa only [hs₂] using h
  have hFc : IsIso (F.functor.map s.hom₃) :=
    map_comparison_isIso_of_split_lagrangian F A i j k hT hL s.hom₃ hc
  let σ := F.functor.mapTriangle.map s
  have hFa : IsIso (F.functor.map s.hom₁) :=
    isIso₁_of_isIso₂₃ σ (F.distinguished T hT)
      (F.distinguished (D.dualTriangle T) (hD.1 T hT))
      (by change IsIso (F.functor.map s.hom₂); rw [hs₂]; infer_instance)
      hFc
  letI := hFa
  obtain ⟨N, r, hN, hn⟩ := exists_neutral_surgery D hD T s hs₃
  let δ := (D.eta M).inv ≫ k ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁
  have hδ : k ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁ = (D.eta M).hom ≫ δ := by
    simp only [δ, Iso.hom_inv_id_assoc]
  obtain ⟨f, hif, hjf⟩ := complete_distinguished_triangle_morphism₂ T
    (N.lagrangianTriangle (D.obj M) r δ) hT hN s.hom₁ (D.eta M).hom hδ
  change i ≫ f = s.hom₁ ≫ r at hif
  change j ≫ (D.eta M).hom = f ≫ N.pairing.hom ≫ D.map r at hjf
  let ψ : T ⟶ N.lagrangianTriangle (D.obj M) r δ := {
    hom₁ := s.hom₁
    hom₂ := f
    hom₃ := (D.eta M).hom
    comm₁ := hif
    comm₂ := hjf
    comm₃ := hδ }
  have hFf : IsIso (F.functor.map f) :=
    isIso₂_of_isIso₁₃ (F.functor.mapTriangle.map ψ) (F.distinguished T hT)
      (F.distinguished _ hN) hFa
      (by change IsIso (F.functor.map (D.eta M).hom); infer_instance)
  letI := hFf
  have ha : s.hom₁ ≫ D.map j = i ≫ A.pairing.hom := by
    have h := s.comm₁
    change i ≫ s.hom₂ = s.hom₁ ≫ D.map j at h
    simpa only [hs₂] using h.symm
  have hrr : r ≫ N.pairing.hom ≫ D.map r = 0 :=
    comp_distTriang_mor_zero₁₂ _ hN
  exact killed_form_of_neutral_diagram F A N hn i j k hT s.hom₁ r f
    hif hjf.symm ha hrr hL

end Submission.Obl.hs304_localization_witt_kernel_forms.Surgery
