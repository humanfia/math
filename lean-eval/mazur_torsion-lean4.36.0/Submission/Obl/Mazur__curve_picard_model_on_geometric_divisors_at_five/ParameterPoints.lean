import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialParameters
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard FrameSections
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
theorem pull_pull {S : Scheme.{u}} {C : Over S} [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] (c : Over.mk (𝟙 S) ⟶ C)
    {T U V : Over S} (f : T ⟶ U) (g : U ⟶ V) (z : RelativePicard.classes c V) :
    RelativePicard.pull c f (RelativePicard.pull c g z) = RelativePicard.pull c (f ≫ g) z := by
  apply Subtype.ext
  change Picard.pull (C ◁ f).left (Picard.pull (C ◁ g).left z.val) = Picard.pull (C ◁ (f ≫ g)).left z.val
  rw [← Picard.pull_comp_apply,whiskerLeft_comp,Over.comp_left]
private theorem range_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    Set.range f ⊆ U ↔ f ⁻¹ᵁ U = ⊤ := by
  rw [Set.range_subset_iff]
  exact ⟨fun h => top_unique (fun x _ => h x), fun h x => (show x ∈ f ⁻¹ᵁ U from h.symm ▸ (TopologicalSpace.Opens.mem_top x))⟩
namespace AffineOpen
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
    {C : Over (Spec (.of R))} [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
    (W : AffineOpen C A) (P : PencilCover C.hom)
    (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
local notation "H" => W.parameterSpace (n := n) P hu hf
local notation "ιH" => W.parameterInclusion (n := n) P hu hf
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem classify_range (p : Point R (powers a n) T) :
    Set.range (testMap (classify p)).left ⊆ Set.range (ιH).left ↔ W.nonspecialOpen P hu hf p = ⊤ := by
  change Set.range (testMap (classify p)).left ⊆ Set.range (W.nonspecialOpen P hu hf (universal (powers a n))).ι ↔ _
  rw [Scheme.Opens.range_ι]
  have e := W.nonspecialOpen_map P hu hf (universal (powers a n)) (classify p)
  rw [show (universal (powers a n)).map _ (classify p) = p from homEquiv.apply_symm_apply p] at e
  rw [e]
  exact range_preimage_top _ _
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem lift_iff (p : Point R (powers a n) T) :
    (∃ f : affineTest R T ⟶ H, f ≫ ιH = testMap (classify p)) ↔ W.nonspecialOpen P hu hf p = ⊤ := by
  rw [← W.classify_range]
  constructor
  · rintro ⟨f,he⟩
    rw [← he]
    rintro _ ⟨z,rfl⟩
    exact ⟨f.left z,rfl⟩
  · intro h
    have : IsOpenImmersion (ιH).left := inferInstanceAs (IsOpenImmersion (W.nonspecialOpen P hu hf (universal (powers a n))).ι)
    exact ⟨PicardDescent.lift _ _ h,PicardDescent.lift_fac ..⟩
variable (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (D : Reference C n)
def parameterValue : RelativePicard.classes c H :=
  RelativePicard.pull c ιH (W.translated hu hf c D (universal (powers a n)))
theorem value_of_comp {f : affineTest R T ⟶ H} {p : Point R (powers a n) T}
    (h : f ≫ ιH = testMap (classify p)) :
    RelativePicard.pull c f (W.parameterValue P hu hf c D) = W.translated hu hf c D p := by
  rw [parameterValue,pull_pull,h,W.pull_translated]
  exact congrArg _ (homEquiv.apply_symm_apply p)
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] in
theorem point_of_map (f : affineTest R T ⟶ H) :
    ∃ p : Point R (powers a n) T, f ≫ ιH = testMap (classify p) ∧ W.nonspecialOpen P hu hf p = ⊤ := by
  obtain ⟨g,hg⟩ := testMap_surjective (f ≫ ιH)
  let p := homEquiv g
  have hp : classify p = g := homEquiv.symm_apply_apply g
  have he : f ≫ ιH = testMap (classify p) := by rw [hp,hg]
  exact ⟨p,he,(W.lift_iff ..).mp ⟨f,he⟩⟩
theorem affine_factors (hm : W.AvoidsMark c) (L : RelativePicard.classes c (affineTest R T)) :
    (∃ f : affineTest R T ⟶ H, RelativePicard.pull c f (W.parameterValue P hu hf c D) = L) ↔
      ∃ p : Point R (powers a n) T, W.nonspecialOpen P hu hf p = ⊤ ∧ W.lineClass hu hf p = D.lineOf c L := by
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨p,he,hn⟩ := W.point_of_map P hu hf f
    exact ⟨p,hn,by rw [W.value_of_comp P hu hf c D he,W.lineOf_translated hu hf c D hm]⟩
  · rintro ⟨p,hn,hp⟩
    obtain ⟨f,he⟩ := (W.lift_iff P hu hf p).mpr hn
    refine ⟨f,D.lineOf_injective c _ ?_⟩
    rw [W.value_of_comp P hu hf c D he,W.lineOf_translated hu hf c D hm,hp]
theorem affine_injective (hm : W.AvoidsMark c) :
    Function.Injective (fun f : affineTest R T ⟶ H => RelativePicard.pull c f (W.parameterValue P hu hf c D)) := by
  intro f g he
  obtain ⟨p,hp,hn⟩ := W.point_of_map P hu hf f
  obtain ⟨q,hq,hn'⟩ := W.point_of_map P hu hf g
  have h := congrArg (D.lineOf c) he
  simp only [W.value_of_comp P hu hf c D hp, W.value_of_comp P hu hf c D hq, W.lineOf_translated hu hf c D hm] at h
  have ep := W.ideal_injective (SectionIdeal.eq_of_lineClass _ _ (W.chart_generates P hu hf c hm p hn)
    (W.chart_generates P hu hf c hm q hn') h)
  have : Mono ιH := (Over.forget _).mono_of_mono_map (by
    exact inferInstanceAs (Mono (W.nonspecialOpen P hu hf (universal (powers a n))).ι))
  apply (cancel_mono ιH).mp
  rw [hp,hq,ep]
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
