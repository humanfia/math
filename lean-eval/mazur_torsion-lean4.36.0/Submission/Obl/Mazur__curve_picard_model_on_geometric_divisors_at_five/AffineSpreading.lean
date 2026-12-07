import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartRestriction
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleEquality
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace AffineSpreading
open AlgebraicGeometry CategoryTheory Opposite Limits TopologicalSpace TotalPresheaf
universe u
noncomputable section
variable {S P T V X Y Z : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} (p : Element F P)
def AffineInjective : Prop := ∀ (T : Scheme.{u}) [IsAffine T], Function.Injective (fun f : T ⟶ P => restrict F f p)
def Spreads : Prop := ∀ (T : Scheme.{u}) [IsAffine T] (a : Element F T) (K : Type u) [Field K] [IsAlgClosed K]
  (b : Spec (.of K) ⟶ T) (f : Spec (.of K) ⟶ P), restrict F f p = restrict F b a →
    ∃ U : T.Opens, b (IsLocalRing.closedPoint K) ∈ U ∧ ∃ k : (U : Scheme) ⟶ P, restrict F k p = restrict F U.ι a
variable (inj : AffineInjective p) (spread : Spreads p) (hF : Presheaf.IsSheaf Scheme.zariskiTopology (functor F))
include inj in
theorem injective (T : Scheme.{u}) : Function.Injective (fun f : T ⟶ P => restrict F f p) := by
  intro f g h
  change restrict F f p = restrict F g p at h
  apply T.affineCover.hom_ext
  intro i
  apply inj (T.affineCover.X i)
  change restrict F (T.affineCover.f i ≫ f) p = restrict F (T.affineCover.f i ≫ g) p
  rw [← restrict_comp, h, restrict_comp]
include hF in
theorem element_ext (𝒰 : T.OpenCover) {a b : Element F T}
    (h : ∀ i, restrict F (𝒰.f i) a = restrict F (𝒰.f i) b) : a = b := by
  have sh := (isSheaf_iff_isSheaf_of_type _ _).mp hF
  apply (sh.isSheafFor _ 𝒰.mem_grothendieckTopology).isSeparatedFor.ext
  rintro _ _ ⟨i⟩
  exact h i
def locus (a : Element F X) : X.Opens := ⨆ (U : X.Opens) (_ : ∃ k : (U : Scheme) ⟶ P, restrict F k p = restrict F U.ι a), U
theorem mem_locus (a : Element F X) (x : X) : x ∈ locus p a ↔
    ∃ U : X.Opens, x ∈ U ∧ ∃ k : (U : Scheme) ⟶ P, restrict F k p = restrict F U.ι a := by
  simp only [locus, Opens.mem_iSup]
  exact ⟨fun ⟨U,k,h⟩ => ⟨U,h,k⟩,fun ⟨U,h,k⟩ => ⟨U,k,h⟩⟩
theorem mem_of_open (a : Element F X) (i : V ⟶ X) [IsOpenImmersion i] (k : V ⟶ P)
    (hk : restrict F k p = restrict F i a) (z : V) : i z ∈ locus p a := by
  let U := i.opensRange
  have h : Set.range U.ι ⊆ Set.range i := by rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl
  let j := IsOpenImmersion.lift i U.ι h
  have ji : j ≫ i = U.ι := IsOpenImmersion.lift_fac ..
  exact (mem_locus p a _).mpr ⟨U,⟨z,rfl⟩,j ≫ k,by rw [← restrict_comp, hk, restrict_comp, ji]⟩
include spread in
theorem mem_of_geometric (a : Element F X) {K : Type u} [Field K] [IsAlgClosed K]
    (b : Spec (.of K) ⟶ X) (k : Spec (.of K) ⟶ P) (eq : restrict F k p = restrict F b a) :
    b (IsLocalRing.closedPoint K) ∈ locus p a := by
  let x := b (IsLocalRing.closedPoint K)
  let i := X.affineCover.idx x
  let j := X.affineCover.f i
  have h : Set.range b ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact X.affineCover.covers x
  let b' := IsOpenImmersion.lift j b h
  have bj : b' ≫ j = b := IsOpenImmersion.lift_fac ..
  obtain ⟨U,hu,f,hf⟩ := spread _ (restrict F j a) K b' k (by rw [restrict_comp, bj, eq])
  have inc := mem_of_open p a (U.ι ≫ j) f (by rw [hf,restrict_comp]) (⟨b' (IsLocalRing.closedPoint K),hu⟩ : U)
  exact congr($(bj) (IsLocalRing.closedPoint K)) ▸ inc
include inj hF in
theorem glue (𝒰 : X.OpenCover) (a : Element F X) (k : ∀ i, 𝒰.X i ⟶ P)
    (hk : ∀ i, restrict F (k i) p = restrict F (𝒰.f i) a) : ∃ f : X ⟶ P, restrict F f p = a := by
  have cmp (i j) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ k i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ k j := by
    apply injective p inj
    change restrict F (_ ≫ k i) p = restrict F (_ ≫ k j) p
    rw [← restrict_comp, hk, restrict_comp, pullback.condition, ← restrict_comp, ← hk, restrict_comp]
  refine ⟨𝒰.glueMorphisms k cmp,element_ext hF 𝒰 fun i => ?_⟩
  rw [restrict_comp, 𝒰.ι_glueMorphisms,hk]
def chart : OpenChart F := OpenChart.ofElement p (injective p inj) (locus p) (fun {X Y} f a => by
  constructor
  · rintro ⟨k,hk⟩ _ ⟨y,rfl⟩
    obtain ⟨K,_,_,b,hb⟩ := EtaleEquality.geometricPoint Y y
    have h := mem_of_geometric p spread a (b ≫ f) (b ≫ k) (by rw [← restrict_comp, hk, restrict_comp])
    exact (hb (IsLocalRing.closedPoint K)) ▸ h
  · intro inc
    choose U hy k hk using fun y : Y => (mem_locus p a _).mp (inc ⟨y,rfl⟩)
    let V (y : Y) := f ⁻¹ᵁ U y
    have cov : IsOpenCover V := .mk (top_unique fun y _ => Opens.mem_iSup.mpr ⟨y,hy y⟩)
    let 𝒰 := Y.openCoverOfIsOpenCover V cov
    have h (y : Y) : Set.range ((V y).ι ≫ f) ⊆ Set.range (U y).ι := by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z,rfl⟩; exact z.property
    let g (y : Y) := IsOpenImmersion.lift (U y).ι ((V y).ι ≫ f) (h y)
    have eq (y) : g y ≫ (U y).ι = (V y).ι ≫ f := IsOpenImmersion.lift_fac ..
    apply glue p inj hF 𝒰 (restrict F f a) (fun y => g y ≫ k y)
    intro y
    change Y at y
    change restrict F (g y ≫ k y) p = restrict F (V y).ι (restrict F f a)
    rw [← restrict_comp, hk, restrict_comp, eq, restrict_comp])
variable (H : Over S) (v : F.obj (op H))
/-- Relative version of the affine spreading test: all classes and maps
in its hypotheses are objects and morphisms over the fixed base. -/
def ofRelative
    (hi : ∀ (T : Over S) [IsAffine T.left], Function.Injective (fun f : T ⟶ H => F.map f.op v))
    (hs : ∀ (T : Over S) [IsAffine T.left] (a : F.obj (op T)) (K : Type u) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ S) (b : Over.mk t ⟶ T) (f : Over.mk t ⟶ H),
      F.map f.op v = F.map b.op a → ∃ U : T.left.Opens, b.left (IsLocalRing.closedPoint K) ∈ U ∧
        ∃ k : Over.mk (U.ι ≫ T.hom) ⟶ H, F.map k.op v = F.map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op a) :
    OpenChart F := chart (element F H v) (by
      intro Y _ f g eq
      let T := Over.mk (f ≫ H.hom)
      have : IsAffine T.left := inferInstanceAs (IsAffine Y)
      let f' : T ⟶ H := Over.homMk f
      let g' : T ⟶ H := Over.homMk g (congrArg Element.base eq).symm
      exact congrArg Over.Hom.left <| hi T (a₁ := f') (a₂ := g') <| element_inj F T <|
        (restrict_element F f' v).symm.trans (eq.trans (restrict_element F g' v))) (by
      intro Y _ a K _ _ b f eq
      let T := Over.mk a.base
      have : IsAffine T.left := inferInstanceAs (IsAffine Y)
      let t := b ≫ a.base
      let b' : Over.mk t ⟶ T := Over.homMk b
      let f' : Over.mk t ⟶ H := Over.homMk f (congrArg Element.base eq)
      obtain ⟨U,hU,k,hk⟩ := hs T a.value K t b' f' (element_inj F _ <|
        (restrict_element F f' v).symm.trans (eq.trans (restrict_element F b' a.value)))
      let j : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι
      exact ⟨U,hU,k.left,(restrict_element F k v).trans ((congrArg (element F _) hk).trans
        (restrict_element F j a.value).symm)⟩) hF
end
end AffineSpreading
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
