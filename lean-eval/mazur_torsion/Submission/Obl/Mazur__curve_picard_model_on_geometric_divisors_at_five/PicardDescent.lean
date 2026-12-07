import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameRestriction
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GlobalFunctions
import Submission.Lib.CurvePicard.Relative
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PicardDescent
open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory
open Submission.Lib.CurvePicard RelativePicard FrameDescent
noncomputable section
universe u
variable {S : Scheme.{u}} {C : Over S} (c : Over.mk (𝟙 _) ⟶ C) {T V W : Over S}
abbrev proj (C T : Over S) : (C ⊗ T).left ⟶ T.left := pullback.snd C.hom T.hom
theorem section_proj (T : Over S) : (mark c T).left ≫ proj C T = 𝟙 _ := by
  simp [mark, proj]
theorem whisker_square (C : Over S) (g : V ⟶ T) :
    IsPullback (proj C V) (C ◁ g).left g.left (proj C T) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback C.hom T.hom).flip
  · simpa using (IsPullback.of_hasPullback C.hom V.hom).flip
  · simp [proj]
local instance whisker_open (C : Over S) (g : V ⟶ T) [IsOpenImmersion g.left] :
    IsOpenImmersion (C ◁ g).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (whisker_square C g) inferInstance
theorem whisker_range (C : Over S) (g : V ⟶ T) [IsOpenImmersion g.left] :
    (C ◁ g).left.opensRange = proj C T ⁻¹ᵁ g.left.opensRange := by
  apply TopologicalSpace.Opens.ext
  change Set.range (C ◁ g).left = (proj C T) ⁻¹' Set.range g.left
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback (whisker_square C g) Set.univ
abbrev openObject (T : Over S) (U : T.left.Opens) := Over.mk (U.ι ≫ T.hom)
abbrev inclusion (T : Over S) (U : T.left.Opens) : openObject T U ⟶ T := Over.homMk U.ι
def lift (j : V ⟶ T) [IsOpenImmersion j.left] (g : W ⟶ T)
    (h : Set.range g.left ⊆ Set.range j.left) : W ⟶ V :=
  Over.homMk (IsOpenImmersion.lift j.left g.left h) (by
    rw [← j.w, ← Category.assoc, IsOpenImmersion.lift_fac, g.w])
theorem lift_fac (j : V ⟶ T) [IsOpenImmersion j.left] (g : W ⟶ T)
    (h : Set.range g.left ⊆ Set.range j.left) : lift j g h ≫ j = g :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)
def rigidify (L : Picard.Group (C ⊗ T).left) : Picard.Group (C ⊗ T).left :=
  L / Picard.pull (proj C T) (Picard.pull (mark c T).left L)
theorem rigidify_mark (L : Picard.Group (C ⊗ T).left) :
    Picard.pull (mark c T).left (rigidify c L) = 1 := by
  rw [rigidify, map_div, ← Picard.pull_comp_apply, section_proj, Picard.pull_id_apply, div_self']
theorem rigidify_eq {L : Picard.Group (C ⊗ T).left} (h : Picard.pull (mark c T).left L = 1) :
    rigidify c L = L := by rw [rigidify, h, map_one, div_one]
theorem rigidify_pull (g : V ⟶ T) (L : Picard.Group (C ⊗ T).left) :
    Picard.pull (C ◁ g).left (rigidify c L) = rigidify c (Picard.pull (C ◁ g).left L) := by
  simp only [rigidify, map_div, ← Picard.pull_comp_apply, proj]
  rw [Over.whiskerLeft_left_snd_assoc, show g.left ≫ (mark c T).left =
    (mark c V).left ≫ (C ◁ g).left from congrArg Over.Hom.left (mark_natural c g).symm]
theorem represents_rigidify (g : V ⟶ T) {e : Frames (C ⊗ T).left} {L : Picard.Group (C ⊗ V).left}
    (h : Represents (C ◁ g).left e L) :
    Represents (C ◁ g).left (normalize (proj C T) (mark c T).left e) (rigidify c L) :=
  h.normalize (Over.whiskerLeft_left_snd g) (congrArg Over.Hom.left (mark_natural c g))
variable {ι : Type*} {V' : ι → Over S} (j : ∀ i, V' i ⟶ T) [∀ i, IsOpenImmersion (j i).left]
    (cover : ∀ x : T.left, ∃ i, x ∈ (j i).left.opensRange)
    (hp : Mazur__abelian_hom_connected_finite_factor.IsoOnSections (proj C T))
include cover hp in
/-- Two marked classes are equal if they agree over a cover of the base. -/
theorem ext {L M : Picard.Group (C ⊗ T).left} (hL : Picard.pull (mark c T).left L = 1)
    (hM : Picard.pull (mark c T).left M = 1) (h : ∀ i, Picard.pull (C ◁ j i).left L =
      Picard.pull (C ◁ j i).left M) : L = M := by
  induction L using QuotientGroup.induction_on with | H E
  induction M using QuotientGroup.induction_on with | H F
  let p := proj C T
  let m := (mark c T).left
  have hc := section_proj c T
  have d (i : ι) : ∃ a, Identifies (p ⁻¹ᵁ (j i).left.opensRange) E.val F.val a := by
    rw [← whisker_range]
    exact (identifies_iff_eq _ (pull_represents _ E) (pull_represents _ F)).2 (h i)
  choose a ha using d
  obtain ⟨b, hb⟩ := glue_changes p m hc hp _ cover (fun i => normalized p m (a i))
    (fun i => (ha i).normalized p m hc) (fun i => normalized_pull p m hc (a i))
  have rep (A : LocalEquations.equations (Picard.regularAt (C ⊗ T).left)) :
      Represents (𝟙 _) (normalize p m A.val) (rigidify c (QuotientGroup.mk A)) :=
    (mk_represents A).normalize (p := p) (c := m) (p' := p) (c' := m)
      (j := 𝟙 T.left) (by simp) (by simp)
  rw [← rigidify_eq c hL, ← rigidify_eq c hM]
  exact (identifies_iff_eq _ (rep E) (rep F)).mp ⟨b, fun x _ => hb x trivial⟩
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
include cover hp in
/-- A family of marked, fiberwise degree-zero classes compatible under all
restrictions to pairwise overlaps has a unique global class. -/
theorem glue (L : ∀ i, classes c (V' i)) (compat : ∀ i k (B : Over S)
    (f : B ⟶ V' i) (g : B ⟶ V' k), f ≫ j i = g ≫ j k →
      RelativePicard.pull c f (L i) = RelativePicard.pull c g (L k)) :
    ∃! M : classes c T, ∀ i, RelativePicard.pull c (j i) M = L i := by
  classical
  let p := proj C T
  let m := (mark c T).left
  let U (i : ι) := (j i).left.opensRange
  have hc := section_proj c T
  have present (i : ι) := exists_represents (C ◁ j i).left (L i).val
  choose e coh rep using present
  have cohi (i : ι) : CoherentOn (p ⁻¹ᵁ U i) (e i) := by
    rw [← whisker_range]; exact coh i
  have overlap (i k : ι) : ∃ a, Identifies (p ⁻¹ᵁ (U i ⊓ U k)) (e i) (e k) a := by
    let B := openObject T (U i ⊓ U k)
    let v : B ⟶ T := inclusion T (U i ⊓ U k)
    have : IsOpenImmersion v.left := inferInstanceAs (IsOpenImmersion ((U i ⊓ U k) : T.left.Opens).ι)
    have hv : v.left.opensRange = U i ⊓ U k := Scheme.Opens.opensRange_ι _
    have fi : Set.range v.left ⊆ Set.range (j i).left :=
      show v.left.opensRange ≤ U i from hv ▸ inf_le_left
    have fk : Set.range v.left ⊆ Set.range (j k).left :=
      show v.left.opensRange ≤ U k from hv ▸ inf_le_right
    let f := lift (j i) v fi
    let g := lift (j k) v fk
    have fac₁ : f ≫ j i = v := lift_fac ..
    have fac₂ : g ≫ j k = v := lift_fac ..
    have r₁ := (rep i).pull (C ◁ f).left
    have r₂ := (rep k).pull (C ◁ g).left
    rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, fac₁] at r₁
    rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, fac₂] at r₂
    rw [← hv, ← whisker_range]
    apply (identifies_iff_eq _ r₁ r₂).mpr
    exact congrArg Subtype.val (compat i k B f g (fac₁.trans fac₂.symm))
  choose a ha using overlap
  obtain ⟨E, hE⟩ := glue_frames p m hc hp U cover (fun i => normalize p m (e i))
    (fun i => (cohi i).normalize p m hc) (fun i k => normalized p m (a i k))
    (fun i k => (ha i k).normalized p m hc) (fun i k => normalized_pull p m hc _)
  let M := rigidify c (QuotientGroup.mk E)
  have res (i : ι) : Picard.pull (C ◁ j i).left M = (L i).val := by
    have he := hE i
    rw [← whisker_range] at he
    have hi := (identifies_iff_eq _ (represents_rigidify c (j i) (rep i)) (pull_represents _ E)).mp he
    rw [rigidify_eq c (L i).property.1] at hi
    rw [show M = _ from rfl, rigidify_pull, ← hi, rigidify_eq c (L i).property.1]
  have mem : M ∈ classes c T := by
    refine ⟨rigidify_mark c _, ?_⟩
    intro k _ _ t x
    have : Subsingleton (Over.mk t).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    obtain ⟨i, hi⟩ := cover (x.left (IsLocalRing.closedPoint k))
    have hx : Set.range x.left ⊆ Set.range (j i).left := by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y (IsLocalRing.closedPoint k)]
    let f := lift (j i) x hx
    have fac : f ≫ j i = x := lift_fac ..
    rw [← fac, MonoidalCategory.whiskerLeft_comp, Over.comp_left, Picard.pull_comp_apply, res]
    exact (L i).property.2 k t f
  refine ⟨⟨M,mem⟩, fun i => Subtype.ext (res i), fun N hN => Subtype.ext ?_⟩
  apply ext c j cover hp N.property.1 mem.1
  intro i
  exact (congrArg Subtype.val (hN i)).trans (res i).symm
end
end PicardDescent
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
