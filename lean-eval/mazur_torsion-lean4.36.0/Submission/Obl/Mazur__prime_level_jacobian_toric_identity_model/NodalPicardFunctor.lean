import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardSheaf
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
universe u
variable {S : Scheme.{u}} {C : Over S}
/-- Conditions on line classes at geometric points of the base. -/
abbrev FiberCondition (C : Over S) :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S),
    Subgroup (Picard.Group (C ⊗ Over.mk t).left)
variable (c : Over.mk (𝟙 S) ⟶ C) (D : FiberCondition C)
/-- Normalize at the section and impose the chosen condition on every fiber. -/
def classes (T : Over S) : Subgroup (Picard.Group (C ⊗ T).left) :=
  (Picard.pull (RelativePicard.mark c T).left).ker ⊓
    ⨅ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ T),
      (D k t).comap (Picard.pull (C ◁ x).left)
theorem mem_classes {T : Over S} (L : Picard.Group (C ⊗ T).left) :
    L ∈ classes c D T ↔ Picard.pull (RelativePicard.mark c T).left L = 1 ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ T),
        Picard.pull (C ◁ x).left L ∈ D k t := by
  simp only [classes, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_iInf, Subgroup.mem_comap]
/-- Pullback preserves the normalization and every geometric fiber condition. -/
def pull {T U : Over S} (g : T ⟶ U) : classes c D U →* classes c D T :=
  ((Picard.pull (C ◁ g).left).comp (classes c D U).subtype).codRestrict _ fun L => by
    obtain ⟨hm,hf⟩ := (mem_classes c D L.val).mp L.property
    apply (mem_classes c D _).mpr
    change Picard.pull (RelativePicard.mark c T).left (Picard.pull (C ◁ g).left L.val) = 1 ∧ _
    constructor
    · rw [← Picard.pull_comp_apply, ← Over.comp_left, RelativePicard.mark_natural,
        Over.comp_left, Picard.pull_comp_apply, hm, map_one]
    · intro k _ _ t x
      change Picard.pull (C ◁ x).left (Picard.pull (C ◁ g).left L.val) ∈ D k t
      rw [← Picard.pull_comp_apply, ← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp]
      exact hf k t (x ≫ g)
def functor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (classes c D T.unop)
  map f := GrpCat.ofHom (pull c D f.unop)
  map_id T := by
    ext L
    change Picard.pull (C ◁ 𝟙 T.unop).left L.val = L.val
    rw [MonoidalCategory.whiskerLeft_id, Over.id_left, Picard.pull_id_apply]
  map_comp f g := by
    ext L
    change Picard.pull (C ◁ (g.unop ≫ f.unop)).left L.val = _
    rw [MonoidalCategory.whiskerLeft_comp, Over.comp_left, Picard.pull_comp_apply]
    rfl
abbrev relFunctor := functor c D ⋙ forget _
abbrev presheaf := TotalPresheaf.functor (relFunctor c D)
variable {T : Over S} {ι : Type*} {V : ι → Over S} (j : ∀ i, V i ⟶ T)
    [∀ i, IsOpenImmersion (j i).left] (cover : ∀ x : T.left, ∃ i, x ∈ (j i).left.opensRange)
    (hp : Mazur__abelian_hom_connected_finite_factor.IsoOnSections (PicardDescent.proj C T))
include cover hp in
open PicardDescent FrameDescent in
/-- Rigidified frames glue uniquely, and membership in the geometric
subgroups can be checked on any open cover of the base. -/
theorem glue (L : ∀ i, classes c D (V i)) (compat : ∀ i k (B : Over S)
    (f : B ⟶ V i) (g : B ⟶ V k), f ≫ j i = g ≫ j k →
      pull c D f (L i) = pull c D g (L k)) :
    ∃! M : classes c D T, ∀ i, pull c D (j i) M = L i := by
  classical
  let p := proj C T
  let m := (RelativePicard.mark c T).left
  let U (i : ι) := (j i).left.opensRange
  have hc := section_proj c T
  have openJ (i) : IsOpenImmersion (C ◁ j i).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (whisker_square C (j i)) inferInstance
  choose e coh rep using (fun i => exists_represents (C ◁ j i).left (L i).val)
  have cohi (i : ι) : CoherentOn (p ⁻¹ᵁ U i) (e i) := by
    rw [← whisker_range]; exact coh i
  have overlap (i k : ι) : ∃ a, Identifies (p ⁻¹ᵁ (U i ⊓ U k)) (e i) (e k) a := by
    let v := inclusion T (U i ⊓ U k)
    have : IsOpenImmersion v.left := inferInstanceAs (IsOpenImmersion ((U i ⊓ U k) : T.left.Opens).ι)
    have : IsOpenImmersion (C ◁ v).left :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) (whisker_square C v) inferInstance
    have hv : v.left.opensRange = U i ⊓ U k := Scheme.Opens.opensRange_ι _
    let f := lift (j i) v (show v.left.opensRange ≤ U i from hv.le.trans inf_le_left)
    let g := lift (j k) v (show v.left.opensRange ≤ U k from hv.le.trans inf_le_right)
    have hf : f ≫ j i = v := lift_fac ..
    have hg : g ≫ j k = v := lift_fac ..
    have r₁ := (rep i).pull (C ◁ f).left
    have r₂ := (rep k).pull (C ◁ g).left
    rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, hf] at r₁
    rw [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, hg] at r₂
    rw [← hv, ← whisker_range]
    exact (identifies_iff_eq _ r₁ r₂).mpr (congrArg Subtype.val (compat i k _ f g (hf.trans hg.symm)))
  choose a ha using overlap
  obtain ⟨E,hE⟩ := glue_frames p m hc hp U cover (fun i => normalize p m (e i))
    (fun i => (cohi i).normalize p m hc) (fun i k => normalized p m (a i k))
    (fun i k => (ha i k).normalized p m hc) (fun i k => normalized_pull p m hc _)
  let M := rigidify c (QuotientGroup.mk E)
  have res (i : ι) : Picard.pull (C ◁ j i).left M = (L i).val := by
    have he := hE i
    rw [← whisker_range] at he
    have h := (identifies_iff_eq _ (represents_rigidify c (j i) (rep i)) (pull_represents _ E)).mp he
    have hm := ((mem_classes c D _).mp (L i).property).1
    rw [rigidify_eq c hm] at h
    rw [show M = _ from rfl, rigidify_pull, ← h, rigidify_eq c hm]
  have hM : M ∈ classes c D T := by
    apply (mem_classes c D _).mpr
    refine ⟨rigidify_mark c _,?_⟩
    intro k _ _ t x
    have : Subsingleton (Over.mk t).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    obtain ⟨i,hi⟩ := cover (x.left (IsLocalRing.closedPoint k))
    have hx : Set.range x.left ⊆ Set.range (j i).left := by
      rintro _ ⟨y,rfl⟩
      rwa [Subsingleton.elim y (IsLocalRing.closedPoint k)]
    let f := lift (j i) x hx
    have hf : f ≫ j i = x := lift_fac ..
    rw [← hf, MonoidalCategory.whiskerLeft_comp, Over.comp_left, Picard.pull_comp_apply, res]
    exact ((mem_classes c D _).mp (L i).property).2 k t f
  refine ⟨⟨M,hM⟩,fun i => Subtype.ext (res i),fun N hN => Subtype.ext ?_⟩
  apply PicardDescent.ext c j cover hp ((mem_classes c D _).mp N.property).1 (rigidify_mark c _)
  exact fun i => (congrArg Subtype.val (hN i)).trans (res i).symm
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
