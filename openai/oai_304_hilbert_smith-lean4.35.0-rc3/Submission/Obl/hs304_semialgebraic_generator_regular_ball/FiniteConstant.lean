import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generator_regular_ball

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance finiteConstantOpenRestrictionAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : Topology.IsOpenEmbedding i) : (hi.sheafPullback (ModuleCat.{0} ℝ)).Additive where
  map_add := by intros; rfl

/-- Constant real sheaves with a finite-dimensional coefficient space. -/
def IsFiniteConstantSheaf {X : TopCat.{0}} (F : RealSheaf X) : Prop :=
  ∃ V : FGModuleCat.{0} ℝ, Nonempty (F ≅
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
      ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V))

/-- Restriction of constant sheaves preserves the coefficient space. This
follows from uniqueness of the left adjoint to global sections. -/
def openRestrictionConstantIso {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : Topology.IsOpenEmbedding i) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ) ⋙
        hi.sheafPullback (ModuleCat.{0} ℝ) ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ) := by
  let adj := (constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
    (isTerminalTop : IsTerminal (⊤ : Opens Y))).comp
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) i).ofNatIsoLeft
        (hi.sheafPullbackIso (ModuleCat.{0} ℝ)))
  exact adj.leftAdjointUniq
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
      (isTerminalTop : IsTerminal (⊤ : Opens X)))

/-- Iterated sectionwise open restriction is restriction along the composite. -/
def openRestrictionCompIso {X U W : TopCat.{0}} (i : U ⟶ X) (k : W ⟶ U)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k) :
    hi.sheafPullback (ModuleCat.{0} ℝ) ⋙ hk.sheafPullback (ModuleCat.{0} ℝ) ≅
      (show Topology.IsOpenEmbedding (k ≫ i) from hi.comp hk).sheafPullback
        (ModuleCat.{0} ℝ) := by
  let adj₁ := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) i).ofNatIsoLeft
    (hi.sheafPullbackIso (ModuleCat.{0} ℝ))
  let adj₂ := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) k).ofNatIsoLeft
    (hk.sheafPullbackIso (ModuleCat.{0} ℝ))
  exact (adj₁.comp adj₂).leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) (k ≫ i)).ofNatIsoLeft
      ((show Topology.IsOpenEmbedding (k ≫ i) from hi.comp hk).sheafPullbackIso
        (ModuleCat.{0} ℝ)))

/-- Finite constant cohomology remains finite constant after shrinking. -/
theorem IsFiniteConstantSheaf.restrict {X Y : TopCat.{0}} {F : RealSheaf Y}
    (hF : IsFiniteConstantSheaf F) (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    IsFiniteConstantSheaf ((hi.sheafPullback (ModuleCat.{0} ℝ)).obj F) := by
  obtain ⟨V, ⟨e⟩⟩ := hF
  exact ⟨V, ⟨(hi.sheafPullback (ModuleCat.{0} ℝ)).mapIso e ≪≫
    (openRestrictionConstantIso i hi).app _⟩⟩

/-- Isomorphic sheaves have the same finite constant property. -/
theorem IsFiniteConstantSheaf.of_iso {X : TopCat.{0}} {F G : RealSheaf X}
    (hF : IsFiniteConstantSheaf F) (e : G ≅ F) : IsFiniteConstantSheaf G := by
  obtain ⟨V, ⟨f⟩⟩ := hF
  exact ⟨V, ⟨e ≪≫ f⟩⟩

/-- Zero is a finite constant sheaf, with the zero-dimensional coefficient space. -/
theorem isFiniteConstantSheaf_of_isZero {X : TopCat.{0}} {F : RealSheaf X}
    (hF : IsZero F) : IsFiniteConstantSheaf F := by
  let S := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
  let : S.IsLeftAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
      (isTerminalTop : IsTerminal (⊤ : Opens X))).isLeftAdjoint
  refine ⟨FGModuleCat.of ℝ (Fin 0 → ℝ), ⟨?_⟩⟩
  exact hF.iso (S.map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℝ (Fin 0 → ℝ))))

/-- Finite constancy after restriction to an actual open subspace. -/
def FiniteConstantOn {X : TopCat.{0}} (F : RealSheaf X) (W : Opens X) : Prop :=
  IsFiniteConstantSheaf ((W.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).obj F)

/-- Any open embedding whose image lies in the regular open inherits finite
constancy. This permits passage from a regular open to a chart ball. -/
theorem FiniteConstantOn.restrict {X U : TopCat.{0}} {F : RealSheaf X} {W : Opens X}
    (hF : FiniteConstantOn F W) (i : U ⟶ X) (hi : Topology.IsOpenEmbedding i)
    (hW : Set.range i ⊆ W) :
    IsFiniteConstantSheaf ((hi.sheafPullback (ModuleCat.{0} ℝ)).obj F) := by
  let k : U ⟶ TopCat.of W := TopCat.ofHom
    ⟨fun x => ⟨i x, hW ⟨x, rfl⟩⟩, i.hom.continuous.subtype_mk _⟩
  have hk : Topology.IsOpenEmbedding k :=
    Topology.IsOpenEmbedding.of_comp k W.isOpenEmbedding hi
  exact (IsFiniteConstantSheaf.restrict hF k hk).of_iso
    ((openRestrictionCompIso W.inclusion' k W.isOpenEmbedding hk).app F).symm

/-- Finite constancy is preserved on smaller open subsets. -/
theorem FiniteConstantOn.mono {X : TopCat.{0}} {F : RealSheaf X} {U W : Opens X}
    (hF : FiniteConstantOn F W) (hUW : U ≤ W) : FiniteConstantOn F U := by
  exact hF.restrict U.inclusion' U.isOpenEmbedding (by
    rintro _ ⟨x, rfl⟩
    exact hUW x.property)

/-- Generic finite constancy of individual sheaves gives a common nonempty
regular open for any finite list, by repeated shrinking. -/
theorem finiteConstantOn_finite_family {X : TopCat.{0}} {ι : Type}
    (F : ι → RealSheaf X)
    (hgen : ∀ t : ι, ∀ V : Opens X, (V : Set X).Nonempty →
      ∃ W : Opens X, W ≤ V ∧ (W : Set X).Nonempty ∧ FiniteConstantOn (F t) W)
    (S : Finset ι) (V : Opens X) (hne : (V : Set X).Nonempty) :
    ∃ W : Opens X, W ≤ V ∧ (W : Set X).Nonempty ∧
      ∀ t ∈ S, FiniteConstantOn (F t) W := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty => exact ⟨V, le_rfl, hne, by simp⟩
  | @insert t S ht ih =>
      obtain ⟨W, hWV, hW, hSF⟩ := ih V hne
      obtain ⟨U, hUW, hU, htF⟩ := hgen t W hW
      refine ⟨U, hUW.trans hWV, hU, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact htF
      · exact (hSF r hr).mono hUW

/-- For a bounded family indexed by the integers, generic finite constancy
in each degree yields simultaneous finite constancy in every degree. -/
theorem finiteConstantOn_bounded_family {X : TopCat.{0}} (F : ℤ → RealSheaf X)
    (hbounded : ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → IsZero (F r))
    (hgen : ∀ r : ℤ, ∀ V : Opens X, (V : Set X).Nonempty →
      ∃ W : Opens X, W ≤ V ∧ (W : Set X).Nonempty ∧ FiniteConstantOn (F r) W)
    (V : Opens X) (hne : (V : Set X).Nonempty) :
    ∃ W : Opens X, W ≤ V ∧ (W : Set X).Nonempty ∧
      ∀ r : ℤ, FiniteConstantOn (F r) W := by
  obtain ⟨a, b, hab⟩ := hbounded
  obtain ⟨W, hWV, hW, hFW⟩ := finiteConstantOn_finite_family F hgen (Finset.Icc a b) V hne
  refine ⟨W, hWV, hW, ?_⟩
  intro r
  by_cases hr : a ≤ r ∧ r ≤ b
  · exact hFW r (Finset.mem_Icc.mpr hr)
  · apply isFiniteConstantSheaf_of_isZero
    exact (W.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).map_isZero
      (hab r (by omega))

end
end Submission.Obl.hs304_semialgebraic_generator_regular_ball
