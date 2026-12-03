import Mathlib
import ChallengeDeps
import LeanPool.WhiteheadTheorem.Shapes.Pushout

/-!
# Topology of a simultaneous disk attachment
-/

noncomputable section

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

open CategoryTheory CategoryTheory.Limits Topology Set

section Pushout

variable {A X D Y : TopCat.{0}} {a : A ⟶ X} {b : A ⟶ D}
  {f : X ⟶ Y} {c : D ⟶ Y} (sq : IsPushout a b f c)

include sq

/-- A pushout has the final topology for its two structure maps. -/
theorem isClosed_iff_pushout (F : Set Y) :
    IsClosed F ↔ IsClosed (f ⁻¹' F) ∧ IsClosed (c ⁻¹' F) := by
  refine (TopCat.isClosed_iff_of_isColimit sq.cocone sq.isColimit F).trans ?_
  constructor
  · intro h
    exact ⟨h WalkingSpan.left, h WalkingSpan.right⟩
  · rintro ⟨h₁, h₂⟩ j
    exact match j with
    | WalkingSpan.zero => h₁.preimage a.hom.continuous
    | WalkingSpan.left => h₁
    | WalkingSpan.right => h₂

/-- The two maps into a pushout jointly cover its points. -/
theorem pushout_cover (y : Y) : (∃ x, f x = y) ∨ ∃ d, c d = y := by
  exact Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) y

/-- The portion of the new summand outside its attaching locus is open embedded. -/
theorem pushout_off_isOpenEmbedding (hb : IsClosed (Set.range b)) :
    IsOpenEmbedding (c.hom.restrict (Set.range b)ᶜ) := by
  let e := TopCat.homeoOfIso sq.isoPushout.symm
  have h := e.isOpenEmbedding.comp (TopCat.isOpenEmbedding_pushoutInr' a b hb)
  convert h using 1
  funext d
  exact (ConcreteCategory.congr_hom sq.inr_isoPushout_inv d).symm

/-- An unattached point of the new summand is distinct from every old point. -/
theorem pushout_off_ne_old (d : D) (hd : d ∉ Set.range b) (x : X) : c d ≠ f x := by
  intro h
  have h' := congrArg (TopCat.homeoOfIso sq.isoPushout) h
  have hc : (TopCat.homeoOfIso sq.isoPushout) (c d) = pushout.inr a b d :=
    ConcreteCategory.congr_hom sq.inr_isoPushout_hom d
  have hf : (TopCat.homeoOfIso sq.isoPushout) (f x) = pushout.inl a b x :=
    ConcreteCategory.congr_hom sq.inl_isoPushout_hom x
  exact TopCat.pushoutInr_neq_pushoutInl_of_mem_compl_range a b d hd x
    (hc.symm.trans (h'.trans hf))

end Pushout

section Sigma

variable {α : Type} {A B : α → TopCat.{0}} {g : ∀ i, A i ⟶ B i}
  {X Y : TopCat.{0}} {f : X ⟶ Y} (c : HomotopicalAlgebra.AttachCells.{0} g f)

/-- The canonical homeomorphism from a disjoint union to a colimit cofan. -/
def cofanIso {ι : Type} (D : ι → TopCat.{0}) (s : Cofan D) (hs : IsColimit s) :
    TopCat.of (Σ i, D i) ≅ s.pt :=
  (TopCat.sigmaCofanIsColimit D).coconePointUniqueUpToIso hs

theorem cofanIso_mk {ι : Type} (D : ι → TopCat.{0}) (s : Cofan D) (hs : IsColimit s)
    (i : ι) (d : D i) : (cofanIso D s hs).hom ⟨i, d⟩ = s.inj i d := by
  exact ConcreteCategory.congr_hom
    ((TopCat.sigmaCofanIsColimit D).comp_coconePointUniqueUpToIso_hom hs ⟨i⟩) d

/-- Coproduct of the boundary inclusions in an attachment. -/
def sigmaInclusion : TopCat.of (Σ i, A (c.π i)) ⟶ TopCat.of (Σ i, B (c.π i)) :=
  TopCat.ofHom ⟨fun p => ⟨p.1, g (c.π p.1) p.2⟩,
    continuous_sigma (fun i => continuous_sigmaMk.comp (g (c.π i)).hom.continuous)⟩

/-- The map from all boundaries to the old space. -/
def sigmaBoundary : TopCat.of (Σ i, A (c.π i)) ⟶ X :=
  (cofanIso _ c.cofan₁ c.isColimit₁).hom ≫ c.g₁

/-- The map from all characteristic disks to the attached space. -/
def sigmaCell : TopCat.of (Σ i, B (c.π i)) ⟶ Y :=
  (cofanIso _ c.cofan₂ c.isColimit₂).hom ≫ c.g₂

theorem sigmaCell_mk (i : c.ι) (d : B (c.π i)) : sigmaCell c ⟨i, d⟩ = c.cell i d := by
  change c.g₂ ((cofanIso _ c.cofan₂ c.isColimit₂).hom ⟨i, d⟩) = _
  rw [cofanIso_mk]
  rfl

/-- Replace the arbitrary cofans in `AttachCells` by actual disjoint unions. -/
theorem sigma_isPushout : IsPushout (sigmaBoundary c) (sigmaInclusion c) f (sigmaCell c) := by
  let e₁ := cofanIso _ c.cofan₁ c.isColimit₁
  let e₂ := cofanIso _ c.cofan₂ c.isColimit₂
  have hm : e₁.hom ≫ c.m = sigmaInclusion c ≫ e₂.hom := by
    ext ⟨i, d⟩
    change c.m (e₁.hom ⟨i, d⟩) = e₂.hom ⟨i, g (c.π i) d⟩
    rw [cofanIso_mk, cofanIso_mk]
    exact ConcreteCategory.congr_hom (c.hm i) d
  apply c.isPushout.of_iso e₁.symm (Iso.refl X) e₂.symm (Iso.refl Y)
  · simp [sigmaBoundary, e₁]
  · change c.m ≫ e₂.inv = e₁.inv ≫ sigmaInclusion c
    simpa [Category.assoc] using congrArg (fun z => e₁.inv ≫ z ≫ e₂.inv) hm
  · simp
  · simp [sigmaCell, e₂]

end Sigma

end Submission.Obl.hs304_attached_high_disks_relative_compression
