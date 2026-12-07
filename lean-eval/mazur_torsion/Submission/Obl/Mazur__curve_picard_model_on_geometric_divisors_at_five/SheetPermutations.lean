import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OrderedSheets
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DiagonalProjector
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OrderedSheets
open AlgebraicGeometry CategoryTheory Limits TupleSpace
universe u
noncomputable section
variable {S : Scheme.{u}} (X : Over S) [IsFinite X.hom] [Etale X.hom]
def reindex {n : ℕ} (g : Equiv.Perm (Fin n)) : space X n ⟶ space X n :=
  let f := assemble fun i => sheet X n (g i)
  lift X f (by
    rintro _ ⟨z,rfl⟩
    obtain ⟨K,_,_,b,hb⟩ := EtaleEquality.geometricPoint (space X n).left z
    have eq (i : Fin n) : (b ≫ f.left) ≫ (coord X n i).left = b ≫ (sheet X n (g i)).left := by
      rw [Category.assoc, ← Over.comp_left]
      exact congrArg (fun k : space X n ⟶ X => b ≫ k.left) (assemble_coord _ i)
    have inj : Function.Injective (fun i => (b ≫ f.left) ≫ (coord X n i).left) := by
      simp_rw [eq]; exact (injective_sheets X b).comp g.injective
    have h := (mem_distinct_field X (b ≫ f.left)).mpr inj
    exact (hb (IsLocalRing.closedPoint K)) ▸ h)
theorem reindex_sheet {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n) :
    reindex X g ≫ sheet X n i = sheet X n (g i) := by
  unfold reindex
  dsimp only
  rw [sheet, ← Category.assoc]
  apply Eq.trans _ (assemble_coord (fun i => sheet X n (g i)) i)
  apply congrArg (· ≫ coord X n i)
  exact lift_inclusion X _ _
def action (n : ℕ) : DeckAction (space X n).hom (Equiv.Perm (Fin n)) where
  hom g := (reindex X g).left
  one := congrArg Over.Hom.left <| hom_ext X (f := reindex X 1) (h := 𝟙 (space X n)) (fun i => by rw [reindex_sheet, Category.id_comp]; rfl)
  mul g k := congrArg Over.Hom.left <| hom_ext X (f := reindex X (g * k)) (h := reindex X g ≫ reindex X k)
    (fun i => by rw [Category.assoc, reindex_sheet, reindex_sheet, reindex_sheet]; rfl)
  over g := (reindex X g).w
theorem free (n : ℕ) : (action X n).GeometricFree := by
  intro K _ _ b g hb
  apply Equiv.ext
  intro i
  apply injective_sheets X b
  calc
    _ = b ≫ (reindex X g ≫ sheet X n i).left := by rw [reindex_sheet]
    _ = (b ≫ (action X n).hom g) ≫ (sheet X n i).left := (Category.assoc b (reindex X g).left (sheet X n i).left).symm
    _ = _ := by rw [hb]; rfl
def enumeration {n : ℕ} {K : Type u} [Field K] {t : Spec (.of K) ⟶ S} (f : Over.mk t ⟶ space X n) :
    Fin n ↪ (Over.mk t ⟶ X) where
  toFun i := f ≫ sheet X n i
  inj' _ _ h := injective_sheets X f.left (congrArg Over.Hom.left h)
theorem transitive {n : ℕ} (full : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (f : Over.mk t ⟶ space X n), Function.Surjective (enumeration X f)) : (action X n).GeometricTransitive := by
  intro K _ _ f h w
  let t := f ≫ (space X n).hom
  let f' : Over.mk t ⟶ space X n := Over.homMk f
  let h' : Over.mk t ⟶ space X n := Over.homMk h w.symm
  let e := Equiv.ofBijective (enumeration X f') ⟨(enumeration X f').injective,full K t f'⟩
  let d := Equiv.ofBijective (enumeration X h') ⟨(enumeration X h').injective,full K t h'⟩
  let g := d.trans e.symm
  refine ⟨g,congrArg Over.Hom.left (hom_ext X (f := f' ≫ reindex X g) (h := h') fun i => ?_)⟩
  rw [Category.assoc, reindex_sheet]
  exact e.apply_symm_apply (d i)
end
end OrderedSheets
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
