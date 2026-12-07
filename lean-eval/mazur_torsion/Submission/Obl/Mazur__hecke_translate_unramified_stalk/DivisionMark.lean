import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
import Submission.Lib.GeometricDivisors
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.AbelianTorsionPoints
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {S T : Scheme.{u}} {C : Over S} (J : AbelianScheme S) (b : C ⟶ J.group.X)
    (n : ℕ) (c : 𝟙_ (Over S) ⟶ C) (hc : c ≫ b = η[J.group.X])
/-- The group of n-torsion acts simply transitively on the marked fiber. -/
def markFiber : (subgroup n J).X ⟶ division J b n :=
  pullback.lift (toUnit _ ≫ c) (torsionInclusion J n) (by
    rw [Category.assoc, hc, ← Hom.one_def, power, comp_pow, Category.comp_id, torsionInclusion_pow])
/-- The identity in the marked group fiber gives a section of the division cover. -/
def mark : 𝟙_ (Over S) ⟶ division J b n := η[(subgroup n J).X] ≫ markFiber J b n c hc
private theorem incl_mon : IsMonHom (torsionInclusion J n) := by
  let := J.commutative
  exact inferInstanceAs (IsMonHom (equalizer.ι ((𝟙 J.group : J.group ⟶ _) ^ n) 1).hom.hom)
private theorem mark_translate : translate J b n (toUnit _ ≫ mark J b n c hc) (𝟙 (subgroup n J).X) =
    markFiber J b n c hc := by
  have := incl_mon J n
  apply pullback.hom_ext
  · simp only [translate, mark, markFiber, pullback.lift_fst, Category.assoc]
    congr 1
    rw [← Category.assoc]
    rw [toUnit_unique (η[(subgroup n J).X] ≫ toUnit _) (𝟙 _), Category.id_comp]
  · simp only [translate, mark, markFiber, pullback.lift_snd, Category.assoc, Category.id_comp,
      IsMonHom.one_hom, ← Hom.one_def, _root_.one_mul]
/-- Translating the witness by its value at the mark makes its restriction
to the marked fiber equal to its group homomorphism. -/
theorem normalized_extension (w : Witness J b n) :
    ∃ v : division J b n ⟶ w.target.X, markFiber J b n c hc ≫ v = w.φ.hom.hom := by
  let := w.commutative
  let t := mark J b n c hc ≫ w.r
  refine ⟨w.r / (toUnit _ ≫ t), ?_⟩
  rw [GrpObj.comp_div, ← Category.assoc (markFiber ..) (toUnit _), toUnit_unique (markFiber .. ≫ _) (toUnit _)]
  have he := w.equivariant (toUnit _ ≫ mark J b n c hc) (𝟙 (subgroup n J).X)
  rw [mark_translate, Category.id_comp, Category.assoc] at he
  rw [he]
  change ((toUnit _ ≫ t) * w.φ.hom.hom) / (toUnit _ ≫ t) = _
  exact mul_div_cancel_left _ _
variable (i : T ⟶ S)
private theorem map_power : (Over.pullback i).map (power J n) = power (baseChange i J) n := by
  let F := Over.pullback i
  let : GrpObj (F.obj J.group.X) := F.grpObjObj (G := J.group.X)
  have h := map_pow F.homMonoidHom (𝟙 J.group.X : J.group.X ⟶ _) n
  change F.map (power J n) = (F.map (𝟙 J.group.X)) ^ n at h
  rwa [F.map_id] at h
/-- The torsion group commutes with base change, compatibly with its inclusion. -/
theorem torsion_baseChange :
    ∃ e : (Over.pullback i).mapGrp.obj (subgroup n J) ≅ subgroup n (baseChange i J),
      e.hom.hom.hom ≫ torsionInclusion (baseChange i J) n = (Over.pullback i).map (torsionInclusion J n) := by
  let F := Over.pullback i
  let K := baseChange i J
  let G := subgroup n J
  let : GrpObj (F.obj J.group.X) := F.grpObjObj (G := J.group.X)
  let : GrpObj (F.obj G.X) := F.grpObjObj (G := G.X)
  let ε := Functor.Monoidal.εIso F
  have h := (isPullback_torsionInclusion J n).map F
  have h' : IsPullback (F.map (torsionInclusion J n)) (toUnit (F.obj G.X)) (power K n) η[K.group.X] := by
    apply h.of_iso' (Iso.refl _) (Iso.refl _) ε (Iso.refl _)
    · simp
    · apply (cancel_mono ε.inv).mp
      exact toUnit_unique ..
    · simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using map_power J n i
    · rfl
  let hK := isPullback_torsionInclusion K n
  let e := IsPullback.isoIsPullback _ _ h' hK
  have he : e.hom ≫ torsionInclusion K n = F.map (torsionInclusion J n) :=
    IsPullback.isoIsPullback_hom_fst ..
  have := mono_torsionInclusion K n
  have := incl_mon J n
  have := incl_mon K n
  have : IsMonHom e.hom := {
    one_hom := by
      apply (cancel_mono (torsionInclusion K n)).mp
      rw [Category.assoc, he, IsMonHom.one_hom, IsMonHom.one_hom]
    mul_hom := by
      apply (cancel_mono (torsionInclusion K n)).mp
      rw [Category.assoc, he, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
        tensorHom_comp_tensorHom_assoc, he] }
  exact ⟨Grp.mkIso' e, he⟩
/-- A witness on the base-changed division cover induces a nontrivial
homomorphism on the base change of the original marked fiber. -/
theorem extension_after_baseChange
    (w : Witness (baseChange i J) ((Over.pullback i).map b) n) :
    ∃ φ : (Over.pullback i).mapGrp.obj (subgroup n J) ⟶ w.target,
      φ.hom.hom ≠ 1 ∧ ∃ v : (Over.pullback i).obj (division J b n) ⟶ w.target.X,
        (Over.pullback i).map (markFiber J b n c hc) ≫ v = φ.hom.hom := by
  let F := Over.pullback i
  let K := baseChange i J
  let b' := F.map b
  let c' := pullSection i c
  have hc' : c' ≫ b' = η[K.group.X] := by
    change (Functor.LaxMonoidal.ε F ≫ F.map c) ≫ F.map b = _
    rw [Category.assoc, ← F.map_comp, hc]
    rfl
  obtain ⟨e,he⟩ := torsion_baseChange J n i
  let j := markFiber J b n c hc
  let j' := markFiber K b' n c' hc'
  let d : F.obj (division J b n) ⟶ division K b' n :=
    pullback.lift (F.map (pullback.fst b (power J n))) (F.map (pullback.snd b (power J n))) (by
      rw [← map_power J n i]
      change F.map _ ≫ F.map b = _
      rw [← F.map_comp, ← F.map_comp, pullback.condition])
  have hd : F.map j ≫ d = e.hom.hom.hom ≫ j' := by
    apply pullback.hom_ext
    · simp only [d, j', markFiber, Category.assoc, pullback.lift_fst]
      rw [← F.map_comp]
      change F.map (j ≫ pullback.fst _ _) = _
      rw [show j ≫ pullback.fst _ _ = toUnit _ ≫ c from pullback.lift_fst .., F.map_comp]
      change _ = e.hom.hom.hom ≫ toUnit _ ≫ Functor.LaxMonoidal.ε F ≫ F.map c
      rw [← Category.assoc (toUnit _) _ (F.map c), ← Category.assoc _ _ (F.map c)]
      congr 1
      apply (cancel_mono (Functor.Monoidal.εIso F).inv).mp
      exact toUnit_unique ..
    · simp only [d, j', markFiber, Category.assoc, pullback.lift_snd]
      rw [← F.map_comp, show j ≫ pullback.snd _ _ = torsionInclusion J n from pullback.lift_snd ..]
      exact he.symm
  obtain ⟨v,hv⟩ := normalized_extension K b' n c' hc' w
  refine ⟨e.hom ≫ w.φ, fun h ↦ w.nontrivial ((cancel_epi e.hom.hom.hom).mp (h.trans (comp_one _).symm)),
    d ≫ v, ?_⟩
  rw [← Category.assoc, hd, Category.assoc, show j' ≫ v = w.φ.hom.hom from hv]
  rfl
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
