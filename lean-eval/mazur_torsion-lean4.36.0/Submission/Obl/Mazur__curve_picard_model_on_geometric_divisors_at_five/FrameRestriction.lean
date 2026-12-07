import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameDescent
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.OpenPicard
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace FrameDescent
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard
noncomputable section
universe u
variable {W X Y Z : Scheme.{u}}
def pullFrames (j : X ⟶ Y) : Frames Y →* Frames X where
  toFun e x := pullFamilies j (e (j x))
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
theorem pullFrames_comp (f : X ⟶ Y) (g : Y ⟶ Z) (e : Frames Z) :
    pullFrames f (pullFrames g e) = pullFrames (f ≫ g) e := by
  funext x
  exact RegularFamilies.pull_comp f g (e _)
theorem pullFrames_id (e : Frames X) : pullFrames (𝟙 X) e = e :=
  funext fun x => RegularFamilies.pull_id (e x)
/-- The two morphisms in the section retraction act contravariantly on frames. -/
theorem normalize_eq (p : X ⟶ Y) (c : Y ⟶ X) (e : Frames X) :
    normalize p c e = e / pullFrames (p ≫ c) e := by
  funext x
  exact congrArg (e x / ·) (RegularFamilies.pull_comp p c _)
def Represents (j : X ⟶ Y) (e : Frames Y) (L : Picard.Group X) : Prop :=
  ∃ E : LocalEquations.equations (regularAt X),
    E.val = pullFrames j e ∧ QuotientGroup.mk E = L
theorem Represents.pull {j : Y ⟶ Z} {e : Frames Z} {L : Picard.Group Y}
    (h : Represents j e L) (f : X ⟶ Y) : Represents (f ≫ j) e (Picard.pull f L) := by
  obtain ⟨E, he, rfl⟩ := h
  refine ⟨LocalEquations.pullEquations f f.continuous (pullFamilies f) (regular_pull f) E, ?_, rfl⟩
  change pullFrames f E.val = _
  rw [he, pullFrames_comp]
theorem Represents.pullFrames {j : X ⟶ Y} {f : Y ⟶ Z} {e : Frames Z} {L : Picard.Group X}
    (h : Represents (j ≫ f) e L) : Represents j (pullFrames f e) L := by
  simpa only [Represents, pullFrames_comp] using h
theorem Represents.div {j : X ⟶ Y} {e f : Frames Y} {L M : Picard.Group X}
    (h : Represents j e L) (k : Represents j f M) : Represents j (e / f) (L / M) := by
  obtain ⟨E, he, rfl⟩ := h
  obtain ⟨F, hf, rfl⟩ := k
  exact ⟨E / F, by rw [map_div, ← he, ← hf]; rfl, rfl⟩
theorem mk_represents (e : LocalEquations.equations (regularAt X)) :
    Represents (𝟙 X) e.val (QuotientGroup.mk e) :=
  ⟨e, (pullFrames_id _).symm, rfl⟩
theorem pull_represents (j : X ⟶ Y) (e : LocalEquations.equations (regularAt Y)) :
    Represents j e.val (Picard.pull j (QuotientGroup.mk e)) := by
  simpa only [Category.comp_id] using (mk_represents e).pull j
theorem Represents.normalize {p : X ⟶ Y} {c : Y ⟶ X} {p' : W ⟶ Z} {c' : Z ⟶ W}
    {v : W ⟶ X} {j : Z ⟶ Y} (hp : v ≫ p = p' ≫ j) (hc : c' ≫ v = j ≫ c)
    {e : Frames X} {L : Picard.Group W} (h : Represents v e L) :
    Represents v (normalize p c e) (L / Picard.pull p' (Picard.pull c' L)) := by
  rw [normalize_eq]
  apply h.div
  apply Represents.pullFrames
  rw [← Category.assoc, hp, Category.assoc, ← hc]
  simpa only [Category.assoc] using (h.pull c').pull p'
variable (j : X ⟶ Y) [IsOpenImmersion j]
theorem exists_represents (L : Picard.Group X) :
    ∃ e : Frames Y, CoherentOn j.opensRange e ∧ Represents j e L := by
  classical
  induction L using QuotientGroup.induction_on with
  | H E =>
    choose a ha using fun x => OpenPicard.extend_family j (E.val x)
    let e : Frames Y := Function.extend j a (fun _ => 1)
    have he (x : X) : e (j x) = a x := j.isOpenEmbedding.injective.extend_apply _ _ _
    have hr : E.val = pullFrames j e := funext fun x => by
      change _ = pullFamilies j (e (j x))
      rw [he, ha]
    refine ⟨e, ?_, E, hr, rfl⟩
    rintro _ ⟨x, rfl⟩
    rw [← j.isOpenEmbedding.map_nhds_eq x]
    change ∀ᶠ y in 𝓝 x, e (j y) / e (j x) ∈ regularAt Y (j y)
    filter_upwards [E.property x] with y hy
    apply OpenPicard.regular_of_pull j
    rwa [map_div, he, he, ha, ha]
theorem identifies_iff_eq {e f : Frames Y} {L M : Picard.Group X}
    (h : Represents j e L) (k : Represents j f M) :
    (∃ a, Identifies j.opensRange e f a) ↔ L = M := by
  obtain ⟨E, he, rfl⟩ := h
  obtain ⟨F, hf, rfl⟩ := k
  have quotient : (QuotientGroup.mk E : Picard.Group X) = QuotientGroup.mk F ↔
      E / F ∈ LocalEquations.principal (regularAt X) := by
    rw [← div_eq_one]
    exact QuotientGroup.eq_one_iff (E / F)
  rw [quotient]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨pullFamilies j a, fun x => ?_⟩
    have hb := regular_pull j x _ (ha (j x) ⟨x,rfl⟩)
    simpa only [Subgroup.coe_div, Pi.div_apply, he, hf, pullFrames, MonoidHom.coe_mk,
      OneHom.coe_mk, map_div] using hb
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := OpenPicard.extend_family j b
    refine ⟨a, ?_⟩
    rintro _ ⟨x, rfl⟩
    apply OpenPicard.regular_of_pull j
    rw [map_div, map_div, ha]
    simpa only [Subgroup.coe_div, Pi.div_apply, he, hf, pullFrames, MonoidHom.coe_mk,
      OneHom.coe_mk] using hb x
end
end FrameDescent
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
