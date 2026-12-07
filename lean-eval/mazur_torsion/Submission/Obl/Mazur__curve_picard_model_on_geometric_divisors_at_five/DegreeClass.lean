import Submission.Lib.CurvePicardDiagonal.UniversalClass
import Mathlib.AlgebraicGeometry.Pullbacks
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DegreeClass
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
abbrev total {M : Type*} : (M →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ
theorem total_domCongr {M N : Type*} (e : M ≃ N) (D : M →₀ ℤ) :
    total ((Finsupp.domCongr e) D) = total D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D F hD hF => simp only [map_add, hD, hF]
  | single x b => simp [total, Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
variable {S : Scheme.{u}} {C : Over S} [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
def HasDegree (T : Over S) (n : ℤ) (L : Picard.Group (C ⊗ T).left) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ T),
    ∃ D : (Over.mk t ⟶ C) →₀ ℤ, total D = n ∧ Picard.pull (C ◁ x).left L = fiberClass C t (.ofAdd D)
theorem hasDegree_pull {T U : Over S} {n : ℤ} {L : Picard.Group (C ⊗ T).left}
    (h : HasDegree T n L) (g : U ⟶ T) : HasDegree U n (Picard.pull (C ◁ g).left L) := by
  intro k _ _ t x
  rw [← Picard.pull_comp_apply, ← Over.comp_left, ← whiskerLeft_comp]
  exact h k t (x ≫ g)
variable (c : Over.mk (𝟙 S) ⟶ C) (T : Over S)
def rigidify (L : Picard.Group (C ⊗ T).left) : Picard.Group (C ⊗ T).left :=
  L / Picard.pull (snd C T).left (Picard.pull (RelativePicard.mark c T).left L)
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] in
theorem rigidify_mark (L : Picard.Group (C ⊗ T).left) :
    Picard.pull (RelativePicard.mark c T).left (rigidify c T L) = 1 := by
  rw [rigidify, map_div, ← Picard.pull_comp_apply, ← Over.comp_left,
    show RelativePicard.mark c T ≫ snd C T = 𝟙 _ from lift_snd _ _, Over.id_left, Picard.pull_id_apply, div_self']
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] in
theorem rigidify_pull {U : Over S} (g : U ⟶ T) (L : Picard.Group (C ⊗ T).left) :
    Picard.pull (C ◁ g).left (rigidify c T L) = rigidify c U (Picard.pull (C ◁ g).left L) := by
  simp only [rigidify,map_div]
  congr 1
  rw [← Picard.pull_comp_apply, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, Picard.pull_comp_apply,
    ← Picard.pull_comp_apply g.left, ← Over.comp_left, ← RelativePicard.mark_natural, Over.comp_left, Picard.pull_comp_apply]
omit [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] in
theorem rigidify_at_field {k : Type u} [Field k] (t : Spec (.of k) ⟶ S) (x : Over.mk t ⟶ T)
    (L : Picard.Group (C ⊗ T).left) :
    Picard.pull (C ◁ x).left (rigidify c T L) = Picard.pull (C ◁ x).left L := by
  have : Subsingleton (Over.mk t).left := inferInstanceAs (Subsingleton (Spec (.of k)))
  rw [rigidify_pull, rigidify, Picard.eq_one_of_subsingleton (Picard.pull (RelativePicard.mark c (Over.mk t)).left _),
    map_one, div_one]
private theorem map_difference {M G : Type*} [AddCommGroup M] [CommGroup G]
    (f : Multiplicative M →* G) (x y : M) :
    f (.ofAdd (x - y)) = f (.ofAdd x) / f (.ofAdd y) :=
  f.map_div (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
def difference {n : ℤ} (L M : Picard.Group (C ⊗ T).left) (hL : HasDegree T n L) (hM : HasDegree T n M) :
    RelativePicard.classes c T := by
  refine ⟨rigidify c T (L / M), rigidify_mark .., fun k _ _ t x => ?_⟩
  obtain ⟨D,hD,eD⟩ := hL k t x
  obtain ⟨F,hF,eF⟩ := hM k t x
  rw [rigidify_at_field, map_div,eD,eF]
  have eqDF := map_difference (M := (Over.mk t ⟶ C) →₀ ℤ) (G := Picard.Group (pullback C.hom t))
    (fiberClass C t) D F
  refine ⟨Multiplicative.ofAdd (D - F), show total (D - F) = 0 by rw [map_sub,hD,hF,sub_self], ?_⟩
  exact eqDF
def markedPower (d : Picard.Group (C ⊗ C).left) (n : ℕ) : Picard.Group (C ⊗ T).left :=
  (Picard.pull (C ◁ (toUnit T ≫ c)).left d) ^ n
theorem markedPower_degree (d : Picard.Group (C ⊗ C).left) (hd : IsPointClass C d) (n : ℕ) :
    HasDegree T n (markedPower c T d n) := by
  intro k _ _ t x
  let b : Over.mk t ⟶ C := toUnit _ ≫ c
  refine ⟨n • Finsupp.single b 1,by simp [total],?_⟩
  rw [markedPower,map_pow, ← Picard.pull_comp_apply, ← Over.comp_left, ← whiskerLeft_comp,
    ← Category.assoc x, comp_toUnit, hd k t b]
  exact ((fiberClass C t).map_pow (.ofAdd (Finsupp.single b 1)) n).symm
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DegreeClass
