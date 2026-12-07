import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DeckUnits
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard
universe u
noncomputable section
variable {X Y B E : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
    {t : B ⟶ X} {p : E ⟶ Y} {s : E ⟶ B} (H : IsPullback p s q t)
def baseChangeHom (g : G) : E ⟶ E :=
  H.lift (p ≫ A.hom g) s (by rw [Category.assoc, A.over, H.w])
@[reassoc (attr := simp)]
theorem baseChangeHom_fst (g : G) : A.baseChangeHom H g ≫ p = p ≫ A.hom g := H.lift_fst ..
@[reassoc (attr := simp)]
theorem baseChangeHom_snd (g : G) : A.baseChangeHom H g ≫ s = s := H.lift_snd ..
def baseChange : DeckAction s G where
  hom := A.baseChangeHom H
  one := H.hom_ext (by simp [A.one]) (by simp)
  mul g k := H.hom_ext (by simp [A.mul]) (by simp)
  over := A.baseChangeHom_snd H
theorem baseChange_transitive (ht : A.LocallyTransitive) : (A.baseChange H).LocallyTransitive := by
  intro V f h e v
  have w : (f ≫ p) ≫ q = (h ≫ p) ≫ q := by simp only [Category.assoc, H.w]; rw [← Category.assoc, e, Category.assoc]
  obtain ⟨g,U,hU,hg⟩ := ht (f ≫ p) (h ≫ p) w v
  refine ⟨g,U,hU,H.hom_ext ?_ ?_⟩
  · simpa only [Category.assoc, baseChange, baseChangeHom_fst] using hg
  · simp only [Category.assoc, baseChange, baseChangeHom_snd, e]
theorem baseChange_split {ι : Type*} [Fintype ι] {a b : ι → Γ(Y,⊤)} (h : A.SplitsDiagonal a b) :
    (A.baseChange H).SplitsDiagonal (fun i => p.appTop (a i)) (fun i => p.appTop (b i)) := by
  classical
  intro g
  have eq (z : Γ(Y,⊤)) : ((A.baseChange H).hom g).appTop (p.appTop z) =
      p.appTop ((A.hom g).appTop z) := congr($(congrArg Scheme.Hom.appTop (A.baseChangeHom_fst H g)) z)
  simp only [eq, ← map_mul, ← map_sum, h g, apply_ite, map_one, map_zero]
  split <;> simp_all
/-- Finite étale torsor data in terms of the local deck action and the
idempotent supported on its identity sheet. -/
structure FiniteTorsor [Fintype G] : Prop where
  finite : IsFinite q
  etale : Etale q
  surjective : Surjective q
  transitive : A.LocallyTransitive
  splitting : ∃ (n : ℕ) (a b : Fin n → Γ(Y,⊤)), A.SplitsDiagonal a b
theorem FiniteTorsor.baseChange [Fintype G] (h : A.FiniteTorsor) : (A.baseChange H).FiniteTorsor where
  finite := MorphismProperty.of_isPullback (P := @IsFinite) H h.finite
  etale := MorphismProperty.of_isPullback (P := @Etale) H h.etale
  surjective := MorphismProperty.of_isPullback (P := @Surjective) H h.surjective
  transitive := A.baseChange_transitive H h.transitive
  splitting := by
    obtain ⟨n,a,b,hs⟩ := h.splitting
    exact ⟨n,_,_,A.baseChange_split H hs⟩
theorem FiniteTorsor.descend [Fintype G] (h : A.FiniteTorsor) (D : FrameDescent.ActionFrames A.hom) :
    ∃ L : Picard.Group X, Picard.pull q L = QuotientGroup.mk D.equations := by
  have := h.finite
  have := h.etale
  have := h.surjective
  obtain ⟨n,a,b,hs⟩ := h.splitting
  exact A.descend D (A.descendsUnits h.transitive) (injective_stalk q) hs
    (A.transitive_on_fiber h.transitive) q.isOpenMap
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
