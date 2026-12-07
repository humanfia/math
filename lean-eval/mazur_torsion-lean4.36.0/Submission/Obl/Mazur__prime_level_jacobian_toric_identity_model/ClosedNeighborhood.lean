import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.BranchNeighborhood
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.ModularCondition
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.IntegralTranslations
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open PicardBaseChange FrameSections HilbertChart LevelCrossings PicardExcision IntegralTranslations
noncomputable section
universe u
private theorem balanced_near {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [Algebra (ZMod p) k] (D : TorusMark p k) {C T : Over (Spec (.of k))}
    (e : C ≅ fiber p k) (L : Picard.Group (C ⊗ T).left) (x : affineTest k k ⟶ T)
    (hx : Picard.pull (C ◁ x).left L = 1) :
    ∃ V : T.left.Opens, x.left (closedPoint k) ∈ V ∧
      ∀ (E : Type) [Field E] [IsAlgClosed E] (v : Spec (.of E) ⟶ Spec (.of k)) (y : Over.mk v ⟶ T),
        y.left (closedPoint E) ∈ V → Picard.pull (C ◁ y).left L ∈ balanced ((Over.pullback v).obj C) := by
  let b (s : Bool) := D.branch s ≫ e.inv
  let M (s : Bool) := Picard.pull ((Over.pullback T.hom).map (b s)).left L
  have hx' (s : Bool) : Picard.pull (projectiveLine k ◁ x).left (M s) = 1 := by
    rw [← branch_pull,hx,map_one]
  choose V hm h using fun s ↦ projective_trivial_near (M s) x (hx' s)
  refine ⟨V false ⊓ V true,⟨hm false,hm true⟩,?_⟩
  intro E _ _ v y hy
  obtain ⟨v,rfl⟩ := Spec.map_surjective v
  let := v.hom.toAlgebra
  let F := Over.pullback (Spec.algebraMap k E)
  let A := Picard.pull (C ◁ y).left L
  apply (balanced_transport (F.mapIso e) A).mp
  apply (D.geometric_branches E _).mpr
  intro s
  have hs : y.left (closedPoint E) ∈ V s := by cases s <;> first | exact hy.1 | exact hy.2
  have H := h s E y hs
  change Picard.pull (F.map (D.branch s)).left (Picard.pull (F.map e.inv).left A) = 1
  rw [← Picard.pull_comp_apply,← Over.comp_left,← F.map_comp]
  exact (branch_pull (b s) y L).trans H
private def specialLine {S B : Scheme.{u}} (i : B ⟶ S) (C T : Over S) (L : Picard.Group (C ⊗ T).left) :
    Picard.Group ((Over.pullback i).obj C ⊗ (Over.pullback i).obj T).left :=
  Picard.pull (fiberIso i C ((Over.pullback i).obj T)).hom
    (Picard.pull (C ◁ (Over.mapPullbackAdj i).counit.app T).left L)
private theorem specialLine_test {S B : Scheme.{u}} (i : B ⟶ S) (C T : Over S)
    (L : Picard.Group (C ⊗ T).left) {V : Over B} (x : (Over.map i).obj V ⟶ T) :
    Picard.pull ((Over.pullback i).obj C ◁ (Over.mapPullbackAdj i).homEquiv V T x).left (specialLine i C T L) =
      Picard.pull (fiberIso i C V).hom (Picard.pull (C ◁ x).left L) := by
  let y := (Over.mapPullbackAdj i).homEquiv V T x
  rw [specialLine,← Picard.pull_comp_apply,fiberIso_natural,Picard.pull_comp_apply]
  congr 1
  rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp]
  exact congrArg (fun f ↦ Picard.pull (C ◁ f).left L)
    (by
      have h := ((Over.mapPullbackAdj i).homEquiv V T).symm_apply_apply x
      rw [Adjunction.homEquiv_symm_apply] at h
      exact h)
/-- A closed-fiber open on which a family is balanced gives an open in the
total parameter scheme at the identity section. -/
theorem closed_neighborhood (p : ℕ) [Fact p.Prime] (T : Over (Spec (.of (wittRing p))))
    (L : Picard.Group (wittCurve p ⊗ T).left) (σ : Over.mk (𝟙 _) ⟶ T)
    (hσ : Picard.pull (wittCurve p ◁ σ).left L = 1) :
    ∃ U : T.left.Opens, σ.left (closedPoint (wittRing p)) ∈ U ∧
      ∀ (E : Type) [Field E] [IsAlgClosed E] (v : Spec (.of E) ⟶ Spec (.of (closedField p)))
        (x : Over.mk (v ≫ closedMap p) ⟶ T), x.left (closedPoint E) ∈ U →
          Picard.pull (wittCurve p ◁ x).left L ∈ wittCondition p E (v ≫ closedMap p) := by
  let R := wittRing p
  let k := closedField p
  let i := closedMap p
  let C := wittCurve p
  let F := Over.pullback i
  let d := Over.mapPullbackAdj i
  let Y := F.obj T
  let π := pullback.fst T.hom i
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion π := inferInstanceAs (IsClosedImmersion (pullback.fst T.hom i))
  have := closedCharP p
  have := Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
  let := ZMod.algebra k p
  obtain ⟨D⟩ := exists_torusMark p k
  let A := affineTest k k
  let a := toBase ((Over.map i).obj A)
  let x₀ := d.homEquiv A T (a ≫ σ)
  let L' := specialLine i C T L
  have h₀ : Picard.pull (F.obj C ◁ x₀).left L' = 1 := by
    rw [specialLine_test,whiskerLeft_comp,Over.comp_left,Picard.pull_comp_apply,hσ,map_one,map_one]
  obtain ⟨V,hx,good⟩ := balanced_near D (iterated p i) L' x₀ h₀
  let U : T.left.Opens := ⟨(π '' (V : Set Y.left)ᶜ)ᶜ,(π.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have mem (z : Y.left) : π z ∈ U ↔ z ∈ V := by
    change π z ∉ π '' (V : Set Y.left)ᶜ ↔ _
    constructor
    · intro h
      by_contra hn
      exact h ⟨z,hn,rfl⟩
    · rintro h ⟨w,hw,eq⟩
      exact hw (π.isClosedEmbedding.injective eq ▸ h)
  have fac {V' : Over (Spec (.of k))} (f : (Over.map i).obj V' ⟶ T) :
      (d.homEquiv V' T f).left ≫ π = f.left := by
    have h := (d.homEquiv V' T).symm_apply_apply f
    rw [Adjunction.homEquiv_symm_apply] at h
    exact congrArg Over.Hom.left h
  have ex : π (x₀.left (closedPoint k)) = σ.left (closedPoint R) :=
    (congrArg (fun f : Spec (.of k) ⟶ T.left ↦ f (closedPoint k)) (fac (a ≫ σ))).trans
      (congrArg σ.left (IsLocalRing.PrimeSpectrum.comap_residue R _))
  refine ⟨U,ex ▸ (mem _).mpr hx,?_⟩
  intro E _ _ v x hxU
  let y := d.homEquiv (Over.mk v) T x
  have hy : y.left (closedPoint E) ∈ V := (mem _).mp <|
    (congrArg (fun f : Spec (.of E) ⟶ T.left ↦ f (closedPoint E)) (fac (V' := Over.mk v) x)).symm ▸ hxU
  have hb := good E v y hy
  rw [show y = d.homEquiv (Over.mk v) T x from rfl,specialLine_test] at hb
  let f : (Over.pullback v).obj (F.obj C) ≅ (Over.pullback (v ≫ i)).obj C :=
    Over.isoMk (fiberIso i C (Over.mk v)) (pullbackLeftPullbackSndIso_hom_snd ..)
  have := charP_of_injective_ringHom (f := (Spec.preimage v).hom) (Spec.preimage v).hom.injective p
  rw [wittCondition_closed]
  exact (balanced_transport f.symm (Picard.pull (C ◁ x).left L)).mp hb
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
