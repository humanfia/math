import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeChartGenericFiber
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
import Submission.Lib.GeometricDivisorDescent
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.BoundedRelations
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.GeometricDivisors Submission.Lib.GeometricDivisorDescent
open Submission.Lib.PrimeChartGenericFiber
noncomputable section
/-- An integral abelian scheme equipped with a pointed map from the given curve. -/
structure Target {C : Over base} (c : Section C) where
  A : AbelianScheme base
  a : C ⟶ A.group.X
  pointed : c ≫ a = η[_]
private def trivialAbelian (S : Scheme) : AbelianScheme S where
  group := Grp.trivial (Over S)
  smooth := inferInstanceAs (Smooth (𝟙 S))
  proper := inferInstanceAs (IsProper (𝟙 S))
  connected := by
    change GeometricallyConnected (𝟙 S)
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩
    rw [(pullback.snd (𝟙 S) x).homeomorph.connectedSpace_iff]
    infer_instance
  commutative := inferInstanceAs (IsCommMonObj (𝟙_ (Over S)))
variable {C : Over base} {c : Section C}
private def trivialTarget (c : Section C) : Target c where
  A := trivialAbelian base
  a := 1
  pointed := by rw [comp_one]; rfl
abbrev Target.generic (F : Target c) := baseChange genericInclusion F.A
abbrev Target.genericMap (F : Target c) :
    (Over.pullback genericInclusion).obj C ⟶ F.generic.group.X :=
  (Over.pullback genericInclusion).map F.a
/-- The map on the curve is the composite with a homomorphism. -/
def Target.Factors (F G : Target c) : Prop :=
  ∃ m : F.A.group ⟶ G.A.group, F.a ≫ m.hom.hom = G.a
theorem Target.value_eq_one {F G : Target c} (h : F.Factors G)
    (D : DivisorZero ((Over.pullback genericInclusion).obj C))
    (hD : value F.generic F.genericMap D = 1) : value G.generic G.genericMap D = 1 := by
  obtain ⟨m, hm⟩ := h
  let q : F.generic.group ⟶ G.generic.group := (Over.pullback genericInclusion).mapGrp.map m
  have hq : F.genericMap ≫ q.hom.hom = G.genericMap :=
    ((Over.pullback genericInclusion).map_comp ..).symm.trans
      (congrArg (Over.pullback genericInclusion).map hm)
  rw [← hq, ← value_comp (B := G.generic) F.genericMap q.hom.hom, hD, one_comp]
/-- A family of divisors whose evaluation on a pointed target is a regular
morphism and covers all the geometric points of the target. -/
structure Generated (c : Section C) (W : Over (Spec (.of ℚ)))
    (D : Points W → DivisorZero ((Over.pullback genericInclusion).obj C)) extends Target c where
  q : W ⟶ toTarget.generic.group.X
  eval : ∀ w : Points W, w ≫ q = value toTarget.generic toTarget.genericMap (D w)
  onto : Function.Surjective (fun w : Points W => w ≫ q)
private theorem point_eq_one_iff {K : Type*} [Field K]
    (B : AbelianScheme (Spec (.of K))) (p : Points B.group.X) :
    p = 1 ↔ p.left (IsLocalRing.closedPoint _) ∈ Set.range η[B.group.X].left := by
  constructor
  · rintro rfl
    exact ⟨_, rfl⟩
  · intro hp
    let e := η[B.group.X].left
    have : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id B.group.X.hom e (Over.w _)
    let i := pullback.fst p.left e
    have : Subsingleton (Over.mk (geometricPoint K)).left :=
      inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure K))))
    have : IsReduced (Over.mk (geometricPoint K)).left :=
      inferInstanceAs (IsReduced (Spec (.of (AlgebraicClosure K))))
    have : Surjective i := by
      constructor
      rw [← Set.range_eq_univ, Scheme.Pullback.range_fst, Set.eq_univ_iff_forall]
      intro x
      rw [Subsingleton.elim x (IsLocalRing.closedPoint (AlgebraicClosure K))]
      exact hp
    have := isIso_of_isClosedImmersion_of_surjective i
    let b := inv i ≫ pullback.snd p.left e
    have h : b ≫ e = p.left := by simp [b, pullback.condition, i]
    have hb : b = geometricPoint K := by
      have he : e ≫ B.group.X.hom = 𝟙 _ := Over.w _
      have hb : b ≫ e ≫ B.group.X.hom = geometricPoint K := by rw [← Category.assoc, h]; exact p.w
      simpa only [he, Category.comp_id] using hb
    apply Over.OverMorphism.ext
    exact h.symm.trans (by rw [hb]; rfl)
theorem Target.generic_pointed (F : Target c) :
    pullSection genericInclusion c ≫ F.genericMap = η[F.generic.group.X] := by
  change (_ ≫ (Over.pullback genericInclusion).map c) ≫ (Over.pullback genericInclusion).map F.a = _
  rw [Category.assoc, ← Functor.map_comp, F.pointed]
  rfl
/-- It suffices to refine every pair of targets by an integral target generated
by one fixed noetherian family of geometric divisors. -/
theorem exists_albanese_of_generated [Smooth C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C)
    (W : Over (Spec (.of ℚ))) [TopologicalSpace.NoetherianSpace W.left]
    (D : Points W → DivisorZero ((Over.pullback genericInclusion).obj C))
    (refinePair : ∀ F G : Target c, ∃ H : Generated c W D,
      H.toTarget.Factors F ∧ H.toTarget.Factors G) :
    ∃ (J : AbelianScheme base) (a : C ⟶ J.group.X), IsAlbanese c J a := by
  classical
  let center (w : Points W) := w.left (IsLocalRing.closedPoint (AlgebraicClosure ℚ))
  let : TopologicalSpace (Points W) := TopologicalSpace.induced center inferInstance
  have hc : Topology.IsInducing center := ⟨rfl⟩
  have := hc.noetherianSpace
  let locus (H : Generated c W D) : TopologicalSpace.Closeds (Points W) :=
    ⟨{w | w ≫ H.q = 1}, by
      let e := η[H.toTarget.generic.group.X].left
      have : IsClosedImmersion e :=
        isClosedImmersion_of_comp_eq_id H.toTarget.generic.group.X.hom e (Over.w _)
      convert e.isClosedEmbedding.isClosed_range.preimage (H.q.left.continuous.comp hc.continuous) using 1
      ext w
      exact point_eq_one_iff _ (w ≫ H.q)⟩
  obtain ⟨seed, -⟩ := refinePair (trivialTarget c) (trivialTarget c)
  have : Nonempty (Generated c W D) := ⟨seed⟩
  let J := Function.argmin locus
  refine ⟨J.A, J.a, J.pointed, ?_⟩
  intro B f hf
  let G : Target c := ⟨B, f, hf⟩
  obtain ⟨H, hJ, hG⟩ := refinePair J.toTarget G
  have hle : locus H ≤ locus J := by
    intro w (hw : w ≫ H.q = 1)
    exact (J.eval w).trans (Target.value_eq_one hJ _ ((H.eval w).symm.trans hw))
  have heq : locus H = locus J := hle.eq_of_not_lt (Function.not_lt_argmin locus H)
  have hrel : relations J.toTarget.generic J.toTarget.genericMap ⊆ relations G.generic G.genericMap := by
    intro d hd
    obtain ⟨w, hw⟩ := H.onto (value H.toTarget.generic H.toTarget.genericMap d)
    have eqval (T : Target c) (hm : H.toTarget.Factors T) :
        value T.generic T.genericMap (D w) = value T.generic T.genericMap d := by
      obtain ⟨m, hm⟩ := hm
      let q : H.toTarget.generic.group ⟶ T.generic.group := (Over.pullback genericInclusion).mapGrp.map m
      have hq : H.toTarget.genericMap ≫ q.hom.hom = T.genericMap :=
        ((Over.pullback genericInclusion).map_comp ..).symm.trans
          (congrArg (Over.pullback genericInclusion).map hm)
      rw [← hq, ← value_comp (B := T.generic) H.toTarget.genericMap q.hom.hom, ← value_comp (B := T.generic) H.toTarget.genericMap q.hom.hom,
        ← H.eval]
      exact congrArg (· ≫ q.hom.hom) hw
    have hwJ : w ∈ locus J := (J.eval w).trans ((eqval _ hJ).trans hd)
    have hwH : w ∈ locus H := heq.symm ▸ hwJ
    exact (eqval _ hG).symm.trans (Target.value_eq_one hG _ ((H.eval w).symm.trans hwH))
  let F := Over.pullback genericInclusion
  let X := F.obj C
  have : Smooth X.hom := inferInstanceAs (Smooth (pullback.snd C.hom genericInclusion))
  have : IsProper X.hom := inferInstanceAs (IsProper (pullback.snd C.hom genericInclusion))
  have : GeometricallyIntegral X.hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom genericInclusion))
  have hs : Function.Surjective (value J.toTarget.generic J.toTarget.genericMap) := by
    intro z
    obtain ⟨w, rfl⟩ := J.onto z
    exact ⟨D w, (J.eval w).symm⟩
  obtain ⟨q, ⟨hq, hfac⟩, hu⟩ := Mazur.abelian_hom_of_geometric_divisor_relations X
    inferInstance inferInstance inferInstance (pullSection genericInclusion c)
    J.toTarget.generic G.generic J.toTarget.genericMap G.genericMap
    J.toTarget.generic_pointed G.generic_pointed hs hrel
  have : IsDiscreteValuationRing BaseRing := Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have : IsSchemeTheoreticallyDominant genericInclusion :=
    Lib.GroupHomExtension.generic_point_schematically_dense BaseRing ℚ
  have : IsMonHom (M := F.obj J.A.group.X) (N := F.obj B.group.X) q := hq
  obtain ⟨h, hh, hgen⟩ := Lib.AbelianHomExtension.extend_abelian_hom_over_dvr BaseRing ℚ J.A B q
  change F.map h = q at hgen
  have := B.proper
  have := J.A.smooth
  refine ⟨h, ⟨hh, Lib.GroupHomExtension.base_change_hom_injective genericInclusion ?_⟩, ?_⟩
  · change F.map (J.a ≫ h) = F.map f
    rw [F.map_comp, hgen]
    exact hfac
  · rintro k ⟨hk, hka⟩
    apply Lib.GroupHomExtension.base_change_hom_injective genericInclusion
    change F.map k = F.map h
    rw [hgen]
    exact hu (F.map k) ⟨inferInstanceAs (IsMonHom (F.map k)),
      (F.map_comp J.a k).symm.trans (congrArg F.map hka)⟩
end
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.BoundedRelations
