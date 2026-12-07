-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TerminalSections.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LevelTower
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SurfaceCocycles
import Submission.Obl.Piccirillo__parametrizePlanarMultisection.ConnectedSheets

/-! A terminal tower neighborhood splits every double cover. If the total
space is disconnected, either path component maps homeomorphically to the
base. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology LeanEval.KnotTheory

private theorem fiber_two_of_card {α : Type*} (two : Nat.card α = 2) : Nonempty (Fin 2 ≃ α) :=
  ⟨((Nat.equivFinOfCardPos (α := α) (by rw [two]; decide)).trans (finCongr two)).symm⟩

private theorem double_cover_total_t2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {p : Y → X} (cov : IsCoveringMap p) : T2Space Y where
  t2 := by
    intro a b differ
    by_cases eq : p a = p b
    · exact cov.isSeparatedMap a b eq differ
    · obtain ⟨U,V,opU,opV,pa,pb,dis⟩ := t2_separation eq
      exact ⟨p ⁻¹' U,p ⁻¹' V,opU.preimage cov.continuous,opV.preimage cov.continuous,pa,pb,dis.preimage p⟩

/-- If there is no connected double cover of a path connected, locally path
connected Hausdorff space, each double cover admits a continuous section. -/
theorem doubleCoversSplit_of_no_connected {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (terminal : ∀ (E : TopCat.{0}) [T2Space E] [ConnectedSpace E] (p : C(E,X)), IsCoveringMap p →
      ¬∀ b : X, Nonempty (Fin 2 ≃ ↥(p ⁻¹' {b}))) : DoubleCoversSplit X := by
  classical
  intro E _ p cov degree
  let := double_cover_total_t2 cov
  let := Submission.Obl.Piccirillo__parametrizePlanarMultisection.local_path_connected_of_chart cov.isLocalHomeomorph
  have two (x : X) : Nonempty (Fin 2 ≃ ↥(p ⁻¹' {x})) := fiber_two_of_card (degree x)
  have disconnected : ¬ ConnectedSpace E := fun h =>
    @terminal (TopCat.of E) _ h ⟨p,cov.continuous⟩ cov two
  let x := Classical.arbitrary X
  let a := ((two x).some 0).val
  obtain ⟨d,other⟩ : ∃ d : E, ¬Joined a d := by
    by_contra! h
    let : PathConnectedSpace E := ⟨⟨a⟩,fun u v => (h u).symm.trans (h v)⟩
    exact disconnected inferInstance
  let C := pathComponent a
  let f : C → X := p ∘ Subtype.val
  have inj : Injective f := by
    intro u v uv
    obtain ⟨w,hw⟩ := cov.comp_subtypeVal_pathComponent_surjective d (f u)
    let F := p ⁻¹' {f u}
    let u' : F := ⟨u.val,rfl⟩
    let v' : F := ⟨v.val,uv.symm⟩
    let w' : F := ⟨w.val,hw⟩
    have different (z : C) : w.val ≠ z.val := fun eq =>
      other ((mem_pathComponent_iff.mp z.property).trans (eq ▸ (mem_pathComponent_iff.mp w.property).symm))
    let e := (two (f u)).some.symm
    have wu : e w' ≠ e u' := fun eq => different u (congrArg Subtype.val (e.injective eq))
    have wv : e w' ≠ e v' := fun eq => different v (congrArg Subtype.val (e.injective eq))
    have equal : e u' = e v' := by
      have three (i j k : Fin 2) (ij : i ≠ j) (ik : i ≠ k) : j = k := by
        apply Fin.ext
        have h1 : i.val ≠ j.val := fun h => ij (Fin.ext h)
        have h2 : i.val ≠ k.val := fun h => ik (Fin.ext h)
        omega
      exact three _ _ _ wu wv
    exact Subtype.ext (congrArg (fun z : F => z.val) (e.injective equal))
  let e := (Equiv.ofBijective f ⟨inj,cov.comp_subtypeVal_pathComponent_surjective a⟩).toHomeomorphOfContinuousOpen
    (cov.continuous.comp continuous_subtype_val) (cov.isOpenMap.comp (IsClopen.pathComponent a).isOpen.isOpenMap_subtype_val)
  exact ⟨fun z => (e.symm z).val,continuous_subtype_val.comp e.symm.continuous,fun z => e.apply_symm_apply z⟩

/-- Every point of a space homotopy dominated by a path connected space
belongs to its single path component. -/
theorem pathConnected_of_domination {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [PathConnectedSpace A] (i : C(A,X)) (r : C(X,A)) (hom : (i.comp r).Homotopic (.id X)) :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := hom
  have connect (x : X) : Joined (i (r x)) x :=
    ⟨⟨⟨fun t => H (t,x),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,H.apply_zero x,H.apply_one x⟩⟩
  refine ⟨⟨i (Classical.arbitrary A)⟩,fun x y => ?_⟩
  exact (connect x).symm.trans (((PathConnectedSpace.joined (r x) (r y)).map i.continuous).trans (connect y))

namespace AffineLevelDisk
variable {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)

/-- Path connectedness of the exact singular disk image at each covering stage. -/
theorem lifted_range_pathConnected (L : LiftedDisk A.baseMap) : IsPathConnected (range L.disk) := by
  let : PathConnectedSpace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Disk :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_closedBall _ _).isPathConnected
      ⟨0,Metric.mem_closedBall_self (by norm_num)⟩)
  let := A.parameter.pathConnectedSpace
  exact isPathConnected_range L.disk.continuous

/-- The exact terminal assertion, now phrased for arbitrary two-sheeted
covers with no imposed separation or connectedness on their total spaces. -/
theorem terminal_sections (openO : IsOpen O)
    (allowed : (L : LiftedDisk A.baseMap) → Set L.ambient → Prop) :
    ∃ L : LiftedDisk A.baseMap, Relation.ReflTransGen (DiskTowerStep allowed) (A.start openO) L ∧
      ∀ (N : Set L.ambient) (inN : range L.disk ⊆ N), IsOpen N → allowed L N →
        ∀ r : C(N,range L.disk), ((ContinuousMap.inclusion inN).comp r).Homotopic (.id N) →
          DoubleCoversSplit N := by
  obtain ⟨L,reach,term⟩ := A.terminal openO allowed
  refine ⟨L,reach,?_⟩
  intro N inN op ok r H
  let := L.hausdorff
  let := Submission.Obl.Piccirillo__parametrizePlanarMultisection.local_path_connected_of_chart
    (L.localProjection.comp op.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
  let := isPathConnected_iff_pathConnectedSpace.mp (A.lifted_range_pathConnected L)
  let := pathConnected_of_domination (ContinuousMap.inclusion inN) r H
  exact doubleCoversSplit_of_no_connected (term N inN op ok r H)

end AffineLevelDisk
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
