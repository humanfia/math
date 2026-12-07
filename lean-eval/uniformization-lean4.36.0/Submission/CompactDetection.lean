/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.StageRetraction
import Submission.CompactSurfaceGraph
import Submission.Helpers

noncomputable section


/-!
# Compact detection for the fundamental group of an exhausted surface

Loops and path homotopies have compact image.  Consequently every ambient fundamental-group
element appears in a compact stage, and equality of two elements from one stage is detected in a
later stage.  Combined with the explicit split stage maps, this is the direct-limit input needed
for the selected abelianization theorem.
-/

open scoped ContinuousMap
open Set
open LeanEval.Geometry

namespace Submission.RoundedStageSystem

open scoped commutatorElement

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Ambient inclusion of one compact stage. -/
def ambientInclusionMap (E : CompactExhaustion X) (x : X) (n : ℕ) :
    C(Stage E x n, X) := ⟨Subtype.val, continuous_subtype_val⟩

@[simp]
theorem ambientInclusionMap_basepoint
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    ambientInclusionMap E x n (basepoint E x n) = x := rfl

/-- Fundamental-group map from a compact stage into the ambient surface. -/
noncomputable def ambientFundamentalGroupInclusion
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    _root_.FundamentalGroup (Stage E x n) (basepoint E x n) →*
      _root_.FundamentalGroup X x :=
  _root_.FundamentalGroup.mapOfEq (ambientInclusionMap E x n)
    (ambientInclusionMap_basepoint E x n)

/-- A compact-stage inclusion followed by ambient inclusion is the original ambient inclusion. -/
theorem ambientInclusionMap_comp_inclusionMap
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    (ambientInclusionMap E x (n + k)).comp (inclusionMap E x n k) =
      ambientInclusionMap E x n := by
  apply ContinuousMap.ext
  intro p
  exact inclusionMap_val E x n k p

/-- Compatibility of the finite-stage and ambient induced maps. -/
theorem ambientFundamentalGroupInclusion_stage
    (E : CompactExhaustion X) (x : X) (n k : ℕ)
    (g : _root_.FundamentalGroup (Stage E x n) (basepoint E x n)) :
    ambientFundamentalGroupInclusion E x (n + k)
        (fundamentalGroupInclusion E x n k g) =
      ambientFundamentalGroupInclusion E x n g := by
  rw [ambientFundamentalGroupInclusion, fundamentalGroupInclusion,
    Submission.FundamentalGroup.mapOfEq_comp]
  exact Submission.FundamentalGroup.mapOfEq_congr
    (ambientInclusionMap_comp_inclusionMap E x n k) _ _ g

/-- A based path transported along an iterated compact-stage inclusion. -/
noncomputable def mapStagePathToLater
    (E : CompactExhaustion X) (x : X) (n k : ℕ)
    (P : Path (basepoint E x n) (basepoint E x n)) :
    Path (basepoint E x (n + k)) (basepoint E x (n + k)) :=
  (P.map (inclusionMap E x n k).continuous).cast
    (inclusionMap_basepoint E x n k).symm
    (inclusionMap_basepoint E x n k).symm

@[simp]
theorem mapStagePathToLater_val
    (E : CompactExhaustion X) (x : X) (n k : ℕ)
    (P : Path (basepoint E x n) (basepoint E x n)) (t : unitInterval) :
    (mapStagePathToLater E x n k P t).1 = (P t).1 := by
  exact inclusionMap_val E x n k (P t)

@[simp]
theorem fundamentalGroupInclusion_mk
    (E : CompactExhaustion X) (x : X) (n k : ℕ)
    (P : Path (basepoint E x n) (basepoint E x n)) :
    fundamentalGroupInclusion E x n k
        (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P)) =
      _root_.FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (mapStagePathToLater E x n k P)) := by
  rw [fundamentalGroupInclusion, _root_.FundamentalGroup.mapOfEq_apply]
  rfl

/-- The carrier of stage `n` is contained in every stage `n + k`. -/
theorem stage_subset_add
    (E : CompactExhaustion X) (x : X) (n k : ℕ) :
    (roundedFullSurfaceStage E x n).carrier ⊆
      (roundedFullSurfaceStage E x (n + k)).carrier := by
  intro p hp
  have htarget := (inclusionMap E x n k ⟨p, hp⟩).2
  rwa [inclusionMap_val E x n k ⟨p, hp⟩] at htarget

/-- A stage is also contained in `n + j`, with the summands in the order convenient for a
homotopy originating at stage `n`. -/
theorem stage_subset_add_comm
    (E : CompactExhaustion X) (x : X) (j n : ℕ) :
    (roundedFullSurfaceStage E x j).carrier ⊆
      (roundedFullSurfaceStage E x (n + j)).carrier := by
  simpa [Nat.add_comm] using stage_subset_add E x j n

/-- Lift a based ambient path whose image is contained in one compact stage. -/
def liftPathToStage
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    (P : Path x x)
    (hP : Set.range P ⊆ (roundedFullSurfaceStage E x n).carrier) :
    Path (basepoint E x n) (basepoint E x n) where
  toFun t := ⟨P t, hP ⟨t, rfl⟩⟩
  source' := Subtype.ext P.source
  target' := Subtype.ext P.target
  continuous_toFun := Continuous.subtype_mk P.continuous _

@[simp]
theorem liftPathToStage_map_ambient
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    (P : Path x x)
    (hP : Set.range P ⊆ (roundedFullSurfaceStage E x n).carrier) :
    (liftPathToStage E x n P hP).map (ambientInclusionMap E x n).continuous = P := by
  ext t
  rfl

def mapStagePathToAmbient
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    (P : Path (basepoint E x n) (basepoint E x n)) : Path x x :=
  (P.map (ambientInclusionMap E x n).continuous).cast
    (ambientInclusionMap_basepoint E x n).symm
    (ambientInclusionMap_basepoint E x n).symm

@[simp]
theorem mapStagePathToAmbient_apply
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    (P : Path (basepoint E x n) (basepoint E x n)) (t : unitInterval) :
    mapStagePathToAmbient E x n P t = (P t).1 := rfl

@[simp]
theorem ambientFundamentalGroupInclusion_mk
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    (P : Path (basepoint E x n) (basepoint E x n)) :
    ambientFundamentalGroupInclusion E x n
        (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P)) =
      _root_.FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (mapStagePathToAmbient E x n P)) := by
  rw [ambientFundamentalGroupInclusion, _root_.FundamentalGroup.mapOfEq_apply]
  rfl

/-- A based homotopy between two loops in a compact stage, when viewed in the ambient surface,
already has image in some later compact stage. -/
theorem exists_later_stage_homotopy
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    (P Q : Path (basepoint E x n) (basepoint E x n))
    (hPQ : Path.Homotopic.Quotient.mk (mapStagePathToAmbient E x n P) =
      Path.Homotopic.Quotient.mk (mapStagePathToAmbient E x n Q)) :
    ∃ k : ℕ, (mapStagePathToLater E x n k P).Homotopic
      (mapStagePathToLater E x n k Q) := by
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact hPQ
  obtain ⟨j, hj⟩ :=
    exists_subset_roundedFullSurfaceStage_interior_of_isCompact E x
      (isCompact_range F.continuous)
  have hF : Set.range F ⊆ (roundedFullSurfaceStage E x (n + j)).carrier :=
    (hj.trans interior_subset).trans (stage_subset_add_comm E x j n)
  let P' := mapStagePathToLater E x n j P
  let Q' := mapStagePathToLater E x n j Q
  let F' : P'.Homotopy Q' :=
    { toFun := fun z ↦ ⟨F z, hF ⟨z, rfl⟩⟩
      continuous_toFun := Continuous.subtype_mk F.continuous _
      map_zero_left := by
        intro t
        apply Subtype.ext
        exact (F.map_zero_left t).trans (by simp [P'])
      map_one_left := by
        intro t
        apply Subtype.ext
        exact (F.map_one_left t).trans (by simp [Q'])
      prop' := by
        intro t s hs
        apply Subtype.ext
        exact (F.prop' t s hs).trans (by simp [P']) }
  exact ⟨j, ⟨F'⟩⟩

/-- Every ambient fundamental-group element is represented in some compact stage. -/
theorem exists_stage_preimage
    (E : CompactExhaustion X) (x : X) (g : _root_.FundamentalGroup X x) :
    ∃ (n : ℕ)
      (gₙ : _root_.FundamentalGroup (Stage E x n) (basepoint E x n)),
      ambientFundamentalGroupInclusion E x n gₙ = g := by
  obtain ⟨g⟩ := g
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨n, hn⟩ :=
    exists_subset_roundedFullSurfaceStage_interior_of_isCompact E x
      (isCompact_range P.continuous)
  have hP : Set.range P ⊆ (roundedFullSurfaceStage E x n).carrier :=
    hn.trans interior_subset
  let Pₙ := liftPathToStage E x n P hP
  refine ⟨n, _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Pₙ), ?_⟩
  rw [ambientFundamentalGroupInclusion_mk]
  congr 2

/-- Every compact-stage fundamental group embeds in the ambient fundamental group.  If two
stage loops become homotopic in the surface, compactness of that homotopy puts it in a later
stage, where the explicit retraction detects equality. -/
theorem ambientFundamentalGroupInclusion_injective
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    Function.Injective (ambientFundamentalGroupInclusion E x n) := by
  intro g h hgh
  obtain ⟨g⟩ := g
  obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨h⟩ := h
  obtain ⟨Q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective h
  rw [ambientFundamentalGroupInclusion_mk, ambientFundamentalGroupInclusion_mk] at hgh
  obtain ⟨k, hPQ⟩ :=
    exists_later_stage_homotopy E x n P Q (congrArg CategoryTheory.End.asHom hgh)
  apply fundamentalGroupInclusion_injective E x n k
  rw [fundamentalGroupInclusion_mk, fundamentalGroupInclusion_mk]
  exact congrArg CategoryTheory.End.of (Path.Homotopic.Quotient.eq.mpr hPQ)

/-- Transport compact-stage fundamental groups along an equality of stage indices. -/
noncomputable def stageFundamentalGroupCast
    (E : CompactExhaustion X) (x : X) {n m : ℕ} (h : n = m) :
    _root_.FundamentalGroup (Stage E x n) (basepoint E x n) ≃*
      _root_.FundamentalGroup (Stage E x m) (basepoint E x m) := by
  subst m
  exact MulEquiv.refl _

@[simp]
theorem ambientFundamentalGroupInclusion_cast
    (E : CompactExhaustion X) (x : X) {n m : ℕ} (h : n = m)
    (g : _root_.FundamentalGroup (Stage E x n) (basepoint E x n)) :
    ambientFundamentalGroupInclusion E x m (stageFundamentalGroupCast E x h g) =
      ambientFundamentalGroupInclusion E x n g := by
  subst m
  rfl

/-- A compact-stage representative of an ambient fundamental-group element. -/
structure StageGroupWitness (E : CompactExhaustion X) (x : X)
    (g : _root_.FundamentalGroup X x) where
  index : ℕ
  element : _root_.FundamentalGroup (Stage E x index) (basepoint E x index)
  mapsTo : ambientFundamentalGroupInclusion E x index element = g

/-- Every ambient element has a compact-stage witness. -/
noncomputable def stageGroupWitness
    (E : CompactExhaustion X) (x : X) (g : _root_.FundamentalGroup X x) :
    StageGroupWitness E x g :=
  let h := exists_stage_preimage E x g
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

namespace StageGroupWitness

/-- Move the left of two witnesses to their common sum-indexed stage. -/
noncomputable def leftAtCommon
    {E : CompactExhaustion X} {x : X} {g h : _root_.FundamentalGroup X x}
    (a : StageGroupWitness E x g) (b : StageGroupWitness E x h) :
    _root_.FundamentalGroup (Stage E x (a.index + b.index))
      (basepoint E x (a.index + b.index)) :=
  fundamentalGroupInclusion E x a.index b.index a.element

/-- Move the right of two witnesses to the same sum-indexed stage. -/
noncomputable def rightAtCommon
    {E : CompactExhaustion X} {x : X} {g h : _root_.FundamentalGroup X x}
    (a : StageGroupWitness E x g) (b : StageGroupWitness E x h) :
    _root_.FundamentalGroup (Stage E x (a.index + b.index))
      (basepoint E x (a.index + b.index)) :=
  stageFundamentalGroupCast E x (Nat.add_comm b.index a.index)
    (fundamentalGroupInclusion E x b.index a.index b.element)

@[simp]
theorem leftAtCommon_mapsTo
    {E : CompactExhaustion X} {x : X} {g h : _root_.FundamentalGroup X x}
    (a : StageGroupWitness E x g) (b : StageGroupWitness E x h) :
    ambientFundamentalGroupInclusion E x (a.index + b.index) (leftAtCommon a b) = g :=
  (ambientFundamentalGroupInclusion_stage E x a.index b.index a.element).trans a.mapsTo

@[simp]
theorem rightAtCommon_mapsTo
    {E : CompactExhaustion X} {x : X} {g h : _root_.FundamentalGroup X x}
    (a : StageGroupWitness E x g) (b : StageGroupWitness E x h) :
    ambientFundamentalGroupInclusion E x (a.index + b.index) (rightAtCommon a b) = h := by
  rw [rightAtCommon, ambientFundamentalGroupInclusion_cast]
  exact (ambientFundamentalGroupInclusion_stage E x b.index a.index b.element).trans b.mapsTo

end StageGroupWitness

/-- Homomorphisms carry commutator-subgroup elements to commutator-subgroup elements. -/
theorem map_mem_commutator {G H : Type*} [Group G] [Group H]
    (f : G →* H) {g : G} (hg : g ∈ commutator G) : f g ∈ commutator H := by
  apply (QuotientGroup.eq_one_iff (f g)).mp
  change Group.Abelianization.of (f g) = 1
  calc
    Group.Abelianization.of (f g) = Group.Abelianization.map f (Group.Abelianization.of g) := rfl
    _ = Group.Abelianization.map f 1 := congrArg _ ((QuotientGroup.eq_one_iff g).mpr hg)
    _ = 1 := map_one _

/-- Every ambient commutator-subgroup element is already a commutator-subgroup element in one
compact stage.  The proof uses the finite closure expression and moves its finitely many factors
to common sum-indexed stages. -/
theorem exists_stage_commutator_preimage
    (E : CompactExhaustion X) (x : X) {g : _root_.FundamentalGroup X x}
    (hg : g ∈ commutator (_root_.FundamentalGroup X x)) :
    ∃ (n : ℕ)
      (gₙ : _root_.FundamentalGroup (Stage E x n) (basepoint E x n)),
      gₙ ∈ commutator
          (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) ∧
        ambientFundamentalGroupInclusion E x n gₙ = g := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem z hz =>
      obtain ⟨u, v, huv⟩ := hz
      let a := stageGroupWitness E x u
      let b := stageGroupWitness E x v
      refine ⟨a.index + b.index, ⁅a.leftAtCommon b, a.rightAtCommon b⁆, ?_, ?_⟩
      · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · calc
          ambientFundamentalGroupInclusion E x (a.index + b.index)
              ⁅a.leftAtCommon b, a.rightAtCommon b⁆ =
              ⁅ambientFundamentalGroupInclusion E x (a.index + b.index)
                  (a.leftAtCommon b),
                ambientFundamentalGroupInclusion E x (a.index + b.index)
                  (a.rightAtCommon b)⁆ :=
            map_commutatorElement (ambientFundamentalGroupInclusion E x (a.index + b.index)) _ _
          _ = ⁅u, v⁆ := by rw [a.leftAtCommon_mapsTo b, a.rightAtCommon_mapsTo b]
          _ = z := huv
  | one =>
      exact ⟨0, 1, (commutator _).one_mem, map_one _⟩
  | mul a b _ _ IHa IHb =>
      obtain ⟨na, ga, hga, hga_map⟩ := IHa
      obtain ⟨nb, gb, hgb, hgb_map⟩ := IHb
      let wa : StageGroupWitness E x a := ⟨na, ga, hga_map⟩
      let wb : StageGroupWitness E x b := ⟨nb, gb, hgb_map⟩
      refine ⟨na + nb, wa.leftAtCommon wb * wa.rightAtCommon wb, ?_, ?_⟩
      · apply (commutator _).mul_mem
        · exact map_mem_commutator (fundamentalGroupInclusion E x na nb) hga
        · exact map_mem_commutator
            (stageFundamentalGroupCast E x (Nat.add_comm nb na)).toMonoidHom
            (map_mem_commutator (fundamentalGroupInclusion E x nb na) hgb)
      · rw [map_mul, wa.leftAtCommon_mapsTo wb, wa.rightAtCommon_mapsTo wb]
  | inv a _ IHa =>
      obtain ⟨n, ga, hga, hga_map⟩ := IHa
      refine ⟨n, ga⁻¹, (commutator _).inv_mem hga, ?_⟩
      rw [map_inv, hga_map]

/-- A compact-stage element whose ambient image belongs to the ambient commutator subgroup
already belongs to the stage commutator subgroup. -/
theorem ambientFundamentalGroupInclusion_reflects_commutator
    (E : CompactExhaustion X) (x : X) (n : ℕ)
    {gₙ : _root_.FundamentalGroup (Stage E x n) (basepoint E x n)}
    (hg : ambientFundamentalGroupInclusion E x n gₙ ∈
      commutator (_root_.FundamentalGroup X x)) :
    gₙ ∈ commutator
      (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) := by
  obtain ⟨m, hₘ, hhₘ, hhₘ_map⟩ := exists_stage_commutator_preimage E x hg
  let a : StageGroupWitness E x (ambientFundamentalGroupInclusion E x n gₙ) :=
    ⟨n, gₙ, rfl⟩
  let b : StageGroupWitness E x (ambientFundamentalGroupInclusion E x n gₙ) :=
    ⟨m, hₘ, hhₘ_map⟩
  have hab : a.leftAtCommon b = a.rightAtCommon b :=
    ambientFundamentalGroupInclusion_injective E x (n + m) (by
      rw [a.leftAtCommon_mapsTo b, a.rightAtCommon_mapsTo b])
  have hright : a.rightAtCommon b ∈ commutator
      (_root_.FundamentalGroup (Stage E x (n + m)) (basepoint E x (n + m))) :=
    map_mem_commutator
      (stageFundamentalGroupCast E x (Nat.add_comm m n)).toMonoidHom
      (map_mem_commutator (fundamentalGroupInclusion E x m n) hhₘ)
  have hleft : a.leftAtCommon b ∈ commutator
      (_root_.FundamentalGroup (Stage E x (n + m)) (basepoint E x (n + m))) := by
    rwa [hab]
  have hretracted := map_mem_commutator (fundamentalGroupRetraction E x n m) hleft
  simpa [a, b, StageGroupWitness.leftAtCommon] using hretracted

/-- Map on abelianizations induced by inclusion of a compact stage into the ambient surface. -/
noncomputable def ambientAbelianizationInclusion
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    Group.Abelianization
        (_root_.FundamentalGroup (Stage E x n) (basepoint E x n)) →*
      Group.Abelianization (_root_.FundamentalGroup X x) :=
  Group.Abelianization.map (ambientFundamentalGroupInclusion E x n)

/-- Compact-stage abelianization injects into ambient abelianization. -/
theorem ambientAbelianizationInclusion_injective
    (E : CompactExhaustion X) (x : X) (n : ℕ) :
    Function.Injective (ambientAbelianizationInclusion E x n) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨gₙ, rfl⟩ := QuotientGroup.mk'_surjective
    (commutator
      (_root_.FundamentalGroup (Stage E x n) (basepoint E x n))) q
  have hambient : ambientFundamentalGroupInclusion E x n gₙ ∈
      commutator (_root_.FundamentalGroup X x) := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact MonoidHom.mem_ker.mp hq
  exact (QuotientGroup.eq_one_iff gₙ).mpr
    (ambientFundamentalGroupInclusion_reflects_commutator E x n hambient)

end Submission.RoundedStageSystem
