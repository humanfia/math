-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, IndexTopology.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FamilyIndex
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.IndexChart

/-! Separation and compactness of the Borel block and its stopped index. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.IndexTopology

open Set Topology
open ProjectiveCell BorelCoordinates BorelLift
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.IsolatedRampIndex.FiniteIsolation

variable {E V W X : Type*} [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X]

theorem borelHausdorff : T2Space (BorelLift.Space E V W) := by
  let M := (E × V) × AuxSphere W
  let G := AuxSphere ℂ
  let K : Set (G × (M × M)) := {s | BorelLift.rotate s.1.val s.2.2.1 = s.2.1.1 ∧
    s.1.val • s.2.2.2.val = s.2.1.2.val}
  have hK : IsClosed K := by
    change IsClosed ({s : G × (M × M) | BorelLift.rotate s.1.val s.2.2.1 = s.2.1.1} ∩
      {s : G × (M × M) | s.1.val • s.2.2.2.val = s.2.1.2.val})
    dsimp only [M,G,BorelLift.rotate]
    apply IsClosed.inter
    · apply isClosed_eq _ (by fun_prop)
      fun_prop
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  apply (t2Space_iff_of_isOpenQuotientMap (project_open (E := E) (V := V) (W := W))).mpr
  have hproj : {s : M × M | project E V W s.1 = project E V W s.2} = Prod.snd '' K := by
    ext s
    constructor
    · intro hs
      obtain ⟨c,hc,hx,hw⟩ := project_eq.mp hs
      exact ⟨(⟨c,by simpa [G,AuxSphere,dist_zero_right] using hc⟩,s),⟨hx,hw⟩,rfl⟩
    · rintro ⟨⟨c,s⟩,hs,rfl⟩
      exact project_eq.mpr ⟨c,aux_norm c,hs⟩
  rw [hproj]
  exact isClosedMap_snd_of_compactSpace K hK

theorem fiber_closed [T1Space X] {D : Set X} (hD : IsClosed D) (v : Space D) :
    IsClosed ((includePoint D) ⁻¹' {v}) := by
  by_cases he : v = point D
  · have eqD : (includePoint D) ⁻¹' {v} = D := by
      ext x
      exact he ▸ include_eq_point_iff
    rwa [eqD]
  · obtain ⟨y,hy,rfl⟩ := exists_representative he
    have hf : (includePoint D) ⁻¹' {includePoint D y} = {y} := by
      ext x
      change includePoint D x = includePoint D y ↔ x = y
      refine ⟨fun hh => ?_,congrArg (includePoint D)⟩
      have hx : x ∉ D := fun hx => he (hh.symm.trans (include_of_exit hx))
      have hn := congrArg (state D) hh
      simpa [state_include,hx,hy] using hn
    rw [hf]
    exact isClosed_singleton

theorem exitHausdorff [T1Space X] [NormalSpace X] {D : Set X} (hD : IsClosed D) :
    T2Space (Space D) := by
  have sep (u v : Space D) (hu : u ≠ point D) (hne : u ≠ v) :
      ∃ g : C(Space D,ℝ), g u = 1 ∧ g v = 0 := by
    obtain ⟨x,hx,rfl⟩ := exists_representative hu
    let K := D ∪ includePoint D ⁻¹' {v}
    have hK : IsClosed K := hD.union (fiber_closed hD v)
    have hxK : x ∉ K := fun hk => hk.elim hx hne
    obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hK isClosed_singleton
      (disjoint_singleton_right.mpr hxK)
    let van := fun y (hy : y ∈ D) => h₀ (show y ∈ K from Or.inl hy)
    let g : C(Space D,ℝ) := ⟨lift D 0 f van,continuous_lift D 0 f.continuous van⟩
    refine ⟨g,h₁ (mem_singleton x),?_⟩
    by_cases hv : v = point D
    · rw [hv]; rfl
    · obtain ⟨y,_,rfl⟩ := exists_representative hv
      exact h₀ (show y ∈ K from Or.inr rfl)
  apply t2_iff_ultrafilter.mpr
  intro u v l hu hv
  by_contra h
  have same (g : C(Space D,ℝ)) : g u = g v :=
    tendsto_nhds_unique ((g.continuousAt u).tendsto.mono_left hu) ((g.continuousAt v).tendsto.mono_left hv)
  by_cases hp : u = point D
  · obtain ⟨g,h₁,h₀⟩ := sep v u (fun he => h (hp.trans he.symm)) (Ne.symm h)
    linarith [same g]
  · obtain ⟨g,h₁,h₀⟩ := sep u v hp h
    linarith [same g]

theorem indexCompact (S : CappedSystem X) (p) : CompactSpace (S.Space p) := by
  let : CompactSpace (carrier (S.flow p) S.block S.T) :=
    isCompact_iff_compactSpace.mp (carrier_compact _ _ _ S.closed S.compact S.time_nonneg)
  change CompactSpace (Quot _)
  infer_instance

theorem indexHausdorff [T2Space X] (S : CappedSystem X) (p) : T2Space (S.Space p) := by
  let : CompactSpace (carrier (S.flow p) S.block S.T) :=
    isCompact_iff_compactSpace.mp (carrier_compact _ _ _ S.closed S.compact S.time_nonneg)
  exact exitHausdorff (exit_closed ..)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.IndexTopology
