import Submission.Lib.NormalizedDilation

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

namespace Submission.Obl.E197__exists_maximal_retained_system

open Submission.Lib.RankedDilation
open Submission.Lib.NormalizedDilation (borelSpace_of_compact_laws)

-- Adapted from the supplied Submission/Erdos197/Analysis/Dynamics/Ergodic/InvariantMeasure.lean.
theorem exists_ergodic_probabilityMeasure_of_continuous {State : Type*}
    [TopologicalSpace State] [CompactSpace State] [Nonempty State] [T2Space State]
    [SecondCountableTopology State] [MeasurableSpace State] [BorelSpace State]
    {dynamics : State → State} (hcontinuous : Continuous dynamics) :
    ∃ law : ProbabilityMeasure State, Ergodic dynamics (law : Measure State) := by
  let fixed : Set (ProbabilityMeasure State) := {law | law.map dynamics = law}
  have hmem (law : ProbabilityMeasure State) :
      law ∈ fixed ↔ MeasurePreserving dynamics (law : Measure State) law := by
    constructor
    · intro hlaw
      exact ⟨hcontinuous.measurable,
        congrArg (fun probability : ProbabilityMeasure State ↦ (probability : Measure State)) hlaw⟩
    · intro hlaw
      exact ProbabilityMeasure.toMeasure_injective hlaw.map_eq
  have hcompact : IsCompact fixed :=
    (isClosed_eq (ProbabilityMeasure.continuous_map hcontinuous) continuous_id).isCompact
  obtain ⟨initial, hinitial, _, hprobability⟩ :=
    exists_measurePreserving_probabilityMeasure hcontinuous
  let evaluate (law : ProbabilityMeasure State) (test : State →ᵇ ℝ) : ℝ :=
    ∫ point, test point ∂(law : Measure State)
  have hevaluate : Continuous evaluate :=
    continuous_pi fun test ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction test
  have hinjective : Function.Injective evaluate := by
    intro left right heq
    apply ProbabilityMeasure.toMeasure_injective
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun test ↦ congrFun heq test
  have hnonempty : fixed.Nonempty :=
    ⟨initial.toProbabilityMeasure, (hmem initial.toProbabilityMeasure).mpr hinitial⟩
  obtain ⟨value, hvalue⟩ :=
    (hcompact.image hevaluate).extremePoints_nonempty (hnonempty.image evaluate)
  obtain ⟨⟨law, hlaw, rfl⟩, hextreme⟩ := mem_extremePoints_iff_left.mp hvalue
  refine ⟨law, Ergodic.of_mem_extremePoints <| mem_extremePoints_iff_left.mpr
    ⟨⟨(hmem law).mp hlaw, inferInstance⟩, ?_⟩⟩
  rintro left ⟨hleft, hleftProb⟩ right ⟨hright, hrightProb⟩
    ⟨leftWeight, rightWeight, hleftWeight, hrightWeight, hweights, hmix⟩
  have hfinite : leftWeight ≠ ∞ ∧ rightWeight ≠ ∞ :=
    ENNReal.add_ne_top.mp (hweights.trans_ne ENNReal.one_ne_top)
  have hsum : leftWeight.toReal + rightWeight.toReal = 1 := by
    rw [← ENNReal.toReal_add hfinite.1 hfinite.2, hweights, ENNReal.toReal_one]
  suffices left.toProbabilityMeasure = law from
    congrArg (fun probability : ProbabilityMeasure State ↦ (probability : Measure State)) this
  apply hinjective
  refine hextreme (evaluate left.toProbabilityMeasure)
    ⟨_, (hmem left.toProbabilityMeasure).mpr hleft, rfl⟩ (evaluate right.toProbabilityMeasure)
    ⟨_, (hmem right.toProbabilityMeasure).mpr hright, rfl⟩ ?_
  refine ⟨leftWeight.toReal, rightWeight.toReal, ENNReal.toReal_pos hleftWeight.ne' hfinite.1,
    ENNReal.toReal_pos hrightWeight.ne' hfinite.2, hsum, ?_⟩
  funext test
  change leftWeight.toReal • (∫ point, test point ∂left) +
    rightWeight.toReal • (∫ point, test point ∂right) = ∫ point, test point ∂(law : Measure State)
  rw [← integral_smul_measure, ← integral_smul_measure,
    ← integral_add_measure ((test.integrable left).smul_measure hfinite.1)
      ((test.integrable right).smul_measure hfinite.2), hmix]


/-- A compact dynamical system has a minimal forward-invariant closed subset.
On this set every point is a limit of its own forward iterates. -/
theorem exists_recurrent_subsystem {A : Type*} [TopologicalSpace A] [T2Space A]
    [FirstCountableTopology A] [CompactSpace A] [Nonempty A] (T : A ≃ₜ A) :
    ∃ K : Set A, K.Nonempty ∧ IsClosed K ∧ (∀ x, x ∈ K ↔ T x ∈ K) ∧
      ∀ x ∈ K, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun j ↦ T^[k j] x) atTop (𝓝 x) := by
  classical
  let family : Set (Set A) := {C | C.Nonempty ∧ IsClosed C ∧ MapsTo T C C}
  have hall : univ ∈ family := ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _⟩
  have hmin : ∃ K, Minimal (· ∈ family) K := by
    apply zorn_superset
    intro chain hfamily hchain
    rcases chain.eq_empty_or_nonempty with rfl | hne
    · exact ⟨univ, hall, by simp⟩
    have : Nonempty chain := hne.to_subtype
    refine ⟨⋂₀ chain, ⟨?_, isClosed_sInter fun C hC ↦ (hfamily hC).2.1, ?_⟩,
      fun _ ↦ sInter_subset_of_mem⟩
    · have hd : IsChain (· ⊇ ·) chain := hchain.symm
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hd.directedOn
        (fun _ hC ↦ (hfamily hC).1) (fun _ hC ↦ (hfamily hC).2.1.isCompact)
        (fun _ hC ↦ (hfamily hC).2.1)
    · intro x hx C hC
      exact (hfamily hC).2.2 (hx C hC)
  obtain ⟨K, hK⟩ := hmin
  obtain ⟨hne, hclosed, hforward⟩ := hK.prop
  have image_eq : T '' K = K :=
    hK.eq_of_le ⟨hne.image _, T.isClosedMap _ hclosed, fun _ ⟨x, hx, hxy⟩ ↦
      ⟨_, hxy ▸ hforward hx, rfl⟩⟩ hforward.image_subset
  have hiff (x : A) : x ∈ K ↔ T x ∈ K := by
    refine ⟨fun hx ↦ hforward hx, fun hx ↦ ?_⟩
    obtain ⟨y, hy, heq⟩ := image_eq.symm ▸ hx
    exact T.injective heq ▸ hy
  refine ⟨K, hne, hclosed, hiff, fun x hx ↦ MapClusterPt.tendsto_subseq (u := fun n : ℕ ↦ T^[n] x) ?_⟩
  apply mapClusterPt_atTop_iff_forall_mem_closure.mpr
  intro i
  let tail := (fun n : ℕ ↦ T^[n] x) '' Ici i
  have hsub : tail ⊆ K := fun _ ⟨n, _, hn⟩ ↦ hn ▸ hforward.iterate n hx
  have hinv : MapsTo T tail tail := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n+1, Nat.le_succ_of_le hn, iterate_succ_apply' _ _ _⟩
  have heq : closure tail = K :=
    hK.eq_of_le ⟨(nonempty_Ici.image _).closure, isClosed_closure, hinv.closure T.continuous⟩
      (closure_minimal hsub hclosed)
  exact heq.symm ▸ hx

/-- Restrict the doubling homeomorphism on a compact set of admissible laws
to a recurrent subsystem carrying an ergodic probability measure. -/
theorem exists_recurrent_laws {C : Set Law} (hC : IsCompact C) (hne : C.Nonempty)
    (T : C ≃ₜ C) (hT : ∀ P : C, ((T P).val : Measure Entry) = dilate 2 P.val) :
    ∃ X : System, X.states ⊆ C ∧ IsCompact X.states ∧
      Ergodic X.step (X.invariant : Measure X.states) ∧
      ∀ P : X.states, ((X.step P).val : Measure Entry) = dilate 2 P.val ∧
        ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun j ↦ X.step^[k j] P) atTop (𝓝 P) := by
  classical
  have : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure Entry
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have : Nonempty C := hne.to_subtype
  obtain ⟨K, hK, hclosed, hinvar, hrec⟩ := exists_recurrent_subsystem T
  let Y : Set Law := Subtype.val '' K
  have hY : IsCompact Y := hclosed.isCompact.image continuous_subtype_val
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let : MetricSpace Y := metrizableSpaceMetric Y
  have : BorelSpace Y := borelSpace_of_compact_laws hY
  have : Nonempty Y := (hK.image _).to_subtype
  let incl : K ≃ₜ Y := Topology.IsEmbedding.subtypeVal.homeomorphImage K
  let restricted : K ≃ₜ K := T.subtype hinvar
  let step := (incl.symm.trans restricted).trans incl
  obtain ⟨μ, hμ⟩ := exists_ergodic_probabilityMeasure_of_continuous step.continuous
  refine ⟨⟨Y, step, μ⟩, fun _ ⟨P, _, hP⟩ ↦ hP ▸ P.property, hY, hμ, ?_⟩
  change ∀ P : Y, _ ∧ _
  intro P
  obtain ⟨Q, rfl⟩ := incl.surjective P
  have comm : Semiconj incl restricted step := fun q ↦ by simp [step]
  have val_comm : Semiconj Subtype.val restricted T := fun _ ↦ rfl
  constructor
  · rw [← comm.eq]
    exact hT Q.val
  · obtain ⟨k, hmono, hlim⟩ := hrec Q.val Q.property
    refine ⟨k, hmono, ?_⟩
    have hlim' : Tendsto (fun j ↦ restricted^[k j] Q) atTop (𝓝 Q) :=
      tendsto_subtype_rng.mpr (by simpa only [(val_comm.iterate_right _).eq] using hlim)
    have h := incl.continuous.continuousAt.tendsto.comp hlim'
    change Tendsto (fun j ↦ incl (restricted^[k j] Q)) _ _ at h
    simpa only [(comm.iterate_right _).eq] using h

end Submission.Obl.E197__exists_maximal_retained_system
