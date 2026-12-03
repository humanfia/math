import Mathlib
import Submission.Lib.HS304OrbitQuotient
import Submission.Seed.HSPort.HilbertSmith.Padic

/-!
The local primitive of an orbit-invariant cochain descends to a sufficiently
small open-subgroup quotient. This is a direct compact-cover argument.
-/

namespace Submission.Obl.hs304_as_padic_orbit_injective

open Set Topology

noncomputable section

def coboundary {X : Type*} {n : ℕ} (u : (Fin n → X) → ℚ)
    (v : Fin (n + 1) → X) : ℚ :=
  ∑ i : Fin (n + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)

def LocallyExactAlong {X Y : Type*} [TopologicalSpace X] (n : ℕ)
    (f : X → Y) (c : (Fin (n + 1) → Y) → ℚ) : Prop :=
  ∃ u : (Fin n → X) → ℚ, ∀ x : X, ∃ U : Set X,
    IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (n + 1) → X,
      (∀ i, v i ∈ U) → c (f ∘ v) - coboundary u v = 0

/-- A closed surjection permits descent of a primitive when each fiber lies in
one member of its primitive cover. No continuity of the chosen section is needed. -/
theorem descend_of_fiber_cover {X Z Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (q : X → Z) (hq : IsClosedMap q)
    (hs : Function.Surjective q) (f : Z → Y) (n : ℕ)
    (c : (Fin (n + 1) → Y) → ℚ) (u : (Fin n → X) → ℚ)
    (U : X → Set X) (hU : ∀ x, IsOpen (U x))
    (hu : ∀ x, ∀ v : Fin (n + 1) → X, (∀ i, v i ∈ U x) →
      c ((f ∘ q) ∘ v) - coboundary u v = 0)
    (hsmall : ∀ z, ∃ x, q ⁻¹' {z} ⊆ U x) :
    LocallyExactAlong n f c := by
  classical
  let s := Function.surjInv hs
  have hqs : ∀ z, q (s z) = z := Function.rightInverse_surjInv hs
  refine ⟨fun v => u (s ∘ v), fun z => ?_⟩
  obtain ⟨x, hx⟩ := hsmall z
  refine ⟨(q '' (U x)ᶜ)ᶜ, (hq _ (hU x).isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, hw, hwz⟩
    exact hw (hx hwz)
  · intro v hv
    have hvs : ∀ i, s (v i) ∈ U x := by
      intro i
      by_contra hi
      exact hv i ⟨s (v i), hi, hqs (v i)⟩
    have heq : (f ∘ q) ∘ (s ∘ v) = f ∘ v := by
      funext i
      simp only [Function.comp_apply, hqs]
    simpa only [heq, coboundary, Function.comp_assoc] using hu x (s ∘ v) hvs

def stageSubgroup (p : ℕ) [Fact p.Prime] (k : ℕ) : AddSubgroup (PadicInt p) :=
  (Ideal.span {(p : PadicInt p) ^ k}).toAddSubgroup

scoped instance stageSubgroupCompact (p : ℕ) [Fact p.Prime] (k : ℕ) :
    CompactSpace (stageSubgroup p k) := by
  apply isCompact_iff_compactSpace.mp
  have heq : (stageSubgroup p k : Set (PadicInt p)) =
      {x | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} := by
    ext x
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x k).symm
  rw [heq]
  exact (isClosed_le continuous_norm continuous_const).isCompact

abbrev Stage (p : ℕ) [Fact p.Prime] (k : ℕ) (E : Type*) [AddAction (PadicInt p) E] :=
  Quotient (AddAction.orbitRel (stageSubgroup p k) E)

def stageToOrbit (p : ℕ) [Fact p.Prime] (k : ℕ) (E : Type*)
    [AddAction (PadicInt p) E] :
    Stage p k E → Quotient (AddAction.orbitRel (PadicInt p) E) :=
  Quotient.lift Quotient.mk'' fun _ _ h => by
    obtain ⟨a, ha⟩ := AddAction.mem_orbit_iff.mp h
    exact Quotient.sound (AddAction.mem_orbit_iff.mpr ⟨(a : PadicInt p), ha⟩)

/-- Each sufficiently small p-adic subgroup orbit fits in an assigned member
of any open neighborhood cover of a compact metrizable action space. -/
theorem exists_stage_orbits_subordinate (p : ℕ) [Fact p.Prime]
    (E : Type*) [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace.MetrizableSpace E] [AddAction (PadicInt p) E]
    [ContinuousVAdd (PadicInt p) E] (U : E → Set E)
    (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ k : ℕ, ∀ z : Stage p k E, ∃ x : E,
      (Quotient.mk'' : E → Stage p k E) ⁻¹' {z} ⊆ U x := by
  letI : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  obtain ⟨ε, hε, hcover⟩ := lebesgue_number_lemma_of_metric
    (s := (Set.univ : Set E)) isCompact_univ hU
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  obtain ⟨k, hk⟩ := Submission.Seed.HSPort.HilbertSmith.exists_pow_forall_dist_lt
    (p := p) (M := E) isCompact_univ hε
  refine ⟨k, fun z => ?_⟩
  induction z using Quotient.inductionOn with | _ y =>
    obtain ⟨x, hx⟩ := hcover y (Set.mem_univ y)
    refine ⟨x, fun w hw => hx ?_⟩
    have hrel : AddAction.orbitRel (stageSubgroup p k) E w y := Quotient.exact hw
    obtain ⟨a, ha⟩ := AddAction.mem_orbit_iff.mp hrel
    obtain ⟨b, hb⟩ :=
      (Submission.Seed.HSPort.HilbertSmith.mem_span_pow_iff k (a : PadicInt p)).mp a.property
    change dist w y < ε
    rw [← ha]
    change dist ((a : PadicInt p) +ᵥ y) y < ε
    rw [← hb]
    exact hk b y (Set.mem_univ y)

/-- A local primitive of an orbit-space cochain descends to some finite stage. -/
theorem locallyExact_at_some_stage (p : ℕ) [Fact p.Prime]
    (E : Type*) [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace.MetrizableSpace E] [AddAction (PadicInt p) E]
    [ContinuousVAdd (PadicInt p) E] (n : ℕ)
    (c : (Fin (n + 1) → Quotient (AddAction.orbitRel (PadicInt p) E)) → ℚ)
    (hc : LocallyExactAlong n (Quotient.mk'' : E → _) c) :
    ∃ k : ℕ, LocallyExactAlong n (stageToOrbit p k E) c := by
  classical
  obtain ⟨u, hu⟩ := hc
  choose U hU hxU hu using hu
  obtain ⟨k, hk⟩ := exists_stage_orbits_subordinate p E U hU hxU
  refine ⟨k, ?_⟩
  letI : T2Space (Stage p k E) :=
    Submission.Lib.HS304OrbitQuotient.addOrbitQuotient_t2Space (stageSubgroup p k) E
  exact descend_of_fiber_cover (Z := Stage p k E) Quotient.mk''
    (show Continuous (Quotient.mk'' : E → Stage p k E) from continuous_quot_mk).isClosedMap
    Quotient.mk''_surjective (stageToOrbit p k E) n c u U hU hu hk

end

end Submission.Obl.hs304_as_padic_orbit_injective
