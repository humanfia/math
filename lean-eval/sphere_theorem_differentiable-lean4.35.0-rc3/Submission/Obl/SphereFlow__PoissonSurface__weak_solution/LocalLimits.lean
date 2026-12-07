import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.LpTools
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Variational

open MeasureTheory Set Filter Topology UniformSpace

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

/-- Compatible almost-everywhere representatives on a countable measurable
cover have one representative on the ambient space. -/
lemma glue_ae_representatives {X F : Type*} [MeasurableSpace X] [Zero F]
    (μ : Measure X) (K : ℕ → Set X) (hK : ∀ n, MeasurableSet (K n))
    (g : ℕ → X → F)
    (hcompat : ∀ m n, g m =ᵐ[μ.restrict (K m ∩ K n)] g n) :
    ∃ G : X → F, ∀ n, G =ᵐ[μ.restrict (K n)] g n := by
  classical
  let G : X → F := fun x => if hx : ∃ n, x ∈ K n then g (Nat.find hx) x else 0
  refine ⟨G, fun n => ?_⟩
  have hc : ∀ᵐ x ∂μ.restrict (K n), ∀ m, x ∈ K m → g m x = g n x := by
    apply ae_all_iff.mpr
    intro m
    apply (ae_restrict_iff' (hK m)).mp
    simpa only [Measure.restrict_restrict (hK m), Filter.EventuallyEq] using hcompat m n
  filter_upwards [hc, ae_restrict_mem (hK n)] with x hx hxn
  have hex : ∃ n, x ∈ K n := ⟨n, hxn⟩
  simpa only [G, dite_eq_left hex] using hx (Nat.find hex) (Nat.find_spec hex)

section Compatibility

variable {X V F : Type*} [MeasurableSpace X]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} {S T : Set X}

/-- Local bounded operators which have the same pointwise values on the dense
space still agree almost everywhere on their overlap after completion. -/
lemma energyExtension_ae_overlap
    (A : V →L[ℝ] Lp F 2 (μ.restrict S))
    (B : V →L[ℝ] Lp F 2 (μ.restrict T))
    (h : ∀ v : V, (A v : X → F) =ᵐ[μ.restrict (S ∩ T)] (B v : X → F))
    (z : Completion V) :
    (energyExtension A z : X → F) =ᵐ[μ.restrict (S ∩ T)] (energyExtension B z : X → F) := by
  let rS : Lp F 2 (μ.restrict S) →L[ℝ] Lp F 2 (μ.restrict (S ∩ T)) :=
    restrictL2 (μ.restrict_mono_set inter_subset_left)
  let rT : Lp F 2 (μ.restrict T) →L[ℝ] Lp F 2 (μ.restrict (S ∩ T)) :=
    restrictL2 (μ.restrict_mono_set inter_subset_right)
  have heq : rS (energyExtension A z) = rT (energyExtension B z) := by
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro v
      simp only [energyExtension_coe]
      apply Lp.ext
      exact (restrictL2_coe _ _).trans ((h v).trans (restrictL2_coe _ _).symm)
  exact (restrictL2_coe _ (energyExtension A z)).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun q : Lp F 2 (μ.restrict (S ∩ T)) => (q : X → F)) heq)).trans
      (restrictL2_coe _ (energyExtension B z)))

/-- Restricting the output of a bounded operator commutes with extension from
a dense space. -/
lemma energyExtension_ae_subset (hST : S ⊆ T)
    (A : V →L[ℝ] Lp F 2 (μ.restrict S))
    (B : V →L[ℝ] Lp F 2 (μ.restrict T))
    (h : ∀ v : V, (A v : X → F) =ᵐ[μ.restrict S] (B v : X → F))
    (z : Completion V) :
    (energyExtension A z : X → F) =ᵐ[μ.restrict S] (energyExtension B z : X → F) := by
  have hST' : S ∩ T = S := inter_eq_left.mpr hST
  have h' : ∀ v : V, (A v : X → F) =ᵐ[μ.restrict (S ∩ T)] (B v : X → F) := by
    simpa only [hST'] using h
  simpa only [hST'] using energyExtension_ae_overlap A B h' z

end Compatibility

/-- Bounded local realizations of a dense space extend to one locally square
integrable function. This is the local realization step for weak derivatives. -/
lemma exists_local_energy_extension
    {X V F : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) {U : Set X} (hU : IsOpen U) (d : V → X → F)
    (A : ∀ K : Set X, IsCompact K → K ⊆ U → V →L[ℝ] Lp F 2 (μ.restrict K))
    (hA : ∀ K hK hKU v, (A K hK hKU v : X → F) =ᵐ[μ.restrict K] d v)
    (z : Completion V) :
    ∃ G : X → F,
      (∀ K hK hKU, G =ᵐ[μ.restrict K] (energyExtension (A K hK hKU) z : X → F)) ∧
      (∀ K : Set X, IsCompact K → K ⊆ U → MemLp G 2 (μ.restrict K)) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let K : ℕ → Set X := fun n => Subtype.val '' C n
  have hK : ∀ n, IsCompact (K n) := fun n => (C.isCompact n).image continuous_subtype_val
  have hKU : ∀ n, K n ⊆ U := fun n x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.2
  let g : ℕ → X → F := fun n => energyExtension (A (K n) (hK n) (hKU n)) z
  have hcompat : ∀ m n, g m =ᵐ[μ.restrict (K m ∩ K n)] g n := by
    intro m n
    apply energyExtension_ae_overlap
    intro v
    exact ((hA (K m) (hK m) (hKU m) v).filter_mono
      (ae_mono (μ.restrict_mono_set inter_subset_left))).trans
      ((hA (K n) (hK n) (hKU n) v).filter_mono
        (ae_mono (μ.restrict_mono_set inter_subset_right))).symm
  obtain ⟨G, hG⟩ := glue_ae_representatives μ K (fun n => (hK n).measurableSet) g hcompat
  have heq : ∀ S hS hSU, G =ᵐ[μ.restrict S] (energyExtension (A S hS hSU) z : X → F) := by
    intro S hS hSU
    have hS' : IsCompact ((Subtype.val : U → X) ⁻¹' S) := by
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      simpa only [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hSU] using hS
    obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact hS'
    have hSn : S ⊆ K n := by
      intro x hx
      exact ⟨⟨x, hSU hx⟩, hn hx, rfl⟩
    have hlocal := energyExtension_ae_subset hSn (A S hS hSU) (A (K n) (hK n) (hKU n))
      (fun v => (hA S hS hSU v).trans
        ((hA (K n) (hK n) (hKU n) v).filter_mono
          (ae_mono (μ.restrict_mono_set hSn))).symm) z
    exact ((hG n).filter_mono (ae_mono (μ.restrict_mono_set hSn))).trans hlocal.symm
  refine ⟨G, heq, ?_⟩
  intro K hK hKU
  exact MemLp.ae_eq (heq K hK hKU).symm (Lp.memLp _)

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
