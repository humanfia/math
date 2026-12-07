import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.OldCellCertificates
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.RawClassMarginal
import Submission.Obl.k4_horizon_light_cell_mass.Mesh

/-!
Install the old-cell certificates on the literal original observation mesh.
The hidden tag is retained for certification. It can be dropped afterwards,
since an original tagged whole-cell floor also bounds its untagged base cell.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_horizon_light_cell_mass
open Submission.Obl.k4_native_base_flattening (baseCoordinates)

noncomputable section

/-- Quantitative raw averaging of an EARLIER law certifies its original
observation cells for ANY later dominated source satisfying the earlier density
floor. This includes arbitrary further measurable `H` and analysis cuts. -/
theorem original_observation_cell_certificates
    (old current : Measure State) [IsFiniteMeasure old] (hdom : current ≤ old)
    (N B h : ℝ) (hN : 0 < N) (meshPower : ℕ)
    (F g : Raw → ℝ) (hF : Measurable F) (hg : Measurable g)
    (hFi : Integrable F volume) (hF0 : ∀ x, 0 ≤ F x) (hg0 : ∀ x, 0 ≤ g x)
    (hlaw : old.map rawChart = volume.withDensity (fun x => ENNReal.ofReal (F x)))
    (hcell : ∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
      (∀ i ∈ baseCoordinates, ⌊N ^ meshPower * x i⌋ =
        ⌊N ^ meshPower * y i⌋) → g x = g y)
    (catalog : Finset CellCode) {floor : ℝ} (hfloor : 0 ≤ floor)
    (hsource : ∀ᵐ p ∂current,
      meshCode ![(N ^ meshPower)⁻¹, (N ^ meshPower)⁻¹, (N ^ meshPower)⁻¹]
        (pureMap B h p) ∈ catalog ∧ floor ≤ rawClassMarginal B h F (pureMap B h p)) :
    ∃ Good : Finset CellCode, Good ⊆ catalog ∧
      (∀ code ∈ Good, ENNReal.ofReal (floor / (4 * (N ^ meshPower) ^ 3)) ≤
        old ((meshCode ![(N ^ meshPower)⁻¹, (N ^ meshPower)⁻¹,
          (N ^ meshPower)⁻¹] ∘ pureMap B h) ⁻¹' {code})) ∧
      current {p | meshCode ![(N ^ meshPower)⁻¹, (N ^ meshPower)⁻¹,
          (N ^ meshPower)⁻¹] (pureMap B h p) ∉ Good} ≤
        3 * Submission.Lib.K4ModelReduction.densityL1Distance volume g F := by
  classical
  let ρ : ℝ := (N ^ meshPower)⁻¹
  let sizes : Fin 3 → ℝ := ![ρ, ρ, ρ]
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsizes : ∀ i, 0 < sizes i := by intro i; fin_cases i <;> exact hρ
  let cells : CellCode → Set Observation := fun code => meshCode sizes ⁻¹' {code}
  have hcells (code : CellCode) : MeasurableSet (cells code) :=
    meshCode_measurable sizes (measurableSet_singleton _)
  have hdisj : (↑catalog : Set CellCode).PairwiseDisjoint cells := by
    intro i _ j _ hij
    exact Disjoint.preimage _ (disjoint_singleton.mpr hij)
  let fobs := rawClassMarginal B h F
  let gobs := rawClassMarginal B h g
  let a : CellCode → ℝ := fun code => gobs (meshCorner sizes code)
  have hconstant (code : CellCode) (_ : code ∈ catalog) (o : Observation)
      (ho : o ∈ cells code) : gobs o = a code := by
    have heq : meshCode sizes o = meshCode sizes (meshCorner sizes code) :=
      ho.trans (meshCode_corner sizes hsizes code).symm
    have hbase := congrArg Prod.fst heq
    have htag := congrArg Prod.snd heq
    change o.2 = (meshCorner sizes code).2 at htag
    rw [show o = (o.1, o.2) from rfl, htag]
    apply rawClassMarginal_same_cell N B h meshPower hg0 hcell
    intro i
    have hi := congrFun hbase i
    change ⌊o.1 i / sizes i⌋ = ⌊(meshCorner sizes code).1 i / sizes i⌋ at hi
    have hsize : sizes i = ρ := by fin_cases i <;> rfl
    rw [hsize] at hi
    simpa only [ρ, div_inv_eq_mul, mul_comm, meshCorner] using hi
  have hvolume (code : CellCode) (_ : code ∈ catalog) :
      reference (cells code) = ENNReal.ofReal (ρ ^ 3) := by
    convert meshCode_volume sizes hsizes code using 1
    congr 1
    simp [sizes, Fin.prod_univ_succ, pow_succ, mul_assoc]
  have hsrc : ∀ᵐ p ∂current, pureMap B h p ∈ ⋃ code ∈ catalog, cells code ∧
      floor ≤ fobs (pureMap B h p) := by
    filter_upwards [hsource] with p hp
    exact ⟨mem_iUnion₂.mpr ⟨_, hp.1, rfl⟩, hp.2⟩
  obtain ⟨Good, hGood, hcert, herr⟩ := original_cell_certificates_of_dominated_source
    old current hdom reference (pureMap B h) (pureMap_measurable B h)
    fobs gobs (measurable_rawClassMarginal B h hF) (measurable_rawClassMarginal B h hg)
    (rawClassMarginal_nonneg B h hF0) (class_observation_density old B h hF hFi hF0 hlaw)
    catalog cells (fun i _ => hcells i) hdisj a (fun _ => ρ ^ 3)
    (fun _ _ => by positivity) hvolume hconstant hfloor hsrc
  refine ⟨Good, hGood, ?_, ?_⟩
  · intro code hcode
    change ENNReal.ofReal (floor / (4 * (N ^ meshPower) ^ 3)) ≤
      old (pureMap B h ⁻¹' cells code)
    convert hcert code hcode using 1
    congr 1
    dsimp [ρ]
    ring
  · have heq : {p | meshCode sizes (pureMap B h p) ∉ Good} =
        (pureMap B h ⁻¹' (⋃ code ∈ Good, cells code))ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_iUnion,
        exists_prop, cells, mem_singleton_iff]
      constructor
      · intro hn ⟨i, hi, he⟩
        exact hn (he ▸ hi)
      · intro hn hi
        exact hn ⟨_, hi, rfl⟩
    change current {p | meshCode sizes (pureMap B h p) ∉ Good} ≤ _
    rw [heq]
    refine herr.trans (mul_le_mul_right ?_ 3)
    apply (rawClassMarginal_error B h hF hg).trans_eq
    unfold Submission.Lib.K4ModelReduction.densityL1Distance
    simp only [abs_sub_comm]

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
