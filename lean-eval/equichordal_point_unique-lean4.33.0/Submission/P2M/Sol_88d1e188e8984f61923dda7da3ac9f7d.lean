import Submission.P2M.Context_06f0b12404244a799562e1d5e393418f
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalConstantProductSpectrum
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHorizontalEndpointMatches_proper_model
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_scalar_uncountable_fiber_values
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Compactness.Lindelof
                                                                             
                                                              
                                                                                       
                                                                                    
                                                   
                                            

open Geometry.Equichordal Set Metric Filter Topology Function IsManifold
open scoped Manifold ContDiff

private theorem fixed_length_countable (cfg : GeneralizedConfig)
    (D : BoundaryFanData cfg) (n : ℕ) :
    {c : ℂ | ¬ {w ∈ boundaryHorizontalEndpointMatches D n |
      w.1.val * w.2.val / (D.B.μ : ℂ) ^ n = c}.Countable}.Countable := by
  obtain ⟨X, tX, hX2, hXsc, cX, hXm, q, _, _, hqrange, hu, hv, _⟩ :=
    boundaryHorizontalEndpointMatches_proper_model cfg D n
  let := tX
  let := hX2
  let := hXsc
  let := cX
  let := hXm
  let S := boundaryHorizontalEndpointMatches D n
  let P : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r → ℂ :=
    fun w => w.1.val * w.2.val / (D.B.μ : ℂ) ^ n
  let f : X → ℂ := P ∘ q
  have hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
    change ContMDiff _ _ _ (fun x => ((q x).1.val * (q x).2.val) *
      ((D.B.μ : ℂ) ^ n)⁻¹)
    exact (hu.mul hv).mul contMDiff_const
  have hiso : (S \ derivedSet S).Countable := by
    have hi : DiscreteTopology ↥(S \ derivedSet S) := discreteTopology_of_noAccPts
      (fun x hx hacc => hx.2 ((derivedSet_mono _ S diff_subset) hacc))
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_iff_discreteTopology.mpr hi)
  apply (holomorphic_scalar_uncountable_fiber_values f hf).1.mono
  intro c hc hfc
  apply hc
  apply (hiso.union (hfc.image q)).mono
  intro w hw
  by_cases hwd : w ∈ derivedSet S
  · right
    rw [← hqrange] at hwd
    obtain ⟨x, rfl⟩ := hwd
    exact ⟨x, hw.2, rfl⟩
  · exact Or.inl ⟨hw.1, hwd⟩

theorem _root_.P2M_Sol_88d1e188e8984f61923dda7da3ac9f7d.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    (boundaryHorizontalConstantProductSpectrum D).Countable ∧
      ∃ E : Set ℂ, E.Countable ∧ 0 ∈ E ∧
        ∀ (n : ℕ) (c : ℂ) (a : ℝ) (K : Set ℂ),
          a ∈ fanCharacteristicSet cfg.b → a ≠ 0 → ¬ K.Countable →
          (∀ z ∈ K, ∃ w : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r,
            w ∈ boundaryHorizontalEndpointMatches D n ∧ w.1.val = z ∧
            w.1.val * w.2.val / (D.B.μ : ℂ) ^ n = (a : ℂ) * c) → c ∈ E := by
  have hcount : (boundaryHorizontalConstantProductSpectrum D).Countable :=
    Set.countable_iUnion (fun n => fixed_length_countable cfg D n)
  have hmem (n : ℕ) (c : ℂ) (K : Set ℂ) (hK : ¬ K.Countable)
      (hmatch : ∀ z ∈ K, ∃ w : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r,
        w ∈ boundaryHorizontalEndpointMatches D n ∧ w.1.val = z ∧
        w.1.val * w.2.val / (D.B.μ : ℂ) ^ n = c) :
      c ∈ boundaryHorizontalConstantProductSpectrum D := by
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    intro hpair
    apply hK
    apply (hpair.image (fun w : ball (0 : ℂ) D.r × ball (0 : ℂ) D.r => w.1.val)).mono
    intro z hz
    obtain ⟨w, hw, hwz, hwc⟩ := hmatch z hz
    exact ⟨w, ⟨hw, hwc⟩, hwz⟩
  have hchar : (fanCharacteristicSet cfg.b).Countable := by
    apply (countable_range (fanWordCharacteristic cfg.b)).mono
    rintro a ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  let E : Set ℂ := insert 0 ((fun p : ℝ × ℂ => p.2 / (p.1 : ℂ)) ''
    (fanCharacteristicSet cfg.b ×ˢ boundaryHorizontalConstantProductSpectrum D))
  refine ⟨hcount, E, ((hchar.prod hcount).image _).insert 0, mem_insert _ _, ?_⟩
  intro n c a K ha ha0 hK hmatch
  apply mem_insert_of_mem
  refine ⟨(a, (a : ℂ) * c), ⟨ha, hmem n ((a : ℂ) * c) K hK hmatch⟩, ?_⟩
  simp only [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha0)]

