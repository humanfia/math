import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Assembly
import Submission.Obl.root_characteristic_loop_common_access.CommonClosure
import Submission.Obl.root_characteristic_loop_common_access.NullSeqJulia

/-!
# The characteristic access from the strip-crossing lemma

Same assembly as `characteristicAccess_of_inputs`, but the common closure point of the two
paired components comes from `common_closure_of_null` (no Fatou component deep in the band, and
the null sequence of Fatou components), so the only planar input left is `MiddleSep`.
-/

open Set Filter Topology Function Complex Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

theorem characteristicAccess_of_middleSep (hms : MiddleSep) {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ}
    (him : Complex.im (c ^ 3) ≠ 0)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hf : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hroot : ¬ IsPreconnected (filledSet c \ {z}))
    (h : RepellingData c ψ R)
    (hψz : Tendsto ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hb : BoettcherData c b)
    (hcard : ∀ ξ ζ θ : Circle,
      externalLanding b.symm ξ = z → externalLanding b.symm ζ = z →
      externalLanding b.symm θ = z → ξ = ζ ∨ ξ = θ ∨ ζ = θ)
    (hfl : FlowerData c z ψ R) :
    Nonempty (CharacteristicAccess (escapingCoordinates c ψ R)) := by
  set E := escapingCoordinates c ψ R with hEdef
  have hl : UniformRadialLanding b.symm := hb.uniformRadialLanding hi hf hper hd hd2 ht
  have hc : c ∈ interior (filledSet c) :=
    critical_value_mem_interior_filledSet hi hf hper hd hd2 ht
  have hzK : z ∈ filledSet c := periodic_point_mem_filledSet hf
  obtain ⟨ξ, ζ, hne, hξ, hζ, hhalf, -, hfix, -, hfib⟩ :=
    hb.root_pair_of_at_most_two hl h hψz hf hd hd2 hroot hcard
  obtain ⟨η, σ, hηc, hη1, hηE, ⟨a, hηa⟩, hσ, hcompA, hcompB⟩ :=
    loop_components_of_periodic_access_with_tail h hψz hf hd hd2
      (hb.externalRay_access hl hξ hfix) (hb.externalRay_escaping ξ)
      (hb.externalRay_disjoint_half (hhalf.symm ▸ hne))
  -- the lifted half-return ray
  let ηB : ℝ → ℂ := fun s => conj (η (s - 1 / 2)) + 1 / 2
  have hBc : Continuous ηB := by
    have : Continuous fun s : ℝ => η (s - 1 / 2) := hηc.comp (by fun_prop)
    exact (continuous_conj.comp this).add continuous_const
  have hB1 : ∀ s, ηB (s + 1) = ηB s + 1 := by
    intro s
    simp only [ηB]
    rw [show s + 1 - 1 / 2 = (s - 1 / 2) + 1 by ring, hη1, map_add, map_one]
    ring
  have hBE : ∀ s, ηB s ∈ E := fun s =>
    (h.mem_escapingCoordinates_half_iff (η (s - 1 / 2))).mpr (hηE _)
  have hBt : ∀ s ≤ a + 1 / 2, (ηB s).re < -R ∧ ψ (ηB s) = externalRay b ζ s := by
    intro s hs
    have hs' : s - 1 / 2 ≤ a := by linarith
    obtain ⟨hre, hψ⟩ := hηa _ hs'
    refine ⟨?_, ?_⟩
    · simp only [ηB, add_re, conj_re]
      norm_num
      linarith
    · simp only [ηB]
      rw [← h.half _ (by linarith), hψ, hb.externalRay_half, hhalf]
      congr 1
      ring
  have hAt : ∀ s ≤ a, (η s).re < -R ∧ ψ (η s) = externalRay b ξ s := fun s hs =>
    ⟨by linarith [(hηa s hs).1], (hηa s hs).2⟩
  have hsub := h.escaping_subset_union hb hl hzK hψz hfl
    (fun θ hθ => (hfib θ).mp hθ) hξ hζ hηc hη1 hηE hAt hBc hB1 hBE hBt
  have hBcomp : pathComponentIn E (ηB 0) = pathComponentIn E (conj (η 0) + 1 / 2) := by
    have h12 : ηB (1 / 2) = conj (η 0) + 1 / 2 := by simp [ηB]
    rw [← h12]
    exact pathComponentIn_congr (joinedIn_curve hBc hBE (1 / 2) 0)
  have hEU : E ⊆ pathComponentIn E (η 0) ∪ pathComponentIn E (conj (η 0) + 1 / 2) := by
    intro x hx
    rcases hsub hx with hxA | hxB
    · exact Or.inl hxA
    · exact Or.inr (hBcomp ▸ hxB)
  have hcl := common_closure_of_null him hi hf hper hd hd2 ht hroot h hψz hb hfib hne
    hhalf.symm hηc hη1 hηE hEU (null_of_middle_separates hms hi hf hper hd hd2 ht)
  rw [← hcompA, ← hcompB] at hcl
  exact h.characteristicAccess_of_common_closure hb hl hc hσ hcl

end Submission.Obl.root_characteristic_loop_common_access
