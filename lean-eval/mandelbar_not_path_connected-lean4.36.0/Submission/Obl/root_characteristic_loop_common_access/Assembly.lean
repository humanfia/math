import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.EscapingUnion
import Submission.Obl.root_characteristic_loop_common_access.MixedComponents

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Assembly of the characteristic access

The exact two-angle root portrait gives the characteristic loop; the saturated
escaping set is the union of its two half-return-paired components
(`RepellingData.escaping_subset_union`); the reduction of
`closure_inter_nonempty_of_mixed_bounded` turns boundedness of mixed
complementary components near the left end into a common closure point, and
`RepellingData.characteristicAccess_of_common_closure` produces the access.

The three dynamical inputs that are not proved here are explicit hypotheses:
the at-most-two bound on the root landing fiber, the flower property of the
repelling chart, and boundedness of mixed components near the left end.
-/

open Set Filter Topology Function Complex Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Boundedness of the mixed complementary components of the two loop components in
a far-left half-plane. -/
def MixedBoundedNearLeft (E C₁ C₂ : Set ℂ) : Prop :=
  ∃ X : ℝ, ∀ x ∈ {w : ℂ | w.re < -X} \ (closure C₁ ∪ closure C₂),
    (closure (connectedComponentIn ({w : ℂ | w.re < -X} \ (closure C₁ ∪ closure C₂)) x) ∩
      closure C₁ ∩ {w : ℂ | w.re < -X}).Nonempty →
    (closure (connectedComponentIn ({w : ℂ | w.re < -X} \ (closure C₁ ∪ closure C₂)) x) ∩
      closure C₂ ∩ {w : ℂ | w.re < -X}).Nonempty →
    closure (connectedComponentIn ({w : ℂ | w.re < -X} \ (closure C₁ ∪ closure C₂)) x) ⊆
        {w : ℂ | w.re < -X} ∧
      Bornology.IsBounded
        (connectedComponentIn ({w : ℂ | w.re < -X} \ (closure C₁ ∪ closure C₂)) x)

lemma periodic_point_mem_filledSet {c z : ℂ} (hz : (Tantibar c)^[5] z = z) :
    z ∈ filledSet c := by
  have hp : Function.IsPeriodicPt (Tantibar c) 5 z := hz
  refine ⟨∑ k ∈ Finset.range 5, ‖(Tantibar c)^[k] z‖, fun n => ?_⟩
  rw [← hp.iterate_mod_apply n]
  exact Finset.single_le_sum (f := fun k => ‖(Tantibar c)^[k] z‖)
    (fun k _ => norm_nonneg _) (Finset.mem_range.2 (Nat.mod_lt n (by norm_num)))

/-- Every escaping coordinate lies in an unbounded connected subset of the escaping set. -/
lemma RepellingData.escaping_unbounded_connected {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) :
    ∀ e ∈ escapingCoordinates c ψ R, ∃ L ⊆ escapingCoordinates c ψ R,
      IsPreconnected L ∧ e ∈ L ∧ ¬ Bornology.IsBounded L := by
  intro e he
  exact ⟨pathComponentIn (escapingCoordinates c ψ R) e, pathComponentIn_subset,
    (isPathConnected_pathComponentIn he).isConnected.isPreconnected,
    mem_pathComponentIn_self he, h.escaping_component_unbounded he⟩

/-- The characteristic access, from the three remaining dynamical inputs. -/
theorem characteristicAccess_of_inputs {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ}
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
    (hfl : FlowerData c z ψ R)
    (hmixed : ∀ σ : C(unitInterval, ℂ), GoodLoop c ψ R σ →
      escapingCoordinates c ψ R =
        pathComponentIn (escapingCoordinates c ψ R) (σ 0) ∪
          pathComponentIn (escapingCoordinates c ψ R) (conj (σ 0) + 1 / 2) →
      MixedBoundedNearLeft (escapingCoordinates c ψ R)
        (pathComponentIn (escapingCoordinates c ψ R) (σ 0))
        (pathComponentIn (escapingCoordinates c ψ R) (conj (σ 0) + 1 / 2))) :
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
  -- the two components of the loop
  have hBcomp : pathComponentIn E (ηB 0) = pathComponentIn E (conj (σ 0) + 1 / 2) := by
    have h12 : ηB (1 / 2) = conj (η 0) + 1 / 2 := by simp [ηB]
    rw [hcompB, ← h12]
    exact pathComponentIn_congr (joinedIn_curve hBc hBE (1 / 2) 0)
  have hEAB : E = pathComponentIn E (σ 0) ∪ pathComponentIn E (conj (σ 0) + 1 / 2) := by
    apply Subset.antisymm
    · intro x hx
      rcases hsub hx with hxA | hxB
      · exact Or.inl (hcompA ▸ hxA)
      · exact Or.inr (hBcomp ▸ hxB)
    · exact union_subset pathComponentIn_subset pathComponentIn_subset
  obtain ⟨X, hX⟩ := hmixed σ hσ hEAB
  -- points of both components in the far-left half-plane
  have hdeepA : (pathComponentIn E (σ 0) ∩ {w : ℂ | w.re < -X}).Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((η 0).re + X + 1)
    refine ⟨η (-(n : ℝ)), ?_, ?_⟩
    · rw [hcompA]
      exact (joinedIn_curve hηc hηE 0 _)
    · have := periodic_escaping_access_fundamental_loop.lift_add_int hη1 0 (-(n : ℤ))
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at this
      simp only [mem_setOf_eq, this, add_re, neg_re, natCast_re]
      linarith
  have hdeepB : (pathComponentIn E (conj (σ 0) + 1 / 2) ∩ {w : ℂ | w.re < -X}).Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((ηB 0).re + X + 1)
    refine ⟨ηB (-(n : ℝ)), ?_, ?_⟩
    · rw [← hBcomp]
      exact (joinedIn_curve hBc hBE 0 _)
    · have := periodic_escaping_access_fundamental_loop.lift_add_int hB1 0 (-(n : ℤ))
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at this
      simp only [mem_setOf_eq, this, add_re, neg_re, natCast_re]
      linarith
  have hcl := closure_inter_nonempty_of_mixed_bounded h.escaping_unbounded_connected hEAB
    (isOpen_lt continuous_re continuous_const) (convex_halfSpace_re_lt (-X)).isPreconnected
    hdeepA hdeepB hX
  exact h.characteristicAccess_of_common_closure hb hl hc hσ hcl

end Submission.Obl.root_characteristic_loop_common_access
