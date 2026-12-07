import Mathlib

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open MeasureTheory Set Function
open scoped ENNReal NNReal

section TwoCosets

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]

/-- Translate the uniform image of a homomorphism by two coset representatives.
Their equally weighted mixture is uniform on the whole compact group. -/
theorem sum_map_two_cosets (μ : Measure A) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : Measure B) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (f : A →+ B) (hf : Continuous f) (k : B) (h2 : k+k ∈ f.range)
    (hcover : ∀ t : B, t ∈ f.range ∨ t-k ∈ f.range) :
    μ.map f + μ.map (fun a ↦ f a+k) = ν + ν := by
  let row (z : B) := μ.map (fun a ↦ f a+z)
  have add_image (z : B) (a : A) : row (f a+z) = row z := by
    have eq : (fun b ↦ f b+(f a+z)) = (fun b ↦ f b+z) ∘ (fun b ↦ a+b) := by
      funext b
      simp only [comp_apply, map_add]
      abel
    change μ.map (fun b ↦ f b+(f a+z)) = _
    rw [eq, ← Measure.map_map (hf.add_const z).measurable (measurable_const_add a),
      map_add_left_eq_self]
  have trans (t z : B) : (row z).map (fun b ↦ t+b) = row (t+z) := by
    dsimp only [row]
    rw [Measure.map_map (measurable_const_add t) (hf.add_const z).measurable]
    congr 1
    funext a
    dsimp
    abel
  obtain ⟨a₂,ha₂⟩ := h2
  have hrow₀ : row 0 = μ.map f := by simp [row]
  let M := row 0 + row k
  let : M.IsAddLeftInvariant := ⟨fun t ↦ by
    change (row 0 + row k).map _ = row 0 + row k
    rw [Measure.map_add _ _ (measurable_const_add t), trans, trans]
    rcases hcover t with ⟨a, rfl⟩ | ⟨a, ha⟩
    · rw [add_image, add_image]
    · have ht : t = f a+k := by rw [ha]; abel
      rw [ht, add_zero, add_image, add_assoc, add_image, ← ha₂,
        ← add_zero (f a₂), add_image, add_comm]⟩
  have prob (z : B) : IsProbabilityMeasure (row z) :=
    ⟨by simp [row, Measure.map_apply (hf.add_const z).measurable]⟩
  let := prob 0
  let := prob k
  let : IsFiniteMeasure M := by dsimp only [M]; infer_instance
  have hM := Measure.isAddInvariant_eq_smul_of_compactSpace M ν
  have hmass := congrArg (fun ρ : Measure B ↦ ρ univ) hM
  have hfac : (M.addHaarScalarFactor ν : ℝ≥0∞) = 2 := by
    simpa only [M, add_apply, ENNReal.smul_def, smul_apply, measure_univ,
      smul_eq_mul, mul_one, one_add_one_eq_two] using hmass.symm
  rw [← hrow₀]
  change M = ν + ν
  rw [hM, ENNReal.smul_def, hfac, two_smul]

end TwoCosets

section Carries

variable {K H S : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S]

/-- Joint law of the source residue and reflected target for two consecutive carries.
This identity on the whole product can be restricted to any symmetric measurable event
in the two residues, with no conditional choices of Haar representatives. -/
theorem two_carry_balance
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (η : Measure H) [η.IsAddHaarMeasure] [IsProbabilityMeasure η]
    (σ : Measure S) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (π : K →+ S) (hπ : Continuous π) (i : H →+ K) (hi : Continuous i)
    (hsurj : Surjective (π.comp i))
    (k : K) (hk : π k = 0)
    (hhalf : ∀ z : K, π z = 0 → ∃ v : K, π v = 0 ∧ (z = v+v ∨ z = v+v+k)) :
    let T (p : K × H) := p.1+p.1-i p.2
    let L := μ.prod η
    L.map (fun p ↦ (π p.1,T p)) + L.map (fun p ↦ (π p.1,T p+k)) = σ.prod μ + σ.prod μ ∧
      L.map (fun p ↦ (π (T p),p.1)) = σ.prod μ := by
  let T : K × H →+ K := AddMonoidHom.mk' (fun p ↦ p.1+p.1-i p.2) (by
    intro p q; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  have ht : Continuous T := (continuous_fst.add continuous_fst).sub (hi.comp continuous_snd)
  let F : K × H →+ S × K := (π.comp (.fst K H)).prod T
  have hF : Continuous F := (hπ.comp continuous_fst).prodMk ht
  let F' : K × H →+ S × K := (π.comp T).prod (.fst K H)
  have hF' : Continuous F' := (hπ.comp ht).prodMk continuous_fst
  have surj' : Surjective F' := by
    rintro ⟨s,x⟩
    obtain ⟨h,hh⟩ := hsurj (π x + π x - s)
    change π (i h) = _ at hh
    refine ⟨(x,h), Prod.ext ?_ rfl⟩
    change π (x+x-i h) = s
    rw [map_sub, map_add, hh]
    abel
  have cov (p : S × K) : p ∈ F.range ∨ p-(0,k) ∈ F.range := by
    obtain ⟨a,ha⟩ := hsurj p.1
    let x := i a
    have hx : π x = p.1 := ha
    obtain ⟨h,hh⟩ := hsurj (π x+π x-π p.2)
    change π (i h) = _ at hh
    let y := x+x-i h
    have hy : π y = π p.2 := by simp only [y, map_sub, map_add, hh]; abel
    obtain ⟨v,hv,hd | hd⟩ := hhalf (p.2-y) (by rw [map_sub, hy, sub_self])
    · left
      refine ⟨(x+v,h), Prod.ext (by change π (x+v) = _; rw [map_add, hv, add_zero, hx]) ?_⟩
      change (x+v)+(x+v)-i h = p.2
      dsimp [y] at hd
      abel_nf at hd ⊢
      grind
    · right
      refine ⟨(x+v,h), Prod.ext ?_ ?_⟩
      · change π (x+v) = p.1-0
        rw [map_add, hx, hv, sub_zero, add_zero]
      · change (x+v)+(x+v)-i h = p.2-k
        dsimp [y] at hd
        abel_nf at hd ⊢
        grind
  have twice : (0,k)+(0,k) ∈ F.range := by
    refine ⟨(k,0), Prod.ext ?_ ?_⟩
    · change π k = 0+0
      simp [hk]
    · change k+k-i 0 = k+k
      simp
  constructor
  · have h := sum_map_two_cosets (μ.prod η) (σ.prod μ) F hF (0,k) twice cov
    change (μ.prod η).map F + (μ.prod η).map (fun p ↦ (π p.1,T p+k)) = _
    convert h using 2
    congr 1
    funext p
    exact Prod.ext (add_zero _).symm rfl
  · exact (AddMonoidHom.measurePreserving hF' surj' (by simp)).map_eq

end Carries
end Submission.Obl.E197__stationary_half_arcs_null_on_band
