import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.RootPeriodOne
import Submission.Obl.root_essential_loop_component_classification.Flower
import Submission.Obl.root_essential_loop_component_classification.Portrait


/-!
# The root portrait: exactly the expected number of rays at the parabolic point

`flowerData_of_hyp` imports the flower property from the accepted o069 classification.
`root_fiber_at_most_two`: every root angle is fixed by the full return
(`root_angle_return_fixed`), hence a multiple of `1/1023`; the set of such indices is closed
under the half-return `u ↦ -32 u`, so o069's `card_le_two_of_rayLands` bounds it by two.
-/

open Set Filter Topology Function Complex Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open root_essential_loop_component_classification in
/-- The flower property, from the accepted classification of escaping loops. -/
lemma flowerData_of_hyp {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ} (hData : DataHyp c z)
    (hRep : RepHyp c z ψ R) (R' : ℝ) (hR' : R ≤ R') : FlowerData c z ψ R' := by
  have hRep' : RepHyp c z ψ R' := by
    obtain ⟨h1, h2, h3, h4⟩ := hRep
    refine ⟨h1.mono fun w hw => ?_, h2.mono fun w hw => ?_, fun ξ hξ => h3 ξ (by linarith), ?_⟩
    · simp only [mem_setOf_eq] at hw ⊢; linarith
    · simp only [mem_setOf_eq] at hw ⊢; linarith
    · refine h4.mono_left (inf_le_inf_left _ (principal_mono.mpr fun w hw => ?_))
      simp only [mem_setOf_eq] at hw ⊢; linarith
  obtain ⟨ε, hε, hfl⟩ := flower hData hRep'
  exact ⟨ε, hε, fun w hw hd => hfl w hd hw⟩

open root_essential_loop_component_classification in
/-- A landing radial direction gives a landing ray in the angle convention of `Bpt`. -/
lemma rayLands_of_externalLanding {z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hl : UniformRadialLanding b.symm) {ξ : Circle} (hξ : externalLanding b.symm ξ = z)
    {φ : ℝ} (hφ : (ξ : ℂ) = exp (2 * (Real.pi : ℂ) * I * (φ : ℂ))) : RayLands b φ z := by
  have hrad := (hl.radial_limit_iff ξ z).mpr hξ
  have hexp : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := Real.continuous_exp.tendsto 0
      rw [Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact Real.one_lt_exp_iff.mpr hρ
  have h2 := hrad.comp hexp
  unfold RayLands Bpt
  refine h2.congr fun ρ => ?_
  simp only [Function.comp, hφ]
  rw [Complex.exp_add, Complex.ofReal_exp]


/-- Angles fixed by the full return are multiples of `1/1023`. -/
lemma circle_fixed_index {θ : Circle} (hθ : θ ^ 1024 = θ) :
    ∃ m : ZMod 1023, (θ : ℂ) = exp (2 * (Real.pi : ℂ) * I * (((m.val : ℝ) / 1023 : ℝ) : ℂ)) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
  have h2 : Circle.exp ((1024 : ℕ) * t) = Circle.exp t := by
    rw [Circle.exp_natCast_mul]
    exact hθ
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp h2
  have ht : t = (j : ℝ) * (2 * Real.pi) / 1023 := by
    push_cast at hj
    linarith
  set m : ZMod 1023 := (j : ZMod 1023) with hmdef
  have hcong : (((m.val : ℤ)) : ZMod 1023) = ((j : ℤ) : ZMod 1023) := by
    simp [hmdef, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcong
  have hjZ : j = (m.val : ℤ) + 1023 * k := by linear_combination hk
  have hjC : (j : ℂ) = (m.val : ℂ) + 1023 * (k : ℂ) := by
    rw [hjZ]
    push_cast
    ring
  refine ⟨m, ?_⟩
  rw [Circle.coe_exp, ht, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  push_cast
  rw [hjC]
  ring

open root_essential_loop_component_classification in
lemma rayLands_tantibar_iterate {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hB : BoettcherHyp c b) {φ : ℝ} {p : ℂ} (h : RayLands b φ p) (n : ℕ) :
    RayLands b ((-2) ^ n * φ) ((Tantibar c)^[n] p) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm ((-2 : ℝ) ^ n) (-2), mul_assoc]
    exact rayLands_tantibar hB ih


open root_essential_loop_component_classification in
/-- At most two external angles land at the parabolic point. -/
lemma root_fiber_at_most_two {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ} {b : OpenPartialHomeomorph ℂ ℂ}
    (hData : DataHyp c z) (hRep : RepHyp c z ψ R) (hB : BoettcherHyp c b)
    (h : RepellingData c ψ R) (hb : BoettcherData c b) (hl : UniformRadialLanding b.symm) :
    ∀ ξ ζ θ : Circle,
      externalLanding b.symm ξ = z → externalLanding b.symm ζ = z →
      externalLanding b.symm θ = z → ξ = ζ ∨ ξ = θ ∨ ζ = θ := by
  classical
  have hfl := flowerData_of_hyp hData hRep (R + 2) (by linarith)
  have hf : (Tantibar c)^[5] z = z := hData.2.2.1
  have hd : deriv ((Tantibar c)^[10]) z = 1 := hData.2.2.2.2.1
  have hfix : ∀ θ : Circle, externalLanding b.symm θ = z → θ ^ 1024 = θ := fun θ hθ =>
    hb.root_angle_return_fixed h hl hRep.2.2.2 hfl hf hd hθ
  -- the angle index of a root ray
  have hidx : ∀ θ : Circle, externalLanding b.symm θ = z →
      ∃ m : ZMod 1023, (θ : ℂ) = exp (2 * (Real.pi : ℂ) * I * (((m.val : ℝ) / 1023 : ℝ) : ℂ)) ∧
        RayLands b ((m.val : ℝ) / 1023) z := by
    intro θ hθ
    obtain ⟨m, hm⟩ := circle_fixed_index (hfix θ hθ)
    exact ⟨m, hm, rayLands_of_externalLanding hl hθ hm⟩
  let A : Finset (ZMod 1023) :=
    Finset.univ.filter (fun m : ZMod 1023 => RayLands b ((m.val : ℝ) / 1023) z)
  have hmemA : ∀ m, m ∈ A ↔ RayLands b ((m.val : ℝ) / 1023) z := fun m => by simp [A]
  -- closure of the landing set under the half-return
  have hhalf : ∀ u ∈ A, -32 * u ∈ A := by
    intro u hu
    rw [hmemA] at hu ⊢
    have h5 := rayLands_tantibar_iterate hB hu 5
    rw [hf] at h5
    have hcong : ((-32 * (u.val : ℤ) : ℤ) : ZMod 1023) =
        (((-32 * u : ZMod 1023).val : ℤ) : ZMod 1023) := by
      push_cast
      simp [ZMod.natCast_zmod_val]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcong
    have hkZ : (((-32 * u : ZMod 1023).val : ℤ)) = -32 * (u.val : ℤ) + 1023 * k := by
      linear_combination hk
    have hkR : (((-32 * u : ZMod 1023).val : ℝ)) = -32 * (u.val : ℝ) + 1023 * (k : ℝ) := by
      exact_mod_cast hkZ
    have hreal : (((-32 * u : ZMod 1023).val : ℝ) / 1023) =
        (-2 : ℝ) ^ 5 * ((u.val : ℝ) / 1023) + (k : ℤ) := by
      rw [hkR]
      ring
    rw [hreal]
    exact rayLands_add_int h5 k
  have hA32 : A.image (fun u => -32 * u) = A := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hhalf u hu
    · intro hv
      refine ⟨-32 * v, hhalf v hv, ?_⟩
      have : (-32 : ZMod 1023) * -32 = 1 := by decide
      rw [← mul_assoc, this, one_mul]
  intro ξ ζ θ hξ hζ hθ
  obtain ⟨mξ, hξe, hξl⟩ := hidx ξ hξ
  obtain ⟨mζ, hζe, hζl⟩ := hidx ζ hζ
  obtain ⟨mθ, hθe, hθl⟩ := hidx θ hθ
  have hne : A.Nonempty := ⟨mξ, (hmemA mξ).mpr hξl⟩
  obtain ⟨hcard, -⟩ := card_le_two_of_rayLands hData hB A hne hA32
    (fun m hm => (hmemA m).mp hm)
  have hinj : ∀ (α β : Circle) (mα mβ : ZMod 1023),
      (α : ℂ) = exp (2 * (Real.pi : ℂ) * I * (((mα.val : ℝ) / 1023 : ℝ) : ℂ)) →
      (β : ℂ) = exp (2 * (Real.pi : ℂ) * I * (((mβ.val : ℝ) / 1023 : ℝ) : ℂ)) →
      mα = mβ → α = β := by
    intro α β mα mβ hα hβ he
    apply Circle.ext
    rw [hα, hβ, he]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have d1 : mξ ≠ mζ := fun he => h1 (hinj _ _ _ _ hξe hζe he)
  have d2 : mξ ≠ mθ := fun he => h2 (hinj _ _ _ _ hξe hθe he)
  have d3 : mζ ≠ mθ := fun he => h3 (hinj _ _ _ _ hζe hθe he)
  have hsub : ({mξ, mζ, mθ} : Finset (ZMod 1023)) ⊆ A := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact (hmemA _).mpr hξl
    · exact (hmemA _).mpr hζl
    · exact (hmemA _).mpr hθl
  have h3card : ({mξ, mζ, mθ} : Finset (ZMod 1023)).card = 3 := Finset.card_eq_three.mpr
    ⟨mξ, mζ, mθ, d1, d2, d3, rfl⟩
  have := Finset.card_le_card hsub
  omega

end Submission.Obl.root_characteristic_loop_common_access
