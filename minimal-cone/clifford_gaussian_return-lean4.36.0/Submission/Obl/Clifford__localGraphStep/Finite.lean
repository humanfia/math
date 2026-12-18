import Mathlib

/-! # Continuation in a finite dimensional trial space

From x0046 on o021, Finite.lean at fbbf9ca.

Use the inverse theorem on the augmented map, which retains the parameter.
The interval size in the result has no dependence on an inverse norm.
-/

open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__localGraphStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : ℝ × E → E} {b : ℝ} {x : E}

/-- Only the derivative in the second slot needs to have trivial kernel. -/
theorem near_root (hf : ContDiffAt ℝ 1 F (b,x)) (hz : F (b,x) = 0) (hx : ‖x‖ < 1)
    (hker : ∀ y : E, ‖y‖ = 1 → fderiv ℝ F (b,x) (0,y) ≠ 0) :
    ∀ᶠ c in 𝓝 b, ∃ y : E, ‖y‖ ≤ 1 ∧ F (c,y) = 0 := by
  let := FiniteDimensional.proper ℝ E
  let D := fderiv ℝ F (b,x)
  let A := (ContinuousLinearMap.fst ℝ ℝ E).prod D
  have hsurj : A.toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c,y⟩ he
    change (c,D (c,y)) = ((0 : ℝ), (0 : E)) at he
    obtain ⟨rfl,hy⟩ := Prod.mk.inj he
    by_contra hne
    have hy0 : y ≠ 0 := fun h => hne (by rw [h]; rfl)
    refine hker (‖y‖⁻¹ • y) ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    · change D (0, ‖y‖⁻¹ • y) = 0
      rw [show ((0 : ℝ), ‖y‖⁻¹ • y) = ‖y‖⁻¹ • ((0 : ℝ), y) by simp [Prod.smul_mk],
        map_smul, hy, smul_zero]
  have hd : HasStrictFDerivAt (fun z : ℝ × E => (z.1,F z)) A (b,x) :=
    hasStrictFDerivAt_fst.prodMk (hf.hasStrictFDerivAt
      (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
  have hi := (hd.map_nhds_eq_of_surj hsurj)
  change _ = 𝓝 (b,F (b,x)) at hi
  rw [hz] at hi
  have hm : {z : ℝ × E | ‖z.2‖ < 1} ∈ 𝓝 (b,x) :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx
  have hm' := image_mem_map (m := fun z : ℝ × E => (z.1,F z)) hm
  rw [hi] at hm'
  have ht : Tendsto (fun c => (c,(0 : E))) (𝓝 b) (𝓝 (b,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht hm'] with c hc
  obtain ⟨⟨d,y⟩,hy,he⟩ := hc
  obtain ⟨rfl,hy'⟩ := Prod.mk.inj he
  exact ⟨y, le_of_lt hy, hy'⟩

/-- An obstruction is either a boundary solution or a normalized Jacobi
vector at a solution. -/
def Obstruction (F : ℝ × E → E) (b : ℝ) (x : E) : Prop :=
  ‖x‖ = 1 ∨ ∃ y : E, ‖y‖ = 1 ∧ fderiv ℝ F (b,x) (0,y) = 0

theorem finite_continuation {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ c : ℝ, |c| ≤ d → ∀ y : E, ‖y‖ ≤ 1 → ContDiffAt ℝ 1 F (c,y))
    (h0 : F (0,0) = 0)
    (hreg : ∀ c : ℝ, |c| ≤ d → ∀ y : E, ‖y‖ ≤ 1 → F (c,y) = 0 → ¬ Obstruction F c y) :
    ∀ c : ℝ, |c| ≤ d → ∃ y : E, ‖y‖ ≤ 1 ∧ F (c,y) = 0 := by
  let := FiniteDimensional.proper ℝ E
  let I := Icc (-d) d
  let K := I ×ˢ Metric.closedBall (0 : E) 1
  let S := Prod.fst '' (K ∩ F ⁻¹' {0})
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn F K := by
    rintro ⟨c,y⟩ ⟨hc,hy⟩
    exact (hf c (abs_le.mpr hc) y (by simpa using hy)).continuousAt.continuousWithinAt
  have hS : IsClosed S :=
    ((hK.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left).image continuous_fst).isClosed
  have char (c : ℝ) (hc : c ∈ I) : c ∈ S ↔ ∃ y : E, ‖y‖ ≤ 1 ∧ F (c,y) = 0 := by
    constructor
    · rintro ⟨⟨a,y⟩,⟨⟨_,hy⟩,hz⟩,rfl⟩
      exact ⟨y, by simpa using hy, hz⟩
    · rintro ⟨y,hy,hz⟩
      exact ⟨(c,y),⟨⟨hc,by simpa using hy⟩,hz⟩,rfl⟩
  let T := {c : ℝ | ∃ y : E, ‖y‖ ≤ 1 ∧ F (c,y) = 0}
  have hop (c : ℝ) (hc : c ∈ I) (h : c ∈ S) : c ∈ interior T := by
    obtain ⟨y,hy,hz⟩ := (char c hc).mp h
    have hr := hreg c (abs_le.mpr hc) y hy hz
    exact mem_interior_iff_mem_nhds.mpr (near_root (hf c (abs_le.mpr hc) y hy) hz
      (lt_of_le_of_ne hy (fun he => hr (.inl he))) (fun z hzn he => hr (.inr ⟨z,hzn,he⟩)))
  have hi : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hd,hd⟩
  by_contra! h
  obtain ⟨c,hc,hbad⟩ := h
  have hj : c ∈ I := abs_le.mp hc
  have hcov : I ⊆ interior T ∪ Sᶜ := by
    intro a ha
    by_cases hs : a ∈ S
    · exact Or.inl (hop a ha hs)
    · exact Or.inr hs
  have ha : (I ∩ interior T).Nonempty :=
    ⟨0,hi,hop 0 hi ((char 0 hi).mpr ⟨0,by simp,h0⟩)⟩
  have hb : (I ∩ Sᶜ).Nonempty :=
    ⟨c,hj,fun h => by
      obtain ⟨y,hy,hz⟩ := (char c hj).mp h
      exact hbad y hy hz⟩
  obtain ⟨a,hai,hat,has⟩ := isPreconnected_Icc _ _ isOpen_interior hS.isOpen_compl hcov ha hb
  exact has ((char a hai).mpr (interior_subset hat))

end Submission.Obl.Clifford__localGraphStep
