import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Access
import Submission.Obl.root_essential_loop_component_classification.Portrait

/-!
# Assembly of the classification

Given loops `σ, γ` with `L`, their angles are `m₁, -32 m₁` (for `σ, τσ`) and `m₂, -32 m₂`.
Equal angle classes give joined base points (`joinedIn_of_hasAngle`); otherwise the four
angles form a `-32`-invariant set of landing angles with too many elements
(`card_le_two_of_rayLands`).
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {b : OpenPartialHomeomorph ℂ ℂ}

theorem tau_tau (ξ : ℂ) : tau (tau ξ) = ξ + 1 := by
  unfold tau
  simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
  ring

theorem tauLoop_apply (ℓ : C(unitInterval, ℂ)) (s : unitInterval) :
    tauLoop ℓ s = tau (ℓ s) := rfl

/-- Integer angle versus its `ZMod 1023` representative. -/
theorem rayLands_val_of_int {p : ℂ} {m : ℤ} (h : RayLands b ((m : ℝ) / 1023) p) :
    RayLands b ((((m : ZMod 1023)).val : ℝ) / 1023) p := by
  have hval : (((m : ZMod 1023)).val : ℤ) = m % 1023 := by
    rw [ZMod.val_intCast]
    rfl
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (((m : ZMod 1023)).val : ℝ) / 1023 = (m : ℝ) / 1023 + n := by
    refine ⟨-(m / 1023), ?_⟩
    have h1 : ((((m : ZMod 1023)).val : ℤ) : ℝ) = ((m % 1023 : ℤ) : ℝ) := by
      exact_mod_cast hval
    have h2 : (m % 1023 : ℤ) = m - 1023 * (m / 1023) := by
      rw [Int.emod_def]
    push_cast at h1
    rw [h1, h2]
    push_cast
    ring
  rw [hn]
  exact rayLands_add_int h n

theorem loop_data_of_loopHyp (hRep : RepHyp c z Ψ R) {σ : C(unitInterval, ℂ)}
    (hσ : LoopHyp c Ψ R σ) : ∀ s, (σ s).re < -R - 1 ∧ Ψ (σ s) ∉ Kset c := by
  intro s
  obtain ⟨h1, h2⟩ := hσ.2.1 s
  exact ⟨by linarith, h2⟩

theorem tauLoop_data (hRep : RepHyp c z Ψ R) {ℓ : C(unitInterval, ℂ)}
    (hℓ : ∀ s, (ℓ s).re < -R - 1 ∧ Ψ (ℓ s) ∉ Kset c) :
    ∀ s, (tauLoop ℓ s).re < -R - 1 + 1 / 2 ∧ Ψ (tauLoop ℓ s) ∉ Kset c := by
  intro s
  obtain ⟨h1, h2⟩ := hℓ s
  refine ⟨?_, ?_⟩
  · rw [tauLoop_apply]
    unfold tau
    simp only [Complex.add_re, Complex.conj_re]
    norm_num
    linarith
  · rw [tauLoop_apply]
    unfold tau
    rw [← hRep.2.2.1 (ℓ s) h1]
    rw [iterate_mem_Kset_iff]
    exact h2

theorem pathComponentIn_eq_of_joinedIn {E : Set ℂ} {x y : ℂ} (h : JoinedIn E x y) :
    pathComponentIn E x = pathComponentIn E y :=
  (pathComponentIn_congr (show y ∈ pathComponentIn E x from h)).symm

theorem joinedIn_of_loop {E : Set ℂ} (σ : C(unitInterval, ℂ)) (hσ : ∀ s, σ s ∈ E) :
    JoinedIn E (σ 0) (σ 1) :=
  ⟨{ toContinuousMap := σ, source' := rfl, target' := rfl }, hσ⟩

/-- The combinatorial core of the final case analysis. -/
theorem angles_contra (m₁ m₂ : ZMod 1023) (h1 : m₂ ≠ m₁) (h2 : m₂ ≠ -32 * m₁)
    (hcard : ({m₁, -32 * m₁, m₂, -32 * m₂} : Finset (ZMod 1023)).card ≤ 2 ∧
      (({m₁, -32 * m₁, m₂, -32 * m₂} : Finset (ZMod 1023)).card = 2 →
        ∃ a ∈ ({m₁, -32 * m₁, m₂, -32 * m₂} : Finset (ZMod 1023)), -32 * a ≠ a)) : False := by
  have h1024 : (-32 : ZMod 1023) * -32 = 1 := by decide
  have h3 : -32 * m₂ ≠ m₁ := by
    intro h
    apply h2
    calc m₂ = (-32 * -32) * m₂ := by rw [h1024, one_mul]
      _ = -32 * (-32 * m₂) := by ring
      _ = -32 * m₁ := by rw [h]
  have h4 : -32 * m₂ ≠ -32 * m₁ := by
    intro h
    apply h1
    calc m₂ = (-32 * -32) * m₂ := by rw [h1024, one_mul]
      _ = -32 * (-32 * m₂) := by ring
      _ = -32 * (-32 * m₁) := by rw [h]
      _ = (-32 * -32) * m₁ := by ring
      _ = m₁ := by rw [h1024, one_mul]
  obtain ⟨hle, hne⟩ := hcard
  by_cases hf1 : -32 * m₁ = m₁
  · by_cases hf2 : -32 * m₂ = m₂
    · -- the set is `{m₁, m₂}`, both fixed
      have hS : ({m₁, -32 * m₁, m₂, -32 * m₂} : Finset (ZMod 1023)) = {m₁, m₂} := by
        rw [hf1, hf2]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hS] at hle hne
      have hc : ({m₁, m₂} : Finset (ZMod 1023)).card = 2 :=
        Finset.card_pair (Ne.symm h1)
      obtain ⟨a, ha, ha'⟩ := hne hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ha' hf1
      · exact ha' hf2
    · -- `m₁, m₂, -32 m₂` are three distinct elements
      have hsub : ({m₁, m₂, -32 * m₂} : Finset (ZMod 1023)) ⊆
          {m₁, -32 * m₁, m₂, -32 * m₂} := by
        intro x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hc3 : ({m₁, m₂, -32 * m₂} : Finset (ZMod 1023)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hf2)]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm h1, Ne.symm h3⟩
      have := Finset.card_le_card hsub
      omega
  · -- `m₁, -32 m₁, m₂` are three distinct elements
    have hsub : ({m₁, -32 * m₁, m₂} : Finset (ZMod 1023)) ⊆
        {m₁, -32 * m₁, m₂, -32 * m₂} := by
      intro x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hc3 : ({m₁, -32 * m₁, m₂} : Finset (ZMod 1023)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h2)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hf1, Ne.symm h1⟩
    have := Finset.card_le_card hsub
    omega

theorem classification (hData : DataHyp c z) (hRep : RepHyp c z Ψ R) (hB : BoettcherHyp c b)
    {σ γ : C(unitInterval, ℂ)} (hσ : LoopHyp c Ψ R σ) (hγ : LoopHyp c Ψ R γ) :
    (pathComponentIn (Eset c Ψ R) (σ 0) = pathComponentIn (Eset c Ψ R) (γ 0) ∧
        pathComponentIn (Eset c Ψ R) (tau (σ 0)) = pathComponentIn (Eset c Ψ R) (tau (γ 0))) ∨
      (pathComponentIn (Eset c Ψ R) (σ 0) = pathComponentIn (Eset c Ψ R) (tau (γ 0)) ∧
        pathComponentIn (Eset c Ψ R) (tau (σ 0)) = pathComponentIn (Eset c Ψ R) (γ 0)) := by
  set E := Eset c Ψ R with hE
  have hdσ := loop_data_of_loopHyp hRep hσ
  have hdγ := loop_data_of_loopHyp hRep hγ
  have hdτσ' := tauLoop_data hRep hdσ
  have hdτγ' := tauLoop_data hRep hdγ
  have hre : ∀ (ℓ : C(unitInterval, ℂ)) (s : unitInterval),
      (tauLoop ℓ s).re = (ℓ s).re + 1 / 2 := by
    intro ℓ s
    rw [tauLoop_apply]
    unfold tau
    simp
  have hdτσ : ∀ s, (tauLoop σ s).re < -R - 1 ∧ Ψ (tauLoop σ s) ∉ Kset c := by
    intro s
    refine ⟨?_, (hdτσ' s).2⟩
    have := hre σ s
    linarith [(hσ.2.1 s).1]
  have hdτγ : ∀ s, (tauLoop γ s).re < -R - 1 ∧ Ψ (tauLoop γ s) ∉ Kset c := by
    intro s
    refine ⟨?_, (hdτγ' s).2⟩
    have := hre γ s
    linarith [(hγ.2.1 s).1]
  -- the loops lie in `E`
  have hσE : ∀ s, σ s ∈ E := fun s => mem_Eset_of (by linarith [(hdσ s).1]) (hdσ s).2
  -- angles
  obtain ⟨m₁, hm₁⟩ := exists_hasAngle hRep hB σ hσ.1 hdσ
  obtain ⟨m₂, hm₂⟩ := exists_hasAngle hRep hB γ hγ.1 hdγ
  have hm₁' := hasAngle_tauLoop hRep hB (fun s => (hdσ s).1) hm₁
  have hm₂' := hasAngle_tauLoop hRep hB (fun s => (hdγ s).1) hm₂
  -- `τ (τ (σ 0))` is joined to `σ 0`
  have hσ01 : JoinedIn E (σ 0) (tau (tau (σ 0))) := by
    rw [tau_tau, ← hσ.1]
    exact joinedIn_of_loop σ hσE
  by_cases h1 : ((m₂ : ℤ) : ZMod 1023) = (m₁ : ZMod 1023)
  · -- same angle as `σ`
    have hj : JoinedIn E (σ 0) (γ 0) :=
      joinedIn_of_hasAngle hData hRep hB hdσ hdγ hm₁ hm₂ h1.symm
    left
    exact ⟨pathComponentIn_eq_of_joinedIn hj,
      pathComponentIn_eq_of_joinedIn (joinedIn_tau hRep hj)⟩
  by_cases h2 : ((m₂ : ℤ) : ZMod 1023) = (((-32 * m₁ : ℤ)) : ZMod 1023)
  · -- same angle as `τ σ`
    have hj : JoinedIn E (tauLoop σ 0) (γ 0) :=
      joinedIn_of_hasAngle hData hRep hB hdτσ hdγ hm₁' hm₂ h2.symm
    rw [tauLoop_apply] at hj
    have hj' : JoinedIn E (σ 0) (tau (γ 0)) := hσ01.trans (joinedIn_tau hRep hj)
    right
    exact ⟨pathComponentIn_eq_of_joinedIn hj', pathComponentIn_eq_of_joinedIn hj⟩
  · exfalso
    -- the four angles
    have hl1 := rayLands_val_of_int (rayLands_of_hasAngle hData hRep hB hdσ hm₁)
    have hl2 := rayLands_val_of_int (rayLands_of_hasAngle hData hRep hB hdτσ hm₁')
    have hl3 := rayLands_val_of_int (rayLands_of_hasAngle hData hRep hB hdγ hm₂)
    have hl4 := rayLands_val_of_int (rayLands_of_hasAngle hData hRep hB hdτγ hm₂')
    set a₁ : ZMod 1023 := (m₁ : ZMod 1023) with ha₁
    set a₂ : ZMod 1023 := (m₂ : ZMod 1023) with ha₂
    have hc1 : (((-32 * m₁ : ℤ)) : ZMod 1023) = -32 * a₁ := by push_cast; ring
    have hc2 : (((-32 * m₂ : ℤ)) : ZMod 1023) = -32 * a₂ := by push_cast; ring
    rw [hc1] at hl2 h2
    rw [hc2] at hl4
    set A : Finset (ZMod 1023) := {a₁, -32 * a₁, a₂, -32 * a₂} with hA
    have h1024 : (-32 : ZMod 1023) * -32 = 1 := by decide
    have hA32 : A.image (fun u => -32 * u) = A := by
      have hsq : ∀ u : ZMod 1023, -32 * (-32 * u) = u := fun u => by
        rw [← mul_assoc, h1024, one_mul]
      ext x
      simp only [hA, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · rw [hsq]; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hsq]; exact Or.inr (Or.inr (Or.inl rfl))
      · intro hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨-32 * a₁, Or.inr (Or.inl rfl), hsq a₁⟩
        · exact ⟨a₁, Or.inl rfl, rfl⟩
        · exact ⟨-32 * a₂, Or.inr (Or.inr (Or.inr rfl)), hsq a₂⟩
        · exact ⟨a₂, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    have hland : ∀ m ∈ A, RayLands b ((m.val : ℝ) / 1023) z := by
      intro m hm
      simp only [hA, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hl1
      · exact hl2
      · exact hl3
      · exact hl4
    have hne : A.Nonempty := ⟨a₁, by simp [hA]⟩
    exact angles_contra a₁ a₂ h1 h2 (card_le_two_of_rayLands hData hB A hne hA32 hland)

end Submission.Obl.root_essential_loop_component_classification
