import Submission.P2M.Context_7e66b7c0c6314481bcd62254d6b352c3
import Submission.Theorems.Thm_Geometry_Equichordal_coprime_monomial_curve_normalization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
                                                                             
                                              
                                                
                            

open Geometry.Equichordal Set Filter Topology

private theorem scaled_normalization (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (α : ℂ) (hα : α ≠ 0) :
    AnalyticOnNhd ℂ (fun t : ℂ => (α * t ^ m, t ^ n)) univ ∧
      IsClosedEmbedding (fun t : ℂ => (α * t ^ m, t ^ n)) ∧
      range (fun t : ℂ => (α * t ^ m, t ^ n)) =
        {p : ℂ × ℂ | p.1 ^ n = α ^ n * p.2 ^ m} ∧
      ∃ e : ℂ ≃ₜ {p : ℂ × ℂ | p.1 ^ n = α ^ n * p.2 ^ m},
        ∀ t, (e t).val = (α * t ^ m, t ^ n) := by
  obtain ⟨_, he, hrange, _⟩ := coprime_monomial_curve_normalization m n hm hn hcop
  let γ : ℂ → ℂ × ℂ := fun t => (α * t ^ m, t ^ n)
  have ha : AnalyticOnNhd ℂ γ univ := by
    intro t _
    exact (analyticAt_const.mul (analyticAt_id.pow m)).prod (analyticAt_id.pow n)
  have hc : Continuous γ := continuousOn_univ.mp ha.continuousOn
  have hinj : Function.Injective γ := by
    intro s t h
    have h₁ : α * s ^ m = α * t ^ m := congrArg Prod.fst h
    have h₂ : s ^ n = t ^ n := congrArg Prod.snd h
    exact he.isEmbedding.injective (Prod.ext (mul_left_cancel₀ hα h₁) h₂)
  have hproper : IsProperMap γ := by
    apply isProperMap_of_comp_of_t2 hc continuous_snd
    have hh := (Polynomial.X ^ n : Polynomial ℂ).isProperMap_eval
      (by simpa using hn : 0 < (Polynomial.X ^ n : Polynomial ℂ).degree)
    simpa only [γ, Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X] using hh
  have hemb : IsClosedEmbedding γ :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hc, hinj, hproper.isClosedMap⟩
  have hr : range γ = {p : ℂ × ℂ | p.1 ^ n = α ^ n * p.2 ^ m} := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      change (α * t ^ m) ^ n = α ^ n * (t ^ n) ^ m
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m n]
    · intro hp
      have hmem : (p.1 / α, p.2) ∈ range (fun t : ℂ => (t ^ m, t ^ n)) := by
        rw [hrange]
        change (p.1 / α) ^ n = p.2 ^ m
        rw [div_pow, show p.1 ^ n = α ^ n * p.2 ^ m from hp,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hα)]
      obtain ⟨t, ht⟩ := hmem
      have ht₂ : t ^ n = p.2 := congrArg Prod.snd ht
      refine ⟨t, Prod.ext ?_ ht₂⟩
      have ht₁ : t ^ m = p.1 / α := congrArg Prod.fst ht
      change α * t ^ m = p.1
      simpa only [mul_comm] using (eq_div_iff_mul_eq hα).mp ht₁
  refine ⟨ha, hemb, hr, ?_⟩
  exact ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ => rfl⟩

theorem _root_.P2M_Sol_c47fc34efbf44b7fa0f96bc40e473b02.solution (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hcop : m.Coprime n) :
    let R : Set ℂ := {ζ | ζ ^ d = 1}
    let B : ℂ → Set (ℂ × ℂ) := fun ζ => {p | p.1 ^ n = ζ * p.2 ^ m}
    R.Finite ∧ R.ncard = d ∧
      {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} = (⋃ ζ ∈ R, B ζ) ∧
      (∀ ζ ∈ R, ∃ α : ℂ, α ^ n = ζ ∧
        AnalyticOnNhd ℂ (fun t : ℂ => (α * t ^ m, t ^ n)) univ ∧
        IsClosedEmbedding (fun t : ℂ => (α * t ^ m, t ^ n)) ∧
        range (fun t : ℂ => (α * t ^ m, t ^ n)) = B ζ ∧
        ∃ e : ℂ ≃ₜ B ζ, ∀ t, (e t).val = (α * t ^ m, t ^ n)) ∧
      (∀ ζ ∈ R, ∀ η ∈ R, ζ ≠ η → B ζ ∩ B η = {0}) ∧
      (B '' R).ncard = d := by
  classical
  let R : Set ℂ := {ζ | ζ ^ d = 1}
  let B : ℂ → Set (ℂ × ℂ) := fun ζ => {p | p.1 ^ n = ζ * p.2 ^ m}
  change R.Finite ∧ R.ncard = d ∧
    {p : ℂ × ℂ | p.1 ^ (n * d) = p.2 ^ (m * d)} = (⋃ ζ ∈ R, B ζ) ∧ _
  let roots := Polynomial.nthRootsFinset d (1 : ℂ)
  have hR : R = (roots : Set ℂ) := by
    ext ζ
    exact (Polynomial.mem_nthRootsFinset hd _).symm
  have hcard : R.ncard = d := by
    rw [hR, ncard_coe_finset]
    have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
    dsimp only [roots]
    rw [Polynomial.nthRootsFinset_def,
      Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup one_ne_zero),
      hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (1 : ℂ) hd)]
  have hbranch : ∀ ζ ∈ R, ∃ α : ℂ, α ^ n = ζ ∧
      AnalyticOnNhd ℂ (fun t : ℂ => (α * t ^ m, t ^ n)) univ ∧
      IsClosedEmbedding (fun t : ℂ => (α * t ^ m, t ^ n)) ∧
      range (fun t : ℂ => (α * t ^ m, t ^ n)) = B ζ ∧
      ∃ e : ℂ ≃ₜ B ζ, ∀ t, (e t).val = (α * t ^ m, t ^ n) := by
    intro ζ hζ
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ζ hn
    have hαne : α ≠ 0 := by
      intro hzero
      have hζzero : ζ = 0 := by simpa [hzero, hn.ne'] using hα.symm
      have : (0 : ℂ) = 1 := by simpa [R, hζzero, hd.ne'] using hζ
      exact zero_ne_one this
    subst ζ
    exact ⟨α, rfl, scaled_normalization m n hm hn hcop α hαne⟩
  have hinter : ∀ ζ η : ℂ, ζ ≠ η → B ζ ∩ B η = {0} := by
    intro ζ η hne
    ext p
    constructor
    · rintro ⟨hpζ, hpη⟩
      change p.1 ^ n = ζ * p.2 ^ m at hpζ
      change p.1 ^ n = η * p.2 ^ m at hpη
      have heq : ζ * p.2 ^ m = η * p.2 ^ m := hpζ.symm.trans hpη
      have hp₂ : p.2 = 0 := by
        by_contra hp₂
        exact hne (mul_right_cancel₀ (pow_ne_zero _ hp₂) heq)
      have hp₁ : p.1 = 0 := by
        apply (pow_eq_zero_iff hn.ne').mp
        simpa only [hp₂, zero_pow hm.ne', mul_zero] using hpζ
      exact Prod.ext hp₁ hp₂
    · rintro rfl
      simp [B, hn.ne', hm.ne']
  refine ⟨hR ▸ roots.finite_toSet, hcard, ?_, hbranch,
    fun ζ _ η _ hne => hinter ζ η hne, ?_⟩
  · ext p
    constructor
    · intro hp
      change p.1 ^ (n * d) = p.2 ^ (m * d) at hp
      have hp' : (p.1 ^ n) ^ d = (p.2 ^ m) ^ d := by simpa only [pow_mul] using hp
      by_cases hy : p.2 ^ m = 0
      · have hx : p.1 ^ n = 0 := (pow_eq_zero_iff hd.ne').mp
          (hp'.trans (by rw [hy, zero_pow hd.ne']))
        exact mem_iUnion₂.mpr ⟨1, one_pow d, by simp only [B, mem_setOf_eq, hx, hy, mul_zero]⟩
      · refine mem_iUnion₂.mpr ⟨p.1 ^ n / p.2 ^ m, ?_, ?_⟩
        · change (p.1 ^ n / p.2 ^ m) ^ d = 1
          rw [div_pow, hp', div_self (pow_ne_zero _ hy)]
        · exact (div_mul_cancel₀ _ hy).symm
    · intro hp
      obtain ⟨ζ, hζ, hpζ⟩ := mem_iUnion₂.mp hp
      change ζ ^ d = 1 at hζ
      change p.1 ^ n = ζ * p.2 ^ m at hpζ
      change p.1 ^ (n * d) = p.2 ^ (m * d)
      rw [pow_mul, hpζ, mul_pow, hζ, one_mul, ← pow_mul]
  · have hinj : InjOn B R := by
      intro ζ hζ η _ heq
      obtain ⟨α, hα, _, _, _, _⟩ := hbranch ζ hζ
      have hp : (α, 1) ∈ B ζ := by simp [B, hα]
      rw [heq] at hp
      simpa [B, hα] using hp
    rw [hinj.ncard_image, hcard]

