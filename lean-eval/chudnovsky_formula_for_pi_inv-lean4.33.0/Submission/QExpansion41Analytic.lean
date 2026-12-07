import Submission.QExpansion41Principal
import Submission.ModularFunction41
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

namespace Submission.Helpers

open Complex PowerSeries UpperHalfPlane
open scoped MatrixGroups ModularForm Real

lemma qExpansion_E4_eq_e4Formal :
    qExpansion 1 ModularForm.E₄ = e4Formal := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩]
  by_cases hn : n = 0
  · simp [hn, e4Formal]
  · simp [hn, e4Formal, show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma qExpansion_E6_eq_e6Formal :
    qExpansion 1 ModularForm.E₆ = e6Formal := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩]
  by_cases hn : n = 0
  · simp [hn, e6Formal]
  · simp [hn, e6Formal, show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

lemma X_mul_deltaUnitFormal :
    X * deltaUnitFormal = (1728 : ℂ)⁻¹ • deltaNumeratorFormal := by
  ext (_ | n)
  · simp [deltaUnitFormal, deltaNumeratorFormal, e4CubeFormal, e4Formal, e6Formal]
  · simp [deltaUnitFormal]
    ring

lemma qExpansion_discriminant_eq_deltaFormal :
    qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      X * deltaUnitFormal := by
  let e4cube : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by norm_num) (ModularForm.E₄.pow 3)
  let e6sq : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by norm_num) (ModularForm.E₆.pow 2)
  have hform : (CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      (1728 : ℂ)⁻¹ • (e4cube - e6sq) := by
    ext z
    change ModularForm.discriminant z =
      (1728 : ℂ)⁻¹ * (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2)
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [hform]
  change qExpansion 1
      ((1728 : ℂ)⁻¹ • ((e4cube - e6sq : ModularForm 𝒮ℒ 12) : ℍ → ℂ)) = _
  rw [UpperHalfPlane.qExpansion_smul
      (ModularFormClass.analyticAt_cuspFunction_zero
        (e4cube - e6sq) one_pos one_mem_strictPeriods_SL)]
  change (1728 : ℂ)⁻¹ •
      qExpansion 1 ((e4cube : ℍ → ℂ) - (e6sq : ℍ → ℂ)) = _
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  dsimp [e4cube, e6sq]
  change (1728 : ℂ)⁻¹ •
      (qExpansion 1 (ModularForm.E₄.pow 3) -
        qExpansion 1 (ModularForm.E₆.pow 2)) = _
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    qExpansion_E4_eq_e4Formal, qExpansion_E6_eq_e6Formal,
    X_mul_deltaUnitFormal]
  rfl

lemma hasSum_expand_41 {p : PowerSeries ℂ} {q a : ℂ}
    (h : HasSum (fun n : ℕ ↦ coeff n p • (q ^ 41) ^ n) a) :
    HasSum (fun n : ℕ ↦
      coeff n (PowerSeries.expand 41 (by norm_num) p) • q ^ n) a := by
  let g : ℕ → ℕ := fun n ↦ 41 * n
  have hg : Function.Injective g := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmn
  apply (hg.hasSum_iff (f := fun n : ℕ ↦
    coeff n (PowerSeries.expand 41 (by norm_num) p) • q ^ n) (a := a) ?_).mp
  · simpa [g, Function.comp_def, PowerSeries.coeff_expand, pow_mul] using h
  · intro n hn
    have hndvd : ¬41 ∣ n := by
      intro hdiv
      obtain ⟨m, rfl⟩ := hdiv
      exact hn ⟨m, by simp [g, mul_comm]⟩
    simp [PowerSeries.coeff_expand, hndvd]

lemma qParam_chudnovskyScale41 (z : ℍ) :
    Function.Periodic.qParam 1 ((chudnovskyScale41 • z : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ 41 := by
  simp [Function.Periodic.qParam, chudnovskyScale41_smul,
    ← Complex.exp_nat_mul]
  ring_nf

lemma one_mem_strictPeriods_chudnovskyGamma0_41 :
    (1 : ℝ) ∈ ChudnovskyGamma0_41.strictPeriods := by
  simp [ChudnovskyGamma0_41, CongruenceSubgroup.strictPeriods_Gamma0]

lemma qExpansion_scale41 {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (g : ModularForm ChudnovskyGamma0_41 k)
    (hg : ∀ z, g z = f (chudnovskyScale41 • z)) :
    qExpansion 1 g =
      PowerSeries.expand 41 (by norm_num) (qExpansion 1 f) := by
  ext n
  symm
  refine ModularFormClass.qExpansion_coeff_unique
    (f := g)
    (c := fun m ↦ coeff m
      (PowerSeries.expand 41 (by norm_num) (qExpansion 1 f)))
    one_pos one_mem_strictPeriods_chudnovskyGamma0_41 ?_ n
  intro z
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)
    (chudnovskyScale41 • z)
  rw [qParam_chudnovskyScale41] at hsum
  simpa [hg z] using hasSum_expand_41 hsum

lemma qExpansion_chudnovskyE4At1 :
    qExpansion 1 chudnovskyE4At1 = e4Formal := by
  change qExpansion 1 ModularForm.E₄ = e4Formal
  exact qExpansion_E4_eq_e4Formal

lemma qExpansion_chudnovskyDeltaAt1 :
    qExpansion 1 chudnovskyDeltaAt1 = X * deltaUnitFormal := by
  change qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12) = _
  exact qExpansion_discriminant_eq_deltaFormal

lemma qExpansion_chudnovskyE4At41 :
    qExpansion 1 chudnovskyE4At41 =
      PowerSeries.expand 41 (by norm_num) e4Formal := by
  rw [← qExpansion_E4_eq_e4Formal]
  exact qExpansion_scale41 ModularForm.E₄ chudnovskyE4At41
    chudnovskyE4At41_apply

lemma qExpansion_chudnovskyDeltaAt41 :
    qExpansion 1 chudnovskyDeltaAt41 =
      PowerSeries.expand 41 (by norm_num) (X * deltaUnitFormal) := by
  rw [← qExpansion_discriminant_eq_deltaFormal]
  exact qExpansion_scale41
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12) chudnovskyDeltaAt41
    chudnovskyDeltaAt41_apply

end Submission.Helpers
