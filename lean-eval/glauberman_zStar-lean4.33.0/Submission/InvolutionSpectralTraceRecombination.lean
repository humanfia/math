import Submission.InvolutionConcreteSpectralTrace
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

open scoped BigOperators

set_option synthInstance.maxHeartbeats 200000

theorem trace_restrict_eq_of_submodule_eq
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (p q : Submodule K V)
    (hp : Set.MapsTo A p p) (hq : Set.MapsTo A q q) (h : p = q) :
    LinearMap.trace K p (A.restrict hp) =
      LinearMap.trace K q (A.restrict hq) := by
  subst q
  rfl

set_option maxHeartbeats 1000000 in
theorem trace_mul_eq_zero_of_cyclicEigenProjection_traces_zero
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (A B : Module.End K V) (n : ℕ)
    (hcomm : Commute B A) (hBn : B ^ n = 1) (hn : (n : K) ≠ 0)
    (hsplit : ⨆ μ, B.maxGenEigenspace μ = ⊤)
    (htrace : ∀ μ (_hμ : μ ^ n = 1),
      LinearMap.trace K (LinearMap.range (cyclicEigenProjection B μ n))
        (endomorphismOnRangeOfCommute A (cyclicEigenProjection B μ n)
          (cyclicEigenProjection_commutes A B μ n hcomm.symm.eq)) = 0) :
    LinearMap.trace K V (A * B) = 0 := by
  have hBsemisimple : B.IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : K) hn one_ne_zero).squarefree
    simp only [map_sub, map_pow, Polynomial.aeval_X,
      map_one, hBn, sub_self]
  have hBfinitelySemisimple : B.IsFinitelySemisimple :=
    Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hBsemisimple
  apply LinearMap.trace_comp_eq_zero_of_commute_of_trace_restrict_eq_zero
    hcomm hsplit
  intro μ
  let hmaxMaps := B.mapsTo_maxGenEigenspace_of_comm hcomm μ
  let heigenMaps : Set.MapsTo A (B.eigenspace μ) (B.eigenspace μ) := by
    intro x hx
    change x ∈ B.eigenspace μ at hx
    change A x ∈ B.eigenspace μ
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc
      B (A x) = A (B x) := LinearMap.congr_fun hcomm.eq x
      _ = A (μ • x) := congrArg A hx
      _ = μ • A x := A.map_smul μ x
  rw [trace_restrict_eq_of_submodule_eq A
    (B.maxGenEigenspace μ) (B.eigenspace μ) hmaxMaps heigenMaps
    (hBfinitelySemisimple.maxGenEigenspace_eq_eigenspace μ)]
  by_cases hμeigen : B.HasEigenvalue μ
  · obtain ⟨v, hv⟩ := hμeigen.exists_hasEigenvector
    have hvpow := hv.pow_apply n
    rw [hBn, Module.End.one_apply] at hvpow
    have hscalar : (μ ^ n - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← hvpow, sub_self]
    have hμ : μ ^ n = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hscalar).resolve_right hv.2)
    have hμ0 : μ ≠ 0 := by
      intro hzero
      subst μ
      have hnNat : n ≠ 0 := by
        intro hn0
        subst n
        exact hn (Nat.cast_zero)
      rw [zero_pow hnNat] at hμ
      exact zero_ne_one hμ
    let P := cyclicEigenProjection B μ n
    let hPcomm := cyclicEigenProjection_commutes A B μ n hcomm.symm.eq
    let hPmaps : Set.MapsTo A (LinearMap.range P) (LinearMap.range P) := by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      exact ⟨A y, (LinearMap.congr_fun hPcomm y).symm⟩
    rw [trace_restrict_eq_of_submodule_eq A (B.eigenspace μ)
      (LinearMap.range P) heigenMaps hPmaps
      (cyclicEigenProjection_range_eq_eigenspace B μ n hn hBn hμ hμ0).symm]
    change LinearMap.trace K (LinearMap.range P)
      (endomorphismOnRangeOfCommute A P hPcomm) = 0
    exact htrace μ hμ
  · have hE : B.eigenspace μ = ⊥ := by
      exact not_ne_iff.mp (Module.End.hasEigenvalue_iff.not.mp hμeigen)
    let botV : Submodule K V := ⊥
    let hbotMaps : Set.MapsTo A (botV : Set V) (botV : Set V) := by
      intro x hx
      change x = 0 at hx
      subst x
      simp only [map_zero, SetLike.mem_coe, Submodule.zero_mem]
    have hbotMapZero : A.restrict hbotMaps = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change A x.1 = 0
      rw [show x.1 = 0 from x.property, map_zero]
    rw [trace_restrict_eq_of_submodule_eq A (B.eigenspace μ) botV
      heigenMaps hbotMaps hE, hbotMapZero, map_zero]

set_option maxHeartbeats 1000000 in
theorem trace_mul_eq_zero_of_cyclicEigenProjection_traces_zero_of_isAlgClosed
    {K V : Type} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A B : Module.End K V) (n : ℕ)
    (hcomm : Commute B A) (hBn : B ^ n = 1) (hn : (n : K) ≠ 0)
    (htrace : ∀ μ (_hμ : μ ^ n = 1),
      LinearMap.trace K (LinearMap.range (cyclicEigenProjection B μ n))
        (endomorphismOnRangeOfCommute A (cyclicEigenProjection B μ n)
          (cyclicEigenProjection_commutes A B μ n hcomm.symm.eq)) = 0) :
    LinearMap.trace K V (A * B) = 0 := by
  exact trace_mul_eq_zero_of_cyclicEigenProjection_traces_zero A B n
    hcomm hBn hn (Module.End.iSup_maxGenEigenspace_eq_top B) htrace

end

end Submission
