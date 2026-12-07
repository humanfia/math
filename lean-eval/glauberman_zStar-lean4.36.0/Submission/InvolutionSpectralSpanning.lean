import Submission.InvolutionRepresentationFieldRoots

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem _root_.Module.End.exists_hasEigenvalue_of_pow_eq_one_of_splits
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]
    (B : Module.End K V) (n : ℕ) (hn : n ≠ 0) (hBn : B ^ n = 1)
    (hsplit : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial K).Splits) :
    ∃ μ : K, B.HasEigenvalue μ := by
  let p : Polynomial K := Polynomial.X ^ n - Polynomial.C 1
  have hpMonic : p.Monic := Polynomial.monic_X_pow_sub_C 1 hn
  have hpB : Polynomial.aeval B p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_one, hBn,
      sub_self]
  have hnonunit :
      ¬IsUnit (Polynomial.aeval B
        ((p.roots.map fun μ : K ↦ Polynomial.X - Polynomial.C μ).prod)) := by
    rw [← hsplit.eq_prod_roots_of_monic hpMonic, hpB]
    exact not_isUnit_zero
  obtain ⟨μ, hμ, _⟩ := spectrum.exists_mem_of_not_isUnit_aeval_prod hnonunit
  exact ⟨μ, Module.End.HasEigenvalue.of_mem_spectrum hμ⟩

set_option maxHeartbeats 1000000 in
theorem _root_.Module.End.iSup_maxGenEigenspace_eq_top_of_pow_eq_one_of_splits
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (B : Module.End K V) (n : ℕ) (hn : n ≠ 0) (hBn : B ^ n = 1)
    (hsplit : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial K).Splits) :
    ⨆ μ, B.maxGenEigenspace μ = ⊤ := by
  suffices ∀ d, Module.finrank K V = d →
      ⨆ μ, B.maxGenEigenspace μ = ⊤ by
    exact this _ rfl
  intro d hd
  induction d using Nat.strong_induction_on generalizing V with
  | ind d ih =>
      rcases d with _ | d
      · rw [← top_le_iff]
        simp only [Submodule.finrank_eq_zero.1
          (Eq.trans (finrank_top K V) hd), bot_le]
      · haveI : Nontrivial V := Module.finrank_pos_iff.1 (by
          rw [hd]
          exact Nat.zero_lt_succ d)
        obtain ⟨μ, hμ⟩ :=
          B.exists_hasEigenvalue_of_pow_eq_one_of_splits n hn hBn hsplit
        let eigenspace := B.genEigenspace μ (Module.finrank K V)
        let eigenrange := B.genEigenrange μ (Module.finrank K V)
        have hBRange : ∀ x : V, x ∈ eigenrange → B x ∈ eigenrange :=
          fun _ hx ↦ Module.End.map_genEigenrange_le
            (Submodule.mem_map_of_mem hx)
        let restricted : Module.End K eigenrange := B.restrict hBRange
        have hRestrictedPow : restricted ^ n = 1 := by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          simp only [restricted, Module.End.pow_restrict n,
            LinearMap.restrict_apply, hBn, Module.End.one_apply]
        have hEigenspacePos : 0 < Module.finrank K eigenspace := by
          dsimp +instances only [eigenspace]
          rw [hd]
          exact Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hμ
            (Nat.zero_lt_succ d)
        have hFinrankAdd :
            Module.finrank K eigenrange + Module.finrank K eigenspace =
              Module.finrank K V := by
          dsimp +instances only [eigenrange, eigenspace]
          rw [Module.End.genEigenspace_nat,
            Module.End.genEigenrange_nat]
          exact LinearMap.finrank_range_add_finrank_ker
            ((B - μ • (1 : Module.End K V)) ^ Module.finrank K V)
        have hRangeLt : Module.finrank K eigenrange < d.succ := by
          omega
        have hRestrictedSpans :
            ⨆ μ, restricted.maxGenEigenspace μ = ⊤ :=
          ih (Module.finrank K eigenrange) hRangeLt restricted
            hRestrictedPow rfl
        have hRestrictedSpansInRange :
            ⨆ μ, (restricted.maxGenEigenspace μ).map eigenrange.subtype =
              eigenrange := by
          simp only [(Submodule.map_iSup _ _).symm, hRestrictedSpans,
            Submodule.map_subtype_top]
        have hRestrictedLe : ∀ μ,
            (restricted.maxGenEigenspace μ).map eigenrange.subtype ≤
              B.maxGenEigenspace μ := by
          intro ν
          change (Module.End.genEigenspace (B.restrict hBRange) ν ⊤).map
              eigenrange.subtype ≤ Module.End.genEigenspace B ν ⊤
          rw [Module.End.genEigenspace_restrict B eigenrange ⊤ ν hBRange]
          exact Submodule.map_comap_le eigenrange.subtype
            (Module.End.genEigenspace B ν ⊤)
        have hRange : eigenrange ≤ ⨆ μ, B.maxGenEigenspace μ := by
          rw [← hRestrictedSpansInRange]
          exact iSup_mono hRestrictedLe
        have hEigenspace : eigenspace ≤ ⨆ μ, B.maxGenEigenspace μ :=
          ((B.genEigenspace μ).mono le_top).trans
            (le_iSup B.maxGenEigenspace μ)
        have hDisjoint : Disjoint eigenrange eigenspace :=
          Module.End.generalized_eigenvec_disjoint_range_ker B μ
        change ⨆ μ, B.maxGenEigenspace μ = ⊤
        rw [← top_le_iff, ← Submodule.eq_top_of_disjoint eigenrange eigenspace
          hFinrankAdd.ge hDisjoint]
        exact sup_le hRange hEigenspace

theorem ordinaryRepresentationField_iSup_maxGenEigenspace_eq_top
    {G V : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G)
    [AddCommGroup V] [Module (OrdinaryRepresentationField χ) V]
    [FiniteDimensional (OrdinaryRepresentationField χ) V]
    (B : Module.End (OrdinaryRepresentationField χ) V)
    (n : ℕ) (hn : Odd n) (hBn : B ^ n = 1) :
    ⨆ μ, B.maxGenEigenspace μ = ⊤ := by
  exact B.iSup_maxGenEigenspace_eq_top_of_pow_eq_one_of_splits n
    hn.pos.ne' hBn (ordinaryRepresentationField_X_pow_sub_one_splits χ n hn)

end

end Submission
