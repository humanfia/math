import Submission.FixedCosetExternalBrauerPrimitiveFactors

namespace Submission

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite
local instance centralIdempotentPrimitiveDecompositionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem exists_primitiveCentralIdempotent_finset_sum_eq
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G)
    (heidem : IsIdempotentElem e)
    (hecentral : ∀ z, e * z = z * e) :
    ∃ factors : Finset (MonoidAlgebra BrauerField G),
      (∀ f ∈ factors, IsPrimitiveCentralIdempotent f ∧ f * e = f) ∧
        ∑ f ∈ factors, f = e := by
  classical
  let rankRightIdeal (f : MonoidAlgebra BrauerField G) : ℕ :=
    Module.finrank BrauerField (centralIdempotentRightIdeal f)
  suffices hdecomposition : ∀ n : ℕ,
      ∀ e : MonoidAlgebra BrauerField G,
        rankRightIdeal e = n → IsIdempotentElem e →
          (∀ z, e * z = z * e) →
          ∃ factors : Finset (MonoidAlgebra BrauerField G),
            (∀ f ∈ factors,
              IsPrimitiveCentralIdempotent f ∧ f * e = f) ∧
              ∑ f ∈ factors, f = e by
    exact hdecomposition (rankRightIdeal e) e rfl heidem hecentral
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro e herank heidem hecentral
      by_cases hzero : e = 0
      · refine ⟨∅, ?_, ?_⟩
        · simp
        · simp [hzero]
      obtain ⟨f, hf, hfe⟩ :=
        exists_primitiveCentralIdempotent_mul_eq_self
          e heidem hecentral hzero
      have hef : e * f = f := by
        exact (hecentral f).trans hfe
      let d := e - f
      have hdidem : IsIdempotentElem d := by
        change (e - f) * (e - f) = e - f
        noncomm_ring [heidem.eq, hf.1.eq, hfe, hef]
      have hdcentral : ∀ z, d * z = z * d := by
        intro z
        dsimp only [d]
        rw [sub_mul, mul_sub, hecentral z, hf.2.1 z]
      have hde : d * e = d := by
        dsimp only [d]
        rw [sub_mul, heidem.eq, hfe]
      have hed : e * d = d := (hecentral d).trans hde
      have hdne : d ≠ e := by
        intro hdeq
        exact hf.2.2.1 (sub_eq_self.mp hdeq)
      have hdlt : rankRightIdeal d < rankRightIdeal e :=
        Submodule.finrank_lt_finrank_of_lt
          (centralIdempotentRightIdeal_lt_of_subidempotent
            hdidem hde hed hdne)
      have hdltN : rankRightIdeal d < n := by
        simpa only [herank] using hdlt
      obtain ⟨factors, hfactors, hsum⟩ :=
        ih (rankRightIdeal d) hdltN d rfl hdidem hdcentral
      have hfnot : f ∉ factors := by
        intro hfmem
        have hfd : f * d = f := (hfactors f hfmem).2
        have hfdzero : f * d = 0 := by
          dsimp only [d]
          rw [mul_sub, hfe, hf.1.eq, sub_self]
        exact hf.2.2.1 (hfd.symm.trans hfdzero)
      refine ⟨insert f factors, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ⟨hf, hfe⟩
        · obtain ⟨hgprimitive, hgd⟩ := hfactors g hg
          refine ⟨hgprimitive, ?_⟩
          calc
            g * e = (g * d) * e := congrArg (· * e) hgd.symm
            _ = g * (d * e) := mul_assoc _ _ _
            _ = g * d := by rw [hde]
            _ = g := hgd
      · rw [Finset.sum_insert hfnot, hsum]
        dsimp only [d]
        abel

theorem exists_largerTraceTerm_primitiveFactor_finset
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q)) :
    ∃ factors : Finset (BrauerImagePrimitiveFactor
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B),
      (∀ y ∈ factors,
        y.1 * factorOrbitLargerCentralizerTraceTerm Q hQ B x q = y.1) ∧
      ∑ y ∈ factors, y.1 =
        factorOrbitLargerCentralizerTraceTerm Q hQ B x q := by
  let term := factorOrbitLargerCentralizerTraceTerm Q hQ B x q
  let image := brauerHomomorphism
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
    (blockIdempotentFixed
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B)
  have htermIdempotent : IsIdempotentElem term :=
    factorOrbitLargerCentralizerTraceTerm_isIdempotent Q hQ B x q
  have htermCentral : ∀ z, term * z = z * term := by
    intro z
    exact (Subalgebra.mem_center_iff.mp
      (factorOrbitLargerCentralizerTraceTerm_mem_center Q hQ B x q) z).symm
  obtain ⟨rawFactors, hrawFactors, hrawSum⟩ :=
    exists_primitiveCentralIdempotent_finset_sum_eq
      term htermIdempotent htermCentral
  have himageTerm : image * term = term :=
    brauerImage_mul_factorOrbitLargerCentralizerTraceTerm Q hQ B x q hS
  have htermImage : term * image = term :=
    (htermCentral image).trans himageTerm
  have himageFactor (f : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))
      (hfprimitive : IsPrimitiveCentralIdempotent f)
      (hfterm : f * term = f) : image * f = f := by
    calc
      image * f = f * image := (hfprimitive.2.1 image).symm
      _ = (f * term) * image := by rw [hfterm]
      _ = f * (term * image) := mul_assoc _ _ _
      _ = f * term := by rw [htermImage]
      _ = f := hfterm
  let packageFactor : {f // f ∈ rawFactors} ↪
      BrauerImagePrimitiveFactor
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B :=
    { toFun := fun f ↦ ⟨f.1, (hrawFactors f.1 f.2).1, by
        rw [himageFactor f.1 (hrawFactors f.1 f.2).1
          (hrawFactors f.1 f.2).2]
        exact (hrawFactors f.1 f.2).1.2.2.1⟩
      inj' := by
        intro f g hfg
        apply Subtype.ext
        exact congrArg
          (fun y : BrauerImagePrimitiveFactor
            (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B ↦ y.1) hfg }
  let factors := rawFactors.attach.map packageFactor
  refine ⟨factors, ?_, ?_⟩
  · intro y hy
    obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp hy
    exact (hrawFactors f.1 f.2).2
  · dsimp only [factors]
    rw [Finset.sum_map]
    change (∑ f ∈ rawFactors.attach, (f.1 : MonoidAlgebra BrauerField
      (Subgroup.centralizer
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q : Set G)))) = term
    exact (Finset.sum_attach rawFactors (fun f ↦ f)).trans hrawSum

end

end Submission
