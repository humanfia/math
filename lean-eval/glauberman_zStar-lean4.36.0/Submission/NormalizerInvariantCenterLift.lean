import Submission.ModularCentralCharacterUniqueness

namespace Submission

noncomputable section

def centralizerToNormalizerMonoidHom
    {G : Type} [Group G] (Q : Subgroup G) :
    Subgroup.centralizer (Q : Set G) →*
      Subgroup.normalizer (Q : Set G) where
  toFun c := ⟨c, Subgroup.centralizer_le_normalizer (Q : Set G) c.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def centralizerToNormalizerGroupAlgebra
    {G : Type} [Group G] (Q : Subgroup G) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) →ₐ[BrauerField]
      MonoidAlgebra BrauerField (Subgroup.normalizer (Q : Set G)) :=
  MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField
    (centralizerToNormalizerMonoidHom Q)

theorem centralizerToNormalizerGroupAlgebra_conjugation
    {G : Type} [Group G] (Q : Subgroup G)
    (n : Subgroup.normalizer (Q : Set G))
    (x : MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G))) :
    centralizerToNormalizerGroupAlgebra Q
        (normalizerCentralizerGroupAlgebraConjugation Q n x) =
      groupAlgebraConjugation n
        (centralizerToNormalizerGroupAlgebra Q x) := by
  induction x using MonoidAlgebra.induction_on with
  | of c =>
      simp only [centralizerToNormalizerGroupAlgebra,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single,
        normalizerCentralizerGroupAlgebraConjugation_single]
      change MonoidAlgebra.single
          (centralizerToNormalizerMonoidHom Q
            (normalizerCentralizerConjugation Q n c)) 1 =
        groupAlgebraConjugation n
          (MonoidAlgebra.single (centralizerToNormalizerMonoidHom Q c) 1)
      rw [groupAlgebraConjugation_apply]
      simp only [MonoidAlgebra.single_mul_single, one_mul]
      congr 1
  | add x y hx hy => simp [map_add, hx, hy]
  | smul r x hx => simp [map_smul, hx]

def IsNormalizerInvariantCenter
    {G : Type} [Group G] (Q : Subgroup G)
    (z : ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G))) : Prop :=
  ∀ n : Subgroup.normalizer (Q : Set G),
    normalizerCentralizerGroupAlgebraConjugation Q n z.1 = z.1

noncomputable def normalizerInvariantCenterLift
    {G : Type} [Group G] (Q : Subgroup G)
    (z : ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)))
    (hz : IsNormalizerInvariantCenter Q z) :
    ModularGroupAlgebraCenter (Subgroup.normalizer (Q : Set G)) :=
  ⟨centralizerToNormalizerGroupAlgebra Q z.1, by
    rw [Subalgebra.mem_center_iff]
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of n =>
        change MonoidAlgebra.single n 1 *
            centralizerToNormalizerGroupAlgebra Q z.1 =
          centralizerToNormalizerGroupAlgebra Q z.1 *
            MonoidAlgebra.single n 1
        have hinvariant := congrArg (centralizerToNormalizerGroupAlgebra Q) (hz n)
        rw [centralizerToNormalizerGroupAlgebra_conjugation] at hinvariant
        have hmul := congrArg
          (fun y : MonoidAlgebra BrauerField
              (Subgroup.normalizer (Q : Set G)) =>
            y * MonoidAlgebra.single n 1) hinvariant
        simpa only [groupAlgebraConjugation_apply, mul_assoc,
          MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
          ← MonoidAlgebra.one_def, mul_one] using hmul
    | add x y hx hy => simpa [add_mul, mul_add] using congrArg₂ (· + ·) hx hy
    | smul r x hx =>
        simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
          congrArg (r • ·) hx⟩

noncomputable def normalizerCentralizerCoefficientRestriction
    {G : Type} [Group G] (Q : Subgroup G)
    (x : MonoidAlgebra BrauerField (Subgroup.normalizer (Q : Set G))) :
    MonoidAlgebra BrauerField (Subgroup.centralizer (Q : Set G)) :=
  MonoidAlgebra.comapDomain (centralizerToNormalizerMonoidHom Q)
    (fun _ _ h ↦ Subtype.ext
      (congrArg (fun n : Subgroup.normalizer (Q : Set G) => (n : G)) h)) x

theorem normalizerCentralizerCoefficientRestriction_lift
    {G : Type} [Group G] (Q : Subgroup G)
    (z : ModularGroupAlgebraCenter (Subgroup.centralizer (Q : Set G)))
    (hz : IsNormalizerInvariantCenter Q z) :
    normalizerCentralizerCoefficientRestriction Q
        (normalizerInvariantCenterLift Q z hz).1 = z.1 := by
  ext c
  change (Finsupp.mapDomain (centralizerToNormalizerMonoidHom Q)
    z.1.coeff) (centralizerToNormalizerMonoidHom Q c) = z.1.coeff c
  apply Finsupp.mapDomain_apply_of_injective
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun n : Subgroup.normalizer (Q : Set G) => (n : G)) hxy

end

end Submission
