import Submission.TwoGroupOrbitSum

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def subgroupGroupAlgebraEmbedding
    {G : Type*} [Group G] (H : Subgroup G) :
    MonoidAlgebra BrauerField H →ₐ[BrauerField]
      MonoidAlgebra BrauerField G :=
  MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField H.subtype

@[simp]
theorem subgroupGroupAlgebraEmbedding_single
    {G : Type*} [Group G] (H : Subgroup G)
    (h : H) (r : BrauerField) :
    subgroupGroupAlgebraEmbedding H (MonoidAlgebra.single h r) =
      MonoidAlgebra.single (h : G) r := by
  exact MonoidAlgebra.mapDomain_single

noncomputable def subgroupConjugationTraceTerm
    {G : Type*} [Group G] (H : Subgroup G)
    (z : Subalgebra.center BrauerField (MonoidAlgebra BrauerField H)) :
    G ⧸ H → MonoidAlgebra BrauerField G :=
  fun q ↦ Quotient.liftOn' q
    (fun g ↦ MonoidAlgebra.single g 1 *
      subgroupGroupAlgebraEmbedding H z.1 *
        MonoidAlgebra.single g⁻¹ 1)
    (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      let h : H := ⟨a⁻¹ * b, hab⟩
      have hb : b = a * (h : G) := by
        dsimp only [h]
        group
      have hbInv : b⁻¹ = (h : G)⁻¹ * a⁻¹ := by
        rw [hb, mul_inv_rev]
      have hhComm :
          MonoidAlgebra.single (h : G) 1 *
              subgroupGroupAlgebraEmbedding H z.1 =
            subgroupGroupAlgebraEmbedding H z.1 *
              MonoidAlgebra.single (h : G) 1 := by
        have hcenter := Subalgebra.mem_center_iff.mp z.2
          (MonoidAlgebra.single h 1)
        have hmapped := congrArg (subgroupGroupAlgebraEmbedding H) hcenter
        simpa only [map_mul, subgroupGroupAlgebraEmbedding_single] using hmapped
      calc
        MonoidAlgebra.single a 1 * subgroupGroupAlgebraEmbedding H z.1 *
              MonoidAlgebra.single a⁻¹ 1 =
            MonoidAlgebra.single a 1 *
              (subgroupGroupAlgebraEmbedding H z.1 *
                (MonoidAlgebra.single (h : G) 1 *
                  MonoidAlgebra.single (h : G)⁻¹ 1)) *
              MonoidAlgebra.single a⁻¹ 1 := by
                rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel,
                  ← MonoidAlgebra.one_def, mul_one]
        _ = MonoidAlgebra.single a 1 *
              (MonoidAlgebra.single (h : G) 1 *
                subgroupGroupAlgebraEmbedding H z.1 *
                  MonoidAlgebra.single (h : G)⁻¹ 1) *
              MonoidAlgebra.single a⁻¹ 1 := by
                rw [hhComm]
                simp only [mul_assoc]
        _ = MonoidAlgebra.single b 1 * subgroupGroupAlgebraEmbedding H z.1 *
              MonoidAlgebra.single b⁻¹ 1 := by
                rw [hbInv, hb]
                rw [show MonoidAlgebra.single (a * (h : G))
                      (1 : BrauerField) =
                    MonoidAlgebra.single a 1 *
                      MonoidAlgebra.single (h : G) 1 by
                    rw [MonoidAlgebra.single_mul_single, one_mul]]
                rw [show MonoidAlgebra.single ((h : G)⁻¹ * a⁻¹)
                      (1 : BrauerField) =
                    MonoidAlgebra.single (h : G)⁻¹ 1 *
                      MonoidAlgebra.single a⁻¹ 1 by
                    rw [MonoidAlgebra.single_mul_single, one_mul]]
                noncomm_ring)

@[simp]
theorem subgroupConjugationTraceTerm_mk
    {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (z : Subalgebra.center BrauerField (MonoidAlgebra BrauerField H)) :
    subgroupConjugationTraceTerm H z (g : G ⧸ H) =
      MonoidAlgebra.single g 1 * subgroupGroupAlgebraEmbedding H z.1 *
        MonoidAlgebra.single g⁻¹ 1 :=
  rfl

theorem subgroupConjugationTraceTerm_smul
    {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (z : Subalgebra.center BrauerField (MonoidAlgebra BrauerField H))
    (q : G ⧸ H) :
    subgroupConjugationTraceTerm H z (g • q) =
      MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q *
        MonoidAlgebra.single g⁻¹ 1 := by
  refine QuotientGroup.induction_on q ?_
  intro x
  simp only [subgroupConjugationTraceTerm_mk]
  change
    MonoidAlgebra.single (g * x) 1 * subgroupGroupAlgebraEmbedding H z.1 *
        MonoidAlgebra.single (g * x)⁻¹ 1 =
      MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single x 1 * subgroupGroupAlgebraEmbedding H z.1 *
            MonoidAlgebra.single x⁻¹ 1) *
        MonoidAlgebra.single g⁻¹ 1
  rw [mul_inv_rev]
  rw [show MonoidAlgebra.single (g * x) (1 : BrauerField) =
      MonoidAlgebra.single g 1 * MonoidAlgebra.single x 1 by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  rw [show MonoidAlgebra.single (x⁻¹ * g⁻¹) (1 : BrauerField) =
      MonoidAlgebra.single x⁻¹ 1 * MonoidAlgebra.single g⁻¹ 1 by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  noncomm_ring

noncomputable def subgroupConjugationTrace
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (z : Subalgebra.center BrauerField (MonoidAlgebra BrauerField H)) :
    MonoidAlgebra BrauerField G :=
  ∑ q : G ⧸ H, subgroupConjugationTraceTerm H z q

theorem subgroupConjugationTrace_mem_center
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (z : Subalgebra.center BrauerField (MonoidAlgebra BrauerField H)) :
    subgroupConjugationTrace H z ∈
      Subalgebra.center BrauerField (MonoidAlgebra BrauerField G) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
      simp only [subgroupConjugationTrace, Finset.mul_sum, Finset.sum_mul]
      have hterm (q : G ⧸ H) :
          MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q =
            subgroupConjugationTraceTerm H z (g • q) *
              MonoidAlgebra.single g 1 := by
        have hsmul := subgroupConjugationTraceTerm_smul H g z q
        calc
          MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q =
              (MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q *
                MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single g 1 := by
                  symm
                  calc
                    (MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q *
                          MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single g 1 =
                        MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q *
                          (MonoidAlgebra.single g⁻¹ 1 * MonoidAlgebra.single g 1) := by
                            noncomm_ring
                    _ = MonoidAlgebra.single g 1 *
                          subgroupConjugationTraceTerm H z q := by
                            rw [MonoidAlgebra.single_mul_single, one_mul,
                              inv_mul_cancel, ← MonoidAlgebra.one_def, mul_one]
          _ = subgroupConjugationTraceTerm H z (g • q) *
                MonoidAlgebra.single g 1 := by rw [← hsmul]
      calc
        (∑ q, MonoidAlgebra.single g 1 * subgroupConjugationTraceTerm H z q) =
            ∑ q, subgroupConjugationTraceTerm H z (g • q) *
              MonoidAlgebra.single g 1 := by
                apply Finset.sum_congr rfl
                intro q _
                exact hterm q
        _ = ∑ q, subgroupConjugationTraceTerm H z q *
              MonoidAlgebra.single g 1 :=
            Equiv.sum_comp (MulAction.toPerm g)
              (fun q ↦ subgroupConjugationTraceTerm H z q *
                MonoidAlgebra.single g 1)
  | add x y hx hy => simpa [add_mul, mul_add] using congrArg₂ (· + ·) hx hy
  | smul r x hx =>
      simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using
        congrArg (r • ·) hx

noncomputable def subgroupConjugationTraceCenter
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (z : Subalgebra.center BrauerField (MonoidAlgebra BrauerField H)) :
    Subalgebra.center BrauerField (MonoidAlgebra BrauerField G) :=
  ⟨subgroupConjugationTrace H z, subgroupConjugationTrace_mem_center H z⟩

end

end Submission
