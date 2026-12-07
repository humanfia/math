import Submission.InvolutionBrauerBlockComplement

namespace Submission

open scoped BigOperators
noncomputable section

attribute [local instance] Fintype.ofFinite
local instance isolatedInvolutionCenterTransferDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α
local instance isolatedInvolutionCenterTransferDecidable
    (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def brauerCentralizerEmbedding
    {G : Type*} [Group G] (t : G) :
    MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)) →ₐ[BrauerField]
      MonoidAlgebra BrauerField G :=
  MonoidAlgebra.mapDomainAlgHom BrauerField BrauerField
    (Subgroup.centralizer ({t} : Set G)).subtype

@[simp]
theorem brauerCentralizerEmbedding_single
    {G : Type*} [Group G] (t : G)
    (c : Subgroup.centralizer ({t} : Set G)) (r : BrauerField) :
    brauerCentralizerEmbedding t (MonoidAlgebra.single c r) =
      MonoidAlgebra.single (c : G) r := by
  exact MonoidAlgebra.mapDomain_single

noncomputable def brauerConjugationTraceTerm
    {G : Type*} [Group G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    G ⧸ Subgroup.centralizer ({t} : Set G) → MonoidAlgebra BrauerField G :=
  fun q ↦ Quotient.liftOn' q
    (fun g ↦ MonoidAlgebra.single g 1 * brauerCentralizerEmbedding t z.1 *
      MonoidAlgebra.single g⁻¹ 1)
    (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      let c : Subgroup.centralizer ({t} : Set G) := ⟨a⁻¹ * b, hab⟩
      have hb : b = a * (c : G) := by
        dsimp only [c]
        group
      have hbInv : b⁻¹ = (c : G)⁻¹ * a⁻¹ := by
        rw [hb, mul_inv_rev]
      have hcComm :
          MonoidAlgebra.single (c : G) 1 * brauerCentralizerEmbedding t z.1 =
            brauerCentralizerEmbedding t z.1 * MonoidAlgebra.single (c : G) 1 := by
        have h := Subalgebra.mem_center_iff.mp z.2 (MonoidAlgebra.single c 1)
        have hm := congrArg (brauerCentralizerEmbedding t) h
        simpa only [map_mul, brauerCentralizerEmbedding_single] using hm
      calc
        MonoidAlgebra.single a 1 * brauerCentralizerEmbedding t z.1 *
              MonoidAlgebra.single a⁻¹ 1 =
            MonoidAlgebra.single a 1 *
              (brauerCentralizerEmbedding t z.1 *
                (MonoidAlgebra.single (c : G) 1 *
                  MonoidAlgebra.single (c : G)⁻¹ 1)) *
              MonoidAlgebra.single a⁻¹ 1 := by
                rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel,
                  ← MonoidAlgebra.one_def, mul_one]
        _ = MonoidAlgebra.single a 1 *
              (MonoidAlgebra.single (c : G) 1 *
                brauerCentralizerEmbedding t z.1 *
                MonoidAlgebra.single (c : G)⁻¹ 1) *
              MonoidAlgebra.single a⁻¹ 1 := by
                rw [hcComm]
                simp only [mul_assoc]
        _ = MonoidAlgebra.single b 1 * brauerCentralizerEmbedding t z.1 *
              MonoidAlgebra.single b⁻¹ 1 := by
                rw [hbInv, hb]
                rw [show MonoidAlgebra.single (a * (c : G)) (1 : BrauerField) =
                    MonoidAlgebra.single a (1 : BrauerField) *
                      MonoidAlgebra.single (c : G) (1 : BrauerField) by
                    rw [MonoidAlgebra.single_mul_single, one_mul]]
                rw [show MonoidAlgebra.single ((c : G)⁻¹ * a⁻¹) (1 : BrauerField) =
                    MonoidAlgebra.single (c : G)⁻¹ (1 : BrauerField) *
                      MonoidAlgebra.single a⁻¹ (1 : BrauerField) by
                    rw [MonoidAlgebra.single_mul_single, one_mul]]
                noncomm_ring)

@[simp]
theorem brauerConjugationTraceTerm_mk
    {G : Type*} [Group G] (t g : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    brauerConjugationTraceTerm t z
        (g : G ⧸ Subgroup.centralizer ({t} : Set G)) =
      MonoidAlgebra.single g 1 * brauerCentralizerEmbedding t z.1 *
        MonoidAlgebra.single g⁻¹ 1 :=
  rfl

theorem brauerConjugationTraceTerm_smul
    {G : Type*} [Group G] (t g : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G))))
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    brauerConjugationTraceTerm t z (g • q) =
      MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q *
        MonoidAlgebra.single g⁻¹ 1 := by
  refine QuotientGroup.induction_on q ?_
  intro h
  simp only [brauerConjugationTraceTerm_mk]
  change
    MonoidAlgebra.single (g * h) 1 * brauerCentralizerEmbedding t z.1 *
        MonoidAlgebra.single (g * h)⁻¹ 1 =
      MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single h 1 * brauerCentralizerEmbedding t z.1 *
            MonoidAlgebra.single h⁻¹ 1) *
        MonoidAlgebra.single g⁻¹ 1
  rw [mul_inv_rev]
  rw [show MonoidAlgebra.single (g * h) (1 : BrauerField) =
      MonoidAlgebra.single g (1 : BrauerField) *
        MonoidAlgebra.single h (1 : BrauerField) by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  rw [show MonoidAlgebra.single (h⁻¹ * g⁻¹) (1 : BrauerField) =
      MonoidAlgebra.single h⁻¹ (1 : BrauerField) *
        MonoidAlgebra.single g⁻¹ (1 : BrauerField) by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  noncomm_ring

noncomputable def brauerConjugationTrace
    {G : Type*} [Group G] [Finite G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    MonoidAlgebra BrauerField G :=
  ∑ q : G ⧸ Subgroup.centralizer ({t} : Set G),
    brauerConjugationTraceTerm t z q

theorem brauerConjugationTrace_mem_center
    {G : Type*} [Group G] [Finite G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    brauerConjugationTrace t z ∈
      Subalgebra.center BrauerField (MonoidAlgebra BrauerField G) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
      simp only [brauerConjugationTrace, Finset.mul_sum, Finset.sum_mul]
      have hterm (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
          MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q =
            brauerConjugationTraceTerm t z (g • q) * MonoidAlgebra.single g 1 := by
        have h := brauerConjugationTraceTerm_smul t g z q
        calc
          MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q =
              (MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q *
                MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single g 1 := by
                  symm
                  calc
                    (MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q *
                          MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single g 1 =
                        MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q *
                          (MonoidAlgebra.single g⁻¹ 1 * MonoidAlgebra.single g 1) := by
                            noncomm_ring
                    _ = MonoidAlgebra.single g 1 *
                          brauerConjugationTraceTerm t z q := by
                            rw [MonoidAlgebra.single_mul_single, one_mul,
                              inv_mul_cancel, ← MonoidAlgebra.one_def, mul_one]
          _ = brauerConjugationTraceTerm t z (g • q) *
                MonoidAlgebra.single g 1 := by rw [← h]
      calc
        (∑ q, MonoidAlgebra.single g 1 * brauerConjugationTraceTerm t z q) =
            ∑ q, brauerConjugationTraceTerm t z (g • q) *
              MonoidAlgebra.single g 1 := by
                apply Finset.sum_congr rfl
                intro q _
                exact hterm q
        _ = ∑ q, brauerConjugationTraceTerm t z q *
              MonoidAlgebra.single g 1 :=
            Equiv.sum_comp (MulAction.toPerm g)
              (fun q ↦ brauerConjugationTraceTerm t z q *
                MonoidAlgebra.single g 1)
  | add x y hx hy => simpa [add_mul, mul_add] using congrArg₂ (· + ·) hx hy
  | smul r x hx =>
      simpa [Algebra.smul_mul_assoc, Algebra.mul_smul_comm] using congrArg (r • ·) hx

noncomputable def brauerConjugationTraceCenter
    {G : Type*} [Group G] [Finite G] (t : G)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    Subalgebra.center BrauerField (MonoidAlgebra BrauerField G) :=
  ⟨brauerConjugationTrace t z, brauerConjugationTrace_mem_center t z⟩

theorem isolated_involution_fixed_centralizerCoset_iff
    {G : Type*} [Group G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (q : G ⧸ Subgroup.centralizer ({t} : Set G)) :
    t • q = q ↔
      q = ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G)) := by
  let C := Subgroup.centralizer ({t} : Set G)
  constructor
  · intro hq
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro g hfix
    change ((t * g : G) : G ⧸ C) = (g : G ⧸ C) at hfix
    have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
    have hconjC : g⁻¹ * t * g ∈ C := by
      have hmem := QuotientGroup.eq.mp hfix
      simpa only [mul_inv_rev, inv_inv, mul_assoc, htInv] using hmem
    have hconj : g⁻¹ * t * g = t := by
      have h := hisolated g⁻¹ (by
        simpa only [inv_inv] using
          (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hconjC)
      simpa only [inv_inv] using h
    have hgC : g ∈ C := by
      rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      calc
        g * t = g * (g⁻¹ * t * g) := by rw [hconj]
        _ = t * g := by group
    exact QuotientGroup.eq.mpr (by
      simpa only [mul_one] using C.inv_mem hgC)
  · rintro rfl
    rw [MulAction.Quotient.smul_mk]
    change ((t * 1 : G) : G ⧸ C) = ((1 : G) : G ⧸ C)
    simp only [mul_one]
    exact QuotientGroup.eq.mpr (by
      have htC : t ∈ C := by
        rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]
      simpa only [mul_one] using C.inv_mem htC)

theorem involutionCentralizerRestriction_brauerConjugationTrace
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (z : Subalgebra.center BrauerField
      (MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)))) :
    involutionCentralizerRestriction t (brauerConjugationTrace t z) = z.1 := by
  ext c
  rw [involutionCentralizerRestriction_coeff]
  rw [brauerConjugationTrace]
  change (∑ q : G ⧸ Subgroup.centralizer ({t} : Set G),
      brauerConjugationTraceTerm t z q).coeff (c : G) = z.1.coeff c
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  let σ : (G ⧸ Subgroup.centralizer ({t} : Set G)) →
      (G ⧸ Subgroup.centralizer ({t} : Set G)) := fun q ↦ t • q
  let v : (G ⧸ Subgroup.centralizer ({t} : Set G)) → BrauerField :=
    fun q ↦ (brauerConjugationTraceTerm t z q).coeff (c : G)
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have hσ : Function.Involutive σ := by
    intro q
    dsimp only [σ]
    rw [← mul_smul, htSq, one_smul]
  have hv (q : G ⧸ Subgroup.centralizer ({t} : Set G)) : v (σ q) = v q := by
    dsimp only [v, σ]
    rw [brauerConjugationTraceTerm_smul]
    rw [MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_single_mul_apply]
    simp only [one_mul, mul_one, inv_inv]
    congr 1
    have hc : (c : G) * t = t * (c : G) :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp c.property
    rw [htInv]
    calc
      t * ((c : G) * t) = t * (t * (c : G)) := by rw [hc]
      _ = (t * t) * (c : G) := by rw [mul_assoc]
      _ = (c : G) := by rw [htSq, one_mul]
  obtain ⟨w, hsum⟩ :=
    @sum_eq_fixed_add_one_add_of_involution
      (G ⧸ Subgroup.centralizer ({t} : Set G)) BrauerField BrauerField
      (QuotientGroup.fintype (Subgroup.centralizer ({t} : Set G))) _ _ _
      σ hσ
      (LinearMap.id : BrauerField →ₗ[BrauerField] BrauerField) v (by
        intro q
        simpa using hv q)
  have hcancel : w + w = 0 := CharTwo.add_self_eq_zero w
  have hsum' :
      (∑ q : G ⧸ Subgroup.centralizer ({t} : Set G), v q) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ σ q = q), v q + w + w := by
    rw [LinearMap.id_apply] at hsum
    convert hsum using 1
    apply congrArg (fun s : BrauerField ↦ s + w + w)
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · intro q _
      rfl
  calc
    (∑ q : G ⧸ Subgroup.centralizer ({t} : Set G), v q) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ σ q = q), v q + w + w := hsum'
    _ = ∑ q ∈ Finset.univ.filter (fun q ↦ σ q = q), v q := by
          rw [add_assoc, hcancel, add_zero]
    _ = v ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G)) := by
      have hfilter :
          Finset.univ.filter (fun q : G ⧸ Subgroup.centralizer ({t} : Set G) ↦
            σ q = q) =
            {((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G))} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        change t • q = q ↔
          q = ((1 : G) : G ⧸ Subgroup.centralizer ({t} : Set G))
        exact isolated_involution_fixed_centralizerCoset_iff t ht hisolated q
      rw [hfilter]
      simp
    _ = z.1.coeff c := by
      dsimp only [v]
      rw [brauerConjugationTraceTerm_mk]
      simp only [inv_one]
      rw [← MonoidAlgebra.one_def, one_mul, mul_one]
      simp [brauerCentralizerEmbedding]

end

end Submission
