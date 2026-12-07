import Submission.Projective
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RepresentationTheory.Character

set_option backward.isDefEq.respectTransparency false

namespace Submission.CharacterTheory

open scoped Pointwise

theorem involution_conjugate_of_unique_sylow
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (_ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (u : G) (hu : orderOf u = 2) :
    ∃ g : G, g * u * g⁻¹ = t := by
  classical
  have hzu : IsPGroup 2 (Subgroup.zpowers u) := by
    apply IsPGroup.of_card
    exact (Nat.card_zpowers u).trans (hu.trans (pow_one 2).symm)
  obtain ⟨S, hS⟩ := hzu.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S P
  refine ⟨g, ?_⟩
  have hguP : g * u * g⁻¹ ∈ (P : Subgroup G) := by
    rw [← hg]
    change (MulAut.conj g) u ∈ (MulAut.conj g) • (S : Subgroup G)
    exact Subgroup.smul_mem_pointwise_smul u (MulAut.conj g) S
      (hS (Subgroup.mem_zpowers u))
  have hgu : orderOf (g * u * g⁻¹) = 2 := by
    calc
      orderOf (g * u * g⁻¹) = orderOf ((MulAut.conj g) u) := by rfl
      _ = orderOf u := (MulAut.conj g).orderOf_eq u
      _ = 2 := hu
  exact congrArg Subtype.val (hunique ⟨g * u * g⁻¹, hguP⟩ (by
    rw [← Subgroup.orderOf_coe]
    exact hgu))

theorem fixedPoints_even_order_centralizer_cosets_eq_singleton
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : G) (hx : Even (orderOf x)) :
    ∃ q : G ⧸ Subgroup.centralizer {t},
      Function.fixedPoints (MulAction.toPerm x) = {q} := by
  classical
  let z := x ^ (orderOf x / 2)
  have hz : orderOf z = 2 :=
    orderOf_pow_orderOf_div (orderOf_pos x).ne'
      (even_iff_two_dvd.mp hx)
  obtain ⟨g, hg⟩ := involution_conjugate_of_unique_sylow
    P t htP ht hunique z hz
  let q : G ⧸ Subgroup.centralizer {t} :=
    g⁻¹ • ((1 : G) : G ⧸ Subgroup.centralizer {t})
  have hz_fixed : Function.fixedPoints (MulAction.toPerm z) = {q} := by
    ext r
    rw [Set.mem_singleton_iff]
    constructor
    · intro hr
      change z • r = r at hr
      have hgr : g • r ∈ Function.fixedPoints (MulAction.toPerm t) := by
        change t • (g • r) = g • r
        have htg : t * g = g * z := by
          calc
            t * g = (g * z * g⁻¹) * g := by rw [hg]
            _ = g * z := by group
        calc
          t • (g • r) = (t * g) • r := (mul_smul t g r).symm
          _ = (g * z) • r := by rw [htg]
          _ = g • (z • r) := mul_smul g z r
          _ = g • r := by rw [hr]
      have hgr_base : g • r =
          ((1 : G) : G ⧸ Subgroup.centralizer {t}) := by
        exact (Helpers.unique_involution_sylow_fixed_coset_iff
          P t htP ht hunique (g • r)).mp hgr
      calc
        r = g⁻¹ • (g • r) := (inv_smul_smul g r).symm
        _ = q := by rw [hgr_base]
    · intro hr
      subst r
      change z • (g⁻¹ • ((1 : G) : G ⧸ Subgroup.centralizer {t})) =
        g⁻¹ • ((1 : G) : G ⧸ Subgroup.centralizer {t})
      rw [← mul_smul]
      have hzg : z * g⁻¹ = g⁻¹ * t := by
        calc
          z * g⁻¹ = g⁻¹ * (g * z * g⁻¹) := by group
          _ = g⁻¹ * t := by rw [hg]
      rw [hzg, mul_smul]
      congr 1
      exact (Helpers.unique_involution_sylow_smul_base
        P t htP ht hunique ⟨t, htP⟩)
  refine ⟨q, ?_⟩
  ext r
  change x • r = r ↔ r = q
  constructor
  · intro hr
    have hzr : z • r = r := by
      change (x ^ (orderOf x / 2)) • r = r
      generalize orderOf x / 2 = k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, mul_smul, hr, ih]
    have hzmem : r ∈ Function.fixedPoints (MulAction.toPerm z) := hzr
    exact Set.mem_singleton_iff.mp (hz_fixed ▸ hzmem)
  · rintro rfl
    have hzr : z • (x • q) = x • q := by
      calc
        z • (x • q) = (z * x) • q := (mul_smul z x q).symm
        _ = (x * z) • q := by rw [show Commute z x from (Commute.refl x).pow_left _]
        _ = x • (z • q) := mul_smul x z q
        _ = x • q := by
          have hzmem : q ∈ Function.fixedPoints (MulAction.toPerm z) := by
            exact hz_fixed.symm ▸ Set.mem_singleton q
          exact congrArg (x • ·) hzmem
    have hxq : x • q = q := by
      have hzmem : x • q ∈ Function.fixedPoints (MulAction.toPerm z) := hzr
      exact Set.mem_singleton_iff.mp (hz_fixed ▸ hzmem)
    exact hxq

theorem character_ofMulAction_eq_fixedPoints_ncard
    {k G X : Type*} [Field k] [Group G] [MulAction G X] [Finite X]
    (g : G) :
    (Representation.ofMulAction k G X).character g =
      ((Function.fixedPoints (MulAction.toPerm g : Equiv.Perm X)).ncard : k) := by
  classical
  letI := Fintype.ofFinite X
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace k (Finsupp.basisSingleOne)]
  simp [Matrix.trace, LinearMap.toMatrix_apply,
    Representation.ofMulAction_single, Finsupp.single_apply,
    Function.fixedPoints, Function.IsFixedPt]
  rw [Set.ncard_eq_toFinset_card]
  apply congrArg (fun n : ℕ => (n : k))
  congr 1
  ext x
  simp

theorem centralizer_coset_augmentation_character_eq_zero_of_even_order
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (t : G) (htP : t ∈ (P : Subgroup G))
    (ht : orderOf t = 2)
    (hunique : ∀ x : P, orderOf x = 2 → x = (⟨t, htP⟩ : P))
    (x : G) (hx : Even (orderOf x)) :
    (Representation.ofMulAction ℂ G
      (G ⧸ Subgroup.centralizer {t})).character x - 1 = 0 := by
  obtain ⟨q, hfixed⟩ :=
    fixedPoints_even_order_centralizer_cosets_eq_singleton
      P t htP ht hunique x hx
  rw [character_ofMulAction_eq_fixedPoints_ncard, hfixed,
    Set.ncard_singleton]
  norm_num

end Submission.CharacterTheory
