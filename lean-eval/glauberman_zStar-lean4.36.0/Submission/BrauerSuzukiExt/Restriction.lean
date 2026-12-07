import Submission.BrauerSuzukiExt.Brauer
import Submission.BrauerSuzukiExt.Modular

namespace Submission.BrauerSuzukiExt.Restriction

open scoped BigOperators

/-- Restrict the coefficients of a group-algebra vector to the centralizer of
an element.  This is only a linear map on the full group algebra; in
characteristic two it becomes multiplicative on vectors fixed by conjugation
by an involution. -/
noncomputable def centralizerRestriction
    {k G : Type*} [Semiring k] [Group G] (t : G) :
    MonoidAlgebra k G →ₗ[k]
      MonoidAlgebra k (Subgroup.centralizer ({t} : Set G)) :=
  Finsupp.lcomapDomain
    (Subgroup.centralizer ({t} : Set G)).subtype
    (Subgroup.centralizer ({t} : Set G)).subtype_injective

@[simp]
theorem centralizerRestriction_apply
    {k G : Type*} [Semiring k] [Group G] (t : G)
    (x : MonoidAlgebra k G)
    (c : Subgroup.centralizer ({t} : Set G)) :
    centralizerRestriction t x c = x c :=
  rfl

/-- Commuting with the basis element `[t]` is exactly the coefficient
invariance needed by the characteristic-two restriction calculation. -/
theorem coefficient_conj_eq_of_commute_single
    {G : Type*} [Group G] (t : G)
    (x : MonoidAlgebra (ZMod 2) G)
    (hx :
      MonoidAlgebra.single t 1 * x =
        x * MonoidAlgebra.single t 1)
    (g : G) :
    x (t * g * t⁻¹) = x g := by
  have h := congrArg
    (fun z : MonoidAlgebra (ZMod 2) G ↦ z (t * g)) hx
  simpa [MonoidAlgebra.single_mul_apply,
    MonoidAlgebra.mul_single_apply, mul_assoc] using h.symm

theorem zmodTwo_sum_involution
    {X : Type*} [Fintype X] [DecidableEq X]
    (σ : X → X) (hσ : Function.Involutive σ)
    (v : X → ZMod 2) (hv : ∀ x, v (σ x) = v x) :
    (∑ x, v x) = (∑ x, if σ x = x then v x else 0) := by
  classical
  have hzero : (∑ x : X, if σ x = x then 0 else v x) = 0 := by
    have hsum := Finset.sum_involution
      (s := (Finset.univ : Finset X))
      (f := fun x ↦ if σ x = x then 0 else v x)
      (fun x _ ↦ σ x)
      (by
        intro x _
        by_cases hx : σ x = x
        · simp [hx]
        · have hσx : σ (σ x) ≠ σ x := by
            rw [hσ x]
            exact Ne.symm hx
          rw [if_neg hx, if_neg hσx, hv]
          simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel (v x))
      (by
        intro x _ hx
        by_contra hfix
        exact hx (by simp [hfix]))
      (by simp)
      (by
        intro x _
        exact hσ x)
    simpa using hsum
  calc
    (∑ x, v x) =
        (∑ x, ((if σ x = x then v x else 0) +
          (if σ x = x then 0 else v x))) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : σ x = x <;> simp [hx]
    _ = (∑ x, if σ x = x then v x else 0) +
        (∑ x, if σ x = x then 0 else v x) :=
      Finset.sum_add_distrib
    _ = ∑ x, if σ x = x then v x else 0 := by
      rw [hzero, add_zero]

/-- Brauer coefficient restriction is multiplicative on two vectors fixed by
conjugation by the same involution. -/
theorem centralizerRestriction_mul
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (x y : MonoidAlgebra (ZMod 2) G)
    (hx :
      MonoidAlgebra.single t 1 * x =
        x * MonoidAlgebra.single t 1)
    (hy :
      MonoidAlgebra.single t 1 * y =
        y * MonoidAlgebra.single t 1) :
    centralizerRestriction t (x * y) =
      centralizerRestriction t x * centralizerRestriction t y := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (Subgroup.centralizer ({t} : Set G)) :=
    Fintype.ofFinite _
  apply Finsupp.ext
  intro c
  change (x * y) (c : G) =
    (centralizerRestriction t x * centralizerRestriction t y) c
  rw [MonoidAlgebra.mul_apply_left, MonoidAlgebra.mul_apply_left]
  rw [Finsupp.sum_fintype x
    (fun g r ↦ r * y (g⁻¹ * (c : G))) (by simp)]
  rw [Finsupp.sum_fintype (centralizerRestriction t x)
    (fun g r ↦ r * centralizerRestriction t y (g⁻¹ * c)) (by simp)]
  let σ : G → G := fun g ↦ t * g * t⁻¹
  let v : G → ZMod 2 := fun g ↦ x g * y (g⁻¹ * (c : G))
  have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have hσ : Function.Involutive σ := by
    intro g
    dsimp only [σ]
    rw [htInv]
    calc
      t * (t * g * t) * t = (t * t) * g * (t * t) := by group
      _ = g := by rw [htSq]; simp
  have hv (g : G) : v (σ g) = v g := by
    dsimp only [v, σ]
    rw [coefficient_conj_eq_of_commute_single t x hx g]
    have hy' :=
      coefficient_conj_eq_of_commute_single t y hy
        (g⁻¹ * (c : G))
    rw [← hy']
    congr 2
    have hc : (c : G) * t = t * (c : G) :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp c.property
    simp only [mul_inv_rev, htInv]
    simpa only [mul_assoc] using
      congrArg (fun z : G ↦ t * g⁻¹ * z) hc.symm
  rw [zmodTwo_sum_involution σ hσ v hv]
  have hfix (g : G) :
      t * g * t⁻¹ = g ↔
        g ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [show t * g * t⁻¹ = g ↔ g * t = t * g by
      constructor
      · intro h
        exact (mul_inv_eq_iff_eq_mul.mp (by
          simpa only [mul_assoc] using h)).symm
      · intro h
        exact mul_inv_eq_iff_eq_mul.mpr h.symm]
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).symm
  change
    (∑ g : G, if t * g * t⁻¹ = g
      then v g else 0) =
      ∑ g : Subgroup.centralizer ({t} : Set G),
        v (g : G)
  simp_rw [hfix]
  calc
    (∑ g : G, if g ∈ Subgroup.centralizer ({t} : Set G)
        then v g else 0) =
        ∑ g ∈ (Finset.univ.filter
          (fun g : G ↦ g ∈ Subgroup.centralizer ({t} : Set G))),
          v g := by rw [Finset.sum_filter]
    _ = ∑ g : Subgroup.centralizer ({t} : Set G),
        v (g : G) := by
      simpa using Finset.sum_subtype
        (Finset.univ.filter
          (fun g : G ↦ g ∈ Subgroup.centralizer ({t} : Set G)))
        (by simp)
        v

@[simp]
theorem centralizerRestriction_single
    {k G : Type*} [Semiring k] [Group G] (t g : G)
    (hg : g ∈ Subgroup.centralizer ({t} : Set G)) (r : k) :
    centralizerRestriction t (MonoidAlgebra.single g r) =
      MonoidAlgebra.single
        (⟨g, hg⟩ : Subgroup.centralizer ({t} : Set G)) r := by
  classical
  apply Finsupp.ext
  intro c
  rw [centralizerRestriction_apply]
  simp only [Finsupp.single_apply]
  by_cases hgc : g = (c : G)
  · simp [hgc]
  · have hc : (⟨g, hg⟩ :
        Subgroup.centralizer ({t} : Set G)) ≠ c := by
      intro hc
      exact hgc (congrArg Subtype.val hc)
    simp [hgc, hc]

@[simp]
theorem centralizerRestriction_one
    {k G : Type*} [Semiring k] [Group G] (t : G) :
    centralizerRestriction t (1 : MonoidAlgebra k G) = 1 := by
  rw [MonoidAlgebra.one_def]
  rw [centralizerRestriction_single t 1
    (by simp)]
  rfl

/-- Coefficient restriction preserves powers of a vector fixed by conjugation
by the distinguished involution. -/
theorem centralizerRestriction_pow
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (x : MonoidAlgebra (ZMod 2) G)
    (hx :
      MonoidAlgebra.single t 1 * x =
        x * MonoidAlgebra.single t 1)
    (n : ℕ) :
    centralizerRestriction t (x ^ n) =
      centralizerRestriction t x ^ n := by
  induction n with
  | zero =>
      simp only [pow_zero, centralizerRestriction_one]
  | succ n ih =>
      have hxPow :
          MonoidAlgebra.single t 1 * x ^ n =
            x ^ n * MonoidAlgebra.single t 1 :=
        (show Commute (MonoidAlgebra.single t 1) x from hx).pow_right n
      rw [pow_succ, centralizerRestriction_mul t ht _ x hxPow hx,
        ih, pow_succ]

@[simp]
theorem centralizerRestriction_single_of_not_mem
    {k G : Type*} [Semiring k] [Group G] (t g : G)
    (hg : g ∉ Subgroup.centralizer ({t} : Set G)) (r : k) :
    centralizerRestriction t (MonoidAlgebra.single g r) = 0 := by
  classical
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_zero]
  apply Finsupp.ext
  intro c
  have hgc : g ≠ (c : G) := by
    intro hgc
    apply hg
    simpa only [hgc] using c.property
  unfold MonoidAlgebra.coeff
  rw [centralizerRestriction_apply]
  exact Finsupp.single_eq_of_ne hgc.symm

/-- Isolation leaves only the distinguished involution when its conjugacy
class is restricted to its own centralizer. -/
theorem centralizerRestriction_involutionClassSum
    {G : Type*} [Group G] [Finite G]
    (t : G)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t) :
    centralizerRestriction t (Brauer.involutionClassSum G t) =
      MonoidAlgebra.single
        (⟨t, by
          rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩ :
          Subgroup.centralizer ({t} : Set G)) 1 := by
  classical
  let a₀ : ClassSum.conjugateClass G t :=
    ⟨t, IsConj.refl t⟩
  have heq (a : ClassSum.conjugateClass G t)
      (ha : a.1 ∈ Subgroup.centralizer ({t} : Set G)) :
      a = a₀ := by
    obtain ⟨g, hg⟩ := isConj_iff.mp a.2
    have haComm : a.1 * t = t * a.1 :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp ha
    have hgt : g * t * g⁻¹ = t := hisolated g (by
      simpa only [hg] using haComm)
    apply Subtype.ext
    exact hg.symm.trans hgt
  rw [Brauer.involutionClassSum, map_sum]
  rw [Finset.sum_eq_single a₀]
  · exact centralizerRestriction_single t t
      (by rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]) 1
  · intro a _ ha
    apply centralizerRestriction_single_of_not_mem
    intro haC
    exact ha (heq a haC)
  · intro ha
    simp at ha

/-- The projected discrepancy at an isolated involution has zero Brauer
coefficient restriction to its centralizer. -/
theorem centralizerRestriction_projectedDiscrepancy_eq_zero
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G,
      (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
        g * t * g⁻¹ = t)
    (e : MonoidAlgebra (ZMod 2) G)
    (he : e ∈ Subring.center (MonoidAlgebra (ZMod 2) G)) :
    centralizerRestriction t
        (e * (Brauer.involutionClassSum G t +
          MonoidAlgebra.single t 1)) = 0 := by
  have heComm :
      MonoidAlgebra.single t 1 * e =
        e * MonoidAlgebra.single t 1 :=
    Subring.mem_center_iff.mp he (MonoidAlgebra.single t 1)
  have hsumComm :
      MonoidAlgebra.single t 1 *
          (Brauer.involutionClassSum G t +
            MonoidAlgebra.single t 1) =
        (Brauer.involutionClassSum G t +
            MonoidAlgebra.single t 1) *
          MonoidAlgebra.single t 1 := by
    rw [mul_add, add_mul,
      Brauer.involutionClassSum_mul_single]
  rw [centralizerRestriction_mul t ht e _ heComm hsumComm]
  rw [map_add, centralizerRestriction_involutionClassSum t hisolated]
  rw [centralizerRestriction_single t t
    (by rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))])]
  rw [show
    MonoidAlgebra.single
        (⟨t, by
          rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩ :
          Subgroup.centralizer ({t} : Set G)) (1 : ZMod 2) +
      MonoidAlgebra.single
        (⟨t, by
          rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩ :
          Subgroup.centralizer ({t} : Set G)) 1 = 0 by
    apply Finsupp.ext
    intro c
    exact CharTwo.add_self_eq_zero _]
  exact mul_zero _

/-- Coefficient restriction sends central vectors to central vectors. -/
theorem centralizerRestriction_mem_center
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (x : MonoidAlgebra (ZMod 2) G)
    (hx : x ∈ Subring.center (MonoidAlgebra (ZMod 2) G)) :
    centralizerRestriction t x ∈
      Subring.center
        (MonoidAlgebra (ZMod 2)
          (Subgroup.centralizer ({t} : Set G))) := by
  rw [Subring.mem_center_iff]
  intro z
  apply MonoidAlgebra.induction_on z
  · intro c
    have htSingle :
        MonoidAlgebra.single t (1 : ZMod 2) *
            MonoidAlgebra.single (c : G) (1 : ZMod 2) =
          MonoidAlgebra.single (c : G) (1 : ZMod 2) *
            MonoidAlgebra.single t (1 : ZMod 2) := by
      rw [MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single]
      simp only [one_mul]
      congr 1
      exact ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp c.property).symm
    have hxSingle :
        MonoidAlgebra.single t 1 * x =
          x * MonoidAlgebra.single t 1 :=
      Subring.mem_center_iff.mp hx (MonoidAlgebra.single t 1)
    have hxc :
        x * MonoidAlgebra.single (c : G) 1 =
          MonoidAlgebra.single (c : G) 1 * x :=
      (Subring.mem_center_iff.mp hx
        (MonoidAlgebra.single (c : G) 1)).symm
    calc
      MonoidAlgebra.single c 1 * centralizerRestriction t x =
          centralizerRestriction t
            (MonoidAlgebra.single (c : G) 1 * x) := by
              rw [centralizerRestriction_mul t ht _ x htSingle hxSingle]
              rw [centralizerRestriction_single t (c : G) c.property]
      _ = centralizerRestriction t
            (x * MonoidAlgebra.single (c : G) 1) := by rw [hxc]
      _ = centralizerRestriction t x * MonoidAlgebra.single c 1 := by
              rw [centralizerRestriction_mul t ht x _ hxSingle htSingle]
              rw [centralizerRestriction_single t (c : G) c.property]
  · intro y z hy hz
    simp only [add_mul, mul_add, hy, hz]
  · intro r y hy
    simp only [smul_mul_assoc, mul_smul_comm, hy]

/-- In characteristic two, restricting a vector fixed by conjugation by an
involution does not change its augmentation: all omitted coefficients occur
in two-element conjugation orbits. -/
theorem centralizerRestriction_augmentation
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (x : MonoidAlgebra (ZMod 2) G)
    (hx :
      MonoidAlgebra.single t 1 * x =
        x * MonoidAlgebra.single t 1) :
    Modular.groupAlgebraAugmentation
        (centralizerRestriction t x) =
      Modular.groupAlgebraAugmentation x := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (Subgroup.centralizer ({t} : Set G)) :=
    Fintype.ofFinite _
  rw [Modular.groupAlgebraAugmentation_apply,
    Modular.groupAlgebraAugmentation_apply]
  rw [Finsupp.sum_fintype (centralizerRestriction t x)
    (fun _ r ↦ r) (by simp)]
  rw [Finsupp.sum_fintype x (fun _ r ↦ r) (by simp)]
  let σ : G → G := fun g ↦ t * g * t⁻¹
  have htInv : t⁻¹ = t := inv_eq_self_of_orderOf_eq_two ht
  have htSq : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have hσ : Function.Involutive σ := by
    intro g
    dsimp only [σ]
    rw [htInv]
    calc
      t * (t * g * t) * t = (t * t) * g * (t * t) := by group
      _ = g := by rw [htSq]; simp
  have hv (g : G) : x (σ g) = x g := by
    exact coefficient_conj_eq_of_commute_single t x hx g
  rw [zmodTwo_sum_involution σ hσ (fun g ↦ x g) hv]
  have hfix (g : G) :
      σ g = g ↔ g ∈ Subgroup.centralizer ({t} : Set G) := by
    dsimp only [σ]
    rw [show t * g * t⁻¹ = g ↔ g * t = t * g by
      constructor
      · intro h
        exact (mul_inv_eq_iff_eq_mul.mp (by
          simpa only [mul_assoc] using h)).symm
      · intro h
        exact mul_inv_eq_iff_eq_mul.mpr h.symm]
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).symm
  simp_rw [hfix]
  calc
    (∑ c : Subgroup.centralizer ({t} : Set G),
        centralizerRestriction t x c) =
        ∑ c : Subgroup.centralizer ({t} : Set G), x (c : G) := by
          apply Finset.sum_congr rfl
          intro c _
          exact centralizerRestriction_apply t x c
    _ = ∑ g ∈ (Finset.univ.filter
          (fun g : G ↦ g ∈ Subgroup.centralizer ({t} : Set G))),
        x g := by
          symm
          simpa using
            Finset.sum_subtype
              (Finset.univ.filter
                (fun g : G ↦
                  g ∈ Subgroup.centralizer ({t} : Set G)))
              (by simp)
              (fun g : G ↦ x g)
    _ = ∑ g : G,
        if g ∈ Subgroup.centralizer ({t} : Set G) then x g else 0 := by
          rw [Finset.sum_filter]

/-- Brauer coefficient restriction, regarded as a ring homomorphism between
the centers of the ambient and centralizer group algebras. -/
noncomputable def centralizerCenterRingHom
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2) :
    Subring.center (MonoidAlgebra (ZMod 2) G) →+*
      Subring.center
        (MonoidAlgebra (ZMod 2)
          (Subgroup.centralizer ({t} : Set G))) where
  toFun x :=
    ⟨centralizerRestriction t x,
      centralizerRestriction_mem_center t ht x x.property⟩
  map_one' := by
    apply Subtype.ext
    exact centralizerRestriction_one t
  map_zero' := by
    apply Subtype.ext
    exact map_zero (centralizerRestriction t)
  map_add' x y := by
    apply Subtype.ext
    exact map_add (centralizerRestriction t)
      (x : MonoidAlgebra (ZMod 2) G)
      (y : MonoidAlgebra (ZMod 2) G)
  map_mul' x y := by
    apply Subtype.ext
    exact centralizerRestriction_mul t ht x y
      (Subring.mem_center_iff.mp x.property
        (MonoidAlgebra.single t 1))
      (Subring.mem_center_iff.mp y.property
        (MonoidAlgebra.single t 1))

/-- The center-valued Brauer homomorphism commutes with augmentation. -/
theorem centralizerCenterRingHom_augmentation
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2) :
    (Modular.centerGroupAlgebraAugmentation
        (G := Subgroup.centralizer ({t} : Set G))).comp
        (centralizerCenterRingHom t ht) =
      Modular.centerGroupAlgebraAugmentation (G := G) := by
  ext x
  exact centralizerRestriction_augmentation t ht x
    (Subring.mem_center_iff.mp x.property
      (MonoidAlgebra.single t 1))

/-- The principal idempotent restricts to an augmentation-one central
idempotent of the involution centralizer. -/
theorem principalCentralizerRestriction_isIdempotent
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2) :
    let q :=
      centralizerRestriction t
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G)
    IsIdempotentElem q ∧
      q ∈ Subring.center
        (MonoidAlgebra (ZMod 2)
          (Subgroup.centralizer ({t} : Set G))) ∧
      Modular.groupAlgebraAugmentation q = 1 := by
  let p : MonoidAlgebra (ZMod 2) G :=
    Modular.principalGroupAlgebraIdempotent G
  have hpCenter :
      p ∈ Subring.center (MonoidAlgebra (ZMod 2) G) :=
    (Modular.principalGroupAlgebraIdempotent G).property
  have hpComm :
      MonoidAlgebra.single t 1 * p =
        p * MonoidAlgebra.single t 1 :=
    Subring.mem_center_iff.mp hpCenter (MonoidAlgebra.single t 1)
  have hmul :=
    centralizerRestriction_mul t ht p p hpComm hpComm
  have hpIdem : p * p = p :=
    Modular.principalGroupAlgebraIdempotent_isIdempotent G
  dsimp only
  refine ⟨?_, centralizerRestriction_mem_center t ht p hpCenter, ?_⟩
  · change centralizerRestriction t p * centralizerRestriction t p =
      centralizerRestriction t p
    rw [← hmul, hpIdem]
  · rw [centralizerRestriction_augmentation t ht p hpComm]
    exact Modular.principalGroupAlgebraIdempotent_augmentation G

/-- The centralizer's principal component is contained in the restriction of
the ambient principal component. -/
theorem principalCentralizerIdempotent_mul_restriction_eq_self
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2) :
    let C := Subgroup.centralizer ({t} : Set G)
    let q :=
      centralizerRestriction t
        (Modular.principalGroupAlgebraIdempotent G :
          MonoidAlgebra (ZMod 2) G)
    (Modular.principalGroupAlgebraIdempotent C :
        MonoidAlgebra (ZMod 2) C) * q =
      (Modular.principalGroupAlgebraIdempotent C :
        MonoidAlgebra (ZMod 2) C) := by
  classical
  let C := Subgroup.centralizer ({t} : Set G)
  let A := MonoidAlgebra (ZMod 2) C
  let R := Subring.center A
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype A :=
    Fintype.ofEquiv (C → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite R :=
    Finite.of_injective (fun x : R ↦ (x : A)) Subtype.val_injective
  letI : Fintype R := Fintype.ofFinite R
  let q : A :=
    centralizerRestriction t
      (Modular.principalGroupAlgebraIdempotent G :
        MonoidAlgebra (ZMod 2) G)
  obtain ⟨hqIdem, hqCenter, hqAug⟩ :=
    principalCentralizerRestriction_isIdempotent t ht
  let qR : R := ⟨q, hqCenter⟩
  have hqRIdem : IsIdempotentElem qR := by
    apply Subtype.ext
    exact hqIdem
  have hqRAug :
      Modular.centerGroupAlgebraAugmentation qR = 1 := hqAug
  have hcontain :=
    Modular.principalAugmentationIdempotent_mul_eq_self
      R (Modular.centerGroupAlgebraAugmentation (G := C))
      qR hqRIdem hqRAug
  have hpEq :
      (Modular.principalGroupAlgebraIdempotent C : A) =
        (Modular.principalAugmentationIdempotent R
          (Modular.centerGroupAlgebraAugmentation (G := C)) : R) := by
    rfl
  dsimp only
  rw [hpEq]
  exact congrArg Subtype.val hcontain

end Submission.BrauerSuzukiExt.Restriction
