import Submission.ClassSum

set_option backward.isDefEq.respectTransparency false

namespace Submission.Modular

open LeanEval.GroupTheory.Defs
open scoped BigOperators

/-- The usual augmentation of a characteristic-two group algebra. -/
noncomputable def groupAlgebraAugmentation
    {G : Type*} [Group G] : MonoidAlgebra (ZMod 2) G →+* ZMod 2 :=
  (MonoidAlgebra.lift (ZMod 2) (ZMod 2) G
    (1 : G →* ZMod 2)).toRingHom

@[simp]
theorem groupAlgebraAugmentation_apply
    {G : Type*} [Group G] (a : MonoidAlgebra (ZMod 2) G) :
    groupAlgebraAugmentation a = a.sum (fun _ r ↦ r) := by
  classical
  simp [groupAlgebraAugmentation, MonoidAlgebra.lift_apply]

/-- Augmentation restricted to the center of the group algebra. -/
noncomputable def centerGroupAlgebraAugmentation
    {G : Type*} [Group G] :
    Subring.center (MonoidAlgebra (ZMod 2) G) →+* ZMod 2 :=
  groupAlgebraAugmentation.comp
    (Subring.center (MonoidAlgebra (ZMod 2) G)).subtype

/-- The minimal central idempotent component detected by a characteristic-two
augmentation. It is the product of all augmentation-one idempotents. -/
noncomputable def principalAugmentationIdempotent
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) : R := by
  classical
  exact ∏ x ∈ Finset.univ.filter
    (fun x ↦ IsIdempotentElem x ∧ ε x = 1), x

/-- The principal augmentation component is idempotent. -/
theorem principalAugmentationIdempotent_isIdempotent
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) :
    IsIdempotentElem (principalAugmentationIdempotent R ε) := by
  classical
  change principalAugmentationIdempotent R ε *
      principalAugmentationIdempotent R ε =
    principalAugmentationIdempotent R ε
  simp only [principalAugmentationIdempotent, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  exact (Finset.mem_filter.mp hx).2.1

/-- The principal augmentation component has augmentation one. -/
@[simp]
theorem principalAugmentationIdempotent_augmentation
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) :
    ε (principalAugmentationIdempotent R ε) = 1 := by
  classical
  rw [principalAugmentationIdempotent, map_prod]
  apply Finset.prod_eq_one
  intro x hx
  exact (Finset.mem_filter.mp hx).2.2

/-- Every augmentation-one idempotent contains the principal component. -/
theorem principalAugmentationIdempotent_mul_eq_self
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) (e : R)
    (he : IsIdempotentElem e) (hε : ε e = 1) :
    principalAugmentationIdempotent R ε * e =
      principalAugmentationIdempotent R ε := by
  classical
  let S : Finset R := Finset.univ.filter
    (fun x ↦ IsIdempotentElem x ∧ ε x = 1)
  have heS : e ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨he, hε⟩
  have hfactor : (∏ x ∈ S, x) =
      e * ∏ x ∈ S.erase e, x :=
    (Finset.mul_prod_erase S (fun x ↦ x) heS).symm
  change (∏ x ∈ S, x) * e = ∏ x ∈ S, x
  rw [hfactor]
  calc
    (e * ∏ x ∈ S.erase e, x) * e =
        (e * e) * ∏ x ∈ S.erase e, x := by ac_rfl
    _ = e * ∏ x ∈ S.erase e, x := by rw [he]

/-- In a finite monoid, some positive power of every element is idempotent. -/
theorem exists_pos_pow_isIdempotent
    (R : Type*) [Monoid R] [Finite R] (x : R) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  obtain ⟨i, j, hij, hpow⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ x ^ n)
  have aux {i j : ℕ} (hij : i < j) (hpow : x ^ i = x ^ j) :
      ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
    let d := j - i
    let n := d * (i + 1)
    have hdpos : 0 < d := Nat.sub_pos_of_lt hij
    have hd : 1 ≤ d := hdpos
    have hnpos : 0 < n := Nat.mul_pos hdpos (Nat.succ_pos i)
    have hn_ge : i ≤ n := by
      apply (Nat.le_succ i).trans
      dsimp only [n]
      simpa only [one_mul] using Nat.mul_le_mul_right (i + 1) hd
    have hshift (a : ℕ) (ha : i ≤ a) : x ^ a = x ^ (a + d) := by
      have h := congrArg (fun y : R ↦ y * x ^ (a - i)) hpow
      rw [← pow_add, ← pow_add] at h
      calc
        x ^ a = x ^ (i + (a - i)) := by rw [Nat.add_sub_of_le ha]
        _ = x ^ (j + (a - i)) := h
        _ = x ^ (a + d) := by
          congr 1
          dsimp only [d]
          omega
    have hiter (m : ℕ) : x ^ n = x ^ (n + m * d) := by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [ih, hshift (n + m * d)]
          · simp only [Nat.succ_mul, Nat.add_assoc]
          · exact hn_ge.trans (Nat.le_add_right n (m * d))
    refine ⟨n, hnpos, ?_⟩
    change x ^ n * x ^ n = x ^ n
    rw [← pow_add]
    simpa only [n, Nat.mul_comm] using (hiter (i + 1)).symm
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact aux hij hpow
  · exact aux hji hpow.symm

/-- Every augmentation-one element becomes a unit after restricting to the
principal component. The inverse is taken relative to the component identity
`p`, rather than the ambient identity. -/
theorem exists_mul_principalAugmentationIdempotent_mul_eq_self
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) (x : R) (hε : ε x = 1) :
    ∃ y : R,
      y * (principalAugmentationIdempotent R ε * x) =
        principalAugmentationIdempotent R ε := by
  let p := principalAugmentationIdempotent R ε
  let q := p * x
  obtain ⟨n, hnpos, hnIdem⟩ := exists_pos_pow_isIdempotent R q
  have hpIdem : IsIdempotentElem p :=
    principalAugmentationIdempotent_isIdempotent R ε
  have hqAug : ε q = 1 := by
    dsimp only [q]
    rw [map_mul, principalAugmentationIdempotent_augmentation, hε, one_mul]
  have hqnAug : ε (q ^ n) = 1 := by
    rw [map_pow, hqAug, one_pow]
  have hpqn : p * q ^ n = p :=
    principalAugmentationIdempotent_mul_eq_self
      R ε (q ^ n) hnIdem hqnAug
  have hpqn_eq : p * q ^ n = q ^ n := by
    dsimp only [q]
    rw [mul_pow, IsIdempotentElem.pow_eq hpIdem hnpos.ne']
    calc
      p * (p * x ^ n) = (p * p) * x ^ n := by rw [mul_assoc]
      _ = p * x ^ n := by rw [hpIdem]
  have hqn : q ^ n = p := hpqn_eq.symm.trans hpqn
  refine ⟨q ^ (n - 1), ?_⟩
  change q ^ (n - 1) * q = p
  rw [← pow_succ, Nat.sub_add_cancel hnpos, hqn]

/-- The principal component is disjoint from every augmentation-zero
idempotent. -/
theorem principalAugmentationIdempotent_mul_eq_zero
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) (e : R)
    (he : IsIdempotentElem e) (hε : ε e = 0) :
    principalAugmentationIdempotent R ε * e = 0 := by
  have hcomplement : IsIdempotentElem (1 - e) := by
    change (1 - e) * (1 - e) = 1 - e
    calc
      (1 - e) * (1 - e) = 1 - e - e + e * e := by ring
      _ = 1 - e := by rw [he]; abel
  have hεcomplement : ε (1 - e) = 1 := by
    rw [map_sub, map_one, hε]
    simp
  have h := principalAugmentationIdempotent_mul_eq_self
    R ε (1 - e) hcomplement hεcomplement
  rw [mul_sub, mul_one] at h
  exact sub_eq_self.mp h

/-- No nontrivial idempotent is properly contained in the principal
augmentation component. This is the elementary finite-ring form of central
primitivity used for the principal block. -/
theorem idempotent_eq_zero_or_eq_principalAugmentationIdempotent
    (R : Type*) [CommRing R] [Fintype R]
    (ε : R →+* ZMod 2) (e : R)
    (he : IsIdempotentElem e)
    (hle : principalAugmentationIdempotent R ε * e = e) :
    e = 0 ∨ e = principalAugmentationIdempotent R ε := by
  have hε : ε e = 0 ∨ ε e = 1 := by
    apply IsIdempotentElem.iff_eq_zero_or_one.mp
    change ε e * ε e = ε e
    rw [← map_mul, he]
  rcases hε with hε | hε
  · left
    have hzero :=
      principalAugmentationIdempotent_mul_eq_zero R ε e he hε
    exact hle.symm.trans hzero
  · right
    have hself :=
      principalAugmentationIdempotent_mul_eq_self R ε e he hε
    exact hle.symm.trans hself

/-- On the source principal component, every element killed by an
augmentation-preserving map of finite commutative rings is nilpotent. -/
theorem principalAugmentationIdempotent_mul_ker_isNilpotent
    {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
    (εR : R →+* ZMod 2) (εS : S →+* ZMod 2)
    (φ : R →+* S) (hε : εS.comp φ = εR)
    (x : R) (hx : φ x = 0) :
    IsNilpotent (principalAugmentationIdempotent R εR * x) := by
  let p := principalAugmentationIdempotent R εR
  let y := p * x
  obtain ⟨n, hnpos, hnidem⟩ := exists_pos_pow_isIdempotent R y
  have hp : IsIdempotentElem p :=
    principalAugmentationIdempotent_isIdempotent R εR
  have hpy : p * y ^ n = y ^ n := by
    simp only [y, mul_pow, IsIdempotentElem.pow_eq hp hnpos.ne']
    rw [← mul_assoc, hp]
  have hφy : φ (y ^ n) = 0 := by
    rw [map_pow]
    simp only [y, map_mul, hx, mul_zero, zero_pow hnpos.ne']
  have hεy : εR (y ^ n) = 0 := by
    have h := DFunLike.congr_fun hε (y ^ n)
    rw [RingHom.comp_apply, hφy, map_zero] at h
    exact h.symm
  have hzero : p * y ^ n = 0 :=
    principalAugmentationIdempotent_mul_eq_zero
      R εR (y ^ n) hnidem hεy
  exact ⟨n, hpy.symm.trans hzero⟩

/-- The principal augmentation component in the center of a finite group
algebra. -/
noncomputable def principalGroupAlgebraIdempotent
    (G : Type*) [Group G] [Finite G] :
    Subring.center (MonoidAlgebra (ZMod 2) G) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (MonoidAlgebra (ZMod 2) G) :=
    Fintype.ofEquiv (G → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite
      (Subring.center (MonoidAlgebra (ZMod 2) G)) :=
    Finite.of_injective
      (fun x : Subring.center (MonoidAlgebra (ZMod 2) G) ↦
        (x : MonoidAlgebra (ZMod 2) G)) Subtype.val_injective
  letI : Fintype
      (Subring.center (MonoidAlgebra (ZMod 2) G)) := Fintype.ofFinite _
  exact principalAugmentationIdempotent
    (Subring.center (MonoidAlgebra (ZMod 2) G))
    (centerGroupAlgebraAugmentation (G := G))

/-- The principal group-algebra component has augmentation one. -/
@[simp]
theorem principalGroupAlgebraIdempotent_augmentation
    (G : Type*) [Group G] [Finite G] :
    centerGroupAlgebraAugmentation (principalGroupAlgebraIdempotent G) = 1 := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (MonoidAlgebra (ZMod 2) G) :=
    Fintype.ofEquiv (G → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite
      (Subring.center (MonoidAlgebra (ZMod 2) G)) :=
    Finite.of_injective
      (fun x : Subring.center (MonoidAlgebra (ZMod 2) G) ↦
        (x : MonoidAlgebra (ZMod 2) G)) Subtype.val_injective
  letI : Fintype
      (Subring.center (MonoidAlgebra (ZMod 2) G)) := Fintype.ofFinite _
  exact principalAugmentationIdempotent_augmentation
    (Subring.center (MonoidAlgebra (ZMod 2) G))
    (centerGroupAlgebraAugmentation (G := G))

/-- The principal group-algebra component is idempotent in the ambient
group algebra. -/
theorem principalGroupAlgebraIdempotent_isIdempotent
    (G : Type*) [Group G] [Finite G] :
    IsIdempotentElem
      (principalGroupAlgebraIdempotent G :
        MonoidAlgebra (ZMod 2) G) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (MonoidAlgebra (ZMod 2) G) :=
    Fintype.ofEquiv (G → ZMod 2) Finsupp.equivFunOnFinite.symm
  letI : Finite
      (Subring.center (MonoidAlgebra (ZMod 2) G)) :=
    Finite.of_injective
      (fun x : Subring.center (MonoidAlgebra (ZMod 2) G) ↦
        (x : MonoidAlgebra (ZMod 2) G)) Subtype.val_injective
  letI : Fintype
      (Subring.center (MonoidAlgebra (ZMod 2) G)) := Fintype.ofFinite _
  exact congrArg Subtype.val
    (principalAugmentationIdempotent_isIdempotent
      (Subring.center (MonoidAlgebra (ZMod 2) G))
      (centerGroupAlgebraAugmentation (G := G)))

private theorem zmodTwo_sum_involution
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

/-- The subgroup fixing a group-algebra vector under left translation. -/
def groupAlgebraLeftStabilizer
    {G : Type*} [Group G] (e : MonoidAlgebra (ZMod 2) G) : Subgroup G where
  carrier := {g | MonoidAlgebra.single g 1 * e = e}
  one_mem' := by
    change MonoidAlgebra.single 1 1 * e = e
    rw [← MonoidAlgebra.one_def, one_mul]
  mul_mem' := by
    intro g h hg hh
    change MonoidAlgebra.single (g * h) 1 * e = e
    calc
      MonoidAlgebra.single (g * h) 1 * e =
          MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * e) := by
        rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
      _ = MonoidAlgebra.single g 1 * e := by rw [hh]
      _ = e := hg
  inv_mem' := by
    intro g hg
    change MonoidAlgebra.single g⁻¹ 1 * e = e
    have h := congrArg
      (fun z : MonoidAlgebra (ZMod 2) G ↦
        MonoidAlgebra.single g⁻¹ 1 * z) hg
    symm
    calc
      e = MonoidAlgebra.single 1 1 * e := by
        rw [← MonoidAlgebra.one_def, one_mul]
      _ = MonoidAlgebra.single g⁻¹ 1 * e := by
        simpa [← mul_assoc] using h

@[simp]
theorem mem_groupAlgebraLeftStabilizer_iff
    {G : Type*} [Group G] {e : MonoidAlgebra (ZMod 2) G} {g : G} :
    g ∈ groupAlgebraLeftStabilizer e ↔
      MonoidAlgebra.single g 1 * e = e :=
  Iff.rfl

/-- The left stabilizer of a central group-algebra vector is normal. -/
theorem groupAlgebraLeftStabilizer_normal
    {G : Type*} [Group G] (e : MonoidAlgebra (ZMod 2) G)
    (he : e ∈ Subring.center (MonoidAlgebra (ZMod 2) G)) :
    (groupAlgebraLeftStabilizer e).Normal := by
  have heComm := Subring.mem_center_iff.mp he
  have move_right (a b : MonoidAlgebra (ZMod 2) G) :
      a * b * e = a * e * b := by
    rw [mul_assoc, heComm b, ← mul_assoc]
  constructor
  intro n hn g
  change MonoidAlgebra.single (g * n * g⁻¹) 1 * e = e
  change MonoidAlgebra.single n 1 * e = e at hn
  calc
    MonoidAlgebra.single (g * n * g⁻¹) 1 * e =
        MonoidAlgebra.single g 1 * MonoidAlgebra.single n 1 *
          MonoidAlgebra.single g⁻¹ 1 * e := by
      simp [mul_assoc]
    _ = MonoidAlgebra.single g 1 * MonoidAlgebra.single n 1 * e *
        MonoidAlgebra.single g⁻¹ 1 := by
      exact move_right _ _
    _ = MonoidAlgebra.single g 1 *
        (MonoidAlgebra.single n 1 * e) * MonoidAlgebra.single g⁻¹ 1 := by
      simp only [mul_assoc]
    _ = MonoidAlgebra.single g 1 * e * MonoidAlgebra.single g⁻¹ 1 := by
      rw [hn]
    _ = e * MonoidAlgebra.single g 1 * MonoidAlgebra.single g⁻¹ 1 := by
      rw [heComm]
    _ = e := by
      rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel,
        ← MonoidAlgebra.one_def, mul_one]

/-- A left stabilizer has odd order when its invariant vector has augmentation
one over `𝔽₂`. -/
theorem odd_natCard_groupAlgebraLeftStabilizer
    {G : Type*} [Group G] [Fintype G]
    (e : MonoidAlgebra (ZMod 2) G)
    (haugmentation : (∑ g : G, e g) = 1) :
    Odd (Nat.card (groupAlgebraLeftStabilizer e)) := by
  classical
  rw [Helpers.odd_card_iff_forall_orderOf_ne_two]
  intro x hx
  have hxSq : x * x = 1 := by
    have hpow := pow_orderOf_eq_one x
    rw [hx] at hpow
    simpa [pow_two] using hpow
  have hxValSq : (x : G) * (x : G) = 1 := congrArg Subtype.val hxSq
  have hxNe : x ≠ 1 := by
    intro hxOne
    have : orderOf x = 1 := orderOf_eq_one_iff.mpr hxOne
    omega
  have hxValNe : (x : G) ≠ 1 := by
    intro hxOne
    apply hxNe
    exact Subtype.ext hxOne
  let σ : G → G := fun g ↦ (x : G) * g
  have hσ : Function.Involutive σ := by
    intro g
    dsimp only [σ]
    rw [← mul_assoc, hxValSq, one_mul]
  have hσNoFixed (g : G) : σ g ≠ g := by
    intro hg
    apply hxValNe
    apply mul_right_cancel (b := g)
    simpa only [one_mul] using hg
  have hxStabilizes : MonoidAlgebra.single (x : G) 1 * e = e := x.2
  have hInvariant (g : G) : e (σ g) = e g := by
    have hcoeff := congrArg
      (fun a : MonoidAlgebra (ZMod 2) G ↦ a ((x : G) * g)) hxStabilizes
    rw [MonoidAlgebra.single_mul_apply] at hcoeff
    simp only [one_mul] at hcoeff
    have : e g = e ((x : G) * g) := by
      simpa [mul_assoc] using hcoeff
    exact this.symm
  have hsum := zmodTwo_sum_involution σ hσ (fun g ↦ e g) hInvariant
  have hfixedSum : (∑ g : G, if σ g = g then e g else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    rw [if_neg (hσNoFixed g)]
  rw [hfixedSum] at hsum
  exact one_ne_zero (haugmentation.symm.trans hsum)

/-- If both `e` and its left translate by `t` are central, every commutator
with `t` fixes `e`. -/
theorem commutator_mem_groupAlgebraLeftStabilizer
    {G : Type*} [Group G] (t : G)
    (e : MonoidAlgebra (ZMod 2) G)
    (he : e ∈ Subring.center (MonoidAlgebra (ZMod 2) G))
    (hte : MonoidAlgebra.single t 1 * e ∈
      Subring.center (MonoidAlgebra (ZMod 2) G))
    (g : G) :
    g * t * g⁻¹ * t⁻¹ ∈ groupAlgebraLeftStabilizer e := by
  have heComm := Subring.mem_center_iff.mp he
  have hteComm := Subring.mem_center_iff.mp hte
  have move_right (a b : MonoidAlgebra (ZMod 2) G) :
      a * b * e = a * e * b := by
    rw [mul_assoc, heComm b, ← mul_assoc]
  have hconjugate :
      MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single t 1 * e) * MonoidAlgebra.single g⁻¹ 1 =
        MonoidAlgebra.single t 1 * e := by
    calc
      MonoidAlgebra.single g 1 *
          (MonoidAlgebra.single t 1 * e) * MonoidAlgebra.single g⁻¹ 1 =
          (MonoidAlgebra.single t 1 * e) * MonoidAlgebra.single g 1 *
            MonoidAlgebra.single g⁻¹ 1 := by
        rw [hteComm]
      _ = MonoidAlgebra.single t 1 * e := by
        rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel,
          ← MonoidAlgebra.one_def, mul_one]
  change MonoidAlgebra.single (g * t * g⁻¹ * t⁻¹) 1 * e = e
  calc
    MonoidAlgebra.single (g * t * g⁻¹ * t⁻¹) 1 * e =
        MonoidAlgebra.single g 1 * MonoidAlgebra.single t 1 *
          MonoidAlgebra.single g⁻¹ 1 * MonoidAlgebra.single t⁻¹ 1 * e := by
      simp [mul_assoc]
    _ = MonoidAlgebra.single g 1 * MonoidAlgebra.single t 1 *
        MonoidAlgebra.single g⁻¹ 1 * e * MonoidAlgebra.single t⁻¹ 1 := by
      exact move_right _ _
    _ = MonoidAlgebra.single g 1 * MonoidAlgebra.single t 1 * e *
        MonoidAlgebra.single g⁻¹ 1 * MonoidAlgebra.single t⁻¹ 1 := by
      rw [move_right]
    _ = (MonoidAlgebra.single g 1 * (MonoidAlgebra.single t 1 * e) *
        MonoidAlgebra.single g⁻¹ 1) * MonoidAlgebra.single t⁻¹ 1 := by
      simp only [mul_assoc]
    _ = (MonoidAlgebra.single t 1 * e) *
        MonoidAlgebra.single t⁻¹ 1 := by
      rw [hconjugate]
    _ = e := by
      rw [heComm (MonoidAlgebra.single t 1)]
      rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel,
        ← MonoidAlgebra.one_def, mul_one]

/-- A central augmentation-one vector whose `t`-translate is central makes
the image of `t` central modulo the odd core. -/
theorem mem_center_mod_oddCore_of_central_groupAlgebra_vector
    {G : Type*} [Group G] [Finite G] (t : G)
    (e : MonoidAlgebra (ZMod 2) G)
    (haugmentation : groupAlgebraAugmentation e = 1)
    (he : e ∈ Subring.center (MonoidAlgebra (ZMod 2) G))
    (hte : MonoidAlgebra.single t 1 * e ∈
      Subring.center (MonoidAlgebra (ZMod 2) G)) :
    (QuotientGroup.mk t : G ⧸ oddCore G) ∈
      Subgroup.center (G ⧸ oddCore G) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hsum : (∑ g : G, e g) = 1 := by
    simpa [groupAlgebraAugmentation_apply,
      Finsupp.sum_fintype e (fun _ r ↦ r) (by simp)] using haugmentation
  apply Helpers.mem_center_mod_oddCore_of_odd_normal_commutators t
  refine ⟨groupAlgebraLeftStabilizer e,
    groupAlgebraLeftStabilizer_normal e he,
    odd_natCard_groupAlgebraLeftStabilizer e hsum, ?_⟩
  exact commutator_mem_groupAlgebraLeftStabilizer t e he hte

end Submission.Modular
