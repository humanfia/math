import Submission.QuasiElementaryMonomial
import Submission.ArtinInduction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Submission.Helpers

noncomputable section

open scoped Pointwise in
private theorem smul_zpowers_eq_local {α M : Type*} [Group α] [Group M]
    [MulDistribMulAction α M] (a : α) (g : M) :
    a • Subgroup.zpowers g = Subgroup.zpowers (a • g) := by
  ext y
  rw [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
    exact ⟨k, (smul_zpow' a g k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨g ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, smul_zpow' a g k⟩

section PrimeParts

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [Finite G]

/-- The `p`-power part of a positive integer. -/
def primePowerPart (p n : ℕ) : ℕ :=
  p ^ n.factorization p

/-- The factor of a positive integer prime to `p`. -/
def primeToPart (p n : ℕ) : ℕ :=
  n / primePowerPart p n

omit [Fact p.Prime] in
theorem primePowerPart_mul_primeToPart (n : ℕ) :
    primePowerPart p n * primeToPart p n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n p

theorem primePowerPart_pos (n : ℕ) :
    0 < primePowerPart p n :=
  pow_pos (Fact.out : p.Prime).pos _

omit [Fact p.Prime] in
theorem primePowerPart_dvd (n : ℕ) :
    primePowerPart p n ∣ n :=
  Nat.ordProj_dvd n p

omit [Fact p.Prime] in
theorem primeToPart_pos {n : ℕ} (hn : n ≠ 0) :
    0 < primeToPart p n := by
  exact Nat.ordCompl_pos p hn

theorem prime_coprime_primeToPart {n : ℕ} (hn : n ≠ 0) :
    p.Coprime (primeToPart p n) :=
  Nat.coprime_ordCompl Fact.out hn

theorem primePowerPart_coprime_primeToPart {n : ℕ} (hn : n ≠ 0) :
    (primePowerPart p n).Coprime (primeToPart p n) := by
  exact (prime_coprime_primeToPart (p := p) hn).pow_left _

/-- The part of an element whose order is prime to `p`. -/
def pRegularPart (p : ℕ) (g : G) : G :=
  g ^ primePowerPart p (orderOf g)

/-- The part of an element whose order is a power of `p`. -/
def pPrimaryPart (p : ℕ) (g : G) : G :=
  g ^ primeToPart p (orderOf g)

omit [Finite G] in
theorem orderOf_pRegularPart (g : G) :
    orderOf (pRegularPart p g) = primeToPart p (orderOf g) := by
  change
    orderOf (g ^ primePowerPart p (orderOf g)) =
      primeToPart p (orderOf g)
  exact
    orderOf_pow_of_dvd
      (x := g)
      (primePowerPart_pos (p := p) (orderOf g)).ne'
      (primePowerPart_dvd (p := p) (orderOf g))

omit [Fact p.Prime] in
theorem orderOf_pPrimaryPart (g : G) :
    orderOf (pPrimaryPart p g) = primePowerPart p (orderOf g) := by
  have horder : orderOf g ≠ 0 :=
    orderOf_pos g |>.ne'
  change
    orderOf (g ^ primeToPart p (orderOf g)) =
      primePowerPart p (orderOf g)
  rw [orderOf_pow_of_dvd
    (primeToPart_pos (p := p) horder).ne'
    (Nat.ordCompl_dvd (orderOf g) p)]
  calc
    orderOf g / primeToPart p (orderOf g) =
        (primePowerPart p (orderOf g) *
            primeToPart p (orderOf g)) /
          primeToPart p (orderOf g) :=
      congrArg
        (fun n => n / primeToPart p (orderOf g))
        (primePowerPart_mul_primeToPart (p := p) (orderOf g)).symm
    _ = primePowerPart p (orderOf g) :=
      Nat.mul_div_left _
        (primeToPart_pos (p := p) horder)

omit [Fact p.Prime] in
theorem zpowers_pPrimaryPart_isPGroup (g : G) :
    IsPGroup p (Subgroup.zpowers (pPrimaryPart p g)) := by
  apply IsPGroup.of_card
  rw [Nat.card_zpowers, orderOf_pPrimaryPart]
  rfl

theorem pRegularPart_order_coprime (g : G) :
    p.Coprime (orderOf (pRegularPart p g)) := by
  simpa only [orderOf_pRegularPart] using
    prime_coprime_primeToPart (p := p) (orderOf_pos g).ne'

theorem pRegularPart_gcdA_mul_pPrimaryPart_gcdB (g : G) :
    (pRegularPart p g) ^
          Nat.gcdA (primePowerPart p (orderOf g))
            (primeToPart p (orderOf g)) *
        (pPrimaryPart p g) ^
          Nat.gcdB (primePowerPart p (orderOf g))
            (primeToPart p (orderOf g)) =
      g := by
  let q := primePowerPart p (orderOf g)
  let m := primeToPart p (orderOf g)
  have hcoprime : q.Coprime m :=
    primePowerPart_coprime_primeToPart
      (p := p) (orderOf_pos g).ne'
  have hbezout :
      (1 : ℤ) =
        (q : ℤ) * Nat.gcdA q m +
          (m : ℤ) * Nat.gcdB q m := by
    simpa only [hcoprime.gcd_eq_one, Nat.cast_one] using
      Nat.gcd_eq_gcd_ab q m
  calc
    (pRegularPart p g) ^ Nat.gcdA q m *
          (pPrimaryPart p g) ^ Nat.gcdB q m =
        (g ^ (q : ℤ)) ^ Nat.gcdA q m *
          (g ^ (m : ℤ)) ^ Nat.gcdB q m := by
      simp only [pRegularPart, pPrimaryPart, q, m, zpow_natCast]
    _ = g ^ ((q : ℤ) * Nat.gcdA q m) *
          g ^ ((m : ℤ) * Nat.gcdB q m) := by
      rw [zpow_mul, zpow_mul]
    _ = g ^ ((q : ℤ) * Nat.gcdA q m +
          (m : ℤ) * Nat.gcdB q m) := by
      rw [zpow_add]
    _ = g := by
      rw [← hbezout, zpow_one]

omit [Fact p.Prime] [Finite G] in
theorem pRegularPart_commute_pPrimaryPart (g : G) :
    Commute (pRegularPart p g) (pPrimaryPart p g) := by
  apply Commute.pow_pow (Commute.refl g)

end PrimeParts

section FixedPointReduction

open Function MulAction

variable {p : ℕ} [Fact p.Prime]
variable {G X : Type} [Group G] [Finite G]
variable [MulAction G X] [Finite X]

omit [Fact p.Prime] [Finite G] [Finite X] in
theorem pRegularPart_smul_eq_self_of_smul_eq_self
    (g : G) (a : X) (ha : g • a = a) :
    pRegularPart p g • a = a := by
  apply smul_eq_self_of_mem_zpowers
    (Subgroup.npow_mem_zpowers g
      (primePowerPart p (orderOf g)))
  exact ha

omit [Fact p.Prime] [Finite G] [Finite X] in
theorem pPrimaryPart_smul_eq_self_of_smul_eq_self
    (g : G) (a : X) (ha : g • a = a) :
    pPrimaryPart p g • a = a := by
  apply smul_eq_self_of_mem_zpowers
    (Subgroup.npow_mem_zpowers g
      (primeToPart p (orderOf g)))
  exact ha

omit [Finite X] in
theorem smul_eq_self_of_pRegularPart_and_pPrimaryPart
    (g : G) (a : X)
    (hregular : pRegularPart p g • a = a)
    (hprimary : pPrimaryPart p g • a = a) :
    g • a = a := by
  let q := primePowerPart p (orderOf g)
  let m := primeToPart p (orderOf g)
  let u := Nat.gcdA q m
  let v := Nat.gcdB q m
  have hregular' : (pRegularPart p g) ^ u • a = a :=
    smul_eq_self_of_mem_zpowers
      (Subgroup.zpow_mem_zpowers (pRegularPart p g) u)
      hregular
  have hprimary' : (pPrimaryPart p g) ^ v • a = a :=
    smul_eq_self_of_mem_zpowers
      (Subgroup.zpow_mem_zpowers (pPrimaryPart p g) v)
      hprimary
  rw [← pRegularPart_gcdA_mul_pPrimaryPart_gcdB (p := p) g,
    mul_smul, hprimary', hregular']

/-- For a finite `G`-set, replacing an element by its prime-to-`p`
part does not change its number of fixed points modulo `p`. -/
theorem fixedPointCard_modEq_pRegularPart (g : G) :
    Nat.card (fixedPoints (g • · : X → X)) ≡
      Nat.card
        (fixedPoints (pRegularPart p g • · : X → X)) [MOD p] := by
  classical
  let y := pRegularPart p g
  let x := pPrimaryPart p g
  let P := Subgroup.zpowers x
  let Y := fixedPoints (y • · : X → X)
  have hcommute (a : P) : Commute y a.1 := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
    rw [← hk]
    exact (pRegularPart_commute_pPrimaryPart (p := p) g).zpow_right k
  letI : MulAction P Y := {
    smul := fun a z =>
      ⟨a.1 • z.1, by
        have hz : y • z.1 = z.1 := z.2
        change y • (a.1 • z.1) = a.1 • z.1
        rw [← mul_smul, (hcommute a).eq, mul_smul, hz]⟩
    one_smul := fun z => by
      apply Subtype.ext
      exact one_smul G z.1
    mul_smul := fun a b z => by
      apply Subtype.ext
      exact mul_smul (a : G) (b : G) z.1 }
  let e :
      MulAction.fixedPoints P Y ≃
        fixedPoints (g • · : X → X) := {
    toFun := fun z =>
      ⟨z.1.1, by
        have hx : x • z.1.1 = z.1.1 := by
          let xp : P :=
            ⟨x, Subgroup.mem_zpowers x⟩
          exact congrArg Subtype.val (z.2 xp)
        exact smul_eq_self_of_pRegularPart_and_pPrimaryPart
          (p := p) g z.1.1 z.1.2 hx⟩
    invFun := fun z =>
      ⟨⟨z.1,
          pRegularPart_smul_eq_self_of_smul_eq_self
            (p := p) g z.1 z.2⟩,
        by
          intro a
          apply Subtype.ext
          exact smul_eq_self_of_mem_zpowers a.2
            (pPrimaryPart_smul_eq_self_of_smul_eq_self
              (p := p) g z.1 z.2)⟩
    left_inv := fun z => by
      apply Subtype.ext
      rfl
    right_inv := fun z => by
      apply Subtype.ext
      rfl }
  have hmod :=
    (zpowers_pPrimaryPart_isPGroup (p := p) g).card_modEq_card_fixedPoints Y
  rw [Nat.card_congr e] at hmod
  simpa only [Y, y] using hmod.symm

theorem cosetMark_modEq_pRegularPart
    (H : Subgroup G) (g : G) :
    cosetMark H g ≡ cosetMark H (pRegularPart p g) [MOD p] :=
  fixedPointCard_modEq_pRegularPart
    (p := p) (X := RightCoset H) g

end FixedPointReduction

section CosetMarkConjugacy

open Function

variable {G X : Type} [Group G] [MulAction G X]

/-- Conjugation transports fixed points in any group action. -/
def conjugateFixedPointsEquiv (x g : G) :
    fixedPoints (g • · : X → X) ≃
      fixedPoints ((x * g * x⁻¹) • · : X → X) where
  toFun q :=
    ⟨x • q.1, by
      have hq : g • q.1 = q.1 := q.2
      change
        (x * g * x⁻¹) • (x • q.1) = x • q.1
      simp only [mul_smul, inv_smul_smul, hq]⟩
  invFun q :=
    ⟨x⁻¹ • q.1, by
      have hq := congrArg (x⁻¹ • ·) q.2
      change g • (x⁻¹ • q.1) = x⁻¹ • q.1
      simpa only [mul_smul, inv_smul_smul] using hq⟩
  left_inv q := by
    apply Subtype.ext
    exact inv_smul_smul x q.1
  right_inv q := by
    apply Subtype.ext
    exact smul_inv_smul x q.1

theorem cosetMark_conjugate
    (H : Subgroup G) (x g : G) :
    cosetMark H (x * g * x⁻¹) = cosetMark H g := by
  unfold cosetMark
  exact Nat.card_congr
    (conjugateFixedPointsEquiv
      (X := RightCoset H) x g).symm

theorem cosetMark_eq_of_zpowers_eq
    (H : Subgroup G) {g h : G}
    (hz : Subgroup.zpowers g = Subgroup.zpowers h) :
    cosetMark H g = cosetMark H h := by
  unfold cosetMark
  apply Nat.card_congr
  let e :
      fixedPoints (g • · : RightCoset H → RightCoset H) ≃
        fixedPoints (h • · : RightCoset H → RightCoset H) := {
    toFun := fun q =>
      ⟨q.1, smul_eq_self_of_mem_zpowers
        (show h ∈ Subgroup.zpowers g by
          rw [hz]
          exact Subgroup.mem_zpowers h)
        q.2⟩
    invFun := fun q =>
      ⟨q.1, smul_eq_self_of_mem_zpowers
        (show g ∈ Subgroup.zpowers h by
          rw [← hz]
          exact Subgroup.mem_zpowers g)
        q.2⟩
    left_inv := fun q => Subtype.ext rfl
    right_inv := fun q => Subtype.ext rfl }
  exact e

end CosetMarkConjugacy

section PRegularCyclicClasses

open scoped Pointwise

variable {p : ℕ}
variable {G : Type} [Group G] [Fintype G]

/-- A cyclic subgroup whose order is prime to `p`. -/
abbrev PRegularCyclicSubgroup (p : ℕ) (G : Type)
    [Group G] :=
  {C : CyclicSubgroup G // p.Coprime (Nat.card C.1)}

noncomputable instance :
    MulAction (ConjAct G) (PRegularCyclicSubgroup p G) where
  smul g C :=
    ⟨⟨g • C.1.1, by
        letI : IsCyclic C.1.1 := C.1.2
        let e : C.1.1 ≃* (g • C.1.1 : Subgroup G) :=
          Subgroup.equivSMul g C.1.1
        exact isCyclic_of_surjective
          e e.surjective⟩,
      by
        rw [← Nat.card_congr
          (Subgroup.equivSMul g C.1.1).toEquiv]
        exact C.2⟩
  one_smul C :=
    Subtype.ext (Subtype.ext (one_smul (ConjAct G) C.1.1))
  mul_smul g h C :=
    Subtype.ext (Subtype.ext (mul_smul g h C.1.1))

/-- Conjugacy classes of cyclic subgroups of order prime to `p`. -/
abbrev PRegularCyclicClass (p : ℕ) (G : Type)
    [Group G] :=
  MulAction.orbitRel.Quotient
    (ConjAct G) (PRegularCyclicSubgroup p G)

noncomputable instance :
    Fintype (PRegularCyclicClass p G) :=
  Fintype.ofFinite _

noncomputable instance :
    DecidableEq (PRegularCyclicClass p G) :=
  Classical.decEq _

/-- A fixed representative of a conjugacy class of `p`-regular cyclic
subgroups. -/
noncomputable def pRegularClassRepresentative
    (c : PRegularCyclicClass p G) :
    PRegularCyclicSubgroup p G :=
  Quotient.out c

omit [Fintype G] in
@[simp]
theorem pRegularClassRepresentative_mk
    (c : PRegularCyclicClass p G) :
    Quotient.mk'' (pRegularClassRepresentative c) = c :=
  Quotient.out_eq c

/-- A fixed generator of a cyclic subgroup. -/
noncomputable def cyclicSubgroupGenerator
    (C : CyclicSubgroup G) : G :=
  Classical.choose
    ((Subgroup.isCyclic_iff_exists_zpowers_eq_top C.1).mp C.2)

omit [Fintype G] in
theorem zpowers_cyclicSubgroupGenerator
    (C : CyclicSubgroup G) :
    Subgroup.zpowers (cyclicSubgroupGenerator C) = C.1 :=
  Classical.choose_spec
    ((Subgroup.isCyclic_iff_exists_zpowers_eq_top C.1).mp C.2)

omit [Fintype G] in
theorem cyclicSubgroupGenerator_mem
    (C : CyclicSubgroup G) :
    cyclicSubgroupGenerator C ∈ C.1 := by
  rw [← zpowers_cyclicSubgroupGenerator C]
  exact Subgroup.mem_zpowers _

/-- The chosen generator attached to a `p`-regular cyclic conjugacy
class. -/
noncomputable def pRegularClassGenerator
    (c : PRegularCyclicClass p G) : G :=
  cyclicSubgroupGenerator (pRegularClassRepresentative c).1

omit [Fintype G] in
theorem zpowers_pRegularClassGenerator
    (c : PRegularCyclicClass p G) :
    Subgroup.zpowers (pRegularClassGenerator c) =
      (pRegularClassRepresentative c).1.1 :=
  zpowers_cyclicSubgroupGenerator _

omit [Fintype G] in
theorem cosetMark_pRegularClassGenerator_eq
    (H : Subgroup G)
    (C D : PRegularCyclicSubgroup p G)
    (hclass :
      (Quotient.mk'' C : PRegularCyclicClass p G) =
        Quotient.mk'' D) :
    cosetMark H (cyclicSubgroupGenerator C.1) =
      cosetMark H (cyclicSubgroupGenerator D.1) := by
  obtain ⟨a, ha⟩ := Quotient.exact hclass
  have hsub :
      a • D.1.1 = C.1.1 := by
    exact congrArg (fun E :
      PRegularCyclicSubgroup p G => E.1.1) ha
  have hzconjugate :
      Subgroup.zpowers
          (a • cyclicSubgroupGenerator D.1) =
        C.1.1 := by
    rw [← hsub, ← zpowers_cyclicSubgroupGenerator D.1,
      smul_zpowers_eq_local]
    all_goals rfl
  let x : G := ConjAct.ofConjAct a
  calc
    cosetMark H (cyclicSubgroupGenerator C.1) =
        cosetMark H
          (a • cyclicSubgroupGenerator D.1) :=
      cosetMark_eq_of_zpowers_eq H
        ((zpowers_cyclicSubgroupGenerator C.1).trans
          hzconjugate.symm)
    _ = cosetMark H
          (x * cyclicSubgroupGenerator D.1 * x⁻¹) := by
      rfl
    _ = cosetMark H
          (cyclicSubgroupGenerator D.1) :=
      cosetMark_conjugate H x _

end PRegularCyclicClasses

section PLocalSubgroups

open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [Fintype G]

/-- The exact properties of a Sylow preimage in the normalizer of a cyclic
subgroup that are used by the local mark argument. -/
structure PLocalSubgroupData (p : ℕ) (C : CyclicSubgroup G) where
  subgroup : Subgroup G
  cyclic_le : C.1 ≤ subgroup
  le_normalizer : subgroup ≤ Subgroup.normalizer C.1
  normal : (C.1.subgroupOf subgroup).Normal
  quotient_isPGroup :
    @IsPGroup p (subgroup ⧸ C.1.subgroupOf subgroup)
      (@QuotientGroup.Quotient.group subgroup _ _
        normal)
  relIndex_not_dvd :
    ¬p ∣ subgroup.relIndex (Subgroup.normalizer C.1)

omit [Fact p.Prime] [Fintype G] in
/-- The cyclic-by-`p` witness underlying local subgroup data. -/
def PLocalSubgroupData.cyclicByPWitness
    {C : CyclicSubgroup G} (d : PLocalSubgroupData p C) :
    CyclicByPWitness p d.subgroup := by
  let e :
      C.1.subgroupOf d.subgroup ≃* C.1 :=
    Subgroup.subgroupOfEquivOfLe d.cyclic_le
  letI : IsCyclic C.1 := C.2
  have hcyclic : IsCyclic (C.1.subgroupOf d.subgroup) :=
    e.isCyclic.mpr inferInstance
  exact {
    cyclicSubgroup := C.1.subgroupOf d.subgroup
    normal := d.normal
    cyclic := hcyclic
    quotient_isPGroup := d.quotient_isPGroup }

/-- Pulling a Sylow subgroup of `N_G(C) / C` back to the normalizer gives
local subgroup data. -/
theorem exists_pLocalSubgroupData (C : CyclicSubgroup G) :
    Nonempty (PLocalSubgroupData p C) := by
  classical
  let N : Subgroup G := Subgroup.normalizer C.1
  let A : Subgroup N := C.1.subgroupOf N
  letI : A.Normal := Subgroup.normal_in_normalizer
  let q : N →* N ⧸ A := QuotientGroup.mk' A
  let P : Sylow p (N ⧸ A) := Sylow.nonempty.some
  let B : Subgroup N := (P : Subgroup (N ⧸ A)).comap q
  let H : Subgroup G := B.map N.subtype
  have hAB : A ≤ B := by
    intro a ha
    change q a ∈ P
    have hqa : q a = 1 :=
      (QuotientGroup.eq_one_iff a).mpr ha
    rw [hqa]
    exact P.one_mem
  have hCH : C.1 ≤ H := by
    intro c hc
    let n : N := ⟨c, C.1.le_normalizer hc⟩
    have hnA : n ∈ A := hc
    exact ⟨n, hAB hnA, rfl⟩
  have hHN : H ≤ N := by
    rintro h ⟨n, _hnB, rfl⟩
    exact n.2
  have hnormal : (C.1.subgroupOf H).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hHN
  letI : (C.1.subgroupOf H).Normal := hnormal
  have hquotient :
      IsPGroup p (H ⧸ C.1.subgroupOf H) := by
    intro z
    obtain ⟨h, rfl⟩ :=
      QuotientGroup.mk'_surjective (C.1.subgroupOf H) z
    obtain ⟨n, hnB, hn⟩ := h.2
    obtain ⟨k, hk⟩ := P.isPGroup ⟨q n, hnB⟩
    refine ⟨k, ?_⟩
    rw [← map_pow]
    apply
      (QuotientGroup.eq_one_iff
        (h ^ p ^ k)).mpr
    change (h.1 ^ p ^ k : G) ∈ C.1
    rw [← hn]
    change (n.1 ^ p ^ k : G) ∈ C.1
    have hk' : (q n) ^ p ^ k = 1 :=
      congrArg Subtype.val hk
    have hnA : n ^ p ^ k ∈ A :=
      (QuotientGroup.eq_one_iff (n ^ p ^ k)).mp
        (by
          change q (n ^ p ^ k) = 1
          rw [map_pow]
          exact hk')
    exact hnA
  have hrelIndex :
      H.relIndex N = P.index := by
    have htop :
        (⊤ : Subgroup N).map N.subtype = N := by
      ext g
      constructor
      · rintro ⟨n, _hn, rfl⟩
        exact n.2
      · intro hg
        exact ⟨⟨g, hg⟩, trivial, rfl⟩
    calc
      H.relIndex N =
          (B.map N.subtype).relIndex
            ((⊤ : Subgroup N).map N.subtype) := by
        rw [show H = B.map N.subtype by rfl,
          htop]
      _ = B.relIndex ⊤ :=
        Subgroup.relIndex_map_map_of_injective
          B ⊤ N.subtype_injective
      _ = B.index := B.relIndex_top_right
      _ = P.index :=
        P.index_comap_of_surjective
          (QuotientGroup.mk'_surjective A)
  exact ⟨{
    subgroup := H
    cyclic_le := hCH
    le_normalizer := hHN
    normal := hnormal
    quotient_isPGroup := hquotient
    relIndex_not_dvd := by
      rw [hrelIndex]
      exact P.not_dvd_index }⟩

/-- A nonzero mark supplies a conjugate of the marked element lying in the
subgroup. -/
theorem exists_conjugate_mem_of_cosetMark_ne_zero
    (H : Subgroup G) (g : G) (hmark : cosetMark H g ≠ 0) :
    ∃ x : G, x * g * x⁻¹ ∈ H := by
  have hcard :
      0 < Nat.card {x : G // x * g * x⁻¹ ∈ H} := by
    rw [card_conjugates_eq_card_mul_cosetMark]
    exact Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero hmark)
  letI : Nonempty {x : G // x * g * x⁻¹ ∈ H} :=
    (Nat.card_pos_iff.mp hcard).1
  exact ⟨(Classical.arbitrary
      {x : G // x * g * x⁻¹ ∈ H}).1,
    (Classical.arbitrary
      {x : G // x * g * x⁻¹ ∈ H}).2⟩

omit [Fact p.Prime] [Fintype G] in
/-- In local subgroup data, a conjugate of a generator of a `p`-regular
cyclic subgroup can lie in the local subgroup only if it already lies in
the cyclic kernel. -/
theorem PLocalSubgroupData.conjugate_generator_mem_cyclic
    {C : CyclicSubgroup G} (d : PLocalSubgroupData p C)
    (D : PRegularCyclicSubgroup p G) (x : G)
    (hmem :
      x * cyclicSubgroupGenerator D.1 * x⁻¹ ∈ d.subgroup) :
    x * cyclicSubgroupGenerator D.1 * x⁻¹ ∈ C.1 := by
  let e : G :=
    x * cyclicSubgroupGenerator D.1 * x⁻¹
  let eH : d.subgroup := ⟨e, hmem⟩
  letI : (C.1.subgroupOf d.subgroup).Normal := d.normal
  let q :
      d.subgroup →*
        d.subgroup ⧸ C.1.subgroupOf d.subgroup :=
    QuotientGroup.mk' _
  obtain ⟨k, hk⟩ := d.quotient_isPGroup (q eH)
  have hdivp :
      orderOf (q eH) ∣ p ^ k :=
    (orderOf_dvd_iff_pow_eq_one).mpr hk
  have horderGenerator :
      orderOf (cyclicSubgroupGenerator D.1) =
        Nat.card D.1.1 := by
    rw [← Nat.card_zpowers,
      zpowers_cyclicSubgroupGenerator]
  have hsemiconj :
      SemiconjBy x (cyclicSubgroupGenerator D.1) e := by
    dsimp [e, SemiconjBy]
    group
  have horderE :
      orderOf e = Nat.card D.1.1 :=
    (SemiconjBy.orderOf_eq x hsemiconj).symm.trans
      horderGenerator
  have horderEH :
      orderOf eH = Nat.card D.1.1 := by
    rw [← horderE]
    exact (Subgroup.orderOf_mk e hmem)
  have hdivD :
      orderOf (q eH) ∣ Nat.card D.1.1 :=
    (orderOf_map_dvd q eH).trans
      (by rw [horderEH])
  have horderQuotient :
      orderOf (q eH) = 1 :=
    Nat.eq_one_of_dvd_coprimes
      (D.2.symm.pow_right k) hdivD hdivp
  have hqone : q eH = 1 :=
    orderOf_eq_one_iff.mp horderQuotient
  exact (QuotientGroup.eq_one_iff eH).mp hqone

omit [Fact p.Prime] in
/-- A nonzero local mark forces the conjugacy class's cyclic subgroup into
the cyclic kernel. -/
theorem PLocalSubgroupData.conjugate_cyclic_le_of_mark_ne_zero
    {C : CyclicSubgroup G} (d : PLocalSubgroupData p C)
    (D : PRegularCyclicSubgroup p G)
    (hmark :
      cosetMark d.subgroup
        (cyclicSubgroupGenerator D.1) ≠ 0) :
    ∃ x : G,
      (MulAut.conj x) • D.1.1 ≤ C.1 := by
  obtain ⟨x, hx⟩ :=
    exists_conjugate_mem_of_cosetMark_ne_zero
      d.subgroup (cyclicSubgroupGenerator D.1) hmark
  refine ⟨x, ?_⟩
  have hgenerator :=
    d.conjugate_generator_mem_cyclic D x hx
  have hz :
      Subgroup.zpowers
          (x * cyclicSubgroupGenerator D.1 * x⁻¹) =
        (MulAut.conj x) • D.1.1 := by
    rw [← zpowers_cyclicSubgroupGenerator D.1,
      smul_zpowers_eq_local]
    all_goals rfl
  rw [← hz]
  exact Subgroup.zpowers_le.mpr hgenerator

omit [Fact p.Prime] in
/-- The order of a `p`-regular cyclic subgroup whose generator has nonzero
local mark is no larger than the kernel order. -/
theorem PLocalSubgroupData.card_le_of_mark_ne_zero
    {C : CyclicSubgroup G} (d : PLocalSubgroupData p C)
    (D : PRegularCyclicSubgroup p G)
    (hmark :
      cosetMark d.subgroup
        (cyclicSubgroupGenerator D.1) ≠ 0) :
    Nat.card D.1.1 ≤ Nat.card C.1 := by
  obtain ⟨x, hx⟩ :=
    d.conjugate_cyclic_le_of_mark_ne_zero D hmark
  calc
    Nat.card D.1.1 =
        Nat.card ((MulAut.conj x) • D.1.1 : Subgroup G) :=
      Nat.card_congr
        (Subgroup.equivSMul (MulAut.conj x) D.1.1).toEquiv
    _ ≤ Nat.card C.1 :=
      Subgroup.card_le_of_le hx

omit [Fact p.Prime] in
/-- At equal cyclic orders, a nonzero local mark forces equality of the
two cyclic conjugacy classes. -/
theorem PLocalSubgroupData.class_eq_of_card_eq_of_mark_ne_zero
    {C : CyclicSubgroup G} (d : PLocalSubgroupData p C)
    (hC : p.Coprime (Nat.card C.1))
    (D : PRegularCyclicSubgroup p G)
    (hcard : Nat.card D.1.1 = Nat.card C.1)
    (hmark :
      cosetMark d.subgroup
        (cyclicSubgroupGenerator D.1) ≠ 0) :
    (Quotient.mk'' D :
        PRegularCyclicClass p G) =
      Quotient.mk'' (⟨C, hC⟩ :
        PRegularCyclicSubgroup p G) := by
  obtain ⟨x, hx⟩ :=
    d.conjugate_cyclic_le_of_mark_ne_zero D hmark
  have hconjugateCard :
      Nat.card ((MulAut.conj x) • D.1.1 : Subgroup G) =
        Nat.card C.1 := by
    rw [← Nat.card_congr
      (Subgroup.equivSMul (MulAut.conj x) D.1.1).toEquiv]
    exact hcard
  have heq :
      (MulAut.conj x) • D.1.1 = C.1 :=
    Subgroup.eq_of_le_of_card_ge hx hconjugateCard.ge
  symm
  apply Quotient.sound
  refine ⟨ConjAct.toConjAct x, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change (ConjAct.toConjAct x) • D.1.1 = C.1
  have hactions :
      (ConjAct.toConjAct x) • D.1.1 =
        (MulAut.conj x) • D.1.1 := by
    rw [Subgroup.pointwise_smul_def,
      Subgroup.pointwise_smul_def]
    congr 1
  exact hactions.trans heq

omit [Fact p.Prime] in
/-- The diagonal local mark is the relative index in the normalizer. -/
theorem PLocalSubgroupData.cosetMark_generator_eq_relIndex
    (C : PRegularCyclicSubgroup p G)
    (d : PLocalSubgroupData p C.1) :
    cosetMark d.subgroup
        (cyclicSubgroupGenerator C.1) =
      d.subgroup.relIndex
        (Subgroup.normalizer (C.1.1 : Set G)) := by
  let z := cyclicSubgroupGenerator C.1
  let N : Subgroup G :=
    Subgroup.normalizer (C.1.1 : Set G)
  have hset :
      {x : G | x * z * x⁻¹ ∈ d.subgroup} =
        (N : Set G) := by
    ext x
    constructor
    · intro hx
      have hle :
          (MulAut.conj x) • C.1.1 ≤ C.1.1 :=
        by
          have h :=
            d.conjugate_generator_mem_cyclic C x hx
          have hz :
              Subgroup.zpowers
                  (x * cyclicSubgroupGenerator C.1 * x⁻¹) =
                (MulAut.conj x) • C.1.1 := by
            rw [← zpowers_cyclicSubgroupGenerator C.1,
              smul_zpowers_eq_local]
            all_goals rfl
          rw [← hz]
          exact Subgroup.zpowers_le.mpr h
      have hcard :
          Nat.card
              ((MulAut.conj x) • C.1.1 : Subgroup G) =
            Nat.card C.1.1 :=
        Nat.card_congr
          (Subgroup.equivSMul
            (MulAut.conj x) C.1.1).toEquiv |>.symm
      have heq :
          (MulAut.conj x) • C.1.1 = C.1.1 :=
        Subgroup.eq_of_le_of_card_ge hle hcard.ge
      exact
        Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq
    · intro hx
      have heq :
          (MulAut.conj x) • C.1.1 = C.1.1 :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp hx
      have hzmem :
          (MulAut.conj x)
              (cyclicSubgroupGenerator C.1) ∈
            (MulAut.conj x) • C.1.1 :=
        Subgroup.smul_mem_pointwise_smul
          (cyclicSubgroupGenerator C.1)
          (MulAut.conj x) C.1.1
          (cyclicSubgroupGenerator_mem C.1)
      rw [heq] at hzmem
      exact d.cyclic_le (by simpa [z, MulAut.conj_apply] using hzmem)
  have hcard :
      Nat.card
          {x : G // x * z * x⁻¹ ∈ d.subgroup} =
        Nat.card N :=
    Nat.card_congr (Set.equivOfEq hset)
  have hmarkProduct :
      Nat.card d.subgroup *
          cosetMark d.subgroup z =
        Nat.card N :=
    (card_conjugates_eq_card_mul_cosetMark
      d.subgroup z).symm.trans hcard
  let K : Subgroup N :=
    d.subgroup.subgroupOf N
  have hindexProduct := K.card_mul_index
  have hcardK :
      Nat.card K = Nat.card d.subgroup :=
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe
        d.le_normalizer).toEquiv
  have hindexProduct' :
      Nat.card d.subgroup *
          d.subgroup.relIndex N =
        Nat.card N := by
    rw [← hcardK]
    exact hindexProduct
  exact Nat.mul_left_cancel Nat.card_pos
    (hmarkProduct.trans hindexProduct'.symm)

end PLocalSubgroups

section PLocalMarkMatrix

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [Fintype G]

/-- A fixed Sylow-preimage subgroup for each conjugacy class of
`p`-regular cyclic subgroups. -/
noncomputable def pLocalData
    (c : PRegularCyclicClass p G) :
    PLocalSubgroupData p
      (pRegularClassRepresentative c).1 :=
  Classical.choice
    (exists_pLocalSubgroupData
      (p := p) (pRegularClassRepresentative c).1)

/-- The order attached to a `p`-regular cyclic conjugacy class. -/
noncomputable def pRegularClassCard
    (c : PRegularCyclicClass p G) : ℕ :=
  Nat.card (pRegularClassRepresentative c).1.1

/-- The local mark matrix modulo `p`: rows are `p`-regular cyclic classes
and columns are their chosen Sylow-preimage subgroups. -/
noncomputable def pLocalMarkMatrix :
    Matrix (PRegularCyclicClass p G)
      (PRegularCyclicClass p G) (ZMod p) :=
  fun row column =>
    (cosetMark (pLocalData column).subgroup
      (pRegularClassGenerator row) : ZMod p)

theorem pLocalMarkMatrix_blockTriangular :
    Matrix.BlockTriangular
      (pLocalMarkMatrix (p := p) (G := G))
      (pRegularClassCard (p := p) (G := G)) := by
  intro row column hcard
  have hmark :
      cosetMark (pLocalData column).subgroup
          (pRegularClassGenerator row) = 0 := by
    by_contra hne
    have hle :=
      (pLocalData column).card_le_of_mark_ne_zero
        (pRegularClassRepresentative row) hne
    exact (not_lt_of_ge hle) hcard
  simp only [pLocalMarkMatrix, hmark, Nat.cast_zero]

theorem pLocalMarkMatrix_eq_zero_of_same_card_of_ne
    (row column : PRegularCyclicClass p G)
    (hcard :
      pRegularClassCard row =
        pRegularClassCard column)
    (hne : row ≠ column) :
    pLocalMarkMatrix row column = 0 := by
  have hmark :
      cosetMark (pLocalData column).subgroup
          (pRegularClassGenerator row) = 0 := by
    by_contra hmark
    have hclass :=
      (pLocalData column).class_eq_of_card_eq_of_mark_ne_zero
        (pRegularClassRepresentative column).2
        (pRegularClassRepresentative row)
        hcard hmark
    apply hne
    have hrepresentative :
        (⟨(pRegularClassRepresentative column).1,
            (pRegularClassRepresentative column).2⟩ :
          PRegularCyclicSubgroup p G) =
        pRegularClassRepresentative column :=
      Subtype.ext rfl
    rw [hrepresentative] at hclass
    exact (pRegularClassRepresentative_mk row).symm.trans
      (hclass.trans
        (pRegularClassRepresentative_mk column))
  simp only [pLocalMarkMatrix, hmark, Nat.cast_zero]

theorem pLocalMarkMatrix_diagonal
    (c : PRegularCyclicClass p G) :
    pLocalMarkMatrix c c =
      ((pLocalData c).subgroup.relIndex
        (Subgroup.normalizer
          ((pRegularClassRepresentative c).1.1 : Set G)) :
        ZMod p) := by
  change
    (cosetMark (pLocalData c).subgroup
        (cyclicSubgroupGenerator
          (pRegularClassRepresentative c).1) :
      ZMod p) = _
  rw [(pLocalData c).cosetMark_generator_eq_relIndex
    (pRegularClassRepresentative c)]

theorem pLocalMarkMatrix_diagonal_ne_zero
    (c : PRegularCyclicClass p G) :
    pLocalMarkMatrix c c ≠ 0 := by
  rw [pLocalMarkMatrix_diagonal]
  intro hzero
  apply (pLocalData c).relIndex_not_dvd
  exact
    (ZMod.natCast_eq_zero_iff _ _).mp hzero

theorem pLocalMarkMatrix_toSquareBlock_eq_diagonal
    (k : ℕ) :
    (pLocalMarkMatrix (p := p) (G := G)).toSquareBlock
        (pRegularClassCard (p := p) (G := G)) k =
      Matrix.diagonal
        (fun c :
          {c : PRegularCyclicClass p G //
            pRegularClassCard c = k} =>
          pLocalMarkMatrix c.1 c.1) := by
  classical
  ext row column
  by_cases h : row = column
  · subst column
    change pLocalMarkMatrix row.1 row.1 =
      Matrix.diagonal
        (fun c :
          {c : PRegularCyclicClass p G //
            pRegularClassCard c = k} =>
          pLocalMarkMatrix c.1 c.1) row row
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h]
    exact pLocalMarkMatrix_eq_zero_of_same_card_of_ne
      row.1 column.1 (row.2.trans column.2.symm)
      (fun heq => h (Subtype.ext heq))

theorem pLocalMarkMatrix_det_ne_zero :
    (pLocalMarkMatrix (p := p) (G := G)).det ≠ 0 := by
  classical
  rw [(pLocalMarkMatrix_blockTriangular
    (p := p) (G := G)).det]
  rw [Finset.prod_ne_zero_iff]
  intro k _hk
  rw [pLocalMarkMatrix_toSquareBlock_eq_diagonal,
    Matrix.det_diagonal]
  rw [Finset.prod_ne_zero_iff]
  intro c _hc
  exact pLocalMarkMatrix_diagonal_ne_zero c.1

/-- The `p`-regular cyclic class generated by the prime-to-`p` part of an
element. -/
noncomputable def pRegularClassOfElement (g : G) :
    PRegularCyclicClass p G :=
  Quotient.mk''
    (⟨cyclicSubgroupOfElement (pRegularPart p g), by
      change
        p.Coprime
          (Nat.card
            (Subgroup.zpowers (pRegularPart p g)))
      rw [Nat.card_zpowers]
      exact pRegularPart_order_coprime (p := p) g⟩ :
      PRegularCyclicSubgroup p G)

/-- Coefficients obtained by applying the inverse local mark matrix to the
constant vector. -/
noncomputable def pLocalMarkCoefficients :
    PRegularCyclicClass p G → ZMod p :=
  Matrix.mulVec
    (pLocalMarkMatrix (p := p) (G := G))⁻¹
    (fun _ => 1)

theorem pLocalMarkMatrix_mulVec_coefficients
    (row : PRegularCyclicClass p G) :
    ∑ column : PRegularCyclicClass p G,
        pLocalMarkMatrix row column *
          pLocalMarkCoefficients column =
      1 := by
  let M := pLocalMarkMatrix (p := p) (G := G)
  have hunit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr
      pLocalMarkMatrix_det_ne_zero
  change
    Matrix.mulVec M
      (Matrix.mulVec M⁻¹ (fun _ => 1)) row = 1
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M hunit,
    Matrix.one_mulVec]

theorem cosetMark_pRegularClassOfElement
    (H : Subgroup G) (g : G) :
    (cosetMark H
        (pRegularClassGenerator
          (pRegularClassOfElement (p := p) g)) :
      ZMod p) =
      (cosetMark H g : ZMod p) := by
  let Cg : PRegularCyclicSubgroup p G :=
    ⟨cyclicSubgroupOfElement (pRegularPart p g), by
      change
        p.Coprime
          (Nat.card
            (Subgroup.zpowers (pRegularPart p g)))
      rw [Nat.card_zpowers]
      exact pRegularPart_order_coprime (p := p) g⟩
  let row := pRegularClassOfElement (p := p) g
  have hclass :
      (Quotient.mk''
          (pRegularClassRepresentative row) :
        PRegularCyclicClass p G) =
        Quotient.mk'' Cg := by
    exact (pRegularClassRepresentative_mk row).trans rfl
  have hchosen :
      cosetMark H
          (pRegularClassGenerator row) =
        cosetMark H
          (cyclicSubgroupGenerator Cg.1) :=
    cosetMark_pRegularClassGenerator_eq
      H (pRegularClassRepresentative row) Cg hclass
  have hgenerator :
      cosetMark H
          (cyclicSubgroupGenerator Cg.1) =
        cosetMark H (pRegularPart p g) := by
    apply cosetMark_eq_of_zpowers_eq
    exact
      (zpowers_cyclicSubgroupGenerator Cg.1).trans
        (by rfl)
  have hregular :
      (cosetMark H (pRegularPart p g) : ZMod p) =
        (cosetMark H g : ZMod p) := by
    apply
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    exact
      (cosetMark_modEq_pRegularPart
        (p := p) H g).symm
  exact
    (congrArg (fun n : ℕ => (n : ZMod p))
      (hchosen.trans hgenerator)).trans hregular

/-- The chosen cyclic-by-`p` coset marks span the constant function modulo
`p`. -/
theorem pLocalMarkRelation (g : G) :
    ∑ c : PRegularCyclicClass p G,
        pLocalMarkCoefficients c *
          (cosetMark (pLocalData c).subgroup g :
            ZMod p) =
      1 := by
  rw [← pLocalMarkMatrix_mulVec_coefficients
    (p := p) (G := G)
    (pRegularClassOfElement (p := p) g)]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [mul_comm]
  change
    (cosetMark (pLocalData c).subgroup g : ZMod p) *
        pLocalMarkCoefficients c =
      (cosetMark (pLocalData c).subgroup
          (pRegularClassGenerator
            (pRegularClassOfElement (p := p) g)) :
        ZMod p) *
        pLocalMarkCoefficients c
  rw [cosetMark_pRegularClassOfElement
    (p := p) (pLocalData c).subgroup g
    ]

end PLocalMarkMatrix

end

end Submission.Helpers
