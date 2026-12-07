import Mathlib

namespace Submission

open scoped Pointwise

def WeaklyClosedIn {G : Type*} [Group G] (t : G) (P : Subgroup G) : Prop :=
  t ∈ P ∧ ∀ g : G, g * t * g⁻¹ ∈ P → g * t * g⁻¹ = t

theorem orderOf_eq_two_of_involution
    {G : Type*} [Group G] (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1) :
    orderOf t = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · simpa [pow_two] using ht2
  · exact ht1

theorem exists_sylow_two_mem
    {G : Type*} [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1) :
    ∃ P : Sylow 2 G, t ∈ P := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htorder : orderOf t = 2 := orderOf_eq_two_of_involution t ht1 ht2
  have hzpowers : IsPGroup 2 (Subgroup.zpowers t) := by
    apply IsPGroup.of_card (n := 1)
    simp [Nat.card_eq_fintype_card, Fintype.card_zpowers, htorder]
  obtain ⟨P, hP⟩ := hzpowers.exists_le_sylow
  exact ⟨P, hP (Subgroup.mem_zpowers t)⟩

theorem isolated_involution_central_in_sylow
    {G : Type*} [Group G] [Fintype G]
    (t : G)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (P : Sylow 2 G) (htP : t ∈ P) :
    ∀ x : P, (x : G) * t = t * x := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let tP : P := ⟨t, htP⟩
  let C : Subgroup P := Subgroup.centralizer {tP}
  have htC : tP ∈ C := by
    exact (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mpr (by rfl)
  have hCtop : C = ⊤ := by
    by_contra hC
    have hClt : C < ⊤ := lt_top_iff_ne_top.mpr hC
    haveI : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
    have hnormalizer : C < Subgroup.normalizer C :=
      Group.normalizerCondition_of_isNilpotent C hClt
    obtain ⟨x, hxnormalizer, hxnotC⟩ := SetLike.exists_of_lt hnormalizer
    have hmap : C.map (MulAut.conj x) = C :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hxnormalizer
    have hconjC : x * tP * x⁻¹ ∈ C := by
      rw [← hmap]
      exact ⟨tP, htC, by simp [MulAut.conj_apply]⟩
    have hconjComm : (x * tP * x⁻¹) * tP = tP * (x * tP * x⁻¹) :=
      (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hconjC
    have hconjEqG : (x : G) * t * (x : G)⁻¹ = t := by
      apply hisolated x
      exact congrArg Subtype.val hconjComm
    have hconjEqP : x * tP * x⁻¹ = tP := by
      exact Subtype.ext hconjEqG
    have hxComm : x * tP = tP * x := by
      exact (mul_inv_eq_iff_eq_mul).mp hconjEqP
    exact hxnotC ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mpr hxComm)
  intro x
  have hxC : x ∈ C := by rw [hCtop]; trivial
  exact congrArg Subtype.val ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp hxC)

theorem isolated_involution_weaklyClosedIn_sylow
    {G : Type*} [Group G] [Fintype G]
    (t : G)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (P : Sylow 2 G) (htP : t ∈ P) :
    WeaklyClosedIn t P := by
  refine ⟨htP, fun g hg ↦ hisolated g ?_⟩
  exact isolated_involution_central_in_sylow t hisolated P htP ⟨g * t * g⁻¹, hg⟩

theorem weaklyClosedIn_sylow_of_weaklyClosedIn
    {G : Type*} [Group G] [Fintype G]
    (t : G) (P Q : Sylow 2 G) (hweak : WeaklyClosedIn t P) (htQ : t ∈ Q) :
    WeaklyClosedIn t Q := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G Q P
  refine ⟨htQ, fun g hg ↦ ?_⟩
  have hatP : a * t * a⁻¹ ∈ P := by
    rw [← ha]
    change (MulAut.conj a) t ∈ MulAut.conj a • (Q : Set G)
    exact Set.smul_mem_smul_set htQ
  have hat : a * t * a⁻¹ = t := hweak.2 a hatP
  have hagP : a * (g * t * g⁻¹) * a⁻¹ ∈ P := by
    rw [← ha]
    change (MulAut.conj a) (g * t * g⁻¹) ∈ MulAut.conj a • (Q : Set G)
    exact Set.smul_mem_smul_set hg
  have hagtP : (a * g) * t * (a * g)⁻¹ ∈ P := by
    rw [show (a * g) * t * (a * g)⁻¹ = a * (g * t * g⁻¹) * a⁻¹ by group]
    exact hagP
  have hagt : (a * g) * t * (a * g)⁻¹ = t := hweak.2 (a * g) hagtP
  apply (MulAut.conj a).injective
  change a * (g * t * g⁻¹) * a⁻¹ = a * t * a⁻¹
  calc
    a * (g * t * g⁻¹) * a⁻¹ = (a * g) * t * (a * g)⁻¹ := by group
    _ = t := hagt
    _ = a * t * a⁻¹ := hat.symm

theorem weaklyClosedIn_smul
    {G : Type*} [Group G] (t : G) (P : Sylow 2 G)
    (hweak : WeaklyClosedIn t P) (z : G) :
    WeaklyClosedIn (z * t * z⁻¹) (z • P : Sylow 2 G) := by
  refine ⟨?_, fun g hg ↦ ?_⟩
  · change (MulAut.conj z) t ∈ MulAut.conj z • (P : Set G)
    exact Set.smul_mem_smul_set hweak.1
  · change g * (z * t * z⁻¹) * g⁻¹ ∈ MulAut.conj z • (P : Set G) at hg
    obtain ⟨x, hxP, hx⟩ := hg
    have hxconj : (z⁻¹ * g * z) * t * (z⁻¹ * g * z)⁻¹ = x := by
      apply (MulAut.conj z).injective
      change z * ((z⁻¹ * g * z) * t * (z⁻¹ * g * z)⁻¹) * z⁻¹ = z * x * z⁻¹
      calc
        z * ((z⁻¹ * g * z) * t * (z⁻¹ * g * z)⁻¹) * z⁻¹ =
            g * (z * t * z⁻¹) * g⁻¹ := by group
        _ = z * x * z⁻¹ := by
          simpa only [MulAut.smul_def, MulAut.conj_apply] using hx.symm
    have hxt : x = t := by
      apply hxconj.symm.trans
      apply hweak.2 (z⁻¹ * g * z)
      rwa [hxconj]
    calc
      g * (z * t * z⁻¹) * g⁻¹ = z * x * z⁻¹ := by
        simpa only [MulAut.smul_def, MulAut.conj_apply] using hx.symm
      _ = z * t * z⁻¹ := by rw [hxt]

theorem exists_sylow_weaklyClosedIn_subgroup
    {G : Type*} [Group G] [Fintype G]
    (t : G) (P : Sylow 2 G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hweak : WeaklyClosedIn t P) (H : Subgroup G) (htH : t ∈ H) :
    ∃ R : Sylow 2 H, WeaklyClosedIn (⟨t, htH⟩ : H) R := by
  letI : Fintype H := Fintype.ofFinite H
  let tH : H := ⟨t, htH⟩
  have htH1 : tH ≠ 1 := by
    intro h
    exact ht1 (congrArg Subtype.val h)
  have htH2 : tH * tH = 1 := Subtype.ext ht2
  obtain ⟨R, htR⟩ := exists_sylow_two_mem tH htH1 htH2
  obtain ⟨Q, hQR⟩ := R.exists_comap_subtype_eq
  have htQ : t ∈ Q := by
    have : tH ∈ (Q : Subgroup G).comap H.subtype := by
      rw [hQR]
      exact htR
    exact this
  have hQweak : WeaklyClosedIn t Q :=
    weaklyClosedIn_sylow_of_weaklyClosedIn t P Q hweak htQ
  refine ⟨R, htR, fun g hg ↦ ?_⟩
  apply Subtype.ext
  apply hQweak.2 (g : G)
  have : g * tH * g⁻¹ ∈ (Q : Subgroup G).comap H.subtype := by
    rw [hQR]
    exact hg
  exact this

theorem exists_ambient_sylow_weaklyClosedIn
    {G : Type*} [Group G] [Fintype G]
    (t : G) (P : Sylow 2 G) (hweak : WeaklyClosedIn t P)
    (H : Subgroup G) (htH : t ∈ H) (R : Sylow 2 H)
    (htR : (⟨t, htH⟩ : H) ∈ R) :
    ∃ Q : Sylow 2 G, (Q : Subgroup G).comap H.subtype = R ∧ WeaklyClosedIn t Q := by
  obtain ⟨Q, hQR⟩ := R.exists_comap_subtype_eq
  have htQ : t ∈ Q := by
    have : (⟨t, htH⟩ : H) ∈ (Q : Subgroup G).comap H.subtype := by
      rw [hQR]
      exact htR
    exact this
  exact ⟨Q, hQR, weaklyClosedIn_sylow_of_weaklyClosedIn t P Q hweak htQ⟩

end Submission
