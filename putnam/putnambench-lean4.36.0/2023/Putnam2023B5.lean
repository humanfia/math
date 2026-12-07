import Mathlib

open Nat Topology Filter

abbrev putnam_2023_b5_solution : Set ℕ := {n : ℕ | n = 1 ∨ n ≡ 2 [MOD 4]}

namespace Putnam2023B5

lemma modEq_two_mod_four_iff {n : ℕ} : n ≡ 2 [MOD 4] ↔ ∃ q, n = 2 * q ∧ Odd q := by
  constructor
  · intro h
    rw [Nat.ModEq] at h
    norm_num at h
    refine ⟨n / 2, ?_, ?_⟩
    · omega
    · rw [Nat.odd_iff]
      omega
  · rintro ⟨q, rfl, hq⟩
    rw [Nat.ModEq]
    rw [Nat.odd_iff] at hq
    omega

lemma zmod_isUnit_of_isRelPrime {m : ℤ} {n : ℕ} (h : IsRelPrime m (n : ℤ)) :
    IsUnit (m : ZMod n) :=
  (ZMod.coe_int_isUnit_iff_isCoprime m n).2 h.isCoprime.symm

lemma isRelPrime_of_two_mul_right_left {q : ℕ} {m : ℤ}
    (hm : IsRelPrime m ((2 * q : ℕ) : ℤ)) : IsRelPrime m (q : ℤ) :=
  IsRelPrime.of_dvd_right hm (by
    use (2 : ℤ)
    rw [Nat.cast_mul]
    ring)

lemma isRelPrime_of_two_mul_right_two {q : ℕ} {m : ℤ}
    (hm : IsRelPrime m ((2 * q : ℕ) : ℤ)) : IsRelPrime m (2 : ℤ) :=
  IsRelPrime.of_dvd_right hm (by
    use (q : ℤ)
    rw [Nat.cast_mul]
    ring)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma zmod_two_eq_one_of_isUnit {m : ℤ} (h : IsUnit (m : ZMod 2)) :
    (m : ZMod 2) = 1 := by
  rcases zmod2_cases (m : ZMod 2) with h0 | h1
  · rw [h0] at h
    exact absurd h not_isUnit_zero
  · exact h1

noncomputable def finShiftEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv.trans (Equiv.addRight (1 : ZMod n))

@[simp]
lemma finShiftEquiv_apply {n : ℕ} [NeZero n] (k : Fin n) :
    finShiftEquiv n k = (k.1 + 1 : ZMod n) := by
  cases n
  · exact Fin.elim0 k
  · simp [finShiftEquiv]
    have h := (ZMod.natCast_zmod_val ((ZMod.finEquiv (_ + 1)) k)).symm
    simpa [ZMod.val] using! h

noncomputable def zmodMulPerm (n : ℕ) (u : (ZMod n)ˣ) : Equiv.Perm (ZMod n) where
  toFun x := u * x
  invFun x := ↑u⁻¹ * x
  left_inv x := by
    change ↑u⁻¹ * (u * x) = x
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    change u * (↑u⁻¹ * x) = x
    rw [← mul_assoc, Units.mul_inv, one_mul]

@[simp]
lemma zmodMulPerm_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    zmodMulPerm n u x = u * x :=
  rfl

lemma zmodMulPerm_square_of_fin_property {n : ℕ} [NeZero n] {m : ℤ}
    (hm : IsRelPrime m (n : ℤ))
    (hp : ∃ p : Equiv.Perm (Fin n),
      ∀ k : Fin n, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD n]) :
    ∃ τ : Equiv.Perm (ZMod n), zmodMulPerm n (zmod_isUnit_of_isRelPrime hm).unit = τ ^ 2 := by
  rcases hp with ⟨p, hp⟩
  let τ : Equiv.Perm (ZMod n) := Equiv.permCongr (finShiftEquiv n) p
  refine ⟨τ, ?_⟩
  apply Equiv.Perm.ext
  intro x
  obtain ⟨k, rfl⟩ := (finShiftEquiv n).surjective x
  have hmod := hp k
  have hz : finShiftEquiv n (p (p k)) = (m : ZMod n) * finShiftEquiv n k := by
    rw [finShiftEquiv_apply, finShiftEquiv_apply]
    simpa [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff (↑(p (p k)).1 + 1)
      (m * (↑k.1 + 1)) n).2 hmod
  change ((zmod_isUnit_of_isRelPrime hm).unit : ZMod n) * finShiftEquiv n k =
    (τ ^ 2) (finShiftEquiv n k)
  rw [(zmod_isUnit_of_isRelPrime hm).unit_spec]
  have hrhs : (τ ^ 2) (finShiftEquiv n k) = finShiftEquiv n (p (p k)) := by
    have hτ1 : τ (finShiftEquiv n k) = finShiftEquiv n (p k) := by
      dsimp [τ]
      rw [Equiv.symm_apply_apply]
    have hτ2 : τ (finShiftEquiv n (p k)) = finShiftEquiv n (p (p k)) := by
      dsimp [τ]
      rw [Equiv.symm_apply_apply]
    rw [pow_two]
    change τ (τ (finShiftEquiv n k)) = finShiftEquiv n (p (p k))
    rw [hτ1, hτ2]
  rw [hrhs]
  exact hz.symm

lemma zmodMulPerm_square_of_fin_property_unit {n : ℕ} [NeZero n] {m : ℤ}
    (u : (ZMod n)ˣ) (hm : IsRelPrime m (n : ℤ)) (hmu : (m : ZMod n) = u)
    (hp : ∃ p : Equiv.Perm (Fin n),
      ∀ k : Fin n, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD n]) :
    ∃ τ : Equiv.Perm (ZMod n), zmodMulPerm n u = τ ^ 2 := by
  rcases zmodMulPerm_square_of_fin_property hm hp with ⟨τ, hτ⟩
  refine ⟨τ, ?_⟩
  convert hτ using 2
  exact Units.ext ((zmod_isUnit_of_isRelPrime hm).unit_spec.trans hmu).symm

noncomputable def prodSqrtPerm (q : ℕ) (u : (ZMod q)ˣ) : Equiv.Perm (ZMod 2 × ZMod q) where
  toFun x := if x.1 = 0 then (1, x.2) else (0, (u : ZMod q) * x.2)
  invFun x := if x.1 = 0 then (1, ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x.2) else (0, x.2)
  left_inv x := by
    rcases x with ⟨a, b⟩
    rcases zmod2_cases a with rfl | rfl <;> simp [zmod2_one_ne_zero]
  right_inv x := by
    rcases x with ⟨a, b⟩
    rcases zmod2_cases a with rfl | rfl <;> simp [zmod2_one_ne_zero]

lemma prodSqrtPerm_sq_apply (q : ℕ) (u : (ZMod q)ˣ) (x : ZMod 2 × ZMod q) :
    prodSqrtPerm q u (prodSqrtPerm q u x) = (x.1, (u : ZMod q) * x.2) := by
  rcases x with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> simp [prodSqrtPerm, zmod2_one_ne_zero]

noncomputable def crtSqrtPerm (q : ℕ) (hq : Odd q) (u : (ZMod q)ˣ) :
    Equiv.Perm (ZMod (2 * q)) :=
  (Equiv.permCongr (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hq)).toEquiv.symm)
    (prodSqrtPerm q u)

lemma crtSqrtPerm_sq_apply (q : ℕ) (hq : Odd q) (u : (ZMod q)ˣ)
    (x : ZMod (2 * q)) :
    (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hq))
        (crtSqrtPerm q hq u (crtSqrtPerm q hq u x)) =
      let y := (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hq)) x
      (y.1, (u : ZMod q) * y.2) := by
  simp [crtSqrtPerm, prodSqrtPerm_sq_apply]

lemma crtSqrtPerm_sq_eq_mul (q : ℕ) (hq : Odd q) (m : ℤ) (u : (ZMod q)ˣ)
    (hm2 : (m : ZMod 2) = 1) (hu : (u : ZMod q) = (m : ZMod q))
    (x : ZMod (2 * q)) :
    crtSqrtPerm q hq u (crtSqrtPerm q hq u x) = (m : ZMod (2 * q)) * x := by
  apply (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hq)).injective
  rw [crtSqrtPerm_sq_apply]
  simp only [RingEquiv.map_mul, map_intCast]
  rw [hu]
  rcases (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hq)) x with ⟨a, b⟩
  change (a, (m : ZMod q) * b) = ((m : ZMod 2) * a, (m : ZMod q) * b)
  rw [hm2, one_mul]

lemma exists_perm_one (m : ℤ) :
    ∃ p : Equiv.Perm (Fin 1),
      ∀ k : Fin 1, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD 1] := by
  refine ⟨1, ?_⟩
  intro k
  rw [Int.ModEq]
  simp

lemma exists_perm_two_mul_odd (q : ℕ) (hq : Odd q) (m : ℤ)
    (hm : IsRelPrime m ((2 * q : ℕ) : ℤ)) :
    ∃ p : Equiv.Perm (Fin (2 * q)),
      ∀ k : Fin (2 * q), (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD 2 * q] := by
  haveI : NeZero (2 * q) := ⟨by nlinarith [hq.pos]⟩
  let hmq : IsRelPrime m (q : ℤ) := isRelPrime_of_two_mul_right_left hm
  let hm2rel : IsRelPrime m (2 : ℤ) := isRelPrime_of_two_mul_right_two hm
  let u : (ZMod q)ˣ := (zmod_isUnit_of_isRelPrime hmq).unit
  let r : Equiv.Perm (ZMod (2 * q)) := crtSqrtPerm q hq u
  let p : Equiv.Perm (Fin (2 * q)) := (Equiv.permCongr (finShiftEquiv (2 * q)).symm) r
  refine ⟨p, ?_⟩
  intro k
  have hm2 : (m : ZMod 2) = 1 :=
    zmod_two_eq_one_of_isUnit (zmod_isUnit_of_isRelPrime hm2rel)
  have hu : (u : ZMod q) = (m : ZMod q) := (zmod_isUnit_of_isRelPrime hmq).unit_spec
  have hz :
      finShiftEquiv (2 * q) (p (p k)) =
        (m : ZMod (2 * q)) * finShiftEquiv (2 * q) k := by
    simp [p, r, crtSqrtPerm_sq_eq_mul q hq m u hm2 hu]
  rw [finShiftEquiv_apply, finShiftEquiv_apply] at hz
  exact (ZMod.intCast_eq_intCast_iff
    (((p (p k)).1 + 1 : ℕ) : ℤ) (m * ((k.1 + 1 : ℕ) : ℤ)) (2 * q)).1 (by
      simpa [Int.cast_natCast, Int.cast_mul] using hz)

section CycleObstruction

open Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev cycleFactorSet (σ : Equiv.Perm α) (L : ℕ) :=
  {c : Equiv.Perm α // c ∈ σ.cycleFactorsFinset ∧ c.support.card = L}

noncomputable def cycleFactorSetEquiv (σ : Equiv.Perm α) (L : ℕ) :
    {c : σ.cycleFactorsFinset // ((c : Equiv.Perm α).support.card = L)} ≃
      cycleFactorSet σ L where
  toFun c := ⟨(c : Equiv.Perm α), c.1.2, c.2⟩
  invFun c := ⟨⟨(c : Equiv.Perm α), c.2.1⟩, c.2.2⟩
  left_inv c := by
    ext
    rfl
  right_inv c := by
    ext
    rfl

noncomputable def cycleFactorConjPerm (σ τ : Equiv.Perm α) (hσ : σ = τ ^ 2) (L : ℕ) :
    Equiv.Perm (cycleFactorSet σ L) where
  toFun c := by
    refine ⟨τ * (c : Equiv.Perm α) * τ⁻¹, ?_, ?_⟩
    · have hconj : τ * σ * τ⁻¹ = σ := by
        rw [hσ]
        group
      have hc' : τ * (c : Equiv.Perm α) * τ⁻¹ ∈
          (τ * σ * τ⁻¹).cycleFactorsFinset :=
        (Equiv.Perm.mem_cycleFactorsFinset_conj σ τ (c : Equiv.Perm α)).2 c.2.1
      simpa [hconj] using hc'
    · have hcard :
          (τ * (c : Equiv.Perm α) * τ⁻¹).support.card =
            (c : Equiv.Perm α).support.card :=
        Equiv.Perm.card_support_conj
      exact hcard.trans c.2.2
  invFun c := by
    refine ⟨τ⁻¹ * (c : Equiv.Perm α) * τ, ?_, ?_⟩
    · have hconj : τ⁻¹ * σ * τ = σ := by
        rw [hσ]
        group
      have hc' : τ⁻¹ * (c : Equiv.Perm α) * (τ⁻¹)⁻¹ ∈
          (τ⁻¹ * σ * (τ⁻¹)⁻¹).cycleFactorsFinset :=
        (Equiv.Perm.mem_cycleFactorsFinset_conj σ τ⁻¹ (c : Equiv.Perm α)).2 c.2.1
      simpa [hconj] using hc'
    · have hcard :
          (τ⁻¹ * (c : Equiv.Perm α) * (τ⁻¹)⁻¹).support.card =
            (c : Equiv.Perm α).support.card :=
        Equiv.Perm.card_support_conj
      simpa using hcard.trans c.2.2
  left_inv c := by
    ext
    group
  right_inv c := by
    ext
    group

lemma cycleFactorConjPerm_sq (σ τ : Equiv.Perm α) (hσ : σ = τ ^ 2) (L : ℕ) :
    cycleFactorConjPerm σ τ hσ L ^ 2 = 1 := by
  apply Equiv.Perm.ext
  intro c
  apply Subtype.ext
  simp [cycleFactorConjPerm]
  have hccomm : Commute (c : Equiv.Perm α) σ :=
    Equiv.Perm.self_mem_cycle_factors_commute c.2.1
  calc
    τ * (τ * (c : Equiv.Perm α) * τ⁻¹) * τ⁻¹ =
        (τ * τ) * (c : Equiv.Perm α) * (τ⁻¹ * τ⁻¹) := by group
    _ = (τ ^ 2) * (c : Equiv.Perm α) * (τ ^ 2)⁻¹ := by
      simp [pow_two, mul_assoc]
    _ = σ * (c : Equiv.Perm α) * σ⁻¹ := by rw [← hσ]
    _ = (c : Equiv.Perm α) := by
      rw [hccomm.symm.eq]
      simp

lemma cycleFactorConjPerm_no_fixed (σ τ : Equiv.Perm α) (hσ : σ = τ ^ 2)
    {L : ℕ} (hL : Even L)
    (c : cycleFactorSet σ L) :
    cycleFactorConjPerm σ τ hσ L c ≠ c := by
  intro hfix
  let γ : Equiv.Perm α := (c : Equiv.Perm α)
  have hγmem : γ ∈ σ.cycleFactorsFinset := c.2.1
  have hγcard : γ.support.card = L := c.2.2
  have hγcycle : γ.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγmem).1
  have hconj : τ * γ * τ⁻¹ = γ := by
    simpa [cycleFactorConjPerm, γ] using congrArg (fun x : cycleFactorSet σ L => (x : Equiv.Perm α)) hfix
  have hτγ : Commute τ γ := by
    calc
      τ * γ = (τ * γ * τ⁻¹) * τ := by group
      _ = γ * τ := by rw [hconj]
  have hτsupp : ∀ x : α, τ x ∈ γ.support ↔ x ∈ γ.support :=
    fun x => Equiv.Perm.mem_support_iff_of_commute hτγ x
  let t : Equiv.Perm γ.support := τ.subtypePerm hτsupp
  have ht2 : t ^ 2 = γ.subtypePermOfSupport := by
    ext x
    simp [t, Equiv.Perm.subtypePermOfSupport, hσ.symm, γ]
    exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hγmem).2 x x.2).symm
  have hsign_square : Equiv.Perm.sign (γ.subtypePermOfSupport) = 1 := by
    rw [← ht2]
    simp [map_pow, Int.units_sq]
  have hnontriv : (γ.support : Set α).Nontrivial := by
    exact Finset.Nontrivial.coe
      ((Finset.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le Nat.one_lt_two
        hγcycle.two_le_card_support)) : γ.support.Nontrivial)
  have hsubcycle : γ.subtypePermOfSupport.IsCycle := by
    have hσon := Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hγmem
    have hσsub := hσon.isCycle_subtypePerm hnontriv
    simpa [Equiv.Perm.subtypePerm_on_cycleFactorsFinset hγmem] using hσsub
  have hsubsupport : γ.subtypePermOfSupport.support = Finset.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      rw [Equiv.Perm.mem_support]
      intro hx
      exact (Equiv.Perm.mem_support.mp x.2) (congrArg Subtype.val hx)
  have hsubcard : γ.subtypePermOfSupport.support.card = L := by
    rw [hsubsupport, Finset.card_univ, Fintype.card_coe]
    simpa using hγcard
  have hsign_cycle : Equiv.Perm.sign (γ.subtypePermOfSupport) = -1 := by
    rw [hsubcycle.sign, hsubcard, hL.neg_one_pow]
  rw [hsign_cycle] at hsign_square
  norm_num at hsign_square

lemma even_cycleType_count_of_sq (σ τ : Equiv.Perm α) (hσ : σ = τ ^ 2)
    {L : ℕ} (hL : Even L) : Even (σ.cycleType.count L) := by
  classical
  rw [Equiv.Perm.CycleType.count_def]
  let T := cycleFactorSet σ L
  let e : Equiv.Perm T := cycleFactorConjPerm σ τ hσ L
  have hsq : e ^ 2 = 1 := cycleFactorConjPerm_sq σ τ hσ L
  have hsupport : e.support = Finset.univ := by
    ext c
    simp [e, T, Equiv.Perm.mem_support, cycleFactorConjPerm_no_fixed σ τ hσ hL c]
  have hdiv := Equiv.Perm.two_dvd_card_support (σ := e) hsq
  rw [hsupport, Finset.card_univ] at hdiv
  exact even_iff_two_dvd.mpr (by
    simpa [T, Fintype.card_congr (cycleFactorSetEquiv σ L)] using hdiv)

end CycleObstruction

lemma cycleType_count_le_one_of_two_mul_gt_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {L : ℕ} (hL : Fintype.card α < 2 * L) :
    σ.cycleType.count L ≤ 1 := by
  by_contra h
  have htwo : 2 ≤ σ.cycleType.count L := by omega
  have hrep : Multiset.replicate 2 L ≤ σ.cycleType :=
    (Multiset.le_count_iff_replicate_le).mp htwo
  rcases Multiset.le_iff_exists_add.mp hrep with ⟨u, hu⟩
  have hsum : 2 * L ≤ σ.cycleType.sum := by
    rw [hu, Multiset.sum_add, Multiset.sum_replicate]
    simp
  have htotal := σ.sum_cycleType_le
  nlinarith

noncomputable def unitsSubtypeEquiv (R : Type*) [Monoid R] : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨(u : R), u.isUnit⟩
  invFun x := x.2.unit
  left_inv u := by
    exact Units.ext (IsUnit.unit_spec u.isUnit)
  right_inv x := by
    exact Subtype.ext x.2.unit_spec

lemma mulLeft_isCycle_of_generator {G : Type*} [Group G] [DecidableEq G]
    {u : G} (hgen : ∀ x : G, x ∈ Subgroup.zpowers u) (hu : u ≠ 1) :
    (Equiv.mulLeft u).IsCycle := by
  refine ⟨1, ?_, ?_⟩
  · simpa [Equiv.coe_mulLeft] using hu
  · intro y hy
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen y)
    refine ⟨k, ?_⟩
    rw [Equiv.zpow_mulLeft]
    simp [hk]

lemma zmodMulPerm_units_cycle_mem {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (hcycle : (Equiv.mulLeft u).IsCycle) :
    (Equiv.mulLeft u).extendDomain (unitsSubtypeEquiv (ZMod N)) ∈
      (zmodMulPerm N u).cycleFactorsFinset := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
  refine ⟨hcycle.extendDomain (unitsSubtypeEquiv (ZMod N)), ?_⟩
  intro x hx
  have hxunit : IsUnit x := by
    by_contra hnot
    exact (Equiv.Perm.mem_support.mp hx)
      (Equiv.Perm.extendDomain_apply_not_subtype (Equiv.mulLeft u) (unitsSubtypeEquiv (ZMod N))
        hnot)
  rw [Equiv.Perm.extendDomain_apply_subtype (Equiv.mulLeft u) (unitsSubtypeEquiv (ZMod N))
    hxunit]
  change (↑(unitsSubtypeEquiv (ZMod N)
      ((Equiv.mulLeft u) ((unitsSubtypeEquiv (ZMod N)).symm ⟨x, hxunit⟩))) : ZMod N) =
    zmodMulPerm N u x
  simp [unitsSubtypeEquiv, zmodMulPerm, Equiv.coe_mulLeft]

lemma mulLeft_support_univ_of_ne_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {u : G} (hu : u ≠ 1) :
    (Equiv.mulLeft u).support = Finset.univ := by
  ext x
  rw [Equiv.Perm.mem_support]
  constructor
  · intro _; simp
  · intro _ hfix
    apply hu
    have := congrArg (fun y => y * x⁻¹) hfix
    simpa [Equiv.coe_mulLeft, mul_assoc] using this

lemma zmodMulPerm_units_cycle_card {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (hu : u ≠ 1) :
    ((Equiv.mulLeft u).extendDomain (unitsSubtypeEquiv (ZMod N))).support.card =
      Fintype.card (ZMod N)ˣ := by
  rw [Equiv.Perm.card_support_extend_domain]
  rw [mulLeft_support_univ_of_ne_one hu, Finset.card_univ]

section ProductCycleCount

variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

noncomputable def fiberEquiv (b : β) : α ≃ {x : β × α // x.1 = b} where
  toFun a := ⟨(b, a), rfl⟩
  invFun x := x.1.2
  left_inv a := rfl
  right_inv x := by
    rcases x with ⟨⟨b', a⟩, hb'⟩
    simp only
    subst hb'
    rfl

omit [DecidableEq α] [Fintype α] [Fintype β] in
lemma prodExtendRight_eq_extendDomain (b : β) (c : Equiv.Perm α) :
    Equiv.Perm.prodExtendRight b c = c.extendDomain (fiberEquiv (α := α) b) := by
  ext x <;> rcases x with ⟨b', a⟩ <;> by_cases h : b' = b
  · subst h
    simp [Equiv.Perm.prodExtendRight_apply_eq, fiberEquiv,
      Equiv.Perm.extendDomain_apply_subtype]
  · rw [Equiv.Perm.prodExtendRight_apply_ne c h]
    rw [Equiv.Perm.extendDomain_apply_not_subtype c (fiberEquiv (α := α) b)
      (show ¬(b', a).1 = b by simpa using h)]
  · subst h
    simp [Equiv.Perm.prodExtendRight_apply_eq, fiberEquiv,
      Equiv.Perm.extendDomain_apply_subtype]
  · rw [Equiv.Perm.prodExtendRight_apply_ne c h]
    rw [Equiv.Perm.extendDomain_apply_not_subtype c (fiberEquiv (α := α) b)
      (show ¬(b', a).1 = b by simpa using h)]

omit [DecidableEq α] [Fintype α] [Fintype β] in
lemma prodExtendRight_isCycle (b : β) {c : Equiv.Perm α} (hc : c.IsCycle) :
    (Equiv.Perm.prodExtendRight b c).IsCycle := by
  rw [prodExtendRight_eq_extendDomain]
  exact hc.extendDomain (fiberEquiv (α := α) b)

lemma prodExtendRight_mem_cycleFactorsFinset (σ c : Equiv.Perm α) (b : β)
    (hc : c ∈ σ.cycleFactorsFinset) :
    Equiv.Perm.prodExtendRight b c ∈
      Equiv.Perm.cycleFactorsFinset
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
  refine ⟨prodExtendRight_isCycle b (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1, ?_⟩
  intro x hx
  rcases x with ⟨b', a⟩
  have hb : b' = b := Equiv.Perm.eq_of_prodExtendRight_ne (Equiv.Perm.mem_support.mp hx)
  subst hb
  have ha : a ∈ c.support := by
    rw [Equiv.Perm.mem_support]
    intro hca
    exact (Equiv.Perm.mem_support.mp hx) (by simp [Equiv.Perm.prodExtendRight_apply_eq, hca])
  have hbase := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 a ha
  simp [Equiv.Perm.prodExtendRight_apply_eq, Equiv.prodCongrRight_apply, hbase]

lemma prodExtendRight_support_card (b : β) (c : Equiv.Perm α) :
    (Equiv.Perm.prodExtendRight b c).support.card = c.support.card := by
  rw [prodExtendRight_eq_extendDomain]
  exact Equiv.Perm.card_support_extend_domain (fiberEquiv (α := α) b)

omit [Fintype β] in
lemma prodExtendRight_injective_of_nontrivial {c : Equiv.Perm α} (hc : c.IsCycle) :
    Function.Injective (fun b : β => Equiv.Perm.prodExtendRight b c) := by
  intro b₁ b₂ h
  obtain ⟨a, ha⟩ := Equiv.Perm.IsCycle.nonempty_support hc
  have happly := congrFun (congrArg DFunLike.coe h) (b₁, a)
  rw [Equiv.Perm.prodExtendRight_apply_eq] at happly
  by_cases hb : b₁ = b₂
  · exact hb
  · rw [Equiv.Perm.prodExtendRight_apply_ne c hb] at happly
    exfalso
    exact (Equiv.Perm.mem_support.mp ha) (Prod.ext_iff.mp happly).2

noncomputable def longCycleFiber (σ c0 : Equiv.Perm α) {L : ℕ}
    (hc0 : c0 ∈ σ.cycleFactorsFinset) (hc0L : c0.support.card = L) (b : β) :
    {d : Equiv.Perm.cycleFactorsFinset
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) //
      (d : Equiv.Perm (β × α)).support.card = L} :=
  ⟨⟨Equiv.Perm.prodExtendRight b c0, prodExtendRight_mem_cycleFactorsFinset σ c0 b hc0⟩,
    by simpa [prodExtendRight_support_card] using hc0L⟩

noncomputable def cycleFactorFirstCoord {σ : Equiv.Perm α} {L : ℕ}
    (d : {d : Equiv.Perm.cycleFactorsFinset
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) //
      (d : Equiv.Perm (β × α)).support.card = L}) : β :=
  (Classical.choose (Equiv.Perm.IsCycle.nonempty_support
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp d.1.2).1)).1

lemma product_long_cycle_eq_fiber (σ c0 : Equiv.Perm α) {L : ℕ}
    (hunique : ∀ c : Equiv.Perm α, c ∈ σ.cycleFactorsFinset → c.support.card = L → c = c0)
    (d : {d : Equiv.Perm.cycleFactorsFinset
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) //
      (d : Equiv.Perm (β × α)).support.card = L}) :
    (d.1 : Equiv.Perm (β × α)) = Equiv.Perm.prodExtendRight (cycleFactorFirstCoord d) c0 := by
  let x : β × α := Classical.choose (Equiv.Perm.IsCycle.nonempty_support
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp d.1.2).1)
  let b : β := x.1
  let a : α := x.2
  have hx : (b, a) ∈ (d.1 : Equiv.Perm (β × α)).support := by
    simpa [b, a, x] using Classical.choose_spec (Equiv.Perm.IsCycle.nonempty_support
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp d.1.2).1)
  have hbd : b = cycleFactorFirstCoord d := by
    rfl
  have hdx : (d.1 : Equiv.Perm (β × α)) (b, a) =
      ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) (b, a) :=
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp d.1.2).2 (b, a) hx
  have haσ : a ∈ σ.support := by
    rw [Equiv.Perm.mem_support]
    intro ha
    have hfix :
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) (b, a) =
          (b, a) := by
      simp [Equiv.prodCongrRight_apply, ha]
    exact (Equiv.Perm.mem_support.mp hx) (hdx.trans hfix)
  have hbase_mem : σ.cycleOf a ∈ σ.cycleFactorsFinset := by
    rwa [Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff]
  have hprod_mem := prodExtendRight_mem_cycleFactorsFinset σ (σ.cycleOf a) b hbase_mem
  have hxprod : (b, a) ∈ (Equiv.Perm.prodExtendRight b (σ.cycleOf a)).support := by
    rw [Equiv.Perm.mem_support]
    simp [Equiv.Perm.prodExtendRight_apply_eq, Equiv.Perm.cycleOf_apply_self,
      Equiv.Perm.mem_support.mp haσ]
  have hd_eq : (d.1 : Equiv.Perm (β × α)) =
      Equiv.Perm.cycleOf ((Equiv.prodCongrRight (fun _ : β => σ)) :
        Equiv.Perm (β × α)) (b, a) :=
    Equiv.Perm.cycle_is_cycleOf hx d.1.2
  have hprod_eq : Equiv.Perm.prodExtendRight b (σ.cycleOf a) =
      Equiv.Perm.cycleOf ((Equiv.prodCongrRight (fun _ : β => σ)) :
        Equiv.Perm (β × α)) (b, a) :=
    Equiv.Perm.cycle_is_cycleOf hxprod hprod_mem
  have hcard_eq := congrArg (fun e : Equiv.Perm (β × α) => e.support.card)
    (hd_eq.trans hprod_eq.symm)
  have hprod_card : (Equiv.Perm.prodExtendRight b (σ.cycleOf a)).support.card = L :=
    hcard_eq.symm.trans d.2
  have hbase_card : (σ.cycleOf a).support.card = L := by
    simpa [prodExtendRight_support_card] using hprod_card
  have hbase_eq : σ.cycleOf a = c0 := hunique _ hbase_mem hbase_card
  rw [hd_eq, ← hprod_eq, hbase_eq, hbd]

lemma product_cycleType_count_eq_card (σ c0 : Equiv.Perm α) {L : ℕ}
    (hc0 : c0 ∈ σ.cycleFactorsFinset) (hc0L : c0.support.card = L)
    (hunique : ∀ c : Equiv.Perm α, c ∈ σ.cycleFactorsFinset → c.support.card = L → c = c0) :
    (Equiv.Perm.cycleType
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α))).count L =
      Fintype.card β := by
  rw [Equiv.Perm.CycleType.count_def]
  let T := {d : Equiv.Perm.cycleFactorsFinset
        ((Equiv.prodCongrRight (fun _ : β => σ)) : Equiv.Perm (β × α)) //
      (d : Equiv.Perm (β × α)).support.card = L}
  let f : β → T := longCycleFiber σ c0 hc0 hc0L
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    have hperm := congrArg (fun x : T => (x.1 : Equiv.Perm (β × α))) h
    exact prodExtendRight_injective_of_nontrivial (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc0).1
      hperm
  have hsurj : Function.Surjective f := by
    intro d
    refine ⟨cycleFactorFirstCoord d, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (product_long_cycle_eq_fiber σ c0 hunique d).symm
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hsurj⟩)).symm

end ProductCycleCount

lemma zmodMulPerm_neg_one_sq (n : ℕ) :
    zmodMulPerm n (-1 : (ZMod n)ˣ) ^ 2 = 1 := by
  ext x
  simp [zmodMulPerm, pow_two]

lemma zmodMulPerm_neg_one_half_fixed {n : ℕ} [NeZero n]
    (hn2 : n / 2 + n / 2 = n) :
    zmodMulPerm n (-1 : (ZMod n)ˣ) ((n / 2 : ℕ) : ZMod n) =
      ((n / 2 : ℕ) : ZMod n) := by
  change (-1 : ZMod n) * ((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n)
  simp only [neg_one_mul]
  rw [neg_eq_iff_add_eq_zero]
  rw [← Nat.cast_add, hn2]
  exact ZMod.natCast_self n

lemma zmodMulPerm_neg_one_half_ne_zero_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) : (((n / 2 : ℕ) : ZMod n) ≠ 0) := by
  rcases h4 with ⟨r, rfl⟩
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  have hrpos : 0 < r := by
    have hnz : 4 * r ≠ 0 := NeZero.ne (4 * r)
    omega
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

lemma zmodMulPerm_neg_one_fixed_eq_zero_or_half {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (x : Function.fixedPoints (zmodMulPerm n (-1 : (ZMod n)ˣ))) :
    (x : ZMod n) = 0 ∨ (x : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
  have hx := x.2
  change (-1 : ZMod n) * (x : ZMod n) = (x : ZMod n) at hx
  have hneg : - (x : ZMod n) = (x : ZMod n) := by simpa using hx
  rcases (ZMod.neg_eq_self_iff (x : ZMod n)).mp hneg with hx0 | hval
  · exact Or.inl hx0
  · rcases h4 with ⟨r, rfl⟩
    right
    have hxval : (x : ZMod (4 * r)).val = (4 * r) / 2 := by omega
    rw [← ZMod.natCast_zmod_val (x : ZMod (4 * r)), hxval]

lemma zmodMulPerm_neg_one_fixed_card_of_four_dvd {n : ℕ} [NeZero n] (h4 : 4 ∣ n) :
    Fintype.card (Function.fixedPoints (zmodMulPerm n (-1 : (ZMod n)ˣ))) = 2 := by
  classical
  let σ : Equiv.Perm (ZMod n) := zmodMulPerm n (-1 : (ZMod n)ˣ)
  let z0 : Function.fixedPoints σ := ⟨0, by
    change σ 0 = 0
    simp [σ, zmodMulPerm]⟩
  have hn2 : n / 2 + n / 2 = n := by
    rcases h4 with ⟨r, rfl⟩
    omega
  have hhalf_fixed : σ ((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    dsimp [σ]
    exact zmodMulPerm_neg_one_half_fixed hn2
  let h0 : Function.fixedPoints σ := ⟨((n / 2 : ℕ) : ZMod n), by
    exact hhalf_fixed⟩
  have hhalf_ne : (((n / 2 : ℕ) : ZMod n) ≠ 0) :=
    zmodMulPerm_neg_one_half_ne_zero_of_four_dvd h4
  let e : Function.fixedPoints σ ≃ Fin 2 := by
    refine
      { toFun := fun x => if (x : ZMod n) = 0 then 0 else 1
        invFun := fun i => if i = 0 then z0 else h0
        left_inv := ?_
        right_inv := ?_ }
    · intro x
      apply Subtype.ext
      dsimp
      rcases zmodMulPerm_neg_one_fixed_eq_zero_or_half h4 x with hx0 | hxhalf
      · simp [hx0, z0]
      · simp [hxhalf, hhalf_ne, h0]
    · intro i
      fin_cases i <;> simp [z0, h0, hhalf_ne]
  change Fintype.card (Function.fixedPoints σ) = 2
  exact Fintype.card_congr e

lemma zmodMulPerm_neg_one_not_square_of_four_dvd {n : ℕ} [NeZero n] (h4 : 4 ∣ n) :
    ¬ ∃ τ : Equiv.Perm (ZMod n), zmodMulPerm n (-1 : (ZMod n)ˣ) = τ ^ 2 := by
  classical
  intro hsquare
  rcases hsquare with ⟨τ, hτ⟩
  let σ : Equiv.Perm (ZMod n) := zmodMulPerm n (-1 : (ZMod n)ˣ)
  have hτσ : σ = τ ^ 2 := by simpa [σ] using hτ
  have hσsq : σ ^ 2 = 1 := zmodMulPerm_neg_one_sq n
  have hsign_square : Equiv.Perm.sign σ = 1 := by
    rw [hτσ]
    simp [map_pow, Int.units_sq]
  have hexpOdd : Odd ((n - 2) / 2) := by
    rcases h4 with ⟨r, rfl⟩
    have hrpos : 0 < r := by
      have hnz : 4 * r ≠ 0 := NeZero.ne (4 * r)
      omega
    have hcalc : (4 * r - 2) / 2 = 2 * r - 1 := by omega
    rw [hcalc]
    rw [Nat.odd_iff]
    omega
  have hfixed := zmodMulPerm_neg_one_fixed_card_of_four_dvd h4
  have hsign_neg : Equiv.Perm.sign σ = -1 := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one hσsq, hfixed, ZMod.card]
    exact hexpOdd.neg_one_pow
  rw [hsign_square] at hsign_neg
  norm_num at hsign_neg

lemma prime_power_card_lt_two_units {p a : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) :
    Fintype.card (ZMod (p ^ a)) < 2 * Fintype.card (ZMod (p ^ a))ˣ := by
  rw [ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp ha]
  have hpgt2 : 2 < p := by
    have hp2le : 2 ≤ p := hp.two_le
    omega
  have hpowpos : 0 < p ^ (a - 1) := pow_pos hp.pos _
  have hpoweq : p ^ a = p ^ (a - 1) * p := by
    rw [← pow_succ, Nat.sub_one_add_one ha.ne']
  have hpsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  rw [hpoweq]
  nlinarith

lemma prime_power_gt_two {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) :
    2 < p ^ a := by
  have hpgt2 : 2 < p := by
    have hp2le : 2 ≤ p := hp.two_le
    omega
  cases a with
  | zero => omega
  | succ a =>
      exact lt_of_lt_of_le hpgt2 (Nat.le_self_pow (n := a + 1) (by omega) p)

lemma generator_ne_one_of_odd_prime_power {p a : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (u : (ZMod (p ^ a))ˣ) (hgen : ∀ x : (ZMod (p ^ a))ˣ, x ∈ Subgroup.zpowers u) :
    u ≠ 1 := by
  classical
  have hNgt2 : 2 < p ^ a := prime_power_gt_two hp hp2 ha
  haveI : Fact (2 < p ^ a) := ⟨hNgt2⟩
  have hneg : (-1 : (ZMod (p ^ a))ˣ) ≠ 1 := by
    intro h
    exact ZMod.neg_one_ne_one (Units.ext_iff.mp h)
  intro hu
  have hmem := hgen (-1 : (ZMod (p ^ a))ˣ)
  rw [hu] at hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  rcases hmem with ⟨k, hk⟩
  simp at hk
  exact hneg hk.symm

lemma unique_long_cycle_of_odd_prime_power {p a : ℕ} [NeZero (p ^ a)]
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (u : (ZMod (p ^ a))ˣ) (hgen : ∀ x : (ZMod (p ^ a))ˣ, x ∈ Subgroup.zpowers u) :
    let L := Fintype.card (ZMod (p ^ a))ˣ
    let c0 : Equiv.Perm (ZMod (p ^ a)) :=
      (Equiv.mulLeft u).extendDomain (unitsSubtypeEquiv (ZMod (p ^ a)))
    c0 ∈ (zmodMulPerm (p ^ a) u).cycleFactorsFinset ∧
      c0.support.card = L ∧
      (∀ c : Equiv.Perm (ZMod (p ^ a)), c ∈ (zmodMulPerm (p ^ a) u).cycleFactorsFinset →
        c.support.card = L → c = c0) := by
  classical
  intro L c0
  have hu : u ≠ 1 := generator_ne_one_of_odd_prime_power hp hp2 ha u hgen
  have hcycle : (Equiv.mulLeft u).IsCycle := mulLeft_isCycle_of_generator hgen hu
  have hc0 : c0 ∈ (zmodMulPerm (p ^ a) u).cycleFactorsFinset := by
    simpa [c0] using zmodMulPerm_units_cycle_mem (N := p ^ a) u hcycle
  have hc0L : c0.support.card = L := by
    simpa [c0, L] using zmodMulPerm_units_cycle_card (N := p ^ a) u hu
  refine ⟨hc0, hc0L, ?_⟩
  have hcountle : (zmodMulPerm (p ^ a) u).cycleType.count L ≤ 1 :=
    cycleType_count_le_one_of_two_mul_gt_card (zmodMulPerm (p ^ a) u)
      (by simpa [L] using prime_power_card_lt_two_units hp hp2 ha)
  rw [Equiv.Perm.CycleType.count_def] at hcountle
  have hsub : Subsingleton {d : (zmodMulPerm (p ^ a) u).cycleFactorsFinset //
      ((d : Equiv.Perm (ZMod (p ^ a))).support.card = L)} :=
    (Fintype.card_le_one_iff_subsingleton).mp hcountle
  intro c hc hcL
  let dc : {d : (zmodMulPerm (p ^ a) u).cycleFactorsFinset //
      ((d : Equiv.Perm (ZMod (p ^ a))).support.card = L)} := ⟨⟨c, hc⟩, hcL⟩
  let d0 : {d : (zmodMulPerm (p ^ a) u).cycleFactorsFinset //
      ((d : Equiv.Perm (ZMod (p ^ a))).support.card = L)} := ⟨⟨c0, hc0⟩, hc0L⟩
  have hdc : dc = d0 := Subsingleton.elim dc d0
  exact congrArg (fun d : {d : (zmodMulPerm (p ^ a) u).cycleFactorsFinset //
      ((d : Equiv.Perm (ZMod (p ^ a))).support.card = L)} =>
        (d.1 : Equiv.Perm (ZMod (p ^ a)))) hdc

lemma crt_lift_unit_apply {q N : ℕ} (hc : q.Coprime N) (u : (ZMod N)ˣ) :
    let v : (ZMod (q * N))ˣ :=
      ((Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits).symm (1, u)
    (ZMod.chineseRemainder hc) (v : ZMod (q * N)) = (1, (u : ZMod N)) := by
  intro v
  dsimp [v]
  let y : ZMod q × ZMod N := ↑(MulEquiv.prodUnits.symm (1, u) : (ZMod q × ZMod N)ˣ)
  change (ZMod.chineseRemainder hc) ((ZMod.chineseRemainder hc).symm y) =
    (1, (u : ZMod N))
  have hy : (ZMod.chineseRemainder hc) ((ZMod.chineseRemainder hc).symm y) = y := by
    exact (ZMod.chineseRemainder hc).apply_symm_apply y
  rw [hy]
  dsimp [y]
  simp [MulEquiv.prodUnits]

lemma crt_conj_zmodMulPerm {q N : ℕ} (hc : q.Coprime N) (u : (ZMod N)ˣ)
    (v : (ZMod (q * N))ˣ)
    (hv : (ZMod.chineseRemainder hc) (v : ZMod (q * N)) = (1, (u : ZMod N))) :
    Equiv.permCongr (ZMod.chineseRemainder hc).toEquiv (zmodMulPerm (q * N) v) =
      ((Equiv.prodCongrRight (fun _ : ZMod q => zmodMulPerm N u)) :
        Equiv.Perm (ZMod q × ZMod N)) := by
  apply Equiv.Perm.ext
  intro x
  rcases x with ⟨a, b⟩
  change (ZMod.chineseRemainder hc)
      (zmodMulPerm (q * N) v ((ZMod.chineseRemainder hc).symm (a, b))) =
    ((Equiv.prodCongrRight (fun _ : ZMod q => zmodMulPerm N u)) :
      Equiv.Perm (ZMod q × ZMod N)) (a, b)
  simp [zmodMulPerm, Equiv.prodCongrRight_apply, RingEquiv.map_mul, hv]

lemma isRelPrime_of_zmod_unit {M : ℕ} {m : ℤ} (u : (ZMod M)ˣ)
    (hmcast : (m : ZMod M) = u) : IsRelPrime m (M : ℤ) := by
  have hunit : IsUnit (m : ZMod M) := by
    rw [hmcast]
    exact u.isUnit
  have hc : IsCoprime (M : ℤ) m := (ZMod.coe_int_isUnit_iff_isCoprime m M).mp hunit
  rw [isRelPrime_iff_isCoprime]
  simpa [isCoprime_comm] using hc

lemma not_property_of_odd_prime_power_factor {q p a : ℕ}
    (hq : Odd q) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hc : q.Coprime (p ^ a)) :
    ¬ (∀ m : ℤ, IsRelPrime m (((q * p ^ a : ℕ) : ℤ)) →
      ∃ pmt : Equiv.Perm (Fin (q * p ^ a)),
        ∀ k : Fin (q * p ^ a),
          (pmt (pmt k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD q * p ^ a]) := by
  classical
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  haveI : NeZero (q * p ^ a) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne (p ^ a))⟩
  let N := p ^ a
  letI : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
  obtain ⟨u, hgen⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
  let L := Fintype.card (ZMod N)ˣ
  let c0 : Equiv.Perm (ZMod N) := (Equiv.mulLeft u).extendDomain (unitsSubtypeEquiv (ZMod N))
  have hlong := unique_long_cycle_of_odd_prime_power (p := p) (a := a) hp hp2 ha u hgen
  have hc0 : c0 ∈ (zmodMulPerm N u).cycleFactorsFinset := by
    simpa [N, L, c0] using hlong.1
  have hc0L : c0.support.card = L := by
    simpa [N, L, c0] using hlong.2.1
  have hunique : ∀ c : Equiv.Perm (ZMod N),
      c ∈ (zmodMulPerm N u).cycleFactorsFinset → c.support.card = L → c = c0 := by
    simpa [N, L, c0] using hlong.2.2
  have hcountProd : (Equiv.Perm.cycleType
      ((Equiv.prodCongrRight (fun _ : ZMod q => zmodMulPerm N u)) :
        Equiv.Perm (ZMod q × ZMod N))).count L = q := by
    rw [product_cycleType_count_eq_card (σ := zmodMulPerm N u) (c0 := c0) hc0 hc0L
      hunique]
    exact ZMod.card q
  have hLeven : Even L := by
    have hNgt2 : 2 < N := by simpa [N] using prime_power_gt_two hp hp2 ha
    rw [show L = Fintype.card (ZMod N)ˣ by rfl, ZMod.card_units_eq_totient]
    exact Nat.totient_even hNgt2
  intro hprop
  let v : (ZMod (q * N))ˣ :=
    ((Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits).symm
      (1, u)
  have hv : (ZMod.chineseRemainder hc) (v : ZMod (q * N)) = (1, (u : ZMod N)) := by
    simpa [v] using crt_lift_unit_apply (q := q) (N := N) hc u
  obtain ⟨m, hmcast⟩ := ZMod.intCast_surjective (v : ZMod (q * N))
  have hmrel : IsRelPrime m ((q * p ^ a : ℕ) : ℤ) := by
    simpa [N] using isRelPrime_of_zmod_unit (M := q * N) v hmcast
  have hpfin := hprop m hmrel
  have hsquare : ∃ τ : Equiv.Perm (ZMod (q * N)), zmodMulPerm (q * N) v = τ ^ 2 := by
    exact zmodMulPerm_square_of_fin_property_unit (n := q * N) v (by simpa [N] using hmrel)
      hmcast hpfin
  rcases hsquare with ⟨τ, hτ⟩
  let τprod : Equiv.Perm (ZMod q × ZMod N) :=
    Equiv.permCongr (ZMod.chineseRemainder hc).toEquiv τ
  have hprodSq :
      ((Equiv.prodCongrRight (fun _ : ZMod q => zmodMulPerm N u)) :
        Equiv.Perm (ZMod q × ZMod N)) = τprod ^ 2 := by
    have hconj := crt_conj_zmodMulPerm (q := q) (N := N) hc u v hv
    rw [← hconj]
    rw [hτ]
    change Equiv.permCongr (ZMod.chineseRemainder hc).toEquiv (τ ^ 2) = τprod ^ 2
    rw [← Equiv.permCongrHom_coe]
    rw [map_pow]
    dsimp [τprod]
  have hevenCount := even_cycleType_count_of_sq
    (((Equiv.prodCongrRight (fun _ : ZMod q => zmodMulPerm N u)) :
      Equiv.Perm (ZMod q × ZMod N))) τprod hprodSq hLeven
  rw [hcountProd] at hevenCount
  exact (Nat.not_even_iff_odd.mpr hq) hevenCount

lemma not_property_of_four_dvd {n : ℕ} [NeZero n] (h4 : 4 ∣ n) :
    ¬ (∀ m : ℤ, IsRelPrime m (n : ℤ) → ∃ p : Equiv.Perm (Fin n),
      ∀ k : Fin n, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD n]) := by
  intro hprop
  have hmrel : IsRelPrime (-1 : ℤ) (n : ℤ) := by
    simpa using (isRelPrime_one_left (x := (n : ℤ))).neg_left
  have hpfin := hprop (-1) hmrel
  have hsquare : ∃ τ : Equiv.Perm (ZMod n), zmodMulPerm n (-1 : (ZMod n)ˣ) = τ ^ 2 :=
    zmodMulPerm_square_of_fin_property_unit (n := n) (-1 : (ZMod n)ˣ) hmrel (by norm_num)
      hpfin
  exact zmodMulPerm_neg_one_not_square_of_four_dvd h4 hsquare

lemma not_property_of_odd_gt_one {n : ℕ} (hnodd : Odd n) (hn1 : n ≠ 1) :
    ¬ (∀ m : ℤ, IsRelPrime m (n : ℤ) → ∃ p : Equiv.Perm (Fin n),
      ∀ k : Fin n, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD n]) := by
  classical
  have hn0 : n ≠ 0 := hnodd.pos.ne'
  obtain ⟨p, hp, hpdvd⟩ := n.exists_prime_and_dvd hn1
  let a := n.factorization p
  let N := p ^ a
  let q := n / N
  have ha : 0 < a := by
    simpa [a] using hp.factorization_pos_of_dvd hn0 hpdvd
  have hp2 : p ≠ 2 := hnodd.ne_two_of_dvd_nat hpdvd
  have hNdvd : N ∣ n := by
    simpa [N, a] using Nat.ordProj_dvd n p
  have hn_eq : q * p ^ a = n := by
    simpa [q, N] using Nat.div_mul_cancel hNdvd
  have hqodd : Odd q := hnodd.of_dvd_nat (by
    simpa [q, N] using Nat.div_dvd_of_dvd hNdvd)
  have hc : q.Coprime (p ^ a) := by
    have hpq : p.Coprime q := by
      simpa [q, N, a] using Nat.coprime_ordCompl hp hn0
    exact Nat.Coprime.pow_right a hpq.symm
  intro hprop
  let P : ℕ → Prop := fun t =>
    ∀ m : ℤ, IsRelPrime m (t : ℤ) → ∃ p : Equiv.Perm (Fin t),
      ∀ k : Fin t, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD t]
  have hprop_q : P (q * p ^ a) := by
    rw [hn_eq]
    exact hprop
  exact (not_property_of_odd_prime_power_factor hqodd hp hp2 ha hc) hprop_q

end Putnam2023B5

/--
Determine which positive integers $n$ have the following property: For all integers $m$ that are relatively prime to $n$, there exists a permutation $\pi:\{1,2,\dots,n\} \to \{1,2,\dots,n\}$ such that $\pi(\pi(k)) \equiv mk \pmod{n}$ for all $k \in \{1,2,\dots,n\}$.
-/
theorem putnam_2023_b5
  (n : ℕ) :
  n ∈ putnam_2023_b5_solution ↔
    0 < n ∧
    (∀ m : ℤ, IsRelPrime m n → ∃ p : Equiv.Perm (Fin n),
      ∀ k : Fin n, (p (p k)).1 + 1 ≡ m * (k.1 + 1) [ZMOD n]) :=
by
  constructor
  · intro hn
    rcases hn with h1 | hmod
    · subst h1
      exact ⟨by norm_num, fun m _ => Putnam2023B5.exists_perm_one m⟩
    · rcases Putnam2023B5.modEq_two_mod_four_iff.mp hmod with ⟨q, rfl, hq⟩
      exact ⟨by nlinarith [hq.pos], fun m hm =>
        Putnam2023B5.exists_perm_two_mul_odd q hq m (by simpa using hm)⟩
  · intro h
    rcases h with ⟨hnpos, hprop⟩
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      have hnz : n ≠ 0 := hnpos.ne'
      haveI : NeZero n := ⟨hnz⟩
      have hnot0 : n % 4 ≠ 0 := by
        intro h0
        exact (Putnam2023B5.not_property_of_four_dvd (n := n) (Nat.dvd_of_mod_eq_zero h0)) hprop
      have hnot1 : n % 4 ≠ 1 := by
        intro h1
        have hnodd : Odd n := by
          rw [Nat.odd_iff]
          omega
        exact (Putnam2023B5.not_property_of_odd_gt_one hnodd hn1) hprop
      have hnot3 : n % 4 ≠ 3 := by
        intro h3
        have hnodd : Odd n := by
          rw [Nat.odd_iff]
          omega
        exact (Putnam2023B5.not_property_of_odd_gt_one hnodd hn1) hprop
      have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
      have hmod : n % 4 = 2 := by omega
      rw [Nat.ModEq]
      omega
