/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L2_1b

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma isUnit_intCast_zmod_of_coprime {s : ℕ} {a : ℤ} (h : Nat.Coprime s a.natAbs) :
    IsUnit (a : ZMod s) := by
  have hgcd : Int.gcd a (s : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    exact h
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod s), ?_⟩
  have hcast : ((u * a + v * (s : ℤ) : ℤ) : ZMod s) = ((1 : ℤ) : ZMod s) :=
    congr_arg (Int.cast : ℤ → ZMod s) huv
  push_cast at hcast
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hcast
  exact hcast

private lemma card_cube_roots_mulEquiv_prod {G H K : Type*} [Monoid G] [Monoid H] [Monoid K]
    (e : G ≃* H × K) (U : G) :
    Nat.card {x : G // x ^ 3 = U} =
      Nat.card {x : H // x ^ 3 = (e U).1} * Nat.card {y : K // y ^ 3 = (e U).2} := by
  have eqv : {x : G // x ^ 3 = U} ≃
      {x : H // x ^ 3 = (e U).1} × {y : K // y ^ 3 = (e U).2} :=
    { toFun := fun x =>
        (⟨(e x.1).1, by
            have h := congr_arg Prod.fst (show e (x.1 ^ 3) = e U by rw [x.2])
            simpa [map_pow] using h⟩,
         ⟨(e x.1).2, by
            have h := congr_arg Prod.snd (show e (x.1 ^ 3) = e U by rw [x.2])
            simpa [map_pow] using h⟩)
      invFun := fun p =>
        ⟨e.symm (p.1.1, p.2.1), by
          apply e.injective
          rw [map_pow, MulEquiv.apply_symm_apply]
          ext
          · exact p.1.2
          · exact p.2.2⟩
      left_inv := fun x => by
        ext
        simp
      right_inv := fun p => by
        ext
        · simp
        · simp }
  rw [Nat.card_congr eqv, Nat.card_prod]

private lemma card_unit_cube_roots_zmod :
    ∀ s : ℕ, 1 ≤ s → ∀ U : (ZMod s)ˣ,
      Nat.card {x : (ZMod s)ˣ // x ^ 3 = U} ≤ 3 ^ smallOmega s := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs U
    by_cases hs1 : s = 1
    · subst hs1
      classical
      have hcard : Nat.card {x : (ZMod 1)ˣ // x ^ 3 = U} ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      simpa [smallOmega] using hcard
    · have hs_gt : 1 < s := by omega
      have hs0 : s ≠ 0 := by omega
      let p : ℕ := s.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ s := Nat.minFac_dvd s
      let e : ℕ := s.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hs0 hp_dvd
      let a : ℕ := p ^ e
      let b : ℕ := s / p ^ e
      have ha_dvd : a ∣ s := Nat.ordProj_dvd s p
      have hab : a * b = s := Nat.mul_div_cancel' ha_dvd
      have hcop_ab : Nat.Coprime a b :=
        (Nat.coprime_ordCompl hp hs0).pow_left e
      have ha_ge : 2 ≤ a := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with hb0 | hbpos
        · exfalso
          rw [hb0, mul_zero] at hab
          exact hs0 hab.symm
        · exact hbpos
      have hb_lt : b < s := by
        calc
          b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          _ = s := hab
      have homega : smallOmega s = smallOmega b + 1 := by
        unfold smallOmega
        have ha_pf : a.primeFactors = {p} := by
          rw [show a = p ^ e from rfl, Nat.primeFactors_pow p (by omega : e ≠ 0)]
          ext q
          simp only [Nat.mem_primeFactors, Finset.mem_singleton]
          refine ⟨fun ⟨hq, hqp, _⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp, ?_⟩
          rintro rfl
          exact ⟨hp, dvd_rfl, hp.ne_zero⟩
        have hpf : s.primeFactors = a.primeFactors ∪ b.primeFactors := by
          rw [← hab]
          exact Nat.Coprime.primeFactors_mul hcop_ab
        have hp_not_b : p ∉ b.primeFactors := by
          intro hmem
          have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hmem
          have hpa : p ∣ a := dvd_pow_self p (by omega : e ≠ 0)
          exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        rw [hpf, ha_pf, Finset.singleton_union, Finset.card_insert_of_notMem hp_not_b]
      let eRing : ZMod s ≃+* ZMod a × ZMod b :=
        (ZMod.ringEquivCongr hab.symm).trans (ZMod.chineseRemainder hcop_ab)
      let eUnits : (ZMod s)ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
        (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
      rw [card_cube_roots_mulEquiv_prod eUnits U]
      have h1 : Nat.card {x : (ZMod a)ˣ // x ^ 3 = (eUnits U).1} ≤ 3 :=
        (card_unit_cube_roots_prime_pow hp he (eUnits U).1).1
      have h2 : Nat.card {y : (ZMod b)ˣ // y ^ 3 = (eUnits U).2} ≤ 3 ^ smallOmega b :=
        ih b hb_lt hb_pos (eUnits U).2
      calc
        Nat.card {x : (ZMod a)ˣ // x ^ 3 = (eUnits U).1} *
            Nat.card {y : (ZMod b)ˣ // y ^ 3 = (eUnits U).2}
            ≤ 3 * 3 ^ smallOmega b := Nat.mul_le_mul h1 h2
        _ = 3 ^ (smallOmega b + 1) := by ring
        _ = 3 ^ smallOmega s := by rw [homega]

private def boxBody (N' : ℝ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi (fun _ : Fin 2 => Set.Icc (-N') N')

private lemma isSymmConvexBody_boxBody {N' : ℝ} (hN' : 1 ≤ N') :
    IsSymmConvexBody (boxBody N') where
  isCompact := isCompact_univ_pi (fun _ => isCompact_Icc)
  convex := convex_pi (fun _ _ => convex_Icc (-N') N')
  symm := fun x hx i _ => by
    have hi := hx i (Set.mem_univ i)
    simp only [Pi.neg_apply, Set.mem_Icc] at hi ⊢
    constructor <;> linarith
  interior_nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-N') N'), ?_, ?_, ?_⟩⟩
    · intro x hx i _
      exact Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))
    · exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    · intro i _
      simp only [Pi.zero_apply, Set.mem_Ioo]
      constructor <;> linarith

private lemma volume_boxBody_toReal {N' : ℝ} (hN' : 1 ≤ N') :
    (MeasureTheory.volume (boxBody N')).toReal = 4 * N' ^ 2 := by
  have hvol : MeasureTheory.volume (boxBody N') =
      ∏ _ : Fin 2, MeasureTheory.volume (Set.Icc (-N') N') := by
    simpa [boxBody] using MeasureTheory.volume_pi_pi (fun _ : Fin 2 => Set.Icc (-N') N')
  rw [hvol, Fin.prod_univ_two, Real.volume_Icc, ENNReal.toReal_mul]
  have hnn : 0 ≤ N' - -N' := by linarith
  rw [ENNReal.toReal_ofReal hnn]
  ring

private def congBasis (s : ℕ) (hs : 1 ≤ s) (r : ℤ) : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map
    { toFun := fun v => ![(s : ℝ) * v 0 + (r : ℝ) * v 1, v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c v => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      invFun := fun w => ![(w 0 - (r : ℝ) * w 1) / (s : ℝ), w 1]
      left_inv := fun v => by
        have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        ext i
        fin_cases i
        · simp [hs0]
        · simp
      right_inv := fun w => by
        have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        ext i
        fin_cases i
        · simp
          rw [mul_div_cancel₀ _ hs0]
          ring
        · simp }

private lemma congBasis_zero (s : ℕ) (hs : 1 ≤ s) (r : ℤ) :
    congBasis s hs r 0 = ![(s : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [congBasis, Pi.basisFun_apply]

private lemma congBasis_one (s : ℕ) (hs : 1 ≤ s) (r : ℤ) :
    congBasis s hs r 1 = ![(r : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [congBasis, Pi.basisFun_apply]

private def congLattice (s : ℕ) (hs : 1 ≤ s) (r : ℤ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ (Set.range (congBasis s hs r))

private lemma congLattice_subset_int (s : ℕ) (hs : 1 ≤ s) (r : ℤ) :
    ∀ v ∈ congLattice s hs r, ∃ x : Fin 2 → ℤ, v = fun i => (x i : ℝ) := by
  intro v hv
  refine Submodule.span_induction (p := fun v _ => ∃ x : Fin 2 → ℤ, v = fun i => (x i : ℝ))
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨![(s : ℤ), 0], ?_⟩
      ext j
      fin_cases j <;> simp [congBasis_zero]
    · refine ⟨![r, 1], ?_⟩
      ext j
      fin_cases j <;> simp [congBasis_one]
  · exact ⟨0, by ext j; simp⟩
  · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by ext j; simp⟩
  · rintro c _ _ ⟨x, rfl⟩
    exact ⟨c • x, by ext j; simp⟩

private lemma discreteTopology_of_subset_int (L : Submodule ℤ (Fin 2 → ℝ))
    (hL : ∀ v ∈ L, ∃ x : Fin 2 → ℤ, v = fun i => (x i : ℝ)) :
    DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro v
  have hball : ({v} : Set L) = Metric.ball v 1 := by
    ext w
    simp only [Set.mem_singleton_iff, Metric.mem_ball]
    constructor
    · rintro rfl
      simp
    · intro hdist
      obtain ⟨x, hx⟩ := hL v.1 v.2
      obtain ⟨y, hy⟩ := hL w.1 w.2
      apply Subtype.ext
      ext i
      have hcoord : dist (w.1 i) (v.1 i) < 1 :=
        lt_of_le_of_lt (dist_le_pi_dist w.1 v.1 i) hdist
      rw [Real.dist_eq, hx, hy] at hcoord
      dsimp only at hcoord
      have habs : |(y i : ℤ) - x i| < 1 := by
        exact_mod_cast hcoord
      rw [abs_lt] at habs
      have heq : y i = x i := by omega
      simp [hx, hy, heq]
  rw [hball]
  exact Metric.isOpen_ball

private lemma isZLattice_congLattice (s : ℕ) (hs : 1 ≤ s) (r : ℤ)
    [DiscreteTopology (congLattice s hs r)] :
    IsZLattice ℝ (congLattice s hs r) where
  span_top := top_unique <| by
    rw [← (congBasis s hs r).span_eq]
    exact Submodule.span_mono Submodule.subset_span

private lemma covolume_congLattice (s : ℕ) (hs : 1 ≤ s) (r : ℤ)
    [DiscreteTopology (congLattice s hs r)] [IsZLattice ℝ (congLattice s hs r)] :
    latticeCovolume (congLattice s hs r) = (s : ℝ) := by
  unfold latticeCovolume
  have hfd := ZSpan.isAddFundamentalDomain (congBasis s hs r) MeasureTheory.volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (congLattice s hs r) MeasureTheory.volume hfd]
  rw [MeasureTheory.Measure.real_def, ZSpan.volume_fundamentalDomain]
  have hdet : (Matrix.of (congBasis s hs r)).det = (s : ℝ) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply, congBasis_zero, congBasis_one]
  simp [hdet]

private lemma mem_congLattice_of_modEq {s : ℕ} (hs : 1 ≤ s) {r : ℤ} {x : Fin 2 → ℤ}
    (hmod : x 0 ≡ r * x 1 [ZMOD (s : ℤ)]) :
    (fun i => (x i : ℝ)) ∈ congLattice s hs r := by
  have hdvd : (s : ℤ) ∣ x 0 - r * x 1 := Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨k, hk⟩ := hdvd
  have hcomb : k • congBasis s hs r 0 + (x 1) • congBasis s hs r 1 = fun i => (x i : ℝ) := by
    ext i
    fin_cases i
    · have hx0 : x 0 = (s : ℤ) * k + r * x 1 := by linarith
      simp [congBasis_zero, congBasis_one, hx0]
      ring
    · simp [congBasis_zero, congBasis_one]
  rw [← hcomb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ k (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ (x 1) (Submodule.subset_span ⟨1, rfl⟩))

private lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α]
    (R : Finset α) (T : α → Set β) (hfin : ∀ a ∈ R, (T a).Finite) :
    (⋃ a ∈ (R : Set α), T a).ncard ≤ ∑ a ∈ R, (T a).ncard := by
  classical
  induction R using Finset.induction with
  | empty =>
    simp
  | @insert a R ha ih =>
    have hfin_R : ∀ b ∈ R, (T b).Finite := fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hunion : (⋃ b ∈ ((insert a R : Finset α) : Set α), T b) =
        T a ∪ ⋃ b ∈ (R : Set α), T b := by
      simp [Finset.coe_insert]
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le (T a) (⋃ b ∈ (R : Set α), T b)).trans
      (Nat.add_le_add_left (ih hfin_R) _)

theorem n_zero_fiber_count
    (s : ℕ) (hs : 1 ≤ s) (q₂ q₃ : ℤ) (hcop : Nat.Coprime s (q₂ * q₃).natAbs)
    (N' : ℝ) (hN' : 1 ≤ N') :
    ({n : Fin 2 → ℤ | (∀ i : Fin 2, (n i : ℝ) ∈ Set.Icc (-N') N') ∧
        IsPrimVec n ∧
        (n 0) ^ 3 * q₃ + (n 1) ^ 3 * q₂ ≡ 0 [ZMOD (s : ℤ)]}).Finite ∧
      (({n : Fin 2 → ℤ | (∀ i : Fin 2, (n i : ℝ) ∈ Set.Icc (-N') N') ∧
          IsPrimVec n ∧
          (n 0) ^ 3 * q₃ + (n 1) ^ 3 * q₂ ≡ 0 [ZMOD (s : ℤ)]}).ncard : ℝ) ≤
        (3 : ℝ) ^ smallOmega s * (2 + 50 * N' ^ 2 / (s : ℝ)) := by
  classical
  have : NeZero s := ⟨by omega⟩
  set S : Set (Fin 2 → ℤ) :=
    {n : Fin 2 → ℤ | (∀ i : Fin 2, (n i : ℝ) ∈ Set.Icc (-N') N') ∧
      IsPrimVec n ∧
      (n 0) ^ 3 * q₃ + (n 1) ^ 3 * q₂ ≡ 0 [ZMOD (s : ℤ)]}
  have hcop2 : Nat.Coprime s q₂.natAbs := by
    rw [Int.natAbs_mul] at hcop
    exact Nat.Coprime.coprime_mul_right_right hcop
  have hcop3 : Nat.Coprime s q₃.natAbs := by
    rw [Int.natAbs_mul] at hcop
    exact Nat.Coprime.coprime_mul_left_right hcop
  obtain ⟨v₂, hv₂⟩ := isUnit_intCast_zmod_of_coprime hcop2
  obtain ⟨v₃, hv₃⟩ := isUnit_intCast_zmod_of_coprime hcop3
  let U : (ZMod s)ˣ := -v₂ * v₃⁻¹
  let R : Finset (ZMod s)ˣ := Finset.univ.filter (fun lam : (ZMod s)ˣ => lam ^ 3 = U)
  let rOf : (ZMod s)ˣ → ℤ := fun lam => ((lam : ZMod s).val : ℤ)
  let T : (ZMod s)ˣ → Set (Fin 2 → ℤ) := fun lam =>
    {x : Fin 2 → ℤ | (fun i => (x i : ℝ)) ∈ congLattice s hs (rOf lam) ∧
      (fun i => (x i : ℝ)) ∈ boxBody N' ∧ IsPrimVec x}
  have hsub : S ⊆ ⋃ lam ∈ (R : Set (ZMod s)ˣ), T lam := by
    intro n hn
    rcases hn with ⟨hbox, hprim, hcong⟩
    have hcop_n : ∀ j : Fin 2, Nat.Coprime s (n j).natAbs := by
      intro j
      by_contra hnc
      have hne1 : Nat.gcd s (n j).natAbs ≠ 1 := hnc
      let p : ℕ := (Nat.gcd s (n j).natAbs).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne1
      have hpd : p ∣ Nat.gcd s (n j).natAbs := Nat.minFac_dvd _
      have hps : p ∣ s := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpnj : p ∣ (n j).natAbs := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hdvd_sum : (p : ℤ) ∣ (n 0) ^ 3 * q₃ + (n 1) ^ 3 * q₂ := by
        have hs_dvd : (s : ℤ) ∣ (n 0) ^ 3 * q₃ + (n 1) ^ 3 * q₂ := by
          simpa using Int.modEq_iff_dvd.mp hcong.symm
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hps) hs_dvd
      have hpnj_int : (p : ℤ) ∣ n j := Int.natCast_dvd.mpr hpnj
      have hboth : p ∣ (n 0).natAbs ∧ p ∣ (n 1).natAbs := by
        fin_cases j
        · refine ⟨hpnj, ?_⟩
          have hdvd_term : (p : ℤ) ∣ (n 0) ^ 3 * q₃ :=
            dvd_mul_of_dvd_left (dvd_pow hpnj_int (by norm_num)) q₃
          have hdvd_other : (p : ℤ) ∣ (n 1) ^ 3 * q₂ := by
            have := dvd_sub hdvd_sum hdvd_term
            simpa using this
          have hdvd_nat : p ∣ (n 1).natAbs ^ 3 * q₂.natAbs := by
            have := Int.natCast_dvd.mp hdvd_other
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          rcases hp.dvd_mul.mp hdvd_nat with h1 | h2
          · exact hp.dvd_of_dvd_pow h1
          · exfalso
            exact hp.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hps h2)
        · refine ⟨?_, hpnj⟩
          have hdvd_term : (p : ℤ) ∣ (n 1) ^ 3 * q₂ :=
            dvd_mul_of_dvd_left (dvd_pow hpnj_int (by norm_num)) q₂
          have hdvd_other : (p : ℤ) ∣ (n 0) ^ 3 * q₃ := by
            have := dvd_sub hdvd_sum hdvd_term
            simpa using this
          have hdvd_nat : p ∣ (n 0).natAbs ^ 3 * q₃.natAbs := by
            have := Int.natCast_dvd.mp hdvd_other
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          rcases hp.dvd_mul.mp hdvd_nat with h1 | h2
          · exact hp.dvd_of_dvd_pow h1
          · exfalso
            exact hp.not_dvd_one (hcop3.gcd_eq_one ▸ Nat.dvd_gcd hps h2)
      have hpgcd : p ∣ Finset.gcd Finset.univ (fun i : Fin 2 => (n i).natAbs) := by
        refine Finset.dvd_gcd (fun i _ => ?_)
        fin_cases i
        · exact hboth.1
        · exact hboth.2
      rw [hprim] at hpgcd
      exact hp.not_dvd_one hpgcd
    obtain ⟨u₀, hu₀⟩ := isUnit_intCast_zmod_of_coprime (hcop_n 0)
    obtain ⟨u₁, hu₁⟩ := isUnit_intCast_zmod_of_coprime (hcop_n 1)
    let lam : (ZMod s)ˣ := u₀ * u₁⁻¹
    have hlam_mem : lam ∈ R := by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : ((n 0 : ZMod s) ^ 3 * (q₃ : ZMod s) + (n 1 : ZMod s) ^ 3 * (q₂ : ZMod s)) = 0 := by
        have h := (ZMod.intCast_eq_intCast_iff _ _ s).mpr hcong
        simpa using h
      rw [← hu₀, ← hu₁, ← hv₂, ← hv₃] at hz
      apply mul_right_cancel (b := u₁ ^ 3 * v₃)
      have hlhs : lam ^ 3 * (u₁ ^ 3 * v₃) = u₀ ^ 3 * v₃ := by
        dsimp [lam]
        rw [mul_pow, mul_assoc, ← mul_assoc (u₁⁻¹ ^ 3), ← mul_pow, inv_mul_cancel, one_pow,
          one_mul]
      have hrhs : U * (u₁ ^ 3 * v₃) = (-v₂) * u₁ ^ 3 := by
        dsimp [U]
        rw [mul_comm (u₁ ^ 3) v₃, ← mul_assoc, mul_assoc (-v₂), inv_mul_cancel, mul_one]
      apply Units.ext
      rw [hlhs, hrhs]
      push_cast
      rw [eq_neg_of_add_eq_zero_left hz]
      ring
    refine Set.mem_iUnion₂.mpr ⟨lam, hlam_mem, ?_, ?_, hprim⟩
    · apply mem_congLattice_of_modEq hs
      rw [← ZMod.intCast_eq_intCast_iff]
      have hr : ((rOf lam : ℤ) : ZMod s) = (lam : ZMod s) := by
        simp [rOf]
      push_cast
      rw [hr, ← hu₀, ← hu₁]
      simp [lam, mul_assoc]
    · intro i _
      exact hbox i
  have hT : ∀ lam : (ZMod s)ˣ, (T lam).Finite ∧
      ((T lam).ncard : ℝ) ≤ 2 + 50 * N' ^ 2 / (s : ℝ) := by
    intro lam
    have hL_sub := congLattice_subset_int s hs (rOf lam)
    have : DiscreteTopology (congLattice s hs (rOf lam)) :=
      discreteTopology_of_subset_int (congLattice s hs (rOf lam)) hL_sub
    have : IsZLattice ℝ (congLattice s hs (rOf lam)) :=
      isZLattice_congLattice s hs (rOf lam)
    have h2d := card_prim_lattice_inter_body_2d (congLattice s hs (rOf lam)) (boxBody N')
      (isSymmConvexBody_boxBody hN') hL_sub
    refine ⟨h2d.1, ?_⟩
    have hbound := h2d.2
    rw [volume_boxBody_toReal hN', covolume_congLattice s hs (rOf lam)] at hbound
    calc
      ((T lam).ncard : ℝ) ≤ 2 + (25 / 2 : ℝ) * (4 * N' ^ 2 / (s : ℝ)) := hbound
      _ = 2 + 50 * N' ^ 2 / (s : ℝ) := by ring
  have hfin_union : (⋃ lam ∈ (R : Set (ZMod s)ˣ), T lam).Finite :=
    R.finite_toSet.biUnion (fun lam _ => (hT lam).1)
  have hfin_S : S.Finite := hfin_union.subset hsub
  refine ⟨hfin_S, ?_⟩
  have hncard_nat : S.ncard ≤ ∑ lam ∈ R, (T lam).ncard :=
    (Set.ncard_le_ncard hsub hfin_union).trans
      (ncard_biUnion_finset_le R T (fun lam _ => (hT lam).1))
  have hR_card : R.card ≤ 3 ^ smallOmega s := by
    have h1 : R.card = Nat.card {x : (ZMod s)ˣ // x ^ 3 = U} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    exact card_unit_cube_roots_zmod s hs U
  have hnonneg : (0 : ℝ) ≤ 2 + 50 * N' ^ 2 / (s : ℝ) := by positivity
  calc
    (S.ncard : ℝ) ≤ ((∑ lam ∈ R, (T lam).ncard : ℕ) : ℝ) := by exact_mod_cast hncard_nat
    _ = ∑ lam ∈ R, ((T lam).ncard : ℝ) := by push_cast; rfl
    _ ≤ ∑ _lam ∈ R, (2 + 50 * N' ^ 2 / (s : ℝ)) :=
        Finset.sum_le_sum (fun lam _ => (hT lam).2)
    _ = (R.card : ℝ) * (2 + 50 * N' ^ 2 / (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((3 : ℝ) ^ smallOmega s) * (2 + 50 * N' ^ 2 / (s : ℝ)) := by
        gcongr
        exact_mod_cast hR_card

end Cl3SecondMoment
end
