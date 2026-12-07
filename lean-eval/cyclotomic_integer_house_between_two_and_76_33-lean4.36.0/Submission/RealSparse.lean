import Submission.LogMoment

namespace Submission.Cassels

noncomputable section

open NumberField
open scoped ZMod
open AddChar ZMod

def IsSumOfAtMostFourRootsOfUnity
    {K : Type*} [Field K] (x : K) : Prop :=
  ∃ l : List K, l.length ≤ 4 ∧
    (∀ u ∈ l, IsOfFinOrder u) ∧ l.sum = x

def IsSumOfAtMostTwoRootsOfUnity
    {K : Type*} [Field K] (x : K) : Prop :=
  ∃ l : List K, l.length ≤ 2 ∧
    (∀ u ∈ l, IsOfFinOrder u) ∧ l.sum = x

lemma isSumOfAtMostTwo_of_order_or_sum_two
    {K : Type*} [Field K] {x : K}
    (hx : IsOfFinOrder x ∨ IsSumOfTwoRootsOfUnity x) :
    IsSumOfAtMostTwoRootsOfUnity x := by
  rcases hx with hx | hx
  · exact ⟨[x], by simp, by simpa, by simp⟩
  · obtain ⟨u, v, hu, hv, rfl⟩ := hx
    exact ⟨[u, v], by simp, by simp [hu, hv], by simp⟩

lemma isSumOfAtMostTwo_mul_left
    {K : Type*} [Field K] {u x : K} (hu : IsOfFinOrder u)
    (hx : IsSumOfAtMostTwoRootsOfUnity x) :
    IsSumOfAtMostTwoRootsOfUnity (u * x) := by
  obtain ⟨l, hlen, hroots, rfl⟩ := hx
  refine ⟨l.map (u * ·), by simpa, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact hu.mul (hroots w hw)
  · simpa using
      (List.sum_map_mul_left l (fun w : K => w) u)

lemma isSumOfAtMostFour_add_of_two
    {K : Type*} [Field K] {x y : K}
    (hx : IsSumOfAtMostTwoRootsOfUnity x)
    (hy : IsSumOfAtMostTwoRootsOfUnity y) :
    IsSumOfAtMostFourRootsOfUnity (x + y) := by
  obtain ⟨lx, hlx, hxroots, hxl⟩ := hx
  obtain ⟨ly, hly, hyroots, hyl⟩ := hy
  refine ⟨lx ++ ly, by simp; omega, ?_, by simp [hxl, hyl]⟩
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hxroots u hu
  · exact hyroots u hu

lemma isSumOfAtMostFour_of_isOfFinOrder
    {K : Type*} [Field K] {x : K} (hx : IsOfFinOrder x) :
    IsSumOfAtMostFourRootsOfUnity x := by
  exact ⟨[x], by simp, by simpa, by simp⟩

lemma isSumOfAtMostFour_of_isSumOfTwoRootsOfUnity
    {K : Type*} [Field K] {x : K} (hx : IsSumOfTwoRootsOfUnity x) :
    IsSumOfAtMostFourRootsOfUnity x := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hx
  exact ⟨[u, v], by simp, by simp [hu, hv], by simp⟩

lemma isSumOfAtMostFour_mul_left
    {K : Type*} [Field K] {u x : K} (hu : IsOfFinOrder u)
    (hx : IsSumOfAtMostFourRootsOfUnity x) :
    IsSumOfAtMostFourRootsOfUnity (u * x) := by
  obtain ⟨l, hlen, hroots, rfl⟩ := hx
  refine ⟨l.map (u * ·), by simpa, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact hu.mul (hroots w hw)
  · simpa using
      (List.sum_map_mul_left l (fun w : K => w) u)

lemma isSumOfAtMostFour_add
    {K : Type*} [Field K] {x y : K}
    (hx : IsSumOfAtMostFourRootsOfUnity x)
    (hy : IsSumOfAtMostFourRootsOfUnity y)
    (hlen : ∀ lx ly : List K,
      lx.length ≤ 4 → ly.length ≤ 4 →
      lx.sum = x → ly.sum = y → lx.length + ly.length ≤ 4) :
    IsSumOfAtMostFourRootsOfUnity (x + y) := by
  obtain ⟨lx, hlx, hxroots, hxl⟩ := hx
  obtain ⟨ly, hly, hyroots, hyl⟩ := hy
  refine ⟨lx ++ ly, ?_, ?_, ?_⟩
  · simpa using hlen lx ly hlx hly hxl hyl
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hxroots u hu
    · exact hyroots u hu
  · simp [hxl, hyl]

lemma isSumOfAtMostFour_add_of_lengths
    {K : Type*} [Field K] {x y : K}
    {lx ly : List K} (_hlx : lx.length ≤ 4) (_hly : ly.length ≤ 4)
    (hxy : lx.length + ly.length ≤ 4)
    (hxroots : ∀ u ∈ lx, IsOfFinOrder u)
    (hyroots : ∀ u ∈ ly, IsOfFinOrder u)
    (hxl : lx.sum = x) (hyl : ly.sum = y) :
    IsSumOfAtMostFourRootsOfUnity (x + y) := by
  refine ⟨lx ++ ly, by simpa, ?_, by simp [hxl, hyl]⟩
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hxroots u hu
  · exact hyroots u hu

lemma zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_two : p ≠ 2)
    (r : ZMod p) : -r = r ↔ r = 0 := by
  constructor
  · intro hr
    rcases r.neg_eq_self_iff.mp hr with hr0 | hval
    · exact hr0
    · have htwo_dvd : 2 ∣ p := ⟨r.val, hval.symm⟩
      rcases (Nat.dvd_prime Fact.out).mp htwo_dvd with htwo_one | htwo_p
      · norm_num at htwo_one
      · exact (hp_two htwo_p.symm).elim
  · rintro rfl
    simp

lemma neg_stable_finset_card_two
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_two : p ≠ 2)
    (S : Finset (ZMod p)) (hneg : ∀ r, -r ∈ S ↔ r ∈ S)
    (hcard : S.card = 2) :
    ∃ r : ZMod p, r ≠ 0 ∧ S = {r, -r} := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcard
  have haS : a ∈ S := by simp [hS]
  have hbS : b ∈ S := by simp [hS]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hnbS : -b ∈ S := (hneg b).2 hbS
    rw [hS] at hnbS
    rcases Finset.mem_insert.mp hnbS with hnb | hnb
    · have hb0 : b = 0 := by
        rw [ha0] at hnb
        simpa using congrArg Neg.neg hnb
      exact hab (ha0.trans hb0.symm)
    · have hnbb : -b = b := Finset.mem_singleton.mp hnb
      have hb0 := (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two b).mp hnbb
      exact hab (ha0.trans hb0.symm)
  have hnaS : -a ∈ S := (hneg a).2 haS
  rw [hS] at hnaS
  have hna_eq_b : -a = b := by
    rcases Finset.mem_insert.mp hnaS with hnaa | hnab
    · have ha0 := (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two a).mp hnaa
      exact (ha_ne ha0).elim
    · exact Finset.mem_singleton.mp hnab
  refine ⟨a, ha_ne, ?_⟩
  rw [hS, hna_eq_b]

lemma neg_stable_finset_card_one
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_two : p ≠ 2)
    (S : Finset (ZMod p)) (hneg : ∀ r, -r ∈ S ↔ r ∈ S)
    (hcard : S.card = 1) : S = {0} := by
  obtain ⟨a, hS⟩ := Finset.card_eq_one.mp hcard
  have haS : a ∈ S := by simp [hS]
  have hnaS : -a ∈ S := (hneg a).2 haS
  rw [hS] at hnaS
  have hnaa : -a = a := Finset.mem_singleton.mp hnaS
  have ha0 := (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two a).mp hnaa
  rw [hS, ha0]

lemma neg_stable_finset_card_three
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_two : p ≠ 2)
    (S : Finset (ZMod p)) (hneg : ∀ r, -r ∈ S ↔ r ∈ S)
    (hcard : S.card = 3) :
    ∃ r : ZMod p, r ≠ 0 ∧ S = {0, r, -r} := by
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
  have haS : a ∈ S := by simp [hS]
  have hbS : b ∈ S := by simp [hS]
  have hcS : c ∈ S := by simp [hS]
  have hzero : a = 0 ∨ b = 0 ∨ c = 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨ha0, hb0, hc0⟩ := hnone
    have hnaS : -a ∈ S := (hneg a).2 haS
    rw [hS] at hnaS
    have hna : -a = b ∨ -a = c := by
      rcases Finset.mem_insert.mp hnaS with hnaa | hnarest
      · have := (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two a).mp hnaa
        exact (ha0 this).elim
      · rcases Finset.mem_insert.mp hnarest with hnab | hnac
        · exact Or.inl hnab
        · exact Or.inr (Finset.mem_singleton.mp hnac)
    rcases hna with hna | hna
    · have hncS : -c ∈ S := (hneg c).2 hcS
      rw [hS] at hncS
      rcases Finset.mem_insert.mp hncS with hnca | hncrest
      · have hca : c = -a := by
          simpa using congrArg Neg.neg hnca
        exact hbc (hca.trans hna).symm
      · rcases Finset.mem_insert.mp hncrest with hncb | hncc
        · have hcb : c = -b := by
            simpa using congrArg Neg.neg hncb
          have hba : -b = a := by
            simpa using (congrArg Neg.neg hna).symm
          exact hac (hcb.trans hba).symm
        · have hncc' : -c = c := Finset.mem_singleton.mp hncc
          exact hc0 ((zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two c).mp hncc')
    · have hnbS : -b ∈ S := (hneg b).2 hbS
      rw [hS] at hnbS
      rcases Finset.mem_insert.mp hnbS with hnba | hnbrest
      · have hba : b = -a := by
          simpa using congrArg Neg.neg hnba
        exact hbc (hba.trans hna)
      · rcases Finset.mem_insert.mp hnbrest with hnbb | hnbc
        · have hnbb' : -b = b := hnbb
          exact hb0 ((zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two b).mp hnbb')
        · have hbc' : b = -c := by
            simpa using congrArg Neg.neg (Finset.mem_singleton.mp hnbc)
          have hca : -c = a := by
            simpa using (congrArg Neg.neg hna).symm
          exact hab (hbc'.trans hca).symm
  rcases hzero with ha0 | hb0 | hc0
  · refine ⟨b, ?_, ?_⟩
    · intro hbzero
      exact hab (ha0.trans hbzero.symm)
    · have hnbS : -b ∈ S := (hneg b).2 hbS
      rw [hS, ha0] at hnbS
      have hnbc : -b = c := by
        rcases Finset.mem_insert.mp hnbS with hnb0 | hnbrest
        · have hbzero : b = 0 := by simpa using congrArg Neg.neg hnb0
          exact (hab (ha0.trans hbzero.symm)).elim
        · rcases Finset.mem_insert.mp hnbrest with hnbb | hnbc
          · have hbzero :=
              (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two b).mp hnbb
            exact (hab (ha0.trans hbzero.symm)).elim
          · exact Finset.mem_singleton.mp hnbc
      rw [hS, ha0, hnbc]
  · refine ⟨a, ?_, ?_⟩
    · intro hazero
      exact hab (hazero.trans hb0.symm)
    · have hnaS : -a ∈ S := (hneg a).2 haS
      rw [hS, hb0] at hnaS
      have hnac : -a = c := by
        rcases Finset.mem_insert.mp hnaS with hnaa | hnarest
        · have hazero :=
              (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two a).mp hnaa
          exact (hab (hazero.trans hb0.symm)).elim
        · rcases Finset.mem_insert.mp hnarest with hna0 | hnac
          · have hazero : a = 0 := by simpa using congrArg Neg.neg hna0
            exact (hab (hazero.trans hb0.symm)).elim
          · exact Finset.mem_singleton.mp hnac
      ext x
      simp only [hS, hb0, Finset.mem_insert, Finset.mem_singleton]
      rw [hnac]
      aesop
  · refine ⟨a, ?_, ?_⟩
    · intro hazero
      exact hac (hazero.trans hc0.symm)
    · have hnaS : -a ∈ S := (hneg a).2 haS
      rw [hS, hc0] at hnaS
      have hnab : -a = b := by
        rcases Finset.mem_insert.mp hnaS with hnaa | hnarest
        · have hazero :=
              (zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two a).mp hnaa
          exact (hac (hazero.trans hc0.symm)).elim
        · rcases Finset.mem_insert.mp hnarest with hnab | hna0
          · exact hnab
          · have hazero : a = 0 := by
              simpa using congrArg Neg.neg (Finset.mem_singleton.mp hna0)
            exact (hac (hazero.trans hc0.symm)).elim
      ext x
      simp only [hS, hc0, Finset.mem_insert, Finset.mem_singleton]
      rw [hnab]
      aesop

lemma neg_stable_finset_card_four
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_two : p ≠ 2)
    (S : Finset (ZMod p)) (hneg : ∀ r, -r ∈ S ↔ r ∈ S)
    (hcard : S.card = 4) :
    ∃ r s : ZMod p, r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ r ≠ -s ∧
      S = {r, -r, s, -s} := by
  classical
  have hexists : ∃ r ∈ S, r ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : S ⊆ {(0 : ZMod p)} := by
      intro r hr
      simp [h r hr]
    have hle := Finset.card_le_card hsub
    simp [hcard] at hle
  obtain ⟨r, hrS, hr0⟩ := hexists
  have hrneg : r ≠ -r := by
    intro hr
    exact hr0 ((zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp hr.symm)
  let P : Finset (ZMod p) := {r, -r}
  have hPsub : P ⊆ S := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrS
    · exact (hneg r).2 hrS
  have hPcard : P.card = 2 := by simp [P, hrneg]
  let T : Finset (ZMod p) := S \ P
  have hTcard : T.card = 2 := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset hPsub, hcard, hPcard]
  have hPneg (x : ZMod p) : -x ∈ P ↔ x ∈ P := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro hx
    · rcases hx with hx | hx
      · right
        simpa using congrArg Neg.neg hx
      · left
        simpa using congrArg Neg.neg hx
    · rcases hx with hx | hx
      · right
        simpa using congrArg Neg.neg hx
      · left
        simpa using congrArg Neg.neg hx
  have hTneg (x : ZMod p) : -x ∈ T ↔ x ∈ T := by
    simp only [T, Finset.mem_sdiff]
    rw [hneg, hPneg]
  obtain ⟨s, hs0, hT⟩ :=
    neg_stable_finset_card_two hp_two T hTneg hTcard
  have hsT : s ∈ T := by simp [hT]
  have hsr : s ≠ r := by
    intro hsr
    subst s
    exact (Finset.mem_sdiff.mp hsT).2 (by simp [P])
  have hsnr : s ≠ -r := by
    intro hsnr
    subst s
    exact (Finset.mem_sdiff.mp hsT).2 (by simp [P])
  refine ⟨r, s, hr0, hs0, hsr.symm, ?_, ?_⟩
  · exact fun hrs => hsnr (by simpa using (congrArg Neg.neg hrs).symm)
  · calc
      S = P ∪ T := (Finset.union_sdiff_of_subset hPsub).symm
      _ = {r, -r, s, -s} := by
        ext x
        simp [P, hT, or_left_comm]

lemma star_eq_neg_of_zmod_fourier_real
    {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (Φ : ZMod N → ℂ)
    (hreal : ∀ k : ZMod N,
      star (∑ j : ZMod N,
        AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j) =
          ∑ j : ZMod N,
            AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j)
    (r : ZMod N) : star (Φ r) = Φ (-r) := by
  classical
  let χ : AddChar (ZMod N) ℂ := AddChar.zmodChar N hω.pow_eq_one
  let F : ZMod N → ℂ := fun k => ∑ j : ZMod N, χ (-(j * k)) * Φ j
  have hχ_primitive : χ.IsPrimitive := by
    simpa [χ] using AddChar.zmodChar_primitive_of_primitive_root N hω
  have hχstar (a : ZMod N) : star (χ a) = χ (-a) := by
    have hpow : (χ a) ^ N = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    have hnorm : ‖χ a‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne N)
    have hnormSq : Complex.normSq (χ a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hinv : (χ a)⁻¹ = star (χ a) := by
      rw [Complex.inv_def, hnormSq]
      simp
    rw [← hinv, ← map_neg_eq_inv]
  have hsum (t : ZMod N) :
      ∑ k : ZMod N, χ (t * k) = if t = 0 then N else 0 := by
    split_ifs with ht
    · simp [ht]
    · simpa [mulShift_apply, mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (hχ_primitive ht)
  have hinvert (s : ZMod N) :
      ∑ k : ZMod N, χ (s * k) * F k = N * Φ s := by
    dsimp [F]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ j : ZMod N, ∑ k : ZMod N,
          χ (s * k) * (χ (-(j * k)) * Φ j) =
          ∑ j : ZMod N, (∑ k : ZMod N, χ ((s - j) * k)) * Φ j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            rw [← mul_assoc, ← map_add_eq_mul]
            congr 1
            ring_nf
      _ = N * Φ s := by
        simp [hsum, sub_eq_zero]
  have hFreal (k : ZMod N) : star (F k) = F k := by
    simpa only [F, χ] using hreal k
  have hterm (k : ZMod N) :
      star (χ (r * k) * F k) = χ ((-r) * k) * F k := by
    calc
      star (χ (r * k) * F k) = star (χ (r * k)) * star (F k) :=
        map_mul (starRingEnd ℂ) _ _
      _ = χ (-(r * k)) * F k := by rw [hχstar, hFreal]
      _ = χ ((-r) * k) * F k := by
        congr 1
        ring_nf
  have hconj : (N : ℂ) * star (Φ r) = (N : ℂ) * Φ (-r) := by
    have hr := congrArg (starRingEnd ℂ) (hinvert r)
    rw [map_mul] at hr
    simp only [map_natCast] at hr
    rw [map_sum] at hr
    symm at hr
    change (N : ℂ) * star (Φ r) =
      ∑ k : ZMod N, star (χ (r * k) * F k) at hr
    rw [show (∑ k : ZMod N, star (χ (r * k) * F k)) =
        ∑ k : ZMod N, χ ((-r) * k) * F k by
      apply Finset.sum_congr rfl
      intro k _
      exact hterm k] at hr
    exact hr.trans (hinvert (-r))
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hcoeff : star (Φ r) = Φ (-r) := mul_left_cancel₀ hN hconj
  exact hcoeff

lemma normSq_eq_neg_of_zmod_fourier_real
    {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (Φ : ZMod N → ℂ)
    (hreal : ∀ k : ZMod N,
      star (∑ j : ZMod N,
        AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j) =
          ∑ j : ZMod N,
            AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j)
    (r : ZMod N) :
    Complex.normSq (Φ r) = Complex.normSq (Φ (-r)) := by
  have hcoeff := star_eq_neg_of_zmod_fourier_real hω Φ hreal r
  have hnorm := congrArg norm hcoeff
  rw [norm_star] at hnorm
  simp only [Complex.normSq_eq_norm_sq, hnorm]

lemma star_sub_eq_neg_of_zmod_fourier_real_off_zero
    {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (Φ : ZMod N → ℂ)
    (hreal : ∀ k : ZMod N, k ≠ 0 →
      star (∑ j : ZMod N,
        AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j) =
          ∑ j : ZMod N,
            AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j)
    (r s : ZMod N) :
    star (Φ r - Φ s) = Φ (-r) - Φ (-s) := by
  classical
  let χ : AddChar (ZMod N) ℂ := AddChar.zmodChar N hω.pow_eq_one
  let F : ZMod N → ℂ := fun k => ∑ j : ZMod N, χ (-(j * k)) * Φ j
  have hχ_primitive : χ.IsPrimitive := by
    simpa [χ] using AddChar.zmodChar_primitive_of_primitive_root N hω
  have hχstar (a : ZMod N) : star (χ a) = χ (-a) := by
    have hpow : (χ a) ^ N = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    have hnorm : ‖χ a‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne N)
    have hnormSq : Complex.normSq (χ a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hinv : (χ a)⁻¹ = star (χ a) := by
      rw [Complex.inv_def, hnormSq]
      simp
    rw [← hinv, ← map_neg_eq_inv]
  have hsum (t : ZMod N) :
      ∑ k : ZMod N, χ (t * k) = if t = 0 then N else 0 := by
    split_ifs with ht
    · simp [ht]
    · simpa [mulShift_apply, mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (hχ_primitive ht)
  have hinvert (u : ZMod N) :
      ∑ k : ZMod N, χ (u * k) * F k = N * Φ u := by
    dsimp [F]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ j : ZMod N, ∑ k : ZMod N,
          χ (u * k) * (χ (-(j * k)) * Φ j) =
          ∑ j : ZMod N, (∑ k : ZMod N, χ ((u - j) * k)) * Φ j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            rw [← mul_assoc, ← map_add_eq_mul]
            congr 1
            ring_nf
      _ = N * Φ u := by
        simp [hsum, sub_eq_zero]
  have hdiff (u v : ZMod N) :
      N * (Φ u - Φ v) =
        ∑ k : ZMod N, (χ (u * k) - χ (v * k)) * F k := by
    calc
      N * (Φ u - Φ v) = N * Φ u - N * Φ v := by ring
      _ = (∑ k : ZMod N, χ (u * k) * F k) -
          ∑ k : ZMod N, χ (v * k) * F k := by rw [hinvert, hinvert]
      _ = ∑ k : ZMod N, (χ (u * k) - χ (v * k)) * F k := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hterm (k : ZMod N) :
      star ((χ (r * k) - χ (s * k)) * F k) =
        (χ ((-r) * k) - χ ((-s) * k)) * F k := by
    by_cases hk : k = 0
    · subst k
      simp
    · calc
        star ((χ (r * k) - χ (s * k)) * F k) =
            star (χ (r * k) - χ (s * k)) * star (F k) :=
              map_mul (starRingEnd ℂ) _ _
        _ = (star (χ (r * k)) - star (χ (s * k))) * star (F k) := by
              exact congrArg (fun x : ℂ => x * star (F k))
                (map_sub (starRingEnd ℂ) _ _)
        _ = (χ (-(r * k)) - χ (-(s * k))) * star (F k) := by
              rw [hχstar, hχstar]
        _ = (χ ((-r) * k) - χ ((-s) * k)) * F k := by
          have hF : star (F k) = F k := by
            simpa only [F, χ] using hreal k hk
          rw [hF]
          congr 2 <;> ring_nf
  have hconj := congrArg (starRingEnd ℂ) (hdiff r s)
  rw [map_mul, map_sub, map_sum] at hconj
  simp only [map_natCast] at hconj
  change (N : ℂ) * (star (Φ r) - star (Φ s)) =
      ∑ k : ZMod N, star ((χ (r * k) - χ (s * k)) * F k) at hconj
  rw [show (∑ k : ZMod N,
      star ((χ (r * k) - χ (s * k)) * F k)) =
        ∑ k : ZMod N,
          (χ ((-r) * k) - χ ((-s) * k)) * F k by
    apply Finset.sum_congr rfl
    intro k _
    exact hterm k] at hconj
  have htarget := hdiff (-r) (-s)
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hcoeff' : star (Φ r) - star (Φ s) = Φ (-r) - Φ (-s) := by
    apply mul_left_cancel₀ hN
    exact hconj.trans htarget.symm
  have hcoeff : star (Φ r - Φ s) = Φ (-r) - Φ (-s) := by
    calc
      star (Φ r - Φ s) = star (Φ r) - star (Φ s) :=
        map_sub (starRingEnd ℂ) _ _
      _ = Φ (-r) - Φ (-s) := hcoeff'
  exact hcoeff

lemma normSq_sub_eq_neg_of_zmod_fourier_real_off_zero
    {N : ℕ} [NeZero N] {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (Φ : ZMod N → ℂ)
    (hreal : ∀ k : ZMod N, k ≠ 0 →
      star (∑ j : ZMod N,
        AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j) =
          ∑ j : ZMod N,
            AddChar.zmodChar N hω.pow_eq_one (-(j * k)) * Φ j)
    (r s : ZMod N) :
    Complex.normSq (Φ r - Φ s) =
      Complex.normSq (Φ (-r) - Φ (-s)) := by
  have hcoeff := star_sub_eq_neg_of_zmod_fourier_real_off_zero
    hω Φ hreal r s
  have hnorm := congrArg norm hcoeff
  rw [norm_star] at hnorm
  simp only [Complex.normSq_eq_norm_sq, hnorm]

lemma normSq_residueBlock_eq_neg_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (r : ZMod p) :
    Complex.normSq (ι (residueBlock p m f r)) =
      Complex.normSq (ι (residueBlock p m f (-r))) := by
  let Φ : ZMod p → ℂ := residueCoeff p m f ι
  have hfourier_real (k : ZMod p) :
      star (∑ j : ZMod p,
        AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
          (-(j * k)) * Φ j) =
        ∑ j : ZMod p,
          AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
            (-(j * k)) * Φ j := by
    rw [← embedding_phaseAut_eq_fourier p m hpm f hβ ι k]
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (ι.comp (phaseAut p m hpm (-k).val).toRingHom)
  have hcoeff := normSq_eq_neg_of_zmod_fourier_real
    (phaseRoot_isPrimitive p m ι) Φ hfourier_real r
  simpa only [Φ, normSq_residueCoeff] using hcoeff

lemma residueBlock_neg_ne_iff_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (r : ZMod p) :
    residueBlock (K := K) p m f (-r) ≠ 0 ↔
      residueBlock (K := K) p m f r ≠ 0 := by
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hnorm := normSq_residueBlock_eq_neg_of_real
    p m hpm f hβ hβ_real ι r
  constructor
  · intro hneg hr
    rw [hr, map_zero, Complex.normSq_zero] at hnorm
    have : ι (residueBlock (K := K) p m f (-r)) = 0 :=
      Complex.normSq_eq_zero.mp hnorm.symm
    exact hneg (ι.injective (by simpa using this))
  · intro hr hneg
    rw [hneg, map_zero, Complex.normSq_zero] at hnorm
    have : ι (residueBlock (K := K) p m f r) = 0 :=
      Complex.normSq_eq_zero.mp hnorm
    exact hr (ι.injective (by simpa using this))

lemma residueBlock_moment_neg_eq_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (r : ZMod p) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (residueBlock p m f (-r)))‖ ^ 2 =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (residueBlock p m f r))‖ ^ 2 := by
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have hnorm := normSq_residueBlock_eq_neg_of_real
    p m hpm f hβ hβ_real (ι.comp g.toRingHom) r
  change Complex.normSq (ι (g (residueBlock p m f r))) =
      Complex.normSq (ι (g (residueBlock p m f (-r)))) at hnorm
  simpa only [Complex.normSq_eq_norm_sq] using hnorm.symm

lemma star_embedding_squarefreeCoeff_sub_eq_neg_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (r s : ZMod p) :
    star (ι (squarefreeCoeff (K := K) p m f r -
          squarefreeCoeff (K := K) p m f s)) =
      ι (squarefreeCoeff (K := K) p m f (-r) -
          squarefreeCoeff (K := K) p m f (-s)) := by
  let χ : AddChar (ZMod p) ℂ :=
    AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
  let Φ : ZMod p → ℂ := fun u => ι (squarefreeCoeff (K := K) p m f u)
  have hfourier_real (k : ZMod p) (hk : k ≠ 0) :
      star (∑ j : ZMod p,
        AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
          (-(j * k)) * Φ j) =
        ∑ j : ZMod p,
          AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
            (-(j * k)) * Φ j := by
    let q : ZMod p := k + excludedPhase p m
    have hq : q ≠ excludedPhase p m := by
      intro hq
      apply hk
      dsimp [q] at hq
      exact add_right_cancel (hq.trans (zero_add _).symm)
    have hrewrite :
        (∑ j : ZMod p,
          AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
              (-(j * k)) * Φ j) =
          ∑ j : ZMod p,
            AddChar.zmodChar p (phaseRoot_isPrimitive p m ι).pow_eq_one
                (-(j * q)) * residueCoeff p m f ι j := by
      apply Finset.sum_congr rfl
      intro j _
      change χ (-(j * k)) * ι (squarefreeCoeff (K := K) p m f j) =
        χ (-(j * q)) * residueCoeff p m f ι j
      rw [embedding_squarefreeCoeff]
      change χ (-(j * k)) * (χ (-(j * excludedPhase p m)) *
        residueCoeff p m f ι j) = χ (-(j * q)) * residueCoeff p m f ι j
      rw [← mul_assoc, ← map_add_eq_mul]
      congr 2
      dsimp [q]
      ring
    rw [hrewrite, ← embedding_squarefreePhaseAut_eq_fourier
      p m hpm f hβ ι q hq]
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (ι.comp (squarefreePhaseAut p m hpm q hq).toRingHom)
  have hcoeff := star_sub_eq_neg_of_zmod_fourier_real_off_zero
    (phaseRoot_isPrimitive p m ι) Φ hfourier_real r s
  simpa only [Φ, map_sub] using hcoeff

lemma normSq_squarefreeCoeff_sub_eq_neg_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (r s : ZMod p) :
    Complex.normSq
        (ι (squarefreeCoeff (K := K) p m f r -
          squarefreeCoeff (K := K) p m f s)) =
      Complex.normSq
        (ι (squarefreeCoeff (K := K) p m f (-r) -
          squarefreeCoeff (K := K) p m f (-s))) := by
  have hcoeff := star_embedding_squarefreeCoeff_sub_eq_neg_of_real
    p m hpm f hβ hβ_real ι r s
  have hnorm := congrArg norm hcoeff
  rw [norm_star] at hnorm
  simp only [Complex.normSq_eq_norm_sq]
  rw [hnorm]

lemma squarefreeCoeff_sub_moment_neg_eq_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ) (r s : ZMod p) :
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (squarefreeCoeff (K := K) p m f (-r) -
            squarefreeCoeff (K := K) p m f (-s)))‖ ^ 2 =
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ g : K ≃ₐ[ℚ] K,
          ‖ι (g (squarefreeCoeff (K := K) p m f r -
            squarefreeCoeff (K := K) p m f s))‖ ^ 2 := by
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have hnorm := normSq_squarefreeCoeff_sub_eq_neg_of_real
    p m hpm f hβ hβ_real (ι.comp g.toRingHom) r s
  change Complex.normSq (ι (g (squarefreeCoeff (K := K) p m f r -
      squarefreeCoeff (K := K) p m f s))) =
    Complex.normSq (ι (g (squarefreeCoeff (K := K) p m f (-r) -
      squarefreeCoeff (K := K) p m f (-s)))) at hnorm
  simpa only [map_sub, Complex.normSq_eq_norm_sq] using hnorm.symm

lemma squarefreeCoeff_neg_eq_iff_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (r s : ZMod p) :
    squarefreeCoeff (K := K) p m f (-r) =
        squarefreeCoeff (K := K) p m f (-s) ↔
      squarefreeCoeff (K := K) p m f r =
        squarefreeCoeff (K := K) p m f s := by
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hnorm := normSq_squarefreeCoeff_sub_eq_neg_of_real
    p m hpm f hβ hβ_real ι r s
  constructor
  · intro hneg
    rw [hneg, sub_self, map_zero, Complex.normSq_zero] at hnorm
    have hzero : ι (squarefreeCoeff (K := K) p m f r -
        squarefreeCoeff (K := K) p m f s) = 0 :=
      Complex.normSq_eq_zero.mp hnorm
    exact sub_eq_zero.mp (ι.injective (by simpa using hzero))
  · intro hrs
    rw [hrs, sub_self, map_zero, Complex.normSq_zero] at hnorm
    have hzero : ι (squarefreeCoeff (K := K) p m f (-r) -
        squarefreeCoeff (K := K) p m f (-s)) = 0 :=
      Complex.normSq_eq_zero.mp hnorm.symm
    exact sub_eq_zero.mp (ι.injective (by simpa using hzero))

theorem exists_squarefree_sparse_descent_of_moment_lt_four
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_ne : β ≠ 0) (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4) :
    ∃ r₀ : ZMod p,
      let coeff : ZMod p → K := squarefreeCoeff (K := K) p m f
      let support : Finset (ZMod p) :=
        Finset.univ.filter fun r => coeff r ≠ coeff r₀
      support.Nonempty ∧ support.card ≤ 7 ∧
      (∑ s : ZMod p,
          (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (coeff r₀ - coeff s))‖ ^ 2) ≤
        2 * ((Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2) ∧
      (∀ r s : ZMod p, coeff (-r) = coeff (-s) ↔ coeff r = coeff s) ∧
      β = ∑ r ∈ support,
        squarefreeWeight (K := K) p m r * (coeff r - coeff r₀) := by
  classical
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod p → K := squarefreeCoeff (K := K) p m f
  let moment : ZMod p → ZMod p → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖ι (g (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ι (g β)‖ ^ 2
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  obtain ⟨r₀, hr₀budget⟩ :=
    exists_squarefree_coeff_with_moment_budget p m hpm f hβ ι
  change ∑ s : ZMod p, moment r₀ s ≤ 2 * M at hr₀budget
  let support : Finset (ZMod p) :=
    Finset.univ.filter fun r => coeff r ≠ coeff r₀
  have heach (r : ZMod p) (hr : r ∈ support) : 1 ≤ moment r₀ r := by
    apply OrbitMoments.one_le_absolute_second_moment
      ((squarefreeCoeff_isIntegral (K := K) p m f r₀).sub
        (squarefreeCoeff_isIntegral (K := K) p m f r))
      (sub_ne_zero.mpr (Finset.mem_filter.mp hr).2.symm) ι
  have hnonneg (r : ZMod p) : 0 ≤ moment r₀ r := by
    dsimp [moment]
    positivity
  have hcard_real : (support.card : ℝ) ≤ ∑ r : ZMod p, moment r₀ r := by
    calc
      (support.card : ℝ) = ∑ r ∈ support, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ support, moment r₀ r := by
        apply Finset.sum_le_sum
        intro r hr
        exact heach r hr
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)), moment r₀ r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _
        exact hnonneg r
      _ = ∑ r : ZMod p, moment r₀ r := rfl
  have hcard_lt : (support.card : ℝ) < 8 := by
    change M < 4 at hM
    linarith
  have hcard_le : support.card ≤ 7 := by
    have : support.card < 8 := by exact_mod_cast hcard_lt
    omega
  have hsupport_nonempty : support.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hconst (r : ZMod p) : coeff r = coeff r₀ := by
      by_contra hr
      have : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hs] at this
      simp at this
    apply hβ_ne
    rw [← hβ, sum_range_eq_sum_zmod]
    calc
      ∑ r : ZMod p,
          IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val * residueBlock p m f r =
          ∑ r : ZMod p,
            squarefreeWeight (K := K) p m r * coeff r := by
              apply Finset.sum_congr rfl
              intro r _
              exact (squarefreeWeight_mul_coeff p m f r).symm
      _ = ∑ r : ZMod p,
          squarefreeWeight (K := K) p m r * coeff r₀ := by
            apply Finset.sum_congr rfl
            intro r _
            rw [hconst r]
      _ = 0 := by
        rw [← Finset.sum_mul, sum_squarefreeWeight_eq_zero p m hpm, zero_mul]
  have hneg (r s : ZMod p) : coeff (-r) = coeff (-s) ↔ coeff r = coeff s := by
    simpa only [coeff] using
      squarefreeCoeff_neg_eq_iff_of_real p m hpm f hβ hβ_real r s
  have hweighted :
      ∑ r : ZMod p, squarefreeWeight (K := K) p m r * coeff r = β := by
    calc
      ∑ r : ZMod p, squarefreeWeight (K := K) p m r * coeff r =
          ∑ r : ZMod p,
            IsCyclotomicExtension.zeta (p * m) ℚ K ^ r.val *
              residueBlock p m f r := by
                apply Finset.sum_congr rfl
                intro r _
                exact squarefreeWeight_mul_coeff p m f r
      _ = ∑ r ∈ Finset.range p,
          IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) := by
                rw [sum_range_eq_sum_zmod]
                rfl
      _ = β := hβ
  have hformula : β = ∑ r ∈ support,
      squarefreeWeight (K := K) p m r * (coeff r - coeff r₀) := by
    rw [← hweighted]
    have hshift :
        ∑ r : ZMod p,
            squarefreeWeight (K := K) p m r * (coeff r - coeff r₀) =
          ∑ r : ZMod p, squarefreeWeight (K := K) p m r * coeff r := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, sum_squarefreeWeight_eq_zero p m hpm,
        zero_mul, sub_zero]
    rw [← hshift]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    have hr_eq : coeff r = coeff r₀ := by
      by_contra hr_ne
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ne⟩)
    rw [hr_eq, sub_self, mul_zero]
  exact ⟨r₀, hsupport_nonempty, hcard_le, hr₀budget, hneg, hformula⟩

theorem repeated_support_nonempty_and_card_le_three_of_moment_lt_four
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_ne : β ≠ 0) (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4) :
    let support : Finset (ZMod p) := Finset.univ.filter fun r =>
      residueBlock (K := K) p m f r ≠ 0
    support.Nonempty ∧ support.card ≤ 3 := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let block : ZMod p → K := residueBlock (K := K) p m f
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
        ∑ r : ZMod p, moment r := by
    simpa only [block, moment] using
      absolute_moment_eq_sum_residueBlocks p m hpm f hβ ι
  have heach (r : ZMod p) (hr : block r ≠ 0) : 1 ≤ moment r := by
    exact OrbitMoments.one_le_absolute_second_moment
      (residueBlock_isIntegral (K := K) p m f r) hr ι
  have hnonneg (r : ZMod p) : 0 ≤ moment r := by
    dsimp [moment]
    positivity
  have hcard_real : (support.card : ℝ) ≤ ∑ r : ZMod p, moment r := by
    calc
      (support.card : ℝ) = ∑ r ∈ support, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ support, moment r := by
        apply Finset.sum_le_sum
        intro r hr
        exact heach r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)), moment r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _
        exact hnonneg r
      _ = ∑ r : ZMod p, moment r := rfl
  have hcard_lt : (support.card : ℝ) < 4 := by
    rw [← hmoment] at hcard_real
    exact hcard_real.trans_lt hM
  have hcard_le : support.card ≤ 3 := by
    have : support.card < 4 := by exact_mod_cast hcard_lt
    omega
  have hsupport_nonempty : support.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hzero (r : ZMod p) : block r = 0 := by
      by_contra hr
      have : r ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      rw [hs] at this
      simp at this
    apply hβ_ne
    rw [← hβ, sum_range_eq_sum_zmod]
    apply Finset.sum_eq_zero
    intro r _
    rw [show
      (CyclotomicRepresentation.residuePart p r.val f).eval₂ (algebraMap ℤ K)
          (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = block r by rfl,
      hzero r, mul_zero]
  exact ⟨hsupport_nonempty, hcard_le⟩

set_option maxHeartbeats 50000 in
theorem exists_repeated_one_term_descent_or_sum_four_of_moment_lt_four_of_real
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hp_two : p ≠ 2) (hpm : p ∣ m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range p,
        IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_ne : β ≠ 0) (ι : K →+* ℂ)
    (hM :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < 4) :
    β ∈ lowerCyclotomicField (K := K) p m ∨
      IsSumOfAtMostFourRootsOfUnity β := by
  classical
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p * m} ℚ K
  let z : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  let block : ZMod p → K := residueBlock (K := K) p m f
  let weight : ZMod p → K := fun r => z ^ r.val
  let moment : ZMod p → ℝ := fun r =>
    (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g (block r))‖ ^ 2
  let support : Finset (ZMod p) := Finset.univ.filter fun r => block r ≠ 0
  have hsparse : support.Nonempty ∧ support.card ≤ 3 := by
    simpa only [support, block] using
      repeated_support_nonempty_and_card_le_three_of_moment_lt_four
        p m hpm f hβ hβ_ne ι hM
  have hneg (r : ZMod p) : -r ∈ support ↔ r ∈ support := by
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, block]
    exact residueBlock_neg_ne_iff_of_real p m hpm f hβ hβ_real r
  have hmoment_neg (r : ZMod p) : moment (-r) = moment r := by
    simpa only [moment, block] using
      residueBlock_moment_neg_eq_of_real p m hpm f hβ hβ_real ι r
  have hmoment :
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
        ∑ r : ZMod p, moment r := by
    simpa only [block, moment] using
      absolute_moment_eq_sum_residueBlocks p m hpm f hβ ι
  have heach (r : ZMod p) (hr : r ∈ support) : 1 ≤ moment r := by
    exact OrbitMoments.one_le_absolute_second_moment
      (residueBlock_isIntegral (K := K) p m f r)
      (Finset.mem_filter.mp hr).2 ι
  have houtside (r : ZMod p) (hr : r ∉ support) : block r = 0 := by
    by_contra hblock
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblock⟩)
  have hsum_support :
      ∑ r : ZMod p, moment r = ∑ r ∈ support, moment r := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    simp [moment, houtside r hr]
  have hformula : β = ∑ r ∈ support, weight r * block r := by
    rw [← hβ, sum_range_eq_sum_zmod]
    change (∑ r : ZMod p, weight r * block r) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    rw [houtside r hr, mul_zero]
  have hweight (r : ZMod p) : IsOfFinOrder (weight r) := by
    exact ((IsCyclotomicExtension.zeta_spec (p * m) ℚ K).isOfFinOrder
      (NeZero.ne (p * m))).pow
  have hcard_cases : support.card = 1 ∨ support.card = 2 ∨ support.card = 3 := by
    have hpos : 0 < support.card := Finset.card_pos.mpr hsparse.1
    omega
  rcases hcard_cases with hone | htwo | hthree
  · left
    have hsupport : support = {0} :=
      neg_stable_finset_card_one hp_two support hneg hone
    have hzero_mem : (0 : ZMod p) ∈ support := by simp [hsupport]
    have hβzero : β = block 0 := by
      rw [hformula, hsupport]
      simp [weight, block]
    rw [hβzero]
    exact residueBlock_mem_lower p m f 0
  · right
    obtain ⟨r, hr0, hsupport⟩ :=
      neg_stable_finset_card_two hp_two support hneg htwo
    have hrneg : r ≠ -r := by
      intro hr
      have : -r = r := hr.symm
      exact hr0 ((zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two r).mp this)
    have hr_mem : r ∈ support := by simp [hsupport]
    have hneg_mem : -r ∈ support := by simp [hsupport]
    have htotal :
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
          moment r + moment (-r) := by
      rw [hmoment, hsum_support, hsupport]
      simp [hrneg]
    have hr_moment : moment r < 2 := by
      rw [hmoment_neg] at htotal
      linarith
    have hneg_moment : moment (-r) < 2 := by simpa [hmoment_neg] using hr_moment
    have hr_class : IsSumOfAtMostTwoRootsOfUnity (block r) := by
      apply isSumOfAtMostTwo_of_order_or_sum_two
      apply isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (residueBlock_isIntegral (K := K) p m f r)
        (Finset.mem_filter.mp hr_mem).2 ι
      simpa only [moment, block] using hr_moment
    have hneg_class : IsSumOfAtMostTwoRootsOfUnity (block (-r)) := by
      apply isSumOfAtMostTwo_of_order_or_sum_two
      apply isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (residueBlock_isIntegral (K := K) p m f (-r))
        (Finset.mem_filter.mp hneg_mem).2 ι
      simpa only [moment, block] using hneg_moment
    have hterm_r := isSumOfAtMostTwo_mul_left (hweight r) hr_class
    have hterm_neg := isSumOfAtMostTwo_mul_left (hweight (-r)) hneg_class
    rw [hformula, hsupport]
    simpa [hrneg] using isSumOfAtMostFour_add_of_two hterm_r hterm_neg
  · right
    obtain ⟨r, hr0, hsupport⟩ :=
      neg_stable_finset_card_three hp_two support hneg hthree
    have hrneg : r ≠ -r := by
      intro hr
      have : -r = r := hr.symm
      exact hr0 ((zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two hp_two r).mp this)
    have hsum_three_real (v : ZMod p → ℝ) :
        ∑ x ∈ ({0, r, -r} : Finset (ZMod p)), v x =
          v 0 + v r + v (-r) := by
      have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hr0, Ne.symm (neg_ne_zero.mpr hr0)⟩
      have hr_not : r ∉ ({-r} : Finset (ZMod p)) := by
        simpa only [Finset.mem_singleton] using hrneg
      rw [Finset.sum_insert hzero_not, Finset.sum_insert hr_not,
        Finset.sum_singleton]
      rw [add_assoc]
    have hsum_three_field (v : ZMod p → K) :
        ∑ x ∈ ({0, r, -r} : Finset (ZMod p)), v x =
          v 0 + v r + v (-r) := by
      have hzero_not : (0 : ZMod p) ∉ ({r, -r} : Finset (ZMod p)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hr0, Ne.symm (neg_ne_zero.mpr hr0)⟩
      have hr_not : r ∉ ({-r} : Finset (ZMod p)) := by
        simpa only [Finset.mem_singleton] using hrneg
      rw [Finset.sum_insert hzero_not, Finset.sum_insert hr_not,
        Finset.sum_singleton]
      rw [add_assoc]
    have hzero_mem : (0 : ZMod p) ∈ support := by simp [hsupport]
    have hr_mem : r ∈ support := by simp [hsupport]
    have hneg_mem : -r ∈ support := by simp [hsupport]
    have htotal :
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 =
          moment 0 + moment r + moment (-r) := by
      rw [hmoment, hsum_support, hsupport]
      exact hsum_three_real moment
    have hr_moment : moment r < (3 : ℝ) / 2 := by
      rw [hmoment_neg] at htotal
      nlinarith [heach 0 hzero_mem]
    have hneg_moment : moment (-r) < (3 : ℝ) / 2 := by
      simpa [hmoment_neg] using hr_moment
    have hzero_moment : moment 0 < 2 := by
      rw [hmoment_neg] at htotal
      nlinarith [heach r hr_mem]
    have hzero_class : IsSumOfAtMostTwoRootsOfUnity (block 0) := by
      apply isSumOfAtMostTwo_of_order_or_sum_two
      apply isOfFinOrder_or_isSumOfTwoRootsOfUnity_of_absolute_moment_lt_two
        (p * m) (residueBlock_isIntegral (K := K) p m f 0)
        (Finset.mem_filter.mp hzero_mem).2 ι
      simpa only [moment, block] using hzero_moment
    have hr_order : IsOfFinOrder (block r) := by
      apply isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
        (residueBlock_isIntegral (K := K) p m f r)
        (Finset.mem_filter.mp hr_mem).2 ι
      simpa only [moment, block] using hr_moment
    have hneg_order : IsOfFinOrder (block (-r)) := by
      apply isOfFinOrder_of_absolute_moment_lt_three_halves (p * m)
        (residueBlock_isIntegral (K := K) p m f (-r))
        (Finset.mem_filter.mp hneg_mem).2 ι
      simpa only [moment, block] using hneg_moment
    obtain ⟨l, hlen, hroots, hlsum⟩ := hzero_class
    refine ⟨l ++ [weight r * block r, weight (-r) * block (-r)], ?_, ?_, ?_⟩
    · simp
      omega
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hroots u hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (hweight r).mul hr_order
        · exact (hweight (-r)).mul hneg_order
    · rw [hformula, hsupport]
      rw [hsum_three_field]
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        hlsum, weight, ZMod.val_zero, pow_zero, one_mul]
      ring

end

end Submission.Cassels
