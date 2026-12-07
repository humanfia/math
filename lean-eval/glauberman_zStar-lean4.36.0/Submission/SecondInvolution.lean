import Submission.TwoCore

set_option linter.style.haveILetI false

namespace Submission

open scoped IsMulCommutative

def HasUniqueInvolution {G : Type*} [Group G] (P : Subgroup G) : Prop :=
  ∃! x : P, (x : G) ≠ 1 ∧ (x : G) * x = 1

private def HasUniqueInvolutionType (G : Type*) [Group G] : Prop :=
  ∃! x : G, x ≠ 1 ∧ x * x = 1

private theorem card_sq_ker_eq_two
    {G : Type*} [CommGroup G] [Finite G]
    (hunique : HasUniqueInvolutionType G) :
    Nat.card (powMonoidHom (α := G) 2).ker = 2 := by
  rw [Nat.card_eq_two_iff' (1 : (powMonoidHom (α := G) 2).ker)]
  obtain ⟨z, hz, huniq⟩ := hunique
  refine ⟨⟨z, ?_⟩, ?_, ?_⟩
  · simpa [pow_two] using hz.2
  · exact fun h => hz.1 (congr_arg Subtype.val h)
  · intro y hy
    apply Subtype.ext
    apply huniq y.1
    refine ⟨fun h => hy (Subtype.ext h), ?_⟩
    have hyprop := y.property
    change y.1 ^ 2 = 1 at hyprop
    simpa only [pow_two] using hyprop

private theorem isCyclic_of_isPGroup_uniqueInvolution_comm
    {G : Type*} [CommGroup G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G) : IsCyclic G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  apply isCyclic_of_card_pow_eq_one_le
  intro n hn
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change Nat.card (powMonoidHom (α := G) n).ker ≤ n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases heven : Even n
      · obtain ⟨m, rfl⟩ := heven
        have hm : 0 < m := by omega
        let rootsDouble : Subgroup G := (powMonoidHom (α := G) (m + m)).ker
        let roots : Subgroup G := (powMonoidHom (α := G) m).ker
        let sq : rootsDouble →* roots :=
          (powMonoidHom (α := G) 2).domRestrict rootsDouble |>.codRestrict roots (by
            intro x
            change (x.1 ^ 2) ^ m = 1
            rw [← pow_mul, two_mul]
            have hx := x.property
            change x.1 ^ (m + m) = 1 at hx
            exact hx)
        have hker : Nat.card sq.ker ≤ 2 := by
          rw [← card_sq_ker_eq_two hunique]
          exact Nat.card_le_card_of_injective
            (fun x : sq.ker =>
              (⟨x.1.1, by
                change x.1.1 ^ 2 = 1
                have hx := x.property
                change sq x.1 = 1 at hx
                simpa [sq] using congr_arg Subtype.val hx⟩ :
                (powMonoidHom (α := G) 2).ker))
            (by
              intro x y hxy
              apply Subtype.ext
              apply Subtype.ext
              exact congr_arg (fun z => z.1) hxy)
        have hrange : Nat.card sq.range ≤ Nat.card roots :=
          Nat.card_le_card_of_injective (fun x : sq.range => x.1)
            (by intro x y hxy; exact Subtype.ext hxy)
        have hfactor : Nat.card rootsDouble = Nat.card sq.ker * Nat.card sq.range := by
          rw [← Subgroup.index_ker sq, sq.ker.card_mul_index]
        have hroots : Nat.card roots ≤ m := ih m (by omega) hm
        change Nat.card rootsDouble ≤ m + m
        rw [hfactor]
        simpa [two_mul] using
          (Nat.mul_le_mul hker hrange).trans (Nat.mul_le_mul_left 2 hroots)
      · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
        have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
        have hbot : (powMonoidHom (α := G) n).ker = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]
          intro x hx
          have hdiv : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
          have horder : orderOf x = 1 :=
            Nat.eq_one_of_dvd_coprimes (hp.orderOf_coprime hcop x) dvd_rfl hdiv
          exact orderOf_eq_one_iff.mp horder
        rw [hbot, Subgroup.card_bot]
        omega

private theorem hasUniqueInvolutionType_subgroup
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    (A : Subgroup G) [Nontrivial A] : HasUniqueInvolutionType A := by
  have hcard : 2 ∣ Nat.card A :=
    ((hp.to_subgroup A).card_eq_or_dvd).resolve_left fun h => by
      have hlt : 1 < Nat.card A := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      omega
  obtain ⟨x, hxorder⟩ := exists_prime_orderOf_dvd_card' 2 hcard
  have hxne : x ≠ 1 := by
    intro h
    subst x
    simp at hxorder
  have hxsq : x * x = 1 := by
    rw [← pow_two, ← hxorder]
    exact pow_orderOf_eq_one x
  refine ⟨x, ⟨hxne, hxsq⟩, ?_⟩
  intro y hy
  apply Subtype.ext
  obtain ⟨z, hz, huniq⟩ := hunique
  calc
    (y : G) = z := huniq y.1 ⟨fun h => hy.1 (Subtype.ext h), by
      exact congr_arg Subtype.val hy.2⟩
    _ = (x : G) := (huniq x.1 ⟨fun h => hxne (Subtype.ext h), by
      exact congr_arg Subtype.val hxsq⟩).symm

private theorem isCyclic_subgroup_of_isMulCommutative
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    (A : Subgroup G) [IsMulCommutative A] : IsCyclic A := by
  by_cases hA : Nontrivial A
  · letI := hA
    exact isCyclic_of_isPGroup_uniqueInvolution_comm
      (hp.to_subgroup A) (hasUniqueInvolutionType_subgroup hp hunique A)
  · haveI : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    exact isCyclic_of_subsingleton

private theorem subgroup_le_of_card_le_of_isCyclic_isPGroup
    {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hp : IsPGroup 2 G) {A B : Subgroup G} (hcard : Nat.card A ≤ Nat.card B) : A ≤ B := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : CommGroup G := (inferInstance : IsCyclic G).commGroup
  obtain ⟨r, hr⟩ := (hp.to_subgroup A).exists_card_eq
  obtain ⟨s, hs⟩ := (hp.to_subgroup B).exists_card_eq
  have hrs : r ≤ s := by
    rw [hr, hs, Nat.pow_le_pow_iff_right (by omega : 1 < 2)] at hcard
    exact hcard
  obtain ⟨b, hb⟩ := (B.isCyclic_iff_exists_zpowers_eq_top).mp inferInstance
  have hbmem : b ∈ B := by rw [← hb]; exact Subgroup.mem_zpowers b
  have hborder : orderOf b = 2 ^ s := by
    rw [← hs, ← Nat.card_zpowers, hb]
  let d := b ^ (2 ^ (s - r))
  have hdiv : 2 ^ (s - r) ∣ orderOf b := by
    rw [hborder]
    exact Nat.pow_dvd_pow 2 (Nat.sub_le s r)
  have hdorder : orderOf d = 2 ^ r := by
    change orderOf (b ^ (2 ^ (s - r))) = 2 ^ r
    rw [orderOf_pow_of_dvd (by positivity) hdiv, hborder,
      Nat.pow_div (Nat.sub_le s r) (by omega)]
    simp [Nat.sub_sub_self hrs]
  let K : Subgroup G := (powMonoidHom (α := G) (2 ^ r)).ker
  have hAK : A ≤ K := by
    intro x hx
    change x ^ (2 ^ r) = 1
    rw [← hr]
    have hxcard : (⟨x, hx⟩ : A) ^ Nat.card A = 1 := pow_card_eq_one'
    exact congr_arg Subtype.val hxcard
  have hKcard : Nat.card K ≤ Nat.card A := by
    rw [hr]
    letI : Fintype K := Fintype.ofFinite K
    have hroots := IsCyclic.card_pow_eq_one_le (α := G) (n := 2 ^ r) (by positivity)
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card] at hroots
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hroots
    exact hroots
  have hKA : K = A := (A.eq_of_le_of_card_ge hAK hKcard).symm
  have hdK : d ∈ K := by
    change d ^ (2 ^ r) = 1
    rw [← orderOf_dvd_iff_pow_eq_one, hdorder]
  have hdA : d ∈ A := by rw [← hKA]; exact hdK
  have hdB : d ∈ B := B.pow_mem hbmem _
  have hDA : Subgroup.zpowers d ≤ A := Subgroup.zpowers_le_of_mem hdA
  have hDcard : Nat.card (Subgroup.zpowers d) = Nat.card A := by
    rw [Nat.card_zpowers, hdorder, hr]
  have hDAeq : Subgroup.zpowers d = A :=
    Subgroup.eq_of_le_of_card_ge hDA (by rw [hDcard])
  rw [← hDAeq]
  exact Subgroup.zpowers_le_of_mem hdB

private theorem center_lt_zpowers_of_not_mem
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    {g : G} (hg : g ∉ Subgroup.center G) :
    Subgroup.center G < Subgroup.zpowers g := by
  let S := Subgroup.zpowers g ⊔ Subgroup.center G
  have hScomm : IsMulCommutative S := by
    apply IsMulCommutative.of_setLike_mul_comm
    intro x hx y hy
    obtain ⟨a, ha, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    obtain ⟨b, hb, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    have hab : a * b = b * a := setLike_mul_comm ha hb
    have hz' := Subgroup.mem_center_iff.mp hz
    have hw' := Subgroup.mem_center_iff.mp hw
    calc
      (a * z) * (b * w) = (a * b) * (z * w) := by
        rw [mul_assoc a z, ← mul_assoc z b w, ← hz' b, mul_assoc b z w,
          ← mul_assoc a b]
      _ = (b * a) * (w * z) := by rw [hab, ← hz' w]
      _ = (b * w) * (a * z) := by
        symm
        rw [mul_assoc b w, ← mul_assoc w a z, ← hw' a, mul_assoc a w z,
          ← mul_assoc b a]
  letI : IsMulCommutative S := hScomm
  have hScyclic : IsCyclic S :=
    isCyclic_subgroup_of_isMulCommutative hp hunique S
  letI : IsCyclic S := hScyclic
  let Z : Subgroup S := (Subgroup.center G).subgroupOf S
  let C : Subgroup S := (Subgroup.zpowers g).subgroupOf S
  have hcompare : Z ≤ C ∨ C ≤ Z := by
    rcases le_total (Nat.card Z) (Nat.card C) with hcard | hcard
    · exact Or.inl (subgroup_le_of_card_le_of_isCyclic_isPGroup
        (hp.to_subgroup S) hcard)
    · exact Or.inr (subgroup_le_of_card_le_of_isCyclic_isPGroup
        (hp.to_subgroup S) hcard)
  have hZC : Z ≤ C := hcompare.resolve_right fun hCZ => by
    let gs : S := ⟨g, Subgroup.mem_sup_left (Subgroup.mem_zpowers g)⟩
    have hgsC : gs ∈ C := Subgroup.mem_zpowers g
    exact hg (hCZ hgsC)
  have hcenterLe : Subgroup.center G ≤ Subgroup.zpowers g := by
    intro z hz
    let zs : S := ⟨z, Subgroup.mem_sup_right hz⟩
    exact hZC (show zs ∈ Z from hz)
  exact lt_of_le_of_ne hcenterLe fun heq =>
    hg (heq.symm ▸ Subgroup.mem_zpowers g)

private theorem exists_central_mod_center_involution
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hnotcomm : ¬ IsMulCommutative G) :
    ∃ a : G, a ∉ Subgroup.center G ∧ a ^ 2 ∈ Subgroup.center G ∧
      ((a : G ⧸ Subgroup.center G) ∈ Subgroup.center (G ⧸ Subgroup.center G)) := by
  let Z := Subgroup.center G
  let Q := G ⧸ Z
  have hZne : Z ≠ ⊤ := fun h => hnotcomm (Subgroup.center_eq_top_iff.mp h)
  letI : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr hZne
  have hpQ : IsPGroup 2 Q := hp.to_quotient Z
  letI : Nontrivial (Subgroup.center Q) := hpQ.center_nontrivial
  have hcard : 2 ∣ Nat.card (Subgroup.center Q) :=
    ((hpQ.to_subgroup (Subgroup.center Q)).card_eq_or_dvd).resolve_left fun h => by
      have hlt : 1 < Nat.card (Subgroup.center Q) :=
        Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      omega
  obtain ⟨q, hqorder⟩ := exists_prime_orderOf_dvd_card' 2 hcard
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective Z q.1
  refine ⟨a, ?_, ?_, ?_⟩
  · intro haZ
    have hqone : q.1 = 1 := by
      rw [← ha]
      exact QuotientGroup.eq_one_iff a |>.mpr haZ
    have : orderOf q = 1 := orderOf_eq_one_iff.mpr (Subtype.ext hqone)
    omega
  · change a ^ 2 ∈ Z
    rw [← QuotientGroup.eq_one_iff (a ^ 2), QuotientGroup.mk_pow]
    change (QuotientGroup.mk' Z a) ^ 2 = 1
    rw [ha]
    have hqpow : q ^ 2 = 1 := by rw [← hqorder]; exact pow_orderOf_eq_one q
    exact congr_arg Subtype.val hqpow
  · change (a : Q) ∈ Subgroup.center Q
    change QuotientGroup.mk' Z a ∈ Subgroup.center Q
    rw [ha]
    exact q.2

private theorem zpowers_sq_eq_center
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) {a : G}
    (hcenter : Subgroup.center G < Subgroup.zpowers a)
    (hasq : a ^ 2 ∈ Subgroup.center G) :
    Subgroup.zpowers (a ^ 2) = Subgroup.center G := by
  let Z := Subgroup.center G
  let A := Subgroup.zpowers a
  let D := Subgroup.zpowers (a ^ 2)
  obtain ⟨r, hr⟩ := (hp.to_subgroup Z).exists_card_eq
  obtain ⟨s, hsorder⟩ := IsPGroup.iff_orderOf.mp hp a
  have hAcard : Nat.card A = 2 ^ s := by rw [Nat.card_zpowers, hsorder]
  have hcardlt : Nat.card Z < Nat.card A := by
    have hle : Nat.card Z ≤ Nat.card A := Subgroup.card_le_of_le hcenter.le
    exact lt_of_le_of_ne hle fun heq =>
      hcenter.ne (Subgroup.eq_of_le_of_card_ge hcenter.le heq.ge)
  have hrs : r < s := by
    rw [hr, hAcard, Nat.pow_lt_pow_iff_right (by omega : 1 < 2)] at hcardlt
    exact hcardlt
  have hspos : 0 < s := hrs.trans_le' r.zero_le
  have htwo : 2 ∣ orderOf a := by
    rw [hsorder]
    exact dvd_pow_self 2 hspos.ne'
  have hDcard : Nat.card D = 2 ^ (s - 1) := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (by omega) htwo, hsorder,
      Nat.pow_div (by omega : 1 ≤ s) (by omega : 0 < 2)]
  have hDZ : D ≤ Z := Subgroup.zpowers_le_of_mem hasq
  have hsr : s - 1 ≤ r := by
    have hle := Subgroup.card_le_of_le hDZ
    rw [hDcard, hr, Nat.pow_le_pow_iff_right (by omega : 1 < 2)] at hle
    exact hle
  have hs : s - 1 = r := by omega
  exact Subgroup.eq_of_le_of_card_ge hDZ (by rw [hDcard, hr, hs])

private theorem exists_noncommuting_partner_sq_center
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    {a : G} (ha : a ∉ Subgroup.center G)
    (haSq : Subgroup.zpowers (a ^ 2) = Subgroup.center G) :
    ∃ c : G, ¬ Commute a c ∧ Subgroup.zpowers (c ^ 2) = Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at ha
  push Not at ha
  obtain ⟨b, hba⟩ := ha
  have hb : b ∉ Subgroup.center G := by
    intro hb
    exact hba (Subgroup.mem_center_iff.mp hb a).symm
  have hcenterB := center_lt_zpowers_of_not_mem hp hunique hb
  let Z := Subgroup.center G
  let B := Subgroup.zpowers b
  obtain ⟨r, hr⟩ := (hp.to_subgroup Z).exists_card_eq
  obtain ⟨s, hsorder⟩ := IsPGroup.iff_orderOf.mp hp b
  have hBcard : Nat.card B = 2 ^ s := by rw [Nat.card_zpowers, hsorder]
  have hcardlt : Nat.card Z < Nat.card B := by
    have hle : Nat.card Z ≤ Nat.card B := Subgroup.card_le_of_le hcenterB.le
    exact lt_of_le_of_ne hle fun heq =>
      hcenterB.ne (Subgroup.eq_of_le_of_card_ge hcenterB.le heq.ge)
  have hrs : r < s := by
    rw [hr, hBcard, Nat.pow_lt_pow_iff_right (by omega : 1 < 2)] at hcardlt
    exact hcardlt
  let e := s - r - 1
  let c := b ^ (2 ^ e)
  have he : e ≤ s := by dsimp [e]; omega
  have hediv : 2 ^ e ∣ orderOf b := by rw [hsorder]; exact Nat.pow_dvd_pow 2 he
  have hsc : s - e = r + 1 := by dsimp [e]; omega
  have hcorder : orderOf c = 2 ^ (r + 1) := by
    change orderOf (b ^ (2 ^ e)) = 2 ^ (r + 1)
    rw [orderOf_pow_of_dvd (by positivity) hediv, hsorder, Nat.pow_div he (by omega), hsc]
  let C := Subgroup.zpowers c
  have hCcard : Nat.card C = 2 ^ (r + 1) := by rw [Nat.card_zpowers, hcorder]
  have hcB : c ∈ B := by exact Subgroup.npow_mem_zpowers b _
  have hCB : C ≤ B := Subgroup.zpowers_le_of_mem hcB
  have hctwo : 2 ∣ orderOf c := by rw [hcorder]; exact dvd_pow_self 2 (by omega)
  let D := Subgroup.zpowers (c ^ 2)
  have hDcard : Nat.card D = 2 ^ r := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (by omega) hctwo, hcorder,
      Nat.pow_div (by omega : 1 ≤ r + 1) (by omega : 0 < 2)]
    congr 1
  have hDB : D ≤ B := by
    apply Subgroup.zpowers_le_of_mem
    exact B.pow_mem hcB _
  let ZB : Subgroup B := Z.subgroupOf B
  let DB : Subgroup B := D.subgroupOf B
  have hZBcard : Nat.card ZB = Nat.card Z :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hcenterB.le).toEquiv
  have hDBcard : Nat.card DB = Nat.card D :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDB).toEquiv
  letI : IsCyclic B := inferInstance
  have hZDB : ZB ≤ DB :=
    subgroup_le_of_card_le_of_isCyclic_isPGroup (hp.to_subgroup B) (by
      rw [hZBcard, hDBcard, hr, hDcard])
  have hDBZ : DB ≤ ZB :=
    subgroup_le_of_card_le_of_isCyclic_isPGroup (hp.to_subgroup B) (by
      rw [hZBcard, hDBcard, hr, hDcard])
  have hDZ : D = Z := by
    apply le_antisymm
    · intro x hx
      let xb : B := ⟨x, hDB hx⟩
      exact hDBZ (show xb ∈ DB from hx)
    · intro x hx
      let xb : B := ⟨x, hcenterB.le hx⟩
      exact hZDB (show xb ∈ ZB from hx)
  refine ⟨c, ?_, hDZ⟩
  intro hac
  let T := Subgroup.closure ({a, c} : Set G)
  have hTcomm : IsMulCommutative T := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact hac.eq
    · exact hac.eq.symm
    · rfl
  letI : IsMulCommutative T := hTcomm
  have hTcyc : IsCyclic T := isCyclic_subgroup_of_isMulCommutative hp hunique T
  letI : IsCyclic T := hTcyc
  have haT : a ∈ T := Subgroup.subset_closure (by simp)
  have hcT : c ∈ T := Subgroup.subset_closure (by simp)
  let AT : Subgroup T := (Subgroup.zpowers a).subgroupOf T
  let CT : Subgroup T := (Subgroup.zpowers c).subgroupOf T
  have hATcard : Nat.card AT = Nat.card (Subgroup.zpowers a) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le_of_mem haT)).toEquiv
  have hCTcard : Nat.card CT = Nat.card C :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le_of_mem hcT)).toEquiv
  have haorder : orderOf a = 2 ^ (r + 1) := by
    obtain ⟨u, hu⟩ := IsPGroup.iff_orderOf.mp hp a
    have hupos : 0 < u := by
      by_contra h
      have hu0 : u = 0 := by omega
      have ha1 : a = 1 := orderOf_eq_one_iff.mp (by simp [hu, hu0])
      exact hba (by simp [ha1])
    have htwo : 2 ∣ orderOf a := by
      rw [hu]
      exact dvd_pow_self 2 hupos.ne'
    have hasqorder : orderOf (a ^ 2) = 2 ^ (u - 1) := by
      rw [orderOf_pow_of_dvd (by omega) htwo, hu,
        Nat.pow_div (by omega : 1 ≤ u) (by omega : 0 < 2)]
    have hsqcard : 2 ^ (u - 1) = 2 ^ r := by
      rw [← hasqorder, ← Nat.card_zpowers, haSq, hr]
    have hur : u - 1 = r := by
      apply le_antisymm
      · exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hsqcard.le
      · exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hsqcard.ge
    rw [hu]
    congr 1
    omega
  have hcards : Nat.card AT = Nat.card CT := by
    rw [hATcard, hCTcard, Nat.card_zpowers, haorder, hCcard]
  have hATeqCT : AT = CT := le_antisymm
    (subgroup_le_of_card_le_of_isCyclic_isPGroup (hp.to_subgroup T) hcards.le)
    (subgroup_le_of_card_le_of_isCyclic_isPGroup (hp.to_subgroup T) hcards.ge)
  have haC : a ∈ C := by
    let aT : T := ⟨a, haT⟩
    have haTAT : aT ∈ AT := Subgroup.mem_zpowers a
    have haTCT : aT ∈ CT := hATeqCT ▸ haTAT
    exact haTCT
  have haB : a ∈ B := hCB haC
  exact hba (setLike_mul_comm (Subgroup.mem_zpowers b) haB)

private theorem exists_noncommuting_partner_same_square
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    {a c : G} (hac : ¬ Commute a c)
    (haSq : Subgroup.zpowers (a ^ 2) = Subgroup.center G)
    (hcSq : Subgroup.zpowers (c ^ 2) = Subgroup.center G) :
    ∃ d : G, ¬ Commute a d ∧ d ^ 2 = a ^ 2 ∧
      Subgroup.zpowers d = Subgroup.zpowers c := by
  have ha2mem : a ^ 2 ∈ Subgroup.zpowers (c ^ 2) := by
    rw [hcSq, ← haSq]
    exact Subgroup.mem_zpowers (a ^ 2)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha2mem
  let d := c ^ k
  have hdsq : d ^ 2 = a ^ 2 := by
    change (c ^ k) ^ 2 = a ^ 2
    rw [show (c ^ k) ^ 2 = (c ^ 2) ^ k by group, hk]
  obtain ⟨r, hr⟩ := (hp.to_subgroup (Subgroup.center G)).exists_card_eq
  obtain ⟨z, hz, _⟩ := hunique
  letI : Nontrivial G := ⟨⟨z, 1, hz.1⟩⟩
  have hcenterNontriv : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  have hcenterNe : Subgroup.center G ≠ ⊥ :=
    (Subgroup.center G).one_lt_card_iff_ne_bot.mp
      (Finite.one_lt_card_iff_nontrivial.mpr hcenterNontriv)
  have hrpos : 0 < r := by
    have hlt : 1 < Nat.card (Subgroup.center G) :=
      Finite.one_lt_card_iff_nontrivial.mpr hcenterNontriv
    rw [hr] at hlt
    by_contra h
    have : r = 0 := by omega
    simp [this] at hlt
  have hdorder : orderOf d = 2 ^ (r + 1) := by
    obtain ⟨u, hu⟩ := IsPGroup.iff_orderOf.mp hp d
    have hupos : 0 < u := by
      by_contra h
      have hu0 : u = 0 := by omega
      have hd1 : d = 1 := orderOf_eq_one_iff.mp (by simp [hu, hu0])
      have ha2one : a ^ 2 = 1 := by rw [← hdsq, hd1]; simp
      have hcenterBot : Subgroup.center G = ⊥ := by
        rw [← haSq, ha2one, Subgroup.zpowers_one_eq_bot]
      exact hcenterNe hcenterBot
    have htwo : 2 ∣ orderOf d := by rw [hu]; exact dvd_pow_self 2 hupos.ne'
    have hsqorder : orderOf (d ^ 2) = 2 ^ (u - 1) := by
      rw [orderOf_pow_of_dvd (by omega) htwo, hu,
        Nat.pow_div (by omega : 1 ≤ u) (by omega : 0 < 2)]
    have hpoweq : 2 ^ (u - 1) = 2 ^ r := by
      rw [← hsqorder, hdsq, ← Nat.card_zpowers, haSq, hr]
    have hur : u - 1 = r := by
      apply le_antisymm
      · exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpoweq.le
      · exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpoweq.ge
    rw [hu]
    congr 1
    omega
  have hcorder : orderOf c = 2 ^ (r + 1) := by
    obtain ⟨u, hu⟩ := IsPGroup.iff_orderOf.mp hp c
    have hupos : 0 < u := by
      by_contra h
      have hu0 : u = 0 := by omega
      have hc1 : c = 1 := orderOf_eq_one_iff.mp (by simp [hu, hu0])
      exact hac (hc1 ▸ Commute.one_right a)
    have htwo : 2 ∣ orderOf c := by rw [hu]; exact dvd_pow_self 2 hupos.ne'
    have hsqorder : orderOf (c ^ 2) = 2 ^ (u - 1) := by
      rw [orderOf_pow_of_dvd (by omega) htwo, hu,
        Nat.pow_div (by omega : 1 ≤ u) (by omega : 0 < 2)]
    have hpoweq : 2 ^ (u - 1) = 2 ^ r := by
      rw [← hsqorder, ← Nat.card_zpowers, hcSq, hr]
    have hur : u - 1 = r := by
      apply le_antisymm
      · exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpoweq.le
      · exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpoweq.ge
    rw [hu]
    congr 1
    omega
  have hdC : d ∈ Subgroup.zpowers c := Subgroup.zpow_mem_zpowers c k
  have hDC : Subgroup.zpowers d ≤ Subgroup.zpowers c := Subgroup.zpowers_le_of_mem hdC
  have hcards : Nat.card (Subgroup.zpowers d) = Nat.card (Subgroup.zpowers c) := by
    rw [Nat.card_zpowers, hdorder, Nat.card_zpowers, hcorder]
  have hDCeq : Subgroup.zpowers d = Subgroup.zpowers c :=
    Subgroup.eq_of_le_of_card_ge hDC hcards.ge
  refine ⟨d, ?_, hdsq, hDCeq⟩
  intro had
  apply hac
  have hcD : c ∈ Subgroup.zpowers d := by rw [hDCeq]; exact Subgroup.mem_zpowers c
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hcD
  rw [← hn]
  exact had.zpow_right n

private theorem card_center_eq_two_of_not_isCyclic
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    (hnotcyc : ¬ IsCyclic G) : Nat.card (Subgroup.center G) = 2 := by
  have hnotcomm : ¬ IsMulCommutative G := by
    intro hcomm
    letI : IsMulCommutative G := hcomm
    exact hnotcyc (by
      open scoped IsMulCommutative in
      exact isCyclic_of_isPGroup_uniqueInvolution_comm hp hunique)
  obtain ⟨a, ha, ha2, haQ⟩ := exists_central_mod_center_involution hp hnotcomm
  have hcenterA := center_lt_zpowers_of_not_mem hp hunique ha
  have haSq := zpowers_sq_eq_center hp hcenterA ha2
  obtain ⟨c, hac, hcSq⟩ := exists_noncommuting_partner_sq_center hp hunique ha haSq
  obtain ⟨d, had, hdsq, _⟩ :=
    exists_noncommuting_partner_same_square hp hunique hac haSq hcSq
  let y := d⁻¹
  let z := (a * y)⁻¹ * (y * a)
  have hqcomm : (y : G ⧸ Subgroup.center G) * (a : G ⧸ Subgroup.center G) =
      (a : G ⧸ Subgroup.center G) * (y : G ⧸ Subgroup.center G) :=
    Subgroup.mem_center_iff.mp haQ (y : G ⧸ Subgroup.center G)
  have hzCenter : z ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff z]
    change ((a : G ⧸ Subgroup.center G) * (y : G ⧸ Subgroup.center G))⁻¹ *
      ((y : G ⧸ Subgroup.center G) * (a : G ⧸ Subgroup.center G)) = 1
    rw [hqcomm]
    simp
  have hrel : a * y * z = y * a := by dsimp [z]; group
  have hzNe : z ≠ 1 := by
    intro hz
    have hay : Commute a y := by
      apply (commute_iff_eq a y).mpr
      simpa [hz] using hrel
    apply had
    have : Commute a y⁻¹ := hay.inv_right
    simpa [y] using this
  have hysq : y ^ 2 = (a ^ 2)⁻¹ := by
    dsimp [y]
    rw [inv_pow, hdsq]
  have hconj : a⁻¹ * y * a = y * z := by
    calc
      a⁻¹ * y * a = a⁻¹ * (y * a) := by group
      _ = a⁻¹ * (a * y * z) := by rw [hrel]
      _ = y * z := by group
  have hyz : Commute y z := Subgroup.mem_center_iff.mp hzCenter y
  have hzsq : z ^ 2 = 1 := by
    have hleft : (a⁻¹ * y * a) ^ 2 = y ^ 2 := by
      calc
        (a⁻¹ * y * a) ^ 2 = a⁻¹ * y ^ 2 * a := by simp only [pow_two]; group
        _ = y ^ 2 := by rw [hysq]; group
    have heq : y ^ 2 = y ^ 2 * z ^ 2 := by
      calc
        y ^ 2 = (a⁻¹ * y * a) ^ 2 := hleft.symm
        _ = (y * z) ^ 2 := congr_arg (· ^ 2) hconj
        _ = y ^ 2 * z ^ 2 := hyz.mul_pow 2
    calc
      z ^ 2 = (y ^ 2)⁻¹ * (y ^ 2 * z ^ 2) := by group
      _ = (y ^ 2)⁻¹ * y ^ 2 := by rw [← heq]
      _ = 1 := by group
  let p := a * y
  have hpsq : p ^ 2 = z := by
    change (a * y) ^ 2 = z
    rw [pow_two]
    calc
      a * y * (a * y) = a * (y * a) * y := by group
      _ = a * (a * y * z) * y := by rw [hrel]
      _ = a ^ 2 * y ^ 2 * z := by
        calc
          a * (a * y * z) * y = a * a * (y * z * y) := by group
          _ = a * a * (y * y * z) := by rw [hyz.symm.right_comm y]
          _ = a ^ 2 * y ^ 2 * z := by simp only [pow_two]; group
      _ = z := by rw [hysq]; group
  have hporder : orderOf p = 4 := by
    change orderOf p = 2 ^ (1 + 1)
    apply orderOf_eq_prime_pow
    · intro hp2
      have hp2' : p ^ 2 = 1 := by simpa using hp2
      exact hzNe (hpsq ▸ hp2')
    · norm_num
      rw [show p ^ 4 = (p ^ 2) ^ 2 by group, hpsq, hzsq]
  have hpNotCenter : p ∉ Subgroup.center G := by
    intro hpZ
    have hpA : p ∈ Subgroup.zpowers a := hcenterA.le hpZ
    have haA : a ∈ Subgroup.zpowers a := Subgroup.mem_zpowers a
    have hyA : y ∈ Subgroup.zpowers a := by
      rw [show y = a⁻¹ * p by dsimp [p]; group]
      exact (Subgroup.zpowers a).mul_mem ((Subgroup.zpowers a).inv_mem haA) hpA
    have hdA : d ∈ Subgroup.zpowers a := by
      have : y⁻¹ ∈ Subgroup.zpowers a := (Subgroup.zpowers a).inv_mem hyA
      simpa [y] using this
    exact had (setLike_mul_comm haA hdA)
  have hcenterP := center_lt_zpowers_of_not_mem hp hunique hpNotCenter
  obtain ⟨r, hr⟩ := (hp.to_subgroup (Subgroup.center G)).exists_card_eq
  have hlt : 2 ^ r < 4 := by
    rw [← hr, ← hporder, ← Nat.card_zpowers]
    have hle := Subgroup.card_le_of_le hcenterP.le
    exact lt_of_le_of_ne hle fun heq =>
      hcenterP.ne (Subgroup.eq_of_le_of_card_ge hcenterP.le heq.ge)
  obtain ⟨u, hu, _⟩ := hunique
  letI : Nontrivial G := ⟨⟨u, 1, hu.1⟩⟩
  have hcenterNontriv : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  have hrpos : 0 < r := by
    have hc : 1 < Nat.card (Subgroup.center G) :=
      Finite.one_lt_card_iff_nontrivial.mpr hcenterNontriv
    rw [hr] at hc
    by_contra h
    have : r = 0 := by omega
    simp [this] at hc
  have hrlt : r < 2 := by
    change 2 ^ r < 2 ^ 2 at hlt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  have : r = 1 := by omega
  simp [hr, this]

private theorem exists_normal_cyclic_subgroup_card_four
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    (hnotcyc : ¬ IsCyclic G) :
    ∃ a : G, Nat.card (Subgroup.zpowers a) = 4 ∧ (Subgroup.zpowers a).Normal := by
  have hnotcomm : ¬ IsMulCommutative G := by
    intro hcomm
    letI : IsMulCommutative G := hcomm
    exact hnotcyc (by
      open scoped IsMulCommutative in
      exact isCyclic_of_isPGroup_uniqueInvolution_comm hp hunique)
  have hcenterCard := card_center_eq_two_of_not_isCyclic hp hunique hnotcyc
  obtain ⟨a, ha, ha2, haQ⟩ := exists_central_mod_center_involution hp hnotcomm
  have hcenterA := center_lt_zpowers_of_not_mem hp hunique ha
  have haSq := zpowers_sq_eq_center hp hcenterA ha2
  have ha2order : orderOf (a ^ 2) = 2 := by
    rw [← Nat.card_zpowers, haSq, hcenterCard]
  have ha2pow : (a ^ 2) ^ 2 = 1 := by
    calc
      (a ^ 2) ^ 2 = (a ^ 2) ^ orderOf (a ^ 2) :=
        congr_arg (fun n => (a ^ 2) ^ n) ha2order.symm
      _ = 1 := pow_orderOf_eq_one (a ^ 2)
  have haorder : orderOf a = 4 := by
    change orderOf a = 2 ^ (1 + 1)
    apply orderOf_eq_prime_pow
    · intro h
      have ha2one : a ^ 2 = 1 := by simpa using h
      exact (by omega : orderOf (a ^ 2) ≠ 1) (orderOf_eq_one_iff.mpr ha2one)
    · norm_num
      calc
        a ^ 4 = (a ^ 2) ^ 2 := by group
        _ = 1 := ha2pow
  refine ⟨a, by rw [Nat.card_zpowers, haorder], ?_⟩
  refine ⟨fun n hn g => ?_⟩
  have hqcomm : (g : G ⧸ Subgroup.center G) * (a : G ⧸ Subgroup.center G) =
      (a : G ⧸ Subgroup.center G) * (g : G ⧸ Subgroup.center G) :=
    Subgroup.mem_center_iff.mp haQ (g : G ⧸ Subgroup.center G)
  let w := g * a * g⁻¹ * a⁻¹
  have hwCenter : w ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff w]
    change (g : G ⧸ Subgroup.center G) * (a : G ⧸ Subgroup.center G) *
      (g : G ⧸ Subgroup.center G)⁻¹ * (a : G ⧸ Subgroup.center G)⁻¹ = 1
    rw [hqcomm]
    group
  have hwA : w ∈ Subgroup.zpowers a := hcenterA.le hwCenter
  have hconjA : g * a * g⁻¹ ∈ Subgroup.zpowers a := by
    rw [show g * a * g⁻¹ = w * a by dsimp [w]; group]
    exact (Subgroup.zpowers a).mul_mem hwA (Subgroup.mem_zpowers a)
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hconjpow : g * a ^ k * g⁻¹ = (g * a * g⁻¹) ^ k := by
    change MulAut.conj g (a ^ k) = (MulAut.conj g a) ^ k
    exact map_zpow (MulAut.conj g) a k
  rw [hconjpow]
  exact Subgroup.zpow_mem _ hconjA k

private theorem conj_kernel_index_two_and_isCyclic
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    (hnotcyc : ¬ IsCyclic G) (A : Subgroup G) [A.Normal]
    (hAcard : Nat.card A = 4) (hAcyclic : IsCyclic A) :
    let rho : G →* MulAut A := MulAut.conjNormal
    let K := rho.ker
    K.index = 2 ∧ IsCyclic K ∧ A ≤ K ∧ A.subgroupOf K ≤ Subgroup.center K := by
  let rho : G →* MulAut A := MulAut.conjNormal
  let K := rho.ker
  letI : IsCyclic A := hAcyclic
  have hA_le_K : A ≤ K := by
    intro x hx
    change rho x = 1
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    change x * y.1 * x⁻¹ = y.1
    rw [setLike_mul_comm hx y.property]
    group
  have hAKcenter : A.subgroupOf K ≤ Subgroup.center K := by
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro k
    apply Subtype.ext
    change k.1 * a.1 = a.1 * k.1
    have hk : rho k.1 = 1 := k.property
    have hka' := DFunLike.congr_fun hk (⟨a.1, ha⟩ : A)
    rw [show (1 : MulAut A) (⟨a.1, ha⟩ : A) = ⟨a.1, ha⟩ by rfl] at hka'
    have hka : k.1 * a.1 * k.1⁻¹ = a.1 := by
      simpa only [rho, MulAut.conjNormal_apply] using congr_arg Subtype.val hka'
    calc
      k.1 * a.1 = (k.1 * a.1 * k.1⁻¹) * k.1 := by group
      _ = a.1 * k.1 := by rw [hka]
  have hA_not_le_center : ¬ A ≤ Subgroup.center G := by
    intro hle
    have := Subgroup.card_le_of_le hle
    rw [hAcard, card_center_eq_two_of_not_isCyclic hp hunique hnotcyc] at this
    omega
  have hrange_ne_bot : rho.range ≠ ⊥ := by
    intro hrange
    have hrho : rho = 1 := MonoidHom.range_eq_bot_iff.mp hrange
    apply hA_not_le_center
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : rho g = 1 := DFunLike.congr_fun hrho g
    have hga' := DFunLike.congr_fun hg (⟨a, ha⟩ : A)
    rw [show (1 : MulAut A) (⟨a, ha⟩ : A) = ⟨a, ha⟩ by rfl] at hga'
    have hga : g * a * g⁻¹ = a := by
      simpa only [rho, MulAut.conjNormal_apply] using congr_arg Subtype.val hga'
    calc
      g * a = (g * a * g⁻¹) * g := by group
      _ = a * g := by rw [hga]
  have hrangeCardLower : 1 < Nat.card rho.range :=
    Finite.one_lt_card_iff_nontrivial.mpr
      ((Subgroup.nontrivial_iff_ne_bot rho.range).mpr hrange_ne_bot)
  have hMulAutCard : Nat.card (MulAut A) = 2 := by
    rw [IsCyclic.card_mulAut A, hAcard, show 4 = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
    norm_num
  have hrangeCardUpper : Nat.card rho.range ≤ 2 := by
    rw [← hMulAutCard]
    exact Subgroup.card_le_card_group rho.range
  have hKindex : K.index = 2 := by
    change rho.ker.index = 2
    rw [Subgroup.index_ker]
    omega
  have hAKcard : Nat.card (A.subgroupOf K) = 4 := by
    rw [← hAcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA_le_K).toEquiv
  have hAKcard_le : 4 ≤ Nat.card K := by
    rw [← hAKcard]
    exact Subgroup.card_le_card_group (A.subgroupOf K)
  letI : Nontrivial K :=
    Finite.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by omega) hAKcard_le)
  have hKcyclic : IsCyclic K := by
    by_contra hKnot
    have hcenterKcard := card_center_eq_two_of_not_isCyclic
      (hp.to_subgroup K) (hasUniqueInvolutionType_subgroup hp hunique K) hKnot
    have hcenterKlower : 4 ≤ Nat.card (Subgroup.center K) := by
      rw [← hAKcard]
      exact Subgroup.card_le_of_le hAKcenter
    omega
  exact ⟨hKindex, hKcyclic, hA_le_K, hAKcenter⟩

private theorem exists_quaternion_generators
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G)
    (A : Subgroup G) [A.Normal] (hAcard : Nat.card A = 4)
    (hAcyclic : IsCyclic A)
    (hKindex : (MulAut.conjNormal : G →* MulAut A).ker.index = 2)
    (hKcyclic : IsCyclic (MulAut.conjNormal : G →* MulAut A).ker)
    (hA_le_K : A ≤ (MulAut.conjNormal : G →* MulAut A).ker) :
    ∃ (k : ℕ) (x y : G), 1 ≤ k ∧ orderOf x = 2 * 2 ^ k ∧
      Subgroup.zpowers x = (MulAut.conjNormal : G →* MulAut A).ker ∧
      y ∉ (MulAut.conjNormal : G →* MulAut A).ker ∧ y ^ 2 = x ^ (2 ^ k) ∧
      x * y = y * x⁻¹ ∧ ∀ g : G, g ∈ (MulAut.conjNormal : G →* MulAut A).ker ∨
        ∃ i : ℤ, g = y * x ^ i := by
  classical
  let rho : G →* MulAut A := MulAut.conjNormal
  let K := rho.ker
  change K.index = 2 at hKindex
  change IsCyclic K at hKcyclic
  change A ≤ K at hA_le_K
  letI : IsCyclic A := hAcyclic
  letI : IsCyclic K := hKcyclic
  have hAKcard : Nat.card (A.subgroupOf K) = 4 := by
    rw [← hAcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA_le_K).toEquiv
  have hKcardLower : 4 ≤ Nat.card K := by
    rw [← hAKcard]
    exact Subgroup.card_le_card_group (A.subgroupOf K)
  obtain ⟨m, hm⟩ := (hp.to_subgroup K).exists_card_eq
  have hmLower : 2 ≤ m := by
    rw [hm] at hKcardLower
    by_contra h
    interval_cases m <;> norm_num at hKcardLower
  obtain ⟨xK, hxgen⟩ := IsCyclic.exists_generator (α := K)
  let x : G := xK
  have hxorderK : orderOf xK = Nat.card K :=
    orderOf_eq_card_of_forall_mem_zpowers hxgen
  have hxorder : orderOf x = 2 ^ m := by
    change orderOf (xK : G) = 2 ^ m
    rw [Subgroup.orderOf_coe, hxorderK, hm]
  have hxK : Subgroup.zpowers x = K := by
    apply le_antisymm
    · exact Subgroup.zpowers_le_of_mem xK.property
    · intro g hg
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hxgen ⟨g, hg⟩)
      apply Subgroup.mem_zpowers_iff.mpr
      refine ⟨i, ?_⟩
      exact congr_arg Subtype.val hi
  let k := m - 1
  have hmk : m = k + 1 := by omega
  have hk : 1 ≤ k := by omega
  have hxorder' : orderOf x = 2 * 2 ^ k := by
    rw [hxorder, hmk, pow_succ]
    omega
  letI : Nontrivial A :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hAcard]; omega)
  have huniqueA := hasUniqueInvolutionType_subgroup hp hunique A
  obtain ⟨u, hu, huuniq⟩ := hunique
  obtain ⟨uA, huA, _⟩ := huniqueA
  have huK : u ∈ K := by
    have huAu : uA.1 = u := huuniq uA.1
      ⟨fun h => huA.1 (Subtype.ext h), by
        simpa using congr_arg Subtype.val huA.2⟩
    rw [← huAu]
    exact hA_le_K uA.property
  have hMulAutCard : Nat.card (MulAut A) = 2 := by
    rw [IsCyclic.card_mulAut A, hAcard, show 4 = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)]
    norm_num
  letI : Fintype (MulAut A) := Fintype.ofFinite (MulAut A)
  have hsquareK (g : G) : g ^ 2 ∈ K := by
    change rho (g ^ 2) = 1
    rw [map_pow]
    apply (orderOf_dvd_iff_pow_eq_one).mp
    have horder := orderOf_dvd_card (x := rho g)
    rw [← Nat.card_eq_fintype_card, hMulAutCard] at horder
    exact horder
  have hsquare_unique {g : G} (hg : g ∉ K) : g ^ 2 = u := by
    have hg2ne : g ^ 2 ≠ 1 := by
      intro hg2
      have hg1 : g ≠ 1 := fun h => hg (h ▸ K.one_mem)
      have hgu : g = u := huuniq g ⟨hg1, by simpa [pow_two] using hg2⟩
      exact hg (hgu ▸ huK)
    have hg4 : g ^ 4 = 1 := by
      by_contra hg4
      obtain ⟨s, hs⟩ := IsPGroup.iff_orderOf.mp hp (g ^ 2)
      have hsLower : 2 ≤ s := by
        by_contra hslt
        have hdvd : orderOf (g ^ 2) ∣ 2 := by
          rw [hs]
          interval_cases s <;> norm_num
        have := (orderOf_dvd_iff_pow_eq_one).mp hdvd
        exact hg4 (by simpa [show g ^ 4 = (g ^ 2) ^ 2 by group] using this)
      let g2K : K := ⟨g ^ 2, hsquareK g⟩
      have hg2order : orderOf g2K = 2 ^ s := by
        rw [← Subgroup.orderOf_coe g2K]
        exact hs
      have hg2card : Nat.card (Subgroup.zpowers g2K) = 2 ^ s := by
        rw [Nat.card_zpowers, hg2order]
      have hA_le_g2 : A.subgroupOf K ≤ Subgroup.zpowers g2K := by
        apply subgroup_le_of_card_le_of_isCyclic_isPGroup (hp.to_subgroup K)
        rw [hAKcard, hg2card]
        change 2 ^ 2 ≤ 2 ^ s
        exact Nat.pow_le_pow_right (by omega) hsLower
      have hgCentralA : ∀ a ∈ A, Commute g a := by
        intro a ha
        have ha' : (⟨a, hA_le_K ha⟩ : K) ∈ A.subgroupOf K := ha
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hA_le_g2 ha')
        have hi' : (g ^ 2) ^ i = a := congr_arg Subtype.val hi
        have hc : Commute g ((g ^ 2) ^ i) :=
          ((Commute.refl g).pow_right 2).zpow_right i
        rwa [hi'] at hc
      apply hg
      change rho g = 1
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change g * a.1 * g⁻¹ = a.1
      have hc := hgCentralA a.1 a.property
      rw [hc.eq]
      group
    apply huuniq (g ^ 2)
    exact ⟨hg2ne, by simpa [pow_two, show g ^ 4 = (g ^ 2) ^ 2 by group] using hg4⟩
  obtain ⟨y, hy, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hKindex
  have hy2 : y ^ 2 = u := hsquare_unique hy
  have hyx : y * x ∉ K := by
    intro hyx
    apply hy
    rw [show y = (y * x) * x⁻¹ by group]
    exact K.mul_mem hyx (K.inv_mem (hxK ▸ Subgroup.mem_zpowers x))
  have hyx2 : (y * x) ^ 2 = u := hsquare_unique hyx
  have hxy : x * y = y * x⁻¹ := by
    have heq : (y * x) ^ 2 = y ^ 2 := hyx2.trans hy2.symm
    have heq' : y * x * y * x = y * y := by
      calc
        y * x * y * x = (y * x) ^ 2 := by simp only [pow_two]; group
        _ = y ^ 2 := heq
        _ = y * y := pow_two y
    apply mul_right_cancel (b := x)
    calc
      x * y * x = y⁻¹ * (y * x * y * x) := by group
      _ = y⁻¹ * (y * y) := by rw [heq']
      _ = (y * x⁻¹) * x := by group
  have hxnNe : x ^ (2 ^ k) ≠ 1 := by
    intro h
    have hdvd := (orderOf_dvd_iff_pow_eq_one).mpr h
    have hnpos : 0 < 2 ^ k := pow_pos (by omega) k
    have hle := Nat.le_of_dvd hnpos hdvd
    rw [hxorder'] at hle
    omega
  have hxnSq : (x ^ (2 ^ k)) * x ^ (2 ^ k) = 1 := by
    calc
      x ^ (2 ^ k) * x ^ (2 ^ k) = (x ^ (2 ^ k)) ^ 2 := by rw [pow_two]
      _ = x ^ (2 ^ k * 2) := by rw [pow_mul]
      _ = x ^ (2 * 2 ^ k) := by rw [mul_comm]
      _ = 1 := by rw [← hxorder']; exact pow_orderOf_eq_one x
  have hxn : x ^ (2 ^ k) = u := huuniq _ ⟨hxnNe, hxnSq⟩
  have hAutUnique : ∀ {g : G}, g ∉ K → rho g = rho y := by
    obtain ⟨b, hb, hbuniq⟩ := (Nat.card_eq_two_iff' (1 : MulAut A)).mp hMulAutCard
    intro g hg
    have hg' : rho g ≠ 1 := by simpa [K, MonoidHom.mem_ker] using hg
    have hy' : rho y ≠ 1 := by simpa [K, MonoidHom.mem_ker] using hy
    exact (hbuniq (rho g) hg').trans (hbuniq (rho y) hy').symm
  have hdecomp (g : G) : g ∈ K ∨ ∃ i : ℤ, g = y * x ^ i := by
    by_cases hg : g ∈ K
    · exact Or.inl hg
    · right
      have htail : y⁻¹ * g ∈ K := by
        change rho (y⁻¹ * g) = 1
        rw [map_mul, map_inv, hAutUnique hg]
        group
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hxK.ge htail)
      refine ⟨i, ?_⟩
      calc
        g = y * (y⁻¹ * g) := by group
        _ = y * x ^ i := by rw [hi]
  refine ⟨k, x, y, hk, hxorder', hxK, hy, ?_, hxy, hdecomp⟩
  exact hy2.trans hxn.symm

private theorem nonempty_mulEquiv_quaternion_of_generators
    {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hKindex : K.index = 2)
    (k : ℕ) (x y : G) (hxorder : orderOf x = 2 * 2 ^ k)
    (hxK : Subgroup.zpowers x = K) (hy2 : y ^ 2 = x ^ (2 ^ k))
    (hxy : x * y = y * x⁻¹)
    (hdecomp : ∀ g : G, g ∈ K ∨ ∃ i : ℤ, g = y * x ^ i) :
    Nonempty (G ≃* QuaternionGroup (2 ^ k)) := by
  classical
  let n := 2 ^ k
  let d := 2 * n
  have hnpos : 0 < n := pow_pos (by omega) k
  letI : NeZero n := ⟨hnpos.ne'⟩
  let xK : K := ⟨x, hxK ▸ Subgroup.mem_zpowers x⟩
  have hxgen : ∀ z : K, z ∈ Subgroup.zpowers xK := by
    intro z
    have hz : z.1 ∈ Subgroup.zpowers x := hxK.symm ▸ z.property
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hz
    apply Subgroup.mem_zpowers_iff.mpr
    exact ⟨i, Subtype.ext hi⟩
  have hKcard : Nat.card K = d := by
    rw [← hxK, Nat.card_zpowers, hxorder]
  let e : Multiplicative (ZMod d) ≃* K := zmodMulEquivOfGenerator hxgen hKcard
  let p (i : ZMod d) : G := (e (Multiplicative.ofAdd i)).1
  have hpInt (i : ℤ) : p (i : ZMod d) = x ^ i := by
    change (e (Multiplicative.ofAdd (i : ZMod d))).1 = (xK ^ i).1
    exact congr_arg Subtype.val
      (zmodMulEquivOfGenerator_apply_ofAdd_intCast hxgen hKcard i)
  have hpNat (i : ℕ) : p (i : ZMod d) = x ^ i := by
    simpa using hpInt (i : ℤ)
  have hpadd (i j : ZMod d) : p (i + j) = p i * p j := by
    change (e (Multiplicative.ofAdd (i + j))).1 =
      (e (Multiplicative.ofAdd i) * e (Multiplicative.ofAdd j)).1
    exact congr_arg Subtype.val (e.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have hpneg (i : ZMod d) : p (-i) = (p i)⁻¹ := by
    dsimp only [p]
    exact congr_arg Subtype.val (e.map_inv (Multiplicative.ofAdd i))
  have hpowY : ∀ i : ℕ, x ^ i * y = y * (x ^ i)⁻¹ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        calc
          x ^ (i + 1) * y = x ^ i * (x * y) := by rw [pow_succ]; group
          _ = x ^ i * (y * x⁻¹) := by rw [hxy]
          _ = (x ^ i * y) * x⁻¹ := by group
          _ = (y * (x ^ i)⁻¹) * x⁻¹ := by rw [ih]
          _ = y * (x ^ (i + 1))⁻¹ := by rw [pow_succ]; group
  have hpY (i : ZMod d) : p i * y = y * (p i)⁻¹ := by
    rw [show p i = x ^ i.val by
      calc
        p i = p (i.val : ZMod d) := congr_arg p (ZMod.natCast_zmod_val i).symm
        _ = x ^ i.val := hpNat i.val]
    exact hpowY i.val
  let f : QuaternionGroup n →* G :=
    { toFun := fun q => match q with
        | QuaternionGroup.a i => p i
        | QuaternionGroup.xa i => y * p i
      map_one' := by
        change p 0 = 1
        change (e 1).1 = 1
        exact congr_arg Subtype.val e.map_one
      map_mul' := by
        rintro (i | i) (j | j)
        · exact hpadd i j
        · change y * p (j - i) = p i * (y * p j)
          symm
          calc
            p i * (y * p j) = (p i * y) * p j := by group
            _ = (y * (p i)⁻¹) * p j := by rw [hpY]
            _ = y * (p (-i) * p j) := by rw [hpneg]; group
            _ = y * p (-i + j) := by rw [hpadd]
            _ = y * p (j - i) := by congr 2; ring
        · change y * p (i + j) = (y * p i) * p j
          rw [hpadd]
          group
        · change p ((n : ZMod d) + j - i) = (y * p i) * (y * p j)
          symm
          calc
            (y * p i) * (y * p j) = y * (p i * y) * p j := by group
            _ = y * (y * (p i)⁻¹) * p j := by rw [hpY]
            _ = y ^ 2 * ((p i)⁻¹ * p j) := by rw [pow_two]; group
            _ = x ^ n * ((p i)⁻¹ * p j) := by rw [show y ^ 2 = x ^ n by simpa [n] using hy2]
            _ = x ^ n * (p (-i) * p j) := by rw [hpneg]
            _ = p (n : ZMod d) * (p (-i) * p j) := by rw [hpNat]
            _ = p ((n : ZMod d) + (-i + j)) := by rw [hpadd, hpadd]
            _ = p ((n : ZMod d) + j - i) := by congr 1; ring }
  have hsurj : Function.Surjective f := by
    intro g
    rcases hdecomp g with hg | ⟨i, hi⟩
    · have hg' : g ∈ Subgroup.zpowers x := hxK.symm ▸ hg
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hg'
      refine ⟨QuaternionGroup.a (i : ZMod d), ?_⟩
      change p (i : ZMod d) = g
      rw [hpInt, hi]
    · refine ⟨QuaternionGroup.xa (i : ZMod d), ?_⟩
      change y * p (i : ZMod d) = g
      rw [hpInt, hi]
  have hGcard : Nat.card G = 4 * n := by
    calc
      Nat.card G = Nat.card K * K.index := K.card_mul_index.symm
      _ = (2 * n) * 2 := by rw [hKcard, hKindex]
      _ = 4 * n := by ring
  have hfcard : Nat.card (QuaternionGroup n) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card, hGcard]
  have hbij : Function.Bijective f :=
    (Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hfcard⟩
  exact ⟨(MulEquiv.ofBijective f hbij).symm⟩

private theorem isCyclic_or_equiv_quaternion_of_unique_involution_type
    {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (hunique : HasUniqueInvolutionType G) :
    IsCyclic G ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k)) := by
  by_cases hcyclic : IsCyclic G
  · exact Or.inl hcyclic
  · right
    obtain ⟨a, hAcard, hAnormal⟩ :=
      exists_normal_cyclic_subgroup_card_four hp hunique hcyclic
    let A : Subgroup G := Subgroup.zpowers a
    haveI : A.Normal := by simpa only [A] using hAnormal
    have hAcard' : Nat.card A = 4 := by simpa only [A] using hAcard
    have hAcyclic : IsCyclic A := by
      dsimp only [A]
      exact Subgroup.isCyclic_zpowers a
    obtain ⟨hKindex, hKcyclic, hA_le_K, _⟩ :=
      conj_kernel_index_two_and_isCyclic hp hunique hcyclic A hAcard' hAcyclic
    obtain ⟨k, x, y, hk, hxorder, hxK, hy, hy2, hxy, hdecomp⟩ :=
      exists_quaternion_generators hp hunique A hAcard' hAcyclic
        hKindex hKcyclic hA_le_K
    refine ⟨k, hk, ?_⟩
    exact nonempty_mulEquiv_quaternion_of_generators
      (MulAut.conjNormal : G →* MulAut A).ker hKindex k x y hxorder hxK hy2 hxy hdecomp

theorem isCyclic_or_equiv_quaternion_of_unique_involution
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hunique : HasUniqueInvolution (P : Subgroup G)) :
    IsCyclic P ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  have huniqueP : HasUniqueInvolutionType P := by
    obtain ⟨u, hu, huuniq⟩ := hunique
    refine ⟨u, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro h
        exact hu.1 (congr_arg Subtype.val h)
      · apply Subtype.ext
        exact hu.2
    · intro z hz
      apply huuniq z
      exact ⟨fun h => hz.1 (Subtype.ext h), congr_arg Subtype.val hz.2⟩
  exact isCyclic_or_equiv_quaternion_of_unique_involution_type P.isPGroup' huniqueP

theorem normalizer_le_centralizer_of_isCyclic_sylow
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hmin : (Nat.card G).minFac = 2) (hcyc : IsCyclic P) :
    Subgroup.normalizer P ≤ Subgroup.centralizer (P : Set G) := by
  exact IsCyclic.normalizer_le_centralizer hmin hcyc

theorem cyclic_sylow_transfer_isComplement'
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hmin : (Nat.card G).minFac = 2) (hcyc : IsCyclic P) :
    (MonoidHom.transferSylow P
      (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc)).ker.IsComplement' P := by
  exact MonoidHom.ker_transferSylow_isComplement' P
    (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc)

theorem odd_card_ker_transferSylow
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hmin : (Nat.card G).minFac = 2) (hcyc : IsCyclic P) :
    Odd (Nat.card (MonoidHom.transferSylow P
      (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc)).ker) := by
  rw [← Nat.not_even_iff_odd]
  simpa [even_iff_two_dvd] using
    (MonoidHom.not_dvd_card_ker_transferSylow P
      (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc))

theorem ker_transferSylow_normal
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hmin : (Nat.card G).minFac = 2) (hcyc : IsCyclic P) :
    (MonoidHom.transferSylow P
      (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc)).ker.Normal := by
  infer_instance

theorem ker_transferSylow_le_oddCore
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hmin : (Nat.card G).minFac = 2) (hcyc : IsCyclic P) :
    (MonoidHom.transferSylow P
      (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc)).ker ≤ oddCore G := by
  exact le_oddCore _ (ker_transferSylow_normal P hmin hcyc)
    (odd_card_ker_transferSylow P hmin hcyc)

theorem not_isCyclic_sylow_of_weakZStar_counterexample
    {G : Type} [Group G] [Fintype G]
    (_hsmaller : WeakZStarForSmaller (Nat.card G))
    (t : G) (P : Sylow 2 G) (hcounter : IsWeakZStarCounterexample G t P)
    (hcore : oddCore G = ⊥) : ¬ IsCyclic P := by
  intro hcyc
  have htorder : orderOf t = 2 :=
    orderOf_eq_two_of_involution t hcounter.1 hcounter.2.1
  have htwoDvd : 2 ∣ Nat.card G := by
    rw [← htorder]
    exact orderOf_dvd_natCard t
  have hmin : (Nat.card G).minFac = 2 :=
    (Nat.minFac_eq_two_iff (Nat.card G)).mpr htwoDvd
  let K := (MonoidHom.transferSylow P
    (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyc)).ker
  have hKbot : K = ⊥ := by
    apply bot_unique
    rw [← hcore]
    exact ker_transferSylow_le_oddCore P hmin hcyc
  have hPtop : (P : Subgroup G) = ⊤ := by
    have hsup := (cyclic_sylow_transfer_isComplement' P hmin hcyc).sup_eq_top
    change K ⊔ (P : Subgroup G) = ⊤ at hsup
    simpa [hKbot] using hsup
  obtain ⟨g, hg⟩ := hcounter.2.2.2
  apply hg
  have hconjP : g * t * g⁻¹ ∈ P := by
    change g * t * g⁻¹ ∈ (P : Subgroup G)
    rw [hPtop]
    exact Subgroup.mem_top _
  rw [hcounter.2.2.1.2 g hconjP]
  simp

private theorem quaternionGroup_hasUniqueInvolutionType
    {n : ℕ} [NeZero n] :
    ∃! z : QuaternionGroup n, z ≠ 1 ∧ z * z = 1 := by
  let u : QuaternionGroup n := QuaternionGroup.a (n : ZMod (2 * n))
  have hn : 0 < n := NeZero.pos n
  have huNe : u ≠ 1 := by
    intro h
    rw [QuaternionGroup.one_def] at h
    have hnzero : (n : ZMod (2 * n)) = 0 := QuaternionGroup.a.inj h
    have hdvd : 2 * n ∣ n := (ZMod.natCast_eq_zero_iff n (2 * n)).mp hnzero
    have hle := Nat.le_of_dvd hn hdvd
    omega
  have huSq : u * u = 1 := by
    change QuaternionGroup.a (n : ZMod (2 * n)) * QuaternionGroup.a n = 1
    rw [QuaternionGroup.a_mul_a, QuaternionGroup.one_def]
    apply congr_arg QuaternionGroup.a
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  refine ⟨u, ⟨huNe, huSq⟩, ?_⟩
  intro z hz
  cases z with
  | a i =>
      apply congr_arg QuaternionGroup.a
      have hiNe : i ≠ 0 := by
        intro hi
        apply hz.1
        rw [QuaternionGroup.one_def]
        exact congr_arg QuaternionGroup.a hi
      have hiadd : i + i = 0 := by
        have hsquare : QuaternionGroup.a i * QuaternionGroup.a i = 1 := hz.2
        rw [QuaternionGroup.a_mul_a, QuaternionGroup.one_def] at hsquare
        exact QuaternionGroup.a.inj hsquare
      have hcast : ((2 * i.val : ℕ) : ZMod (2 * n)) = 0 := by
        calc
          ((2 * i.val : ℕ) : ZMod (2 * n)) =
              2 * (i.val : ZMod (2 * n)) := by norm_cast
          _ = (i.val : ZMod (2 * n)) + i.val := two_mul _
          _ = i + i := by rw [ZMod.natCast_zmod_val]
          _ = 0 := hiadd
      have hdvd2 : 2 * n ∣ 2 * i.val :=
        (ZMod.natCast_eq_zero_iff (2 * i.val) (2 * n)).mp hcast
      have hndvd : n ∣ i.val :=
        (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd2
      have hivalPos : 0 < i.val := by
        rw [Nat.pos_iff_ne_zero]
        intro hzero
        exact hiNe ((ZMod.val_eq_zero i).mp hzero)
      have hivalLt : i.val < 2 * n := ZMod.val_lt i
      obtain ⟨c, hc⟩ := hndvd
      rw [hc] at hivalPos hivalLt
      have hcPos : 0 < c := by
        by_contra hc
        have : c = 0 := Nat.eq_zero_of_not_pos hc
        simp [this] at hivalPos
      have hcLt : c < 2 := by
        apply (Nat.mul_lt_mul_left hn).mp
        simpa [mul_comm] using hivalLt
      have hcEq : c = 1 := by omega
      have hival : i.val = n := by rw [hc, hcEq, mul_one]
      rw [← ZMod.natCast_zmod_val i, hival]
  | xa i =>
      exfalso
      apply huNe
      calc
        u = QuaternionGroup.xa i ^ 2 := by rw [QuaternionGroup.xa_sq]
        _ = 1 := by simpa only [pow_two] using hz.2

private theorem hasUniqueInvolutionType_of_mulEquiv
    {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (hB : ∃! z : B, z ≠ 1 ∧ z * z = 1) :
    ∃! z : A, z ≠ 1 ∧ z * z = 1 := by
  obtain ⟨u, hu, huuniq⟩ := hB
  refine ⟨e.symm u, ?_, ?_⟩
  · constructor
    · intro h
      apply hu.1
      calc
        u = e (e.symm u) := (e.apply_symm_apply u).symm
        _ = e 1 := congr_arg e h
        _ = 1 := map_one e
    · apply e.injective
      simp only [map_mul, e.apply_symm_apply, map_one]
      exact hu.2
  · intro z hz
    apply e.injective
    rw [e.apply_symm_apply]
    apply huuniq (e z)
    constructor
    · intro h
      apply hz.1
      exact e.injective (by simpa using h)
    · calc
        e z * e z = e (z * z) := (map_mul e z z).symm
        _ = e 1 := by rw [hz.2]
        _ = 1 := map_one e

private theorem quaternion_sylow_hasUniqueInvolution
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (hQ : ∃ n : ℕ, Nonempty (P ≃* QuaternionGroup n)) :
    HasUniqueInvolution (P : Subgroup G) := by
  obtain ⟨n, ⟨e⟩⟩ := hQ
  have hn : n ≠ 0 := by
    intro hn
    subst n
    letI : Finite (QuaternionGroup 0) := Finite.of_surjective e e.surjective
    letI : Infinite (QuaternionGroup 0) :=
      QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero.toEquiv.infinite_iff.mpr inferInstance
    exact not_finite (QuaternionGroup 0)
  letI : NeZero n := ⟨hn⟩
  have hPtype : ∃! z : P, z ≠ 1 ∧ z * z = 1 :=
    hasUniqueInvolutionType_of_mulEquiv e quaternionGroup_hasUniqueInvolutionType
  obtain ⟨u, hu, huuniq⟩ := hPtype
  refine ⟨u, ?_, ?_⟩
  · exact ⟨fun h => hu.1 (Subtype.ext h), congr_arg Subtype.val hu.2⟩
  · intro z hz
    apply huuniq z
    exact ⟨fun h => hz.1 (congr_arg Subtype.val h), Subtype.ext hz.2⟩

theorem exists_weaklyClosedIn_involution_of_equiv_quaternion
    {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (hQ : ∃ n : ℕ, Nonempty (P ≃* QuaternionGroup n)) :
    ∃ t : G, t ≠ 1 ∧ t * t = 1 ∧ WeaklyClosedIn t P := by
  obtain ⟨u, hu, huuniq⟩ := quaternion_sylow_hasUniqueInvolution P hQ
  refine ⟨u, hu.1, hu.2, u.property, ?_⟩
  intro g hg
  have hconj := huuniq ⟨g * u * g⁻¹, hg⟩ (by
    constructor
    · intro h
      apply hu.1
      change g * u * g⁻¹ = 1 at h
      calc
        (u : G) = g⁻¹ * (g * u * g⁻¹) * g := by group
        _ = 1 := by rw [h]; group
    ·
      change (g * u * g⁻¹) * (g * u * g⁻¹) = 1
      calc
        (g * u * g⁻¹) * (g * u * g⁻¹) = g * (u * u) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [hu.2]
        _ = 1 := by group)
  exact congr_arg Subtype.val hconj

private theorem center_ne_bot_of_isCyclic_sylow_oddCore_eq_bot
    {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) (hO : oddCore G = ⊥)
    (hcyclic : IsCyclic P)
    (hQ : ∃ n : ℕ, Nonempty (P ≃* QuaternionGroup n)) :
    Subgroup.center G ≠ ⊥ := by
  obtain ⟨t, ht1, ht2, _, _⟩ := exists_weaklyClosedIn_involution_of_equiv_quaternion P hQ
  have htorder : orderOf t = 2 :=
    orderOf_eq_two_of_involution t ht1 ht2
  have htwoDvd : 2 ∣ Nat.card G := by
    rw [← htorder]
    exact orderOf_dvd_natCard t
  have hmin : (Nat.card G).minFac = 2 :=
    (Nat.minFac_eq_two_iff (Nat.card G)).mpr htwoDvd
  let K := (MonoidHom.transferSylow P
    (normalizer_le_centralizer_of_isCyclic_sylow P hmin hcyclic)).ker
  have hKbot : K = ⊥ := by
    apply bot_unique
    rw [← hO]
    exact ker_transferSylow_le_oddCore P hmin hcyclic
  have hPtop : (P : Subgroup G) = ⊤ := by
    have hsup := (cyclic_sylow_transfer_isComplement' P hmin hcyclic).sup_eq_top
    change K ⊔ (P : Subgroup G) = ⊤ at hsup
    simpa [hKbot] using hsup
  letI : IsCyclic P := hcyclic
  have hGcyclic : IsCyclic G := by
    apply isCyclic_of_surjective (P : Subgroup G).subtype
    intro g
    exact ⟨⟨g, by rw [hPtop]; exact Subgroup.mem_top g⟩, rfl⟩
  letI : IsCyclic G := hGcyclic
  have hCenterTop : Subgroup.center G = ⊤ :=
    Subgroup.center_eq_top_iff.mpr inferInstance
  intro hCenterBot
  have htCenter : t ∈ Subgroup.center G := by rw [hCenterTop]; exact Subgroup.mem_top t
  rw [hCenterBot] at htCenter
  exact ht1 (by simpa using htCenter)

theorem second_involution_not_isConj
    {G : Type*} [Group G] (t x : G) (P : Subgroup G)
    (hweak : WeaklyClosedIn t P) (hxP : x ∈ P) (hxt : x ≠ t) :
    ¬ IsConj t x := by
  intro hconj
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  apply hxt
  rw [← hg]
  exact hweak.2 g (by simpa [hg] using hxP)

end Submission
