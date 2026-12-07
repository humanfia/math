import Submission.SquarefreeLargeOrbit

namespace Submission.SquarefreeEleven

open NumberField
open scoped ZMod

def zeroOddCheckEleven (S : Finset (ZMod 11)) : Bool :=
  !PeriodFinite.negationStableBool 11 S ||
    !(decide (S.card = 5)) || decide ((0 : ZMod 11) ∈ S)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem zeroOddCertificateEleven :
    (PeriodFinite.candidateSets 11 5).all zeroOddCheckEleven = true := by
  decide

lemma zero_mem_of_negationStable_card_five
    (S : Finset (ZMod 11)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 5) : (0 : ZMod 11) ∈ S := by
  have hchecked : zeroOddCheckEleven S = true :=
    PeriodEnergy.List.mem_of_all_eq_true zeroOddCertificateEleven
      (PeriodFinite.mem_candidateSets PeriodFinite.positive_cover_eleven.1
        PeriodFinite.positive_cover_eleven.2 S hneg)
  have hnegBool : PeriodFinite.negationStableBool 11 S = true := by
    apply PeriodEnergy.List.all_eq_true_of_forall
    intro r _
    simp only [decide_eq_true_eq]
    exact hneg r
  simp [zeroOddCheckEleven, hnegBool, hcard] at hchecked
  exact hchecked

lemma eight_le_unequal_pair_card_of_card_five_of_nonconstant
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (coeff : A → B) (D : Finset A) (hDcard : D.card = 5)
    (hnonconstant : ¬∀ r ∈ D, ∀ s ∈ D, coeff r = coeff s) :
    8 ≤ ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card := by
  classical
  push Not at hnonconstant
  obtain ⟨x, hxD, y, hyD, hxy⟩ := hnonconstant
  let E : Finset A := D.filter fun r => coeff r = coeff x
  let R : Finset A := D \ E
  let Q : Finset (A × A) := E.product R ∪ R.product E
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxD, rfl⟩
  have hyE : y ∉ E := by
    intro hy
    exact hxy (Finset.mem_filter.mp hy).2.symm
  have hEpos : 0 < E.card := Finset.card_pos.mpr ⟨x, hxE⟩
  have hElt : E.card < 5 := by
    rw [← hDcard]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨hED, fun h => hyE (h.symm ▸ hyD)⟩
  have hRcard : R.card = 5 - E.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hED, hDcard]
  have hER : Disjoint E R := by
    dsimp [R]
    exact Finset.disjoint_sdiff
  have hQcard : Q.card = 2 * E.card * (5 - E.card) := by
    change (E.product R ∪ R.product E).card = _
    rw [Cassels.card_cross_pairs E R hER, hRcard]
  have hQlower : 8 ≤ Q.card := by
    rw [hQcard]
    interval_cases E.card <;> norm_num at hEpos hElt ⊢
  have hQsub : Q ⊆ (D.product D).filter fun z => coeff z.1 ≠ coeff z.2 := by
    intro z hz
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hzE, hzR⟩ := Finset.mem_product.mp hz
      refine ⟨Finset.mem_product.mpr
        ⟨hED hzE, (Finset.mem_sdiff.mp hzR).1⟩, ?_⟩
      intro heq
      exact (Finset.mem_sdiff.mp hzR).2
        (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hzR).1,
            heq.symm.trans (Finset.mem_filter.mp hzE).2⟩)
    · obtain ⟨hzR, hzE⟩ := Finset.mem_product.mp hz
      refine ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_sdiff.mp hzR).1, hED hzE⟩, ?_⟩
      intro heq
      exact (Finset.mem_sdiff.mp hzR).2
        (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hzR).1,
            heq.trans (Finset.mem_filter.mp hzE).2⟩)
  exact hQlower.trans (Finset.card_le_card hQsub)

lemma sixteen_le_unequal_pair_card_of_fiber_bounds
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (coeff : I → A) (D : Finset I) (zero : I)
    (hDcard : D.card = 5) (hzeroD : zero ∈ D)
    (hzeroFiber : (D.filter fun r => coeff r = coeff zero).card = 1)
    (hother : ∀ r ∈ D, coeff r ≠ coeff zero →
      (D.filter fun s => coeff s = coeff r).card ≤ 2) :
    16 ≤ ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card := by
  classical
  let E : Finset (I × I) :=
    (D.product D).filter fun z => coeff z.1 = coeff z.2
  have hmaps : (E : Set (I × I)).MapsTo Prod.fst D := by
    intro z hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hEcard : E.card =
      ∑ r ∈ D, (D.filter fun s => coeff s = coeff r).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro r hrD
    apply Finset.card_bij (fun z _ => z.2)
    · intro z hz
      have hzOuter := Finset.mem_filter.mp hz
      have hzE := Finset.mem_filter.mp hzOuter.1
      refine Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp hzE.1).2, ?_⟩
      rw [hzOuter.2] at hzE
      exact hzE.2.symm
    · intro z hz w hw hsecond
      apply Prod.ext
      · exact (Finset.mem_filter.mp hz).2.trans
          (Finset.mem_filter.mp hw).2.symm
      · exact hsecond
    · intro s hs
      refine ⟨(r, s), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hrD, (Finset.mem_filter.mp hs).1⟩, ?_⟩, rfl⟩
      exact (Finset.mem_filter.mp hs).2.symm
  have hzeroClass : D.filter (fun s => coeff s = coeff zero) = {zero} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hzeroFiber
    have hzmem : zero ∈ D.filter (fun s => coeff s = coeff zero) :=
      Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
    have hxzero : x = zero := by
      have : zero ∈ ({x} : Finset I) := by rw [← hx]; exact hzmem
      exact (Finset.mem_singleton.mp this).symm
    simpa [hxzero] using hx
  have hfiber_bound (r : I) (hrD : r ∈ D) :
      (D.filter fun s => coeff s = coeff r).card ≤
        if r = zero then 1 else 2 := by
    by_cases hrzero : r = zero
    · subst r
      simp [hzeroFiber]
    · rw [if_neg hrzero]
      apply hother r hrD
      intro hre
      have hrClass : r ∈ D.filter fun s => coeff s = coeff zero :=
        Finset.mem_filter.mpr ⟨hrD, hre⟩
      rw [hzeroClass] at hrClass
      exact hrzero (Finset.mem_singleton.mp hrClass)
  have hEcard_le : E.card ≤ 9 := by
    rw [hEcard]
    calc
      ∑ r ∈ D, (D.filter fun s => coeff s = coeff r).card ≤
          ∑ r ∈ D, if r = zero then 1 else 2 := by
            apply Finset.sum_le_sum
            intro r hrD
            exact hfiber_bound r hrD
      _ = 9 := by
        let weight : I → ℕ := fun r => if r = zero then 1 else 2
        have herase_card : (D.erase zero).card = 4 := by
          rw [Finset.card_erase_of_mem hzeroD, hDcard]
        have herase_sum : ∑ r ∈ D.erase zero, weight r = 8 := by
          calc
            ∑ r ∈ D.erase zero, weight r = ∑ _r ∈ D.erase zero, 2 := by
              apply Finset.sum_congr rfl
              intro r hr
              have hrzero : r ≠ zero := (Finset.mem_erase.mp hr).1
              simp only [weight, if_neg hrzero]
            _ = 8 := by simp [herase_card]
        have hsplit := Finset.sum_erase_add (s := D) (f := weight) hzeroD
        change (∑ r ∈ D.erase zero, weight r) + weight zero =
          ∑ r ∈ D, weight r at hsplit
        rw [herase_sum] at hsplit
        norm_num [weight] at hsplit
        simpa only [weight] using hsplit.symm
  have hpartition :
      ((D.product D).filter fun z => coeff z.1 ≠ coeff z.2).card +
          E.card = 25 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := D.product D) (fun z : I × I => coeff z.1 ≠ coeff z.2)
    have hcomplement :
        (D.product D).filter (fun z => ¬coeff z.1 ≠ coeff z.2) = E := by
      apply Finset.ext
      intro z
      simp only [E, Finset.mem_filter, not_ne_iff]
    rw [hcomplement] at h
    have hproduct : (D.product D).card = 25 := by
      simp only [Finset.product_eq_sprod, Finset.card_product, hDcard]
    rw [hproduct] at h
    exact h
  omega

lemma fiber_card_le_two_of_zero_fiber_singleton
    {A : Type*} [DecidableEq A] (coeff : ZMod 11 → A)
    (D : Finset (ZMod 11)) (hDcard : D.card = 5)
    (hDneg : PeriodEnergy.NegationStable D)
    (hneg : ∀ r s : ZMod 11,
      coeff (-r) = coeff (-s) ↔ coeff r = coeff s)
    (hzeroD : (0 : ZMod 11) ∈ D)
    (hzeroFiber : (D.filter fun r => coeff r = coeff 0).card = 1)
    (r : ZMod 11) (_hrD : r ∈ D) (hrzero : coeff r ≠ coeff 0)
    (hnonuniform : ∃ s ∈ D \ (D.filter fun t => coeff t = coeff 0),
      coeff s ≠ coeff r) :
    (D.filter fun t => coeff t = coeff r).card ≤ 2 := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let Z : Finset (ZMod 11) := D.filter fun t => coeff t = coeff 0
  let R : Finset (ZMod 11) := D \ Z
  let B : Finset (ZMod 11) := D.filter fun t => coeff t = coeff r
  have hzeroZ : (0 : ZMod 11) ∈ Z := Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
  have hZeq : Z = {0} := by
    obtain ⟨z, hZ⟩ := Finset.card_eq_one.mp (by simpa only [Z] using hzeroFiber)
    have hzzero : z = 0 := by
      have hzeroZ' : (0 : ZMod 11) ∈ ({z} : Finset (ZMod 11)) := by
        rw [← hZ]
        simpa only [Z] using hzeroZ
      exact (Finset.mem_singleton.mp hzeroZ').symm
    simpa [hzzero] using hZ
  have hRcard : R.card = 4 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hDcard,
      show Z.card = 1 by simpa only [Z] using hzeroFiber]
  have hBR : B ⊆ R := by
    intro t htB
    have htD : t ∈ D := (Finset.mem_filter.mp htB).1
    have htr : coeff t = coeff r := (Finset.mem_filter.mp htB).2
    apply Finset.mem_sdiff.mpr
    refine ⟨htD, ?_⟩
    intro htZ
    have htzero : coeff t = coeff 0 := (Finset.mem_filter.mp htZ).2
    exact hrzero (htr.symm.trans htzero)
  have hBcard_le : B.card ≤ 4 := by
    rw [← hRcard]
    exact Finset.card_le_card hBR
  by_contra hBcard_not
  change ¬B.card ≤ 2 at hBcard_not
  have hBcard_ge : 3 ≤ B.card := by omega
  let BN : Finset (ZMod 11) := PeriodEnergy.dilate (-1) B
  have hBNcard : BN.card = B.card := by
    exact PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) B
  have hBNR : BN ⊆ R := by
    intro t htBN
    obtain ⟨s, hsB, hst⟩ := Finset.mem_image.mp htBN
    have htneg : t = -s := by simpa only [neg_one_mul] using hst.symm
    have hsD : s ∈ D := (Finset.mem_filter.mp hsB).1
    have hsr : coeff s = coeff r := (Finset.mem_filter.mp hsB).2
    apply Finset.mem_sdiff.mpr
    refine ⟨by rw [htneg]; exact (hDneg s).mpr hsD, ?_⟩
    intro htZ
    have htzero : coeff t = coeff 0 := (Finset.mem_filter.mp htZ).2
    apply hrzero
    rw [htneg] at htzero
    exact hsr.symm.trans ((hneg s 0).mp (by simpa using htzero))
  have hnotdisjoint : ¬Disjoint B BN := by
    intro hdisjoint
    have hunion : B ∪ BN ⊆ R := Finset.union_subset hBR hBNR
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisjoint, hBNcard, hRcard] at hcard
    omega
  obtain ⟨t, htB, htBN⟩ := Finset.not_disjoint_iff.mp hnotdisjoint
  obtain ⟨s, hsB, hst⟩ := Finset.mem_image.mp htBN
  have htneg : t = -s := by simpa only [neg_one_mul] using hst.symm
  have htr : coeff t = coeff r := (Finset.mem_filter.mp htB).2
  have hsr : coeff s = coeff r := (Finset.mem_filter.mp hsB).2
  have hnegr : coeff (-r) = coeff r := by
    have hsneg : coeff (-s) = coeff (-r) := (hneg s r).mpr hsr
    rw [← htneg] at hsneg
    exact hsneg.symm.trans htr
  have hBneg : PeriodEnergy.NegationStable B := by
    have hforward (u : ZMod 11) (hu : u ∈ B) : -u ∈ B := by
      have huD : u ∈ D := (Finset.mem_filter.mp hu).1
      have hur : coeff u = coeff r := (Finset.mem_filter.mp hu).2
      apply Finset.mem_filter.mpr
      refine ⟨(hDneg u).mpr huD, ?_⟩
      exact ((hneg u r).mpr hur).trans hnegr
    intro u
    constructor
    · intro hnu
      simpa only [neg_neg] using hforward (-u) hnu
    · exact hforward u
  have hBcases : B.card = 3 ∨ B.card = 4 := by omega
  rcases hBcases with hBthree | hBfour
  · obtain ⟨q, -, hBform⟩ := Cassels.neg_stable_finset_card_three
      (p := 11) (by norm_num) B hBneg hBthree
    have hzeroB : (0 : ZMod 11) ∈ B := by rw [hBform]; simp
    have hzeroR := hBR hzeroB
    exact (Finset.mem_sdiff.mp hzeroR).2 hzeroZ
  · have hBR_eq : B = R :=
      Finset.eq_of_subset_of_card_le hBR (by rw [hRcard, hBfour])
    obtain ⟨u, huR, hur⟩ := hnonuniform
    have huB : u ∈ B := by
      rw [hBR_eq]
      simpa only [R, Z] using huR
    exact hur (Finset.mem_filter.mp huB).2

lemma eighteen_le_unequal_pair_card_of_three_singleton_fibers
    {I A : Type*} [DecidableEq I] [DecidableEq A]
    (coeff : I → A) (D : Finset I) (x y z : I)
    (hDcard : D.card = 5) (hxD : x ∈ D) (hyD : y ∈ D) (hzD : z ∈ D)
    (hxy : coeff x ≠ coeff y) (hxz : coeff x ≠ coeff z)
    (hyz : coeff y ≠ coeff z)
    (hxcard : (D.filter fun t => coeff t = coeff x).card = 1)
    (hycard : (D.filter fun t => coeff t = coeff y).card = 1)
    (hzcard : (D.filter fun t => coeff t = coeff z).card = 1) :
    18 ≤ ((D.product D).filter fun w => coeff w.1 ≠ coeff w.2).card := by
  classical
  have hclass (a : I) (haD : a ∈ D)
      (hcard : (D.filter fun t => coeff t = coeff a).card = 1) :
      D.filter (fun t => coeff t = coeff a) = {a} := by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have ha : a ∈ D.filter (fun t => coeff t = coeff a) :=
      Finset.mem_filter.mpr ⟨haD, rfl⟩
    rw [hb] at ha
    have hba : b = a := (Finset.mem_singleton.mp ha).symm
    simpa only [hba] using hb
  have hX := hclass x hxD hxcard
  have hY := hclass y hyD hycard
  have hZ := hclass z hzD hzcard
  let E : Finset I := {x, y, z}
  let R : Finset I := D \ E
  have hxyI : x ≠ y := fun h => hxy (congrArg coeff h)
  have hxzI : x ≠ z := fun h => hxz (congrArg coeff h)
  have hyzI : y ≠ z := fun h => hyz (congrArg coeff h)
  have hEcard : E.card = 3 := by simp [E, hxyI, hxzI, hyzI]
  have hEsub : E ⊆ D := by
    simp only [E, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hxD, hyD, hzD⟩
  have hRcard : R.card = 2 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hEsub, hDcard, hEcard]
  have hER : Disjoint E R := by
    dsimp [R]
    exact Finset.disjoint_sdiff
  have hinj : Set.InjOn coeff (E : Set I) := by
    intro a ha b hb hab
    have ha' : a = x ∨ a = y ∨ a = z := by simpa [E] using ha
    rcases ha' with hax | hay | haz
    · rw [hax] at hab
      have hbClass : b ∈ D.filter (fun t => coeff t = coeff x) :=
        Finset.mem_filter.mpr ⟨hEsub hb, hab.symm⟩
      rw [hX] at hbClass
      exact hax.trans (Finset.mem_singleton.mp hbClass).symm
    · rw [hay] at hab
      have hbClass : b ∈ D.filter (fun t => coeff t = coeff y) :=
        Finset.mem_filter.mpr ⟨hEsub hb, hab.symm⟩
      rw [hY] at hbClass
      exact hay.trans (Finset.mem_singleton.mp hbClass).symm
    · rw [haz] at hab
      have hbClass : b ∈ D.filter (fun t => coeff t = coeff z) :=
        Finset.mem_filter.mpr ⟨hEsub hb, hab.symm⟩
      rw [hZ] at hbClass
      exact haz.trans (Finset.mem_singleton.mp hbClass).symm
  have hcross (a b : I) (ha : a ∈ E) (hb : b ∈ R) :
      coeff a ≠ coeff b := by
    have hbD := (Finset.mem_sdiff.mp hb).1
    have hbE := (Finset.mem_sdiff.mp hb).2
    have ha' : a = x ∨ a = y ∨ a = z := by simpa [E] using ha
    rcases ha' with hax | hay | haz
    · subst a
      intro heq
      have hbClass : b ∈ D.filter (fun t => coeff t = coeff x) :=
        Finset.mem_filter.mpr ⟨hbD, heq.symm⟩
      rw [hX] at hbClass
      apply hbE
      rw [Finset.mem_singleton.mp hbClass]
      simp [E]
    · subst a
      intro heq
      have hbClass : b ∈ D.filter (fun t => coeff t = coeff y) :=
        Finset.mem_filter.mpr ⟨hbD, heq.symm⟩
      rw [hY] at hbClass
      apply hbE
      rw [Finset.mem_singleton.mp hbClass]
      simp [E]
    · subst a
      intro heq
      have hbClass : b ∈ D.filter (fun t => coeff t = coeff z) :=
        Finset.mem_filter.mpr ⟨hbD, heq.symm⟩
      rw [hZ] at hbClass
      apply hbE
      rw [Finset.mem_singleton.mp hbClass]
      simp [E]
  let C : Finset (I × I) := E.product R ∪ R.product E
  let T : Finset (I × I) := E.offDiag
  have hCcard : C.card = 12 := by
    change (E.product R ∪ R.product E).card = 12
    rw [Cassels.card_cross_pairs E R hER, hEcard, hRcard]
  have hTcard : T.card = 6 := by
    dsimp [T]
    rw [Finset.offDiag_card, hEcard]
  have hCT : Disjoint C T := by
    rw [Finset.disjoint_left]
    intro w hwC hwT
    have hwT' := Finset.mem_offDiag.mp hwT
    rcases Finset.mem_union.mp hwC with hw | hw
    · obtain ⟨hwE, hwR⟩ := Finset.mem_product.mp hw
      exact (Finset.disjoint_left.mp hER hwT'.2.1 hwR).elim
    · obtain ⟨hwR, hwE⟩ := Finset.mem_product.mp hw
      exact (Finset.disjoint_left.mp hER hwT'.1 hwR).elim
  let V : Finset (I × I) := C ∪ T
  have hVcard : V.card = 18 := by
    dsimp [V]
    rw [Finset.card_union_of_disjoint hCT, hCcard, hTcard]
  have hVsub : V ⊆ (D.product D).filter fun w => coeff w.1 ≠ coeff w.2 := by
    intro w hwV
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hwV with hwC | hwT
    · rcases Finset.mem_union.mp hwC with hw | hw
      · obtain ⟨hwE, hwR⟩ := Finset.mem_product.mp hw
        exact ⟨Finset.mem_product.mpr
          ⟨hEsub hwE, (Finset.mem_sdiff.mp hwR).1⟩,
          hcross w.1 w.2 hwE hwR⟩
      · obtain ⟨hwR, hwE⟩ := Finset.mem_product.mp hw
        exact ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_sdiff.mp hwR).1, hEsub hwE⟩,
          Ne.symm (hcross w.2 w.1 hwE hwR)⟩
    · have hwT' := Finset.mem_offDiag.mp hwT
      refine ⟨Finset.mem_product.mpr ⟨hEsub hwT'.1, hEsub hwT'.2.1⟩, ?_⟩
      intro heq
      exact hwT'.2.2 (hinj hwT'.1 hwT'.2.1 heq)
  rw [← hVcard]
  exact Finset.card_le_card hVsub

theorem support_card_five_data
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (_hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
    let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
        ∑ u : K ≃ₐ[ℚ] K, ‖ι (u (coeff r - coeff s))‖ ^ 2
    let μ : ZMod 11 → ℝ := fun r => moment r r₀
    let Q : Finset (ZMod 11 × ZMod 11) :=
      (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
    PeriodEnergy.NegationStable D ∧
      (0 : ZMod 11) ∈ D ∧
      (∑ r ∈ D, μ r) < (13 : ℝ) / 2 ∧
      12 * (∑ r ∈ D, μ r) + ∑ z ∈ Q, moment z.1 z.2 < 78 := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let M : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖ι (u β)‖ ^ 2
  let μ : ZMod 11 → ℝ := fun r => moment r r₀
  let Q : Finset (ZMod 11 × ZMod 11) :=
    (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
  have htotal : 2 * ((11 : ℝ) - 1) * M =
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    dsimp only [G, coeff, moment, M]
    convert Cassels.squarefree_absolute_moment_pairwise 11 m hpm f hβ ι using 1
    all_goals norm_num
  have htotal_lt :
      (∑ r : ZMod 11, ∑ s : ZMod 11, moment r s) < 78 := by
    rw [← htotal]
    change M < (39 : ℝ) / 10 at hM
    norm_num
    linarith
  have hnonneg (r s : ZMod 11) : 0 ≤ moment r s := by
    dsimp [moment]
    positivity
  have hsymm (r s : ZMod 11) : moment r s = moment s r := by
    dsimp [moment]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show coeff r - coeff s = -(coeff s - coeff r) by ring,
      map_neg, map_neg, norm_neg]
  let C : Finset (ZMod 11) := Finset.univ \ D
  have hCD : Disjoint C D := Finset.sdiff_disjoint
  have hCcard : C.card = 6 := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, ZMod.card, hDcard]
  have hbase (r : ZMod 11) (hr : r ∈ C) : coeff r = coeff r₀ := by
    have hrD : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rw [hDdef] at hrD
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff,
      coeff] using hrD
  have hsupport (r : ZMod 11) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  let N : Finset (ZMod 11) := PeriodEnergy.dilate (-1) C
  have hNcard : N.card = 6 := by
    rw [show N.card = C.card from
      PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) C, hCcard]
  have hNmem (r : ZMod 11) : r ∈ N ↔ coeff r = coeff (-r₀) := by
    constructor
    · intro hr
      obtain ⟨s, hsC, hsr⟩ := Finset.mem_image.mp hr
      have hrs : r = -s := by simpa only [neg_one_mul] using hsr.symm
      rw [hrs]
      exact (hneg s r₀).mpr (hbase s hsC)
    · intro hr
      apply Finset.mem_image.mpr
      refine ⟨-r, ?_, by simp⟩
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hnrD
      apply hsupport (-r) hnrD
      simpa using (hneg r (-r₀)).mpr hr
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    have hinter : (C ∩ N).Nonempty :=
      Finset.inter_nonempty_of_card_lt_card_add_card
        (Finset.subset_univ C) (Finset.subset_univ N) (by
          rw [Finset.card_univ, ZMod.card, hCcard, hNcard]
          omega)
    obtain ⟨x, hxinter⟩ := hinter
    obtain ⟨hxC, hxN⟩ := Finset.mem_inter.mp hxinter
    exact ((hNmem x).mp hxN).symm.trans (hbase x hxC)
  have hDneg : PeriodEnergy.NegationStable D := by
    intro r
    rw [hDdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : coeff (-r) = coeff (-r₀) ↔ coeff r = coeff r₀ := by
      simpa only [coeff] using hneg r r₀
    rw [hbase_neg] at heq
    exact not_congr heq
  have hzeroD : (0 : ZMod 11) ∈ D :=
    zero_mem_of_negationStable_card_five D hDneg hDcard
  let P : Finset (ZMod 11 × ZMod 11) := C.product D ∪ D.product C
  have hPdisjoint : Disjoint (C.product D) (D.product C) := by
    rw [Finset.disjoint_left]
    intro z hzCD hzDC
    obtain ⟨hzC, -⟩ := Finset.mem_product.mp hzCD
    obtain ⟨hzD, -⟩ := Finset.mem_product.mp hzDC
    exact (Finset.disjoint_left.mp hCD hzC hzD).elim
  have hPsum : ∑ z ∈ P, moment z.1 z.2 = 12 * ∑ r ∈ D, μ r := by
    have hfirst : ∑ z ∈ C.product D, moment z.1 z.2 =
        6 * ∑ r ∈ D, μ r := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product C D (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ C, ∑ y ∈ D, moment x y =
            ∑ _x ∈ C, ∑ y ∈ D, μ y := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y _
              rw [hsymm]
              dsimp [moment, μ]
              rw [hbase x hx]
        _ = 6 * ∑ y ∈ D, μ y := by simp [hCcard]
    have hsecond : ∑ z ∈ D.product C, moment z.1 z.2 =
        6 * ∑ r ∈ D, μ r := by
      rw [Finset.product_eq_sprod,
        Finset.sum_product D C (fun z => moment z.1 z.2)]
      calc
        ∑ x ∈ D, ∑ y ∈ C, moment x y =
            ∑ x ∈ D, ∑ _y ∈ C, μ x := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y hy
              dsimp [moment, μ]
              rw [hbase y hy]
        _ = 6 * ∑ x ∈ D, μ x := by simp [hCcard, Finset.mul_sum]
    change ∑ z ∈ C.product D ∪ D.product C, moment z.1 z.2 = _
    rw [Finset.sum_union hPdisjoint, hfirst, hsecond]
    ring
  have hP_le_total : ∑ z ∈ P, moment z.1 z.2 ≤
      ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    calc
      ∑ z ∈ P, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod 11 × ZMod 11)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
        rw [Fintype.sum_prod_type]
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    have hzDD := Finset.mem_product.mp (Finset.mem_filter.mp hzQ).1
    rcases Finset.mem_union.mp hzP with hz | hz
    · obtain ⟨hzC, -⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzDD.1).elim
    · obtain ⟨-, hzC⟩ := Finset.mem_product.mp hz
      exact (Finset.disjoint_left.mp hCD hzC hzDD.2).elim
  have hPQtotal :
      (∑ z ∈ P, moment z.1 z.2) + ∑ z ∈ Q, moment z.1 z.2 ≤
        ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
    rw [← Finset.sum_union hPQ]
    calc
      ∑ z ∈ P ∪ Q, moment z.1 z.2 ≤
          ∑ z ∈ (Finset.univ : Finset (ZMod 11 × ZMod 11)),
            moment z.1 z.2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              intro z _ _
              exact hnonneg z.1 z.2
      _ = ∑ r : ZMod 11, ∑ s : ZMod 11, moment r s := by
        rw [Fintype.sum_prod_type]
  refine ⟨hDneg, hzeroD, ?_, ?_⟩
  rw [hPsum] at hP_le_total
  nlinarith
  rw [hPsum] at hPQtotal
  nlinarith

theorem nonzero_differences_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    ∀ r ∈ D, r ≠ 0 → IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) 11 m f r -
        Cassels.squarefreeCoeff (K := K) 11 m f r₀) := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let μ : ZMod 11 → ℝ := fun r => moment r r₀
  let Q : Finset (ZMod 11 × ZMod 11) :=
    (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
  obtain ⟨hDneg, -, hmu_sum, hbudget⟩ :=
    support_card_five_data m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg
  have hsupport (r : ZMod 11) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  have heach (r s : ZMod 11) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hmu_lower (r : ZMod 11) (hr : r ∈ D) : 1 ≤ μ r :=
    heach r r₀ (hsupport r hr)
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hnr
    exact hr₀_not ((hDneg r₀).mp (by simpa using hnr))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hmu_neg (r : ZMod 11) : μ (-r) = μ r := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      11 m hpm f hβ hβ_real ι r r₀
    simpa only [μ, moment, coeff, G, hbase_neg] using h
  intro r hrD hrzero
  have hrneg : r ≠ -r := by
    intro hre
    exact hrzero ((Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      (p := 11) (by norm_num) r).mp hre.symm)
  let T : Finset (ZMod 11) := {r, -r}
  let E : Finset (ZMod 11) := D \ T
  have hTsub : T ⊆ D := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrD
    · exact (hDneg r).mpr hrD
  have hTcard : T.card = 2 := by simp [T, hrneg]
  have hEcard : E.card = 3 := by
    dsimp [E]
    rw [Finset.card_sdiff_of_subset hTsub, hDcard, hTcard]
  have hElower : (3 : ℝ) ≤ ∑ x ∈ E, μ x := by
    calc
      (3 : ℝ) = ∑ _x ∈ E, (1 : ℝ) := by simp [hEcard]
      _ ≤ ∑ x ∈ E, μ x := by
        apply Finset.sum_le_sum
        intro x hx
        exact hmu_lower x (Finset.mem_sdiff.mp hx).1
  have hTE : Disjoint T E := by
    dsimp [E]
    exact Finset.sdiff_disjoint.symm
  have hTEunion : T ∪ E = D := by
    dsimp [E]
    exact Finset.union_sdiff_of_subset hTsub
  have hsum_split : ∑ x ∈ D, μ x =
      μ r + μ (-r) + ∑ x ∈ E, μ x := by
    rw [← hTEunion, Finset.sum_union hTE]
    simp [T, hrneg]
  have hmu_lt : μ r < (3 : ℝ) / 2 := by
    by_contra hnot
    push Not at hnot
    have hsum_six : 6 ≤ ∑ x ∈ D, μ x := by
      rw [hsum_split, hmu_neg]
      linarith
    by_cases huniform : ∀ x ∈ D, ∀ y ∈ D, coeff x = coeff y
    · have hmueq (x : ZMod 11) (hx : x ∈ D) : μ x = μ r := by
        dsimp [μ, moment]
        rw [huniform x hx r hrD]
      have hsum_eq : ∑ x ∈ D, μ x = 5 * μ r := by
        calc
          ∑ x ∈ D, μ x = ∑ _x ∈ D, μ r := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hmueq x hx
          _ = 5 * μ r := by simp [hDcard]
      rw [hsum_eq] at hmu_sum
      linarith
    · have hQcard : 8 ≤ Q.card := by
        simpa only [Q, coeff] using
          eight_le_unequal_pair_card_of_card_five_of_nonconstant
            coeff D hDcard huniform
      have hQlower : (8 : ℝ) ≤ ∑ z ∈ Q, moment z.1 z.2 := by
        calc
          (8 : ℝ) ≤ ∑ _z ∈ Q, (1 : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hQcard
          _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
            apply Finset.sum_le_sum
            intro z hz
            exact heach z.1 z.2 (Finset.mem_filter.mp hz).2
      nlinarith
  apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
    ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀))
    (sub_ne_zero.mpr (hsupport r hrD)) ι
  simpa only [μ, moment, coeff, G] using hmu_lt

theorem zero_difference_isOfFinOrder
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K]
    (m : ℕ) [NeZero m] [Fact (Nat.Prime 11)]
    [IsCyclotomicExtension {11 * m} ℚ K]
    (hpm : Nat.Coprime 11 m) {β : K} (f : Polynomial ℤ)
    (hβ : ∑ r ∈ Finset.range 11,
        IsCyclotomicExtension.zeta (11 * m) ℚ K ^ r *
          (CyclotomicRepresentation.residuePart 11 r f).eval₂ (algebraMap ℤ K)
            (IsCyclotomicExtension.zeta (11 * m) ℚ K ^ 11) = β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (ι : K →+* ℂ)
    (hM : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
      ∑ g : K ≃ₐ[ℚ] K, ‖ι (g β)‖ ^ 2 < (39 : ℝ) / 10)
    (r₀ : ZMod 11) (D : Finset (ZMod 11))
    (hDdef : D = Finset.univ.filter fun r =>
      Cassels.squarefreeCoeff (K := K) 11 m f r ≠
        Cassels.squarefreeCoeff (K := K) 11 m f r₀)
    (hDcard : D.card = 5)
    (hneg : ∀ r s : ZMod 11,
      Cassels.squarefreeCoeff (K := K) 11 m f (-r) =
          Cassels.squarefreeCoeff (K := K) 11 m f (-s) ↔
        Cassels.squarefreeCoeff (K := K) 11 m f r =
          Cassels.squarefreeCoeff (K := K) 11 m f s) :
    IsOfFinOrder
      (Cassels.squarefreeCoeff (K := K) 11 m f 0 -
        Cassels.squarefreeCoeff (K := K) 11 m f r₀) := by
  classical
  letI : NeZero 11 := ⟨by norm_num⟩
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {11 * m} ℚ K
  let G := K ≃ₐ[ℚ] K
  let coeff : ZMod 11 → K := Cassels.squarefreeCoeff (K := K) 11 m f
  let moment : ZMod 11 → ZMod 11 → ℝ := fun r s =>
    (Fintype.card G : ℝ)⁻¹ *
      ∑ u : G, ‖ι (u (coeff r - coeff s))‖ ^ 2
  let d : ZMod 11 → K := fun r => coeff r - coeff r₀
  let μ : ZMod 11 → ℝ := fun r => moment r r₀
  let Q : Finset (ZMod 11 × ZMod 11) :=
    (D.product D).filter fun z => coeff z.1 ≠ coeff z.2
  obtain ⟨hDneg, hzeroD, hmu_sum, hbudget⟩ :=
    support_card_five_data m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg
  have hsupport (r : ZMod 11) (hr : r ∈ D) : coeff r ≠ coeff r₀ := by
    rw [hDdef] at hr
    simpa only [coeff] using (Finset.mem_filter.mp hr).2
  have heach (r s : ZMod 11) (hrs : coeff r ≠ coeff s) :
      1 ≤ moment r s := by
    exact OrbitMoments.one_le_absolute_second_moment
      ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r).sub
        (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f s))
      (sub_ne_zero.mpr hrs) ι
  have hr₀_not : r₀ ∉ D := by simp [hDdef]
  have hneg_r₀_not : -r₀ ∉ D := by
    intro hnr
    exact hr₀_not ((hDneg r₀).mp (by simpa using hnr))
  have hbase_neg : coeff (-r₀) = coeff r₀ := by
    by_contra hne
    apply hneg_r₀_not
    rw [hDdef]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [coeff] using hne⟩
  have hstar (u : G) (r : ZMod 11) :
      star (ι (u (d r))) = ι (u (d (-r))) := by
    have h := Cassels.star_embedding_squarefreeCoeff_sub_eq_neg_of_real
      11 m hpm f hβ hβ_real (ι.comp u.toRingHom) r r₀
    change star (ι (u (coeff r - coeff r₀))) =
      ι (u (coeff (-r) - coeff (-r₀))) at h
    rw [hbase_neg] at h
    simpa only [d] using h
  have hmu_neg (r : ZMod 11) : μ (-r) = μ r := by
    have h := Cassels.squarefreeCoeff_sub_moment_neg_eq_of_real
      11 m hpm f hβ hβ_real ι r r₀
    simpa only [μ, moment, coeff, G, hbase_neg] using h
  have hnonzero_root (r : ZMod 11) (hr : r ∈ D) (hrzero : r ≠ 0) :
      IsOfFinOrder (d r) := by
    simpa only [d, coeff] using nonzero_differences_isOfFinOrder
      m hpm f hβ hβ_real ι hM r₀ D hDdef hDcard hneg r hr hrzero
  have hnonzero_mu (r : ZMod 11) (hr : r ∈ D) (hrzero : r ≠ 0) :
      μ r = 1 := by
    simpa only [μ, moment, d, coeff, G] using
      SquarefreeThirteenFive.absolute_moment_eq_one_of_isOfFinOrder
        (hnonzero_root r hr hrzero) ι
  let R : Finset (ZMod 11) := D \ {0}
  have hRcard : R.card = 4 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (by simpa using hzeroD), hDcard]
    norm_num
  have hRneg : PeriodEnergy.NegationStable R := by
    intro r
    simp only [R, Finset.mem_sdiff, Finset.mem_singleton, neg_eq_zero]
    rw [hDneg r]
  have hRsum : ∑ r ∈ R, μ r = 4 := by
    calc
      ∑ r ∈ R, μ r = ∑ _r ∈ R, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hnonzero_mu r (Finset.mem_sdiff.mp hr).1
          (by simpa using (Finset.mem_sdiff.mp hr).2)
      _ = 4 := by simp [hRcard]
  have hzeroR : Disjoint ({0} : Finset (ZMod 11)) R := by
    dsimp [R]
    exact Finset.sdiff_disjoint.symm
  have hzeroRunion : ({0} : Finset (ZMod 11)) ∪ R = D := by
    change ({0} : Finset (ZMod 11)) ∪ (D \ {0}) = D
    exact Finset.union_sdiff_of_subset (by simpa using hzeroD)
  have hmu_split : ∑ r ∈ D, μ r = μ 0 + 4 := by
    rw [← hzeroRunion, Finset.sum_union hzeroR]
    simp [hRsum]
  by_contra hnotroot
  have hd0_ne : d 0 ≠ 0 := by
    simpa only [d] using sub_ne_zero.mpr (hsupport 0 hzeroD)
  have hd0_int : IsIntegral ℤ (d 0) :=
    (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f 0).sub
      (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀)
  have hmu0_ge : (3 : ℝ) / 2 ≤ μ 0 := by
    by_contra h
    apply hnotroot
    apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
      hd0_int hd0_ne ι
    simpa only [d, μ, moment, coeff, G] using lt_of_not_ge h
  let Z : Finset (ZMod 11) := D.filter fun r => coeff r = coeff 0
  have hzeroZ : (0 : ZMod 11) ∈ Z :=
    Finset.mem_filter.mpr ⟨hzeroD, rfl⟩
  have hZsub : Z ⊆ D := Finset.filter_subset _ _
  have hZeq : Z = {0} := by
    ext r
    constructor
    · intro hr
      have hrD := (Finset.mem_filter.mp hr).1
      have hrzero : r = 0 := by
        by_contra hrzero
        apply hnotroot
        have hdr : d r = d 0 := by
          dsimp [d]
          rw [(Finset.mem_filter.mp hr).2]
        have hrroot := hnonzero_root r hrD hrzero
        rw [hdr] at hrroot
        simpa only [d, coeff] using hrroot
      exact Finset.mem_singleton.mpr hrzero
    · intro hr
      have hrzero : r = 0 := Finset.mem_singleton.mp hr
      rw [hrzero]
      exact hzeroZ
  have hZcard : Z.card = 1 := by rw [hZeq]; simp
  have hRnonempty : R.Nonempty :=
    Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨q, hqR⟩ := hRnonempty
  by_cases hRuniform : ∀ r ∈ R, coeff r = coeff q
  ·
    have hqD : q ∈ D := (Finset.mem_sdiff.mp hqR).1
    have hqzero : q ≠ 0 := by simpa using (Finset.mem_sdiff.mp hqR).2
    have hqroot : IsOfFinOrder (d q) := hnonzero_root q hqD hqzero
    have hnegqR : -q ∈ R := (hRneg q).mpr hqR
    have hdq_neg : d (-q) = d q := by
      dsimp [d]
      rw [hRuniform (-q) hnegqR, hRuniform q hqR]
    have hdq_star : star (ι (d q)) = ι (d q) := by
      have h := hstar (1 : G) q
      change star (ι ((1 : K ≃ₐ[ℚ] K) (d q))) =
        ι ((1 : K ≃ₐ[ℚ] K) (d (-q))) at h
      simpa only [AlgEquiv.one_apply, hdq_neg] using h
    have hd0_star : star (ι (d 0)) = ι (d 0) := by
      have h := hstar (1 : G) 0
      change star (ι ((1 : K ≃ₐ[ℚ] K) (d 0))) =
        ι ((1 : K ≃ₐ[ℚ] K) (d (-0))) at h
      simpa only [AlgEquiv.one_apply, neg_zero] using h
    have hcoeff0q : coeff 0 ≠ coeff q := by
      intro heq
      have : q ∈ Z := Finset.mem_filter.mpr ⟨hqD, heq.symm⟩
      obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp hZcard
      have hz0 : z = 0 := by
        rw [hZeq] at hzeroZ
        exact (Finset.mem_singleton.mp hzeroZ).symm
      rw [hZeq, hz0] at this
      exact hqzero (Finset.mem_singleton.mp this)
    have hmoment0q_ge : (3 : ℝ) / 2 ≤ moment 0 q := by
      by_contra hmoment
      have he_ne : d 0 - d q ≠ 0 := by
        dsimp [d]
        rw [sub_sub_sub_cancel_right]
        exact sub_ne_zero.mpr hcoeff0q
      have he_int : IsIntegral ℤ (d 0 - d q) :=
        hd0_int.sub ((Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f q).sub
          (Cassels.squarefreeCoeff_isIntegral (K := K) 11 m f r₀))
      have he_root : IsOfFinOrder (d 0 - d q) := by
        apply Cassels.isOfFinOrder_of_absolute_moment_lt_three_halves (11 * m)
          he_int he_ne ι
        have hlt := lt_of_not_ge hmoment
        have heq : d 0 - d q = coeff 0 - coeff q := by
          dsimp [d]
          ring
        rw [heq]
        simpa only [moment, coeff, G] using hlt
      have he_star : star (ι (d 0 - d q)) = ι (d 0 - d q) := by
        calc
          star (ι (d 0 - d q)) = star (ι (d 0) - ι (d q)) :=
            congrArg star (map_sub ι (d 0) (d q))
          _ = star (ι (d 0)) - star (ι (d q)) := star_sub _ _
          _ = ι (d 0) - ι (d q) := by rw [hd0_star, hdq_star]
          _ = ι (d 0 - d q) := (map_sub ι (d 0) (d q)).symm
      rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
          ι hqroot hdq_star with hdq | hdq <;>
        rcases ShortSums.eq_one_or_neg_one_of_isOfFinOrder_of_star_embedding_eq_self
          ι he_root he_star with he | he
      · have hd0 : d 0 = 2 := by
          calc
            d 0 = (d 0 - d q) + d q := by ring
            _ = 1 + 1 := by rw [he, hdq]
            _ = 2 := by norm_num
        have hmu0 : μ 0 = 4 := by
          change (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ u : K ≃ₐ[ℚ] K, ‖ι (u (d 0))‖ ^ 2 = 4
          rw [hd0]
          have h := Cassels.absolute_moment_intCast (K := K) (2 : ℤ) ι
          norm_num at h ⊢
          exact h
        rw [hmu_split, hmu0] at hmu_sum
        norm_num at hmu_sum
      · have hd0 : d 0 = 0 := by
          calc
            d 0 = (d 0 - d q) + d q := by ring
            _ = -1 + 1 := by rw [he, hdq]
            _ = 0 := by norm_num
        exact hd0_ne hd0
      · have hd0 : d 0 = 0 := by
          calc
            d 0 = (d 0 - d q) + d q := by ring
            _ = 1 + -1 := by rw [he, hdq]
            _ = 0 := by norm_num
        exact hd0_ne hd0
      · have hd0 : d 0 = -2 := by
          calc
            d 0 = (d 0 - d q) + d q := by ring
            _ = -1 + -1 := by rw [he, hdq]
            _ = -2 := by norm_num
        have hmu0 : μ 0 = 4 := by
          change (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ u : K ≃ₐ[ℚ] K, ‖ι (u (d 0))‖ ^ 2 = 4
          rw [hd0]
          have h := Cassels.absolute_moment_intCast (K := K) (-2 : ℤ) ι
          norm_num at h ⊢
          exact h
        rw [hmu_split, hmu0] at hmu_sum
        norm_num at hmu_sum
    let Q₀ : Finset (ZMod 11 × ZMod 11) :=
      ({0} : Finset (ZMod 11)).product R ∪
        R.product ({0} : Finset (ZMod 11))
    have hQ₀card : Q₀.card = 8 := by
      change (({0} : Finset (ZMod 11)).product R ∪
        R.product ({0} : Finset (ZMod 11))).card = 8
      rw [Cassels.card_cross_pairs ({0} : Finset (ZMod 11)) R hzeroR,
        hRcard]
      norm_num
    have hQ₀sub : Q₀ ⊆ Q := by
      intro z hz
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hz0, hzR⟩ := Finset.mem_product.mp hz
        have hzfirst : z.1 = 0 := Finset.mem_singleton.mp hz0
        have hzsecondD : z.2 ∈ D := (Finset.mem_sdiff.mp hzR).1
        refine ⟨Finset.mem_product.mpr ⟨hzfirst ▸ hzeroD, hzsecondD⟩, ?_⟩
        rw [hzfirst]
        intro heq
        exact hcoeff0q (heq.trans (hRuniform z.2 hzR))
      · obtain ⟨hzR, hz0⟩ := Finset.mem_product.mp hz
        have hzsecond : z.2 = 0 := Finset.mem_singleton.mp hz0
        have hzfirstD : z.1 ∈ D := (Finset.mem_sdiff.mp hzR).1
        refine ⟨Finset.mem_product.mpr ⟨hzfirstD, hzsecond ▸ hzeroD⟩, ?_⟩
        rw [hzsecond]
        intro heq
        exact hcoeff0q (heq.symm.trans (hRuniform z.1 hzR))
    have hQ₀moment (z : ZMod 11 × ZMod 11) (hz : z ∈ Q₀) :
        (3 : ℝ) / 2 ≤ moment z.1 z.2 := by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hz0, hzR⟩ := Finset.mem_product.mp hz
        have hzfirst : z.1 = 0 := Finset.mem_singleton.mp hz0
        have heq : moment z.1 z.2 = moment 0 q := by
          dsimp [moment]
          rw [hzfirst, hRuniform z.2 hzR, hRuniform q hqR]
        rwa [heq]
      · obtain ⟨hzR, hz0⟩ := Finset.mem_product.mp hz
        have hzsecond : z.2 = 0 := Finset.mem_singleton.mp hz0
        have heq : moment z.1 z.2 = moment q 0 := by
          dsimp [moment]
          rw [hzsecond, hRuniform z.1 hzR, hRuniform q hqR]
        rw [heq]
        have hsymm : moment q 0 = moment 0 q := by
          dsimp [moment]
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          rw [show coeff q - coeff 0 = -(coeff 0 - coeff q) by ring,
            map_neg, map_neg, norm_neg]
        rwa [hsymm]
    have hQlower : (12 : ℝ) ≤ ∑ z ∈ Q, moment z.1 z.2 := by
      calc
        (12 : ℝ) = ∑ _z ∈ Q₀, ((3 : ℝ) / 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          norm_num [hQ₀card]
        _ ≤ ∑ z ∈ Q₀, moment z.1 z.2 := by
          apply Finset.sum_le_sum
          intro z hz
          exact hQ₀moment z hz
        _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hQ₀sub
          intro z _ _
          dsimp [moment]
          positivity
    rw [hmu_split] at hbudget
    nlinarith
  · push Not at hRuniform
    have hother (r : ZMod 11) (hrD : r ∈ D)
        (hrzeroCoeff : coeff r ≠ coeff 0) :
        (D.filter fun s => coeff s = coeff r).card ≤ 2 := by
      let B : Finset (ZMod 11) := D.filter fun s => coeff s = coeff r
      let BN : Finset (ZMod 11) := PeriodEnergy.dilate (-1) B
      have hBsub : B ⊆ R := by
        intro s hs
        apply Finset.mem_sdiff.mpr
        refine ⟨(Finset.mem_filter.mp hs).1, ?_⟩
        intro hs0
        have hs_zero : s = 0 := Finset.mem_singleton.mp hs0
        exact hrzeroCoeff (by simpa [hs_zero] using (Finset.mem_filter.mp hs).2.symm)
      have hBNcard : BN.card = B.card :=
        PeriodOrbit.dilate_card_eq (-1 : ZMod 11) (by norm_num) B
      have hBNmem (s : ZMod 11) :
          s ∈ BN ↔ s ∈ D ∧ coeff s = coeff (-r) := by
        constructor
        · intro hs
          obtain ⟨t, htB, hts⟩ := Finset.mem_image.mp hs
          have hst : s = -t := by simpa only [neg_one_mul] using hts.symm
          have htD := (Finset.mem_filter.mp htB).1
          have hteq := (Finset.mem_filter.mp htB).2
          constructor
          · rw [hst]
            exact (hDneg t).mpr htD
          · rw [hst]
            simpa only [coeff] using (hneg t r).mpr hteq
        · rintro ⟨hsD, hseq⟩
          apply Finset.mem_image.mpr
          refine ⟨-s, ?_, by simp⟩
          apply Finset.mem_filter.mpr
          refine ⟨(hDneg s).mpr hsD, ?_⟩
          simpa only [coeff, neg_neg] using (hneg s (-r)).mpr hseq
      by_contra hBnot
      change ¬B.card ≤ 2 at hBnot
      have hBthree : 3 ≤ B.card := by omega
      by_cases hpair : coeff (-r) = coeff r
      · have hBneg : PeriodEnergy.NegationStable B := by
          intro s
          simp only [B, Finset.mem_filter]
          constructor
          · rintro ⟨hsD, hscoeff⟩
            refine ⟨(hDneg s).mp hsD, ?_⟩
            have hraw : Cassels.squarefreeCoeff (K := K) 11 m f (-s) =
                Cassels.squarefreeCoeff (K := K) 11 m f (-r) := by
              simpa only [coeff] using hscoeff.trans hpair.symm
            simpa only [coeff] using (hneg s r).mp hraw
          · rintro ⟨hsD, hscoeff⟩
            refine ⟨(hDneg s).mpr hsD, ?_⟩
            have hraw := (hneg s r).mpr (by simpa only [coeff] using hscoeff)
            simpa only [coeff] using hraw.trans hpair
        have hBle : B.card ≤ 4 := (Finset.card_le_card hBsub).trans_eq hRcard
        have hBcases : B.card = 3 ∨ B.card = 4 := by omega
        rcases hBcases with hBthree' | hBfour
        · obtain ⟨a, -, hBform⟩ := Cassels.neg_stable_finset_card_three
            (p := 11) (by norm_num) B hBneg hBthree'
          have hzeroB : (0 : ZMod 11) ∈ B := by rw [hBform]; simp
          exact (Finset.mem_sdiff.mp (hBsub hzeroB)).2 (by simp)
        · have hBR : B = R := Finset.eq_of_subset_of_card_le hBsub (by
            rw [hBfour, hRcard])
          obtain ⟨s, hsR, hsq⟩ := hRuniform
          have hsB : s ∈ B := hBR.symm ▸ hsR
          have hqB : q ∈ B := hBR.symm ▸ hqR
          exact hsq ((Finset.mem_filter.mp hsB).2.trans
            (Finset.mem_filter.mp hqB).2.symm)
      · have hBBN : Disjoint B BN := by
          rw [Finset.disjoint_left]
          intro s hsB hsBN
          exact hpair (((hBNmem s).mp hsBN).2.symm.trans
            (Finset.mem_filter.mp hsB).2)
        have hBNsub : BN ⊆ R := by
          intro s hs
          obtain ⟨hsD, hscoeff⟩ := (hBNmem s).mp hs
          apply Finset.mem_sdiff.mpr
          refine ⟨hsD, ?_⟩
          intro hs0
          have hs_zero : s = 0 := Finset.mem_singleton.mp hs0
          apply hrzeroCoeff
          apply (hneg r 0).mp
          simpa only [coeff, hs_zero, neg_zero] using hscoeff.symm
        have hunionSub : B ∪ BN ⊆ R := Finset.union_subset hBsub hBNsub
        have hcardUnion : (B ∪ BN).card = B.card + BN.card :=
          Finset.card_union_of_disjoint hBBN
        have hle := Finset.card_le_card hunionSub
        rw [hcardUnion, hBNcard, hRcard] at hle
        omega
    have hQcard : 16 ≤ Q.card := by
      simpa only [Q, coeff] using
        sixteen_le_unequal_pair_card_of_fiber_bounds coeff D 0 hDcard hzeroD
          hZcard hother
    have hQlower : (16 : ℝ) ≤ ∑ z ∈ Q, moment z.1 z.2 := by
      calc
        (16 : ℝ) ≤ ∑ _z ∈ Q, (1 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hQcard
        _ ≤ ∑ z ∈ Q, moment z.1 z.2 := by
          apply Finset.sum_le_sum
          intro z hz
          exact heach z.1 z.2 (Finset.mem_filter.mp hz).2
    rw [hmu_split] at hbudget
    nlinarith

end Submission.SquarefreeEleven
