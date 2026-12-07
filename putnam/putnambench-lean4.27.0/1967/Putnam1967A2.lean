import Mathlib

open Nat Topology Filter

namespace Putnam1967A2

private def goodMatrix (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, A i j) = 1)}

private abbrev GoodMatrix (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) ℕ // A ∈ goodMatrix n}

private abbrev InvFun (n : ℕ) :=
  {f : Fin n → Fin n // Function.Involutive f}

private lemma fin_sum_eq_one_iff_single {n : ℕ} (f : Fin n → ℕ) :
    (∑ i, f i) = 1 ↔ ∃ j, f = Pi.single j 1 := by
  constructor
  · intro hf
    have hfinsupp :
        (Finsupp.equivFunOnFinite.symm f).sum (fun _ a ↦ a) = 1 := by
      simpa [Finsupp.equivFunOnFinite_symm_sum] using hf
    obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff (Finsupp.equivFunOnFinite.symm f)).mp hfinsupp
    refine ⟨j, ?_⟩
    apply Finsupp.equivFunOnFinite.symm.injective
    simpa [Finsupp.equivFunOnFinite_symm_single] using hj
  · rintro ⟨j, rfl⟩
    simp

private lemma goodMatrix_col_single {n : ℕ} (A : GoodMatrix n) (j : Fin n) :
    ∃ i, (fun r ↦ A.1 r j) = Pi.single i 1 := by
  exact (fin_sum_eq_one_iff_single (fun r ↦ A.1 r j)).mp (A.2.2 j)

private noncomputable def colChoice {n : ℕ} (A : GoodMatrix n) (j : Fin n) : Fin n :=
  Classical.choose (goodMatrix_col_single A j)

private lemma colChoice_spec {n : ℕ} (A : GoodMatrix n) (j : Fin n) :
    (fun r ↦ A.1 r j) = Pi.single (colChoice A j) 1 :=
  Classical.choose_spec (goodMatrix_col_single A j)

private lemma colChoice_entry {n : ℕ} (A : GoodMatrix n) (j : Fin n) :
    A.1 (colChoice A j) j = 1 := by
  have h := congrFun (colChoice_spec A j) (colChoice A j)
  simpa using h

private lemma colChoice_eq_of_entry {n : ℕ} (A : GoodMatrix n) {i j : Fin n}
    (h : A.1 i j = 1) : colChoice A j = i := by
  have hcol := congrFun (colChoice_spec A j) i
  by_contra hne
  have hzero : A.1 i j = 0 := by
    have hne' : i ≠ colChoice A j := fun h ↦ hne h.symm
    simpa [Pi.single, hne'] using hcol
  omega

private noncomputable def goodMatrixToInvFun {n : ℕ} (A : GoodMatrix n) : InvFun n :=
  ⟨colChoice A, by
    intro j
    apply colChoice_eq_of_entry A
    have hentry : A.1 (colChoice A j) j = 1 := colChoice_entry A j
    have hsym : A.1 (colChoice A j) j = A.1 j (colChoice A j) := A.2.1 _ _
    rwa [hsym] at hentry⟩

private def matrixOfInvFun {n : ℕ} (f : InvFun n) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j ↦ if f.1 j = i then 1 else 0

private lemma matrixOfInvFun_mem {n : ℕ} (f : InvFun n) : matrixOfInvFun f ∈ goodMatrix n := by
  constructor
  · intro i j
    by_cases hji : f.1 j = i
    · have hij : f.1 i = j := by
        simpa [hji] using f.2 j
      simp [matrixOfInvFun, hji, hij]
    · have hij : f.1 i ≠ j := by
        intro hij
        apply hji
        calc
          f.1 j = f.1 (f.1 i) := by rw [hij]
          _ = i := f.2 i
      simp [matrixOfInvFun, hji, hij]
  · intro j
    have hsingle : (fun i ↦ matrixOfInvFun f i j) = Pi.single (f.1 j) 1 := by
      ext i
      by_cases h : i = f.1 j
      · subst i
        simp [matrixOfInvFun]
      · have hji : f.1 j ≠ i := fun hji ↦ h hji.symm
        simp [matrixOfInvFun, Pi.single, h, hji]
    rw [hsingle]
    simp

private def invFunToGoodMatrix {n : ℕ} (f : InvFun n) : GoodMatrix n :=
  ⟨matrixOfInvFun f, matrixOfInvFun_mem f⟩

private noncomputable def goodMatrixEquivInvFun (n : ℕ) : GoodMatrix n ≃ InvFun n where
  toFun := goodMatrixToInvFun
  invFun := invFunToGoodMatrix
  left_inv A := by
    ext i j
    have hcol := congrFun (colChoice_spec A j) i
    by_cases h : colChoice A j = i
    · subst i
      simpa [goodMatrixToInvFun, invFunToGoodMatrix, matrixOfInvFun] using hcol.symm
    · have hi : i ≠ colChoice A j := fun hi ↦ h hi.symm
      simpa [goodMatrixToInvFun, invFunToGoodMatrix, matrixOfInvFun, h, Pi.single, hi] using hcol.symm
  right_inv f := by
    ext j
    have hentry : (invFunToGoodMatrix f).1 (f.1 j) j = 1 := by
      simp [invFunToGoodMatrix, matrixOfInvFun]
    exact congrArg Fin.val (colChoice_eq_of_entry (invFunToGoodMatrix f) hentry)

private lemma invFun_apply_apply {n : ℕ} (f : InvFun n) (i : Fin n) :
    f.1 (f.1 i) = i :=
  f.2 i

private noncomputable def restrictFixedLast {n : ℕ} (f : InvFun (n + 2))
    (hlast : f.1 (Fin.last (n + 1)) = Fin.last (n + 1)) : InvFun (n + 1) := by
  classical
  let e := finSuccAboveEquiv (Fin.last (n + 1))
  refine ⟨fun i ↦ e.symm ⟨f.1 (e i).1, ?_⟩, ?_⟩
  · intro hbad
    have hback : (e i).1 = Fin.last (n + 1) := by
      calc
        (e i).1 = f.1 (f.1 (e i).1) := (f.2 (e i).1).symm
        _ = f.1 (Fin.last (n + 1)) := by rw [hbad]
        _ = Fin.last (n + 1) := hlast
    exact (e i).2 hback
  · intro i
    apply e.injective
    ext
    simp [e, invFun_apply_apply]

private noncomputable def pairedPartner {n : ℕ} (f : InvFun (n + 2))
    (hlast : f.1 (Fin.last (n + 1)) ≠ Fin.last (n + 1)) : Fin (n + 1) := by
  let eLast := finSuccAboveEquiv (Fin.last (n + 1))
  exact eLast.symm ⟨f.1 (Fin.last (n + 1)), hlast⟩

private lemma pairedPartner_spec {n : ℕ} (f : InvFun (n + 2))
    (hlast : f.1 (Fin.last (n + 1)) ≠ Fin.last (n + 1)) :
    (finSuccAboveEquiv (Fin.last (n + 1)) (pairedPartner f hlast)).1 =
      f.1 (Fin.last (n + 1)) := by
  let eLast := finSuccAboveEquiv (Fin.last (n + 1))
  change (eLast (eLast.symm ⟨f.1 (Fin.last (n + 1)), hlast⟩)).1 =
    f.1 (Fin.last (n + 1))
  simp

private noncomputable def restrictPairedWith {n : ℕ} (f : InvFun (n + 2))
    (p : Fin (n + 1))
    (hp : (finSuccAboveEquiv (Fin.last (n + 1)) p).1 = f.1 (Fin.last (n + 1))) :
    InvFun n := by
  classical
  let L : Fin (n + 2) := Fin.last (n + 1)
  let eLast := finSuccAboveEquiv L
  let eP := finSuccAboveEquiv p
  have hp' : (eLast p).1 = f.1 L := by
    simpa [L, eLast] using hp
  have hf_p : f.1 (eLast p).1 = L := by
    rw [hp']
    exact f.2 L
  refine ⟨fun q ↦
    let X : Fin (n + 2) := (eLast (eP q).1).1
    have hX_ne_p : X ≠ (eLast p).1 := by
      intro hX
      have hsub : eLast (eP q).1 = eLast p := Subtype.ext hX
      exact (eP q).2 (eLast.injective hsub)
    let Y : Fin (n + 2) := f.1 X
    have hY_ne_L : Y ≠ L := by
      intro hY
      have hY' : f.1 X = L := hY
      have : X = (eLast p).1 := by
        calc
          X = f.1 (f.1 X) := (f.2 X).symm
          _ = f.1 L := by rw [hY']
          _ = (eLast p).1 := hp'.symm
      exact hX_ne_p this
    have hY_ne_p : Y ≠ (eLast p).1 := by
      intro hY
      have hY' : f.1 X = (eLast p).1 := hY
      have : X = L := by
        calc
          X = f.1 (f.1 X) := (f.2 X).symm
          _ = f.1 (eLast p).1 := by rw [hY']
          _ = L := hf_p
      exact (eLast (eP q).1).2 this
    let y : Fin (n + 1) := eLast.symm ⟨Y, hY_ne_L⟩
    have hy_ne_p : y ≠ p := by
      intro hy
      have hy_sub : eLast y = eLast p := congrArg eLast hy
      have : Y = (eLast p).1 := by
        calc
          Y = (eLast y).1 := by
            change (⟨Y, hY_ne_L⟩ : {x : Fin (n + 2) // x ≠ L}).1 = (eLast y).1
            rw [← eLast.apply_symm_apply ⟨Y, hY_ne_L⟩]
          _ = (eLast p).1 := congrArg Subtype.val hy_sub
      exact hY_ne_p this
    eP.symm ⟨y, hy_ne_p⟩, ?_⟩
  intro q
  apply eP.injective
  apply Subtype.ext
  apply eLast.injective
  ext
  simp [L, eLast, eP, invFun_apply_apply]

private noncomputable def restrictPairedLast {n : ℕ} (f : InvFun (n + 2))
    (hlast : f.1 (Fin.last (n + 1)) ≠ Fin.last (n + 1)) : InvFun n :=
  restrictPairedWith f (pairedPartner f hlast) (by
    simpa using pairedPartner_spec f hlast)

private noncomputable def extendFixedLast {n : ℕ} (g : InvFun (n + 1)) : InvFun (n + 2) := by
  classical
  let L : Fin (n + 2) := Fin.last (n + 1)
  let eLast := finSuccAboveEquiv L
  refine ⟨fun x ↦ if hx : x = L then L else (eLast (g.1 (eLast.symm ⟨x, hx⟩))).1, ?_⟩
  intro x
  by_cases hx : x = L
  · simp [hx, L]
  · have hstep : (eLast (g.1 (eLast.symm ⟨x, hx⟩))).1 ≠ L :=
      (eLast (g.1 (eLast.symm ⟨x, hx⟩))).2
    simp [hx, hstep, L, eLast, invFun_apply_apply]

private noncomputable def extendPairedLast {n : ℕ} (p : Fin (n + 1))
    (g : InvFun n) : InvFun (n + 2) := by
  classical
  let L : Fin (n + 2) := Fin.last (n + 1)
  let eLast := finSuccAboveEquiv L
  let P : Fin (n + 2) := (eLast p).1
  let eP := finSuccAboveEquiv p
  refine ⟨fun x ↦
    if hxL : x = L then P
    else if hxP : x = P then L
    else
      let a : Fin (n + 1) := eLast.symm ⟨x, hxL⟩
      have ha : a ≠ p := by
        intro ha
        apply hxP
        calc
          x = (eLast a).1 := by
            change (⟨x, hxL⟩ : {x : Fin (n + 2) // x ≠ L}).1 = (eLast a).1
            rw [← eLast.apply_symm_apply ⟨x, hxL⟩]
          _ = P := by rw [ha]
      (eLast (eP (g.1 (eP.symm ⟨a, ha⟩))).1).1, ?_⟩
  intro x
  by_cases hxL : x = L
  · simp [hxL, L, P, eLast]
  · by_cases hxP : x = P
    · simp [hxP, L, P, eLast]
    · let a : Fin (n + 1) := eLast.symm ⟨x, hxL⟩
      have ha : a ≠ p := by
        intro ha
        apply hxP
        calc
          x = (eLast a).1 := by
            change (⟨x, hxL⟩ : {x : Fin (n + 2) // x ≠ L}).1 = (eLast a).1
            rw [← eLast.apply_symm_apply ⟨x, hxL⟩]
          _ = P := by rw [ha]
      let q : Fin n := eP.symm ⟨a, ha⟩
      have hY_ne_L : (eLast (eP (g.1 q)).1).1 ≠ L :=
        (eLast (eP (g.1 q)).1).2
      have hY_ne_P : (eLast (eP (g.1 q)).1).1 ≠ P := by
        intro hY
        have hsub : eLast (eP (g.1 q)).1 = eLast p := Subtype.ext hY
        exact (eP (g.1 q)).2 (eLast.injective hsub)
      simp [hxL, hxP, hY_ne_L, hY_ne_P, L, P, eLast, eP, a, q, invFun_apply_apply]

private lemma restrictPairedWith_extendPairedLast {n : ℕ} (p₀ p : Fin (n + 1))
    (g : InvFun n)
    (hp₀ : (finSuccAboveEquiv (Fin.last (n + 1)) p₀).1 =
      (extendPairedLast p g).1 (Fin.last (n + 1)))
    (hp₀p : p₀ = p) :
    restrictPairedWith (extendPairedLast p g) p₀ hp₀ = g := by
  subst p₀
  ext x
  let L : Fin (n + 2) := Fin.last (n + 1)
  let eLast := finSuccAboveEquiv L
  let eP := finSuccAboveEquiv p
  have hL : (eLast (eP x).1).1 ≠ L := (eLast (eP x).1).2
  have hP : (eLast (eP x).1).1 ≠ (eLast p).1 := by
    intro h
    have hsub : eLast (eP x).1 = eLast p := Subtype.ext h
    exact (eP x).2 (eLast.injective hsub)
  simp [restrictPairedWith, extendPairedLast, L, eLast, eP, hL, hP]

private noncomputable def splitInvFun {n : ℕ} (f : InvFun (n + 2)) :
    InvFun (n + 1) ⊕ (Fin (n + 1) × InvFun n) := by
  by_cases hlast : f.1 (Fin.last (n + 1)) = Fin.last (n + 1)
  · exact Sum.inl (restrictFixedLast f hlast)
  · exact Sum.inr (pairedPartner f hlast, restrictPairedLast f hlast)

private noncomputable def unsplitInvFun {n : ℕ} :
    InvFun (n + 1) ⊕ (Fin (n + 1) × InvFun n) → InvFun (n + 2)
  | Sum.inl g => extendFixedLast g
  | Sum.inr pg => extendPairedLast pg.1 pg.2

private noncomputable def invFunSuccSuccEquiv (n : ℕ) :
    InvFun (n + 2) ≃ InvFun (n + 1) ⊕ (Fin (n + 1) × InvFun n) where
  toFun := splitInvFun
  invFun := unsplitInvFun
  left_inv f := by
    dsimp [splitInvFun, unsplitInvFun]
    by_cases hlast : f.1 (Fin.last (n + 1)) = Fin.last (n + 1)
    · ext x
      by_cases hx : x = Fin.last (n + 1)
      · simp [restrictFixedLast, extendFixedLast, hlast, hx]
      · simp [restrictFixedLast, extendFixedLast, hlast, hx]
    · ext x
      by_cases hxL : x = Fin.last (n + 1)
      · simp [extendPairedLast, pairedPartner_spec, hlast, hxL]
      · let L : Fin (n + 2) := Fin.last (n + 1)
        let eLast := finSuccAboveEquiv L
        let p : Fin (n + 1) := pairedPartner f hlast
        let P : Fin (n + 2) := (eLast p).1
        have hp : P = f.1 L := by
          simpa [L, eLast, p, P] using pairedPartner_spec f hlast
        by_cases hxP : x = P
        · have hfx : f.1 x = L := by
            rw [hxP, hp]
            exact f.2 L
          have hP_ne_L : P ≠ L := (eLast p).2
          have hfxP : f.1 P = L := by
            rw [← hxP]
            exact hfx
          have hExt : (extendPairedLast p (restrictPairedLast f hlast)).1 x = f.1 x := by
            rw [hxP, hfxP]
            simp [extendPairedLast, L, eLast, p, P, hP_ne_L]
          simpa [splitInvFun, unsplitInvFun, hlast] using congrArg Fin.val hExt
        · simp [restrictPairedLast, restrictPairedWith, extendPairedLast, hlast, hxL, hxP,
            L, eLast, p, P]
  right_inv s := by
    cases s with
    | inl g =>
        dsimp [splitInvFun, unsplitInvFun]
        have hlast : (extendFixedLast g).1 (Fin.last (n + 1)) = Fin.last (n + 1) := by
          simp [extendFixedLast]
        simp [hlast]
        ext x
        let L : Fin (n + 2) := Fin.last (n + 1)
        let eLast := finSuccAboveEquiv L
        have hx : (eLast x).1 ≠ L := (eLast x).2
        simp [restrictFixedLast, extendFixedLast, L, eLast, hx]
    | inr pg =>
        rcases pg with ⟨p, g⟩
        let F : InvFun (n + 2) := extendPairedLast p g
        have hlast : F.1 (Fin.last (n + 1)) ≠ Fin.last (n + 1) := by
          have hP : (finSuccAboveEquiv (Fin.last (n + 1)) p).1 ≠ Fin.last (n + 1) :=
            (finSuccAboveEquiv (Fin.last (n + 1)) p).2
          simpa [F, extendPairedLast] using hP
        have hpartner_any :
            ∀ h, pairedPartner F h = p := by
          intro h
          apply (finSuccAboveEquiv (Fin.last (n + 1))).injective
          ext
          simp [F, pairedPartner, extendPairedLast]
        have hpartner : pairedPartner F hlast = p := hpartner_any hlast
        have hrestrict : restrictPairedLast F hlast = g := by
          simpa [restrictPairedLast, F] using
            restrictPairedWith_extendPairedLast (pairedPartner F hlast) p g
              (by simpa using pairedPartner_spec F hlast) hpartner
        change splitInvFun F = Sum.inr (p, g)
        dsimp [splitInvFun]
        simp [hlast]
        constructor
        · exact hpartner
        · exact hrestrict

private noncomputable def invCount (n : ℕ) : ℕ :=
  Nat.card (InvFun n)

private lemma invCount_zero : invCount 0 = 1 := by
  let f : InvFun 0 := ⟨fun x ↦ x.elim0, by intro x; exact x.elim0⟩
  haveI : Nonempty (InvFun 0) := ⟨f⟩
  haveI : Subsingleton (InvFun 0) := by
    dsimp [InvFun]
    infer_instance
  exact Nat.card_unique

private lemma goodMatrix_ncard_eq_invCount (n : ℕ) :
    (goodMatrix n).ncard = invCount n := by
  calc
    (goodMatrix n).ncard = (Set.univ : Set (GoodMatrix n)).ncard :=
      (Set.ncard_coe (goodMatrix n)).symm
    _ = (Set.univ : Set (InvFun n)).ncard :=
      Set.ncard_congr' <|
        ((Equiv.Set.univ (GoodMatrix n)).trans (goodMatrixEquivInvFun n)).trans
          (Equiv.Set.univ (InvFun n)).symm
    _ = invCount n := by simp [invCount, Set.ncard_univ]

private lemma invCount_succ_succ (n : ℕ) :
    invCount (n + 2) = invCount (n + 1) + (n + 1) * invCount n := by
  simpa [invCount, Nat.card_sum, Nat.card_prod, Nat.card_fin] using
    Nat.card_congr (invFunSuccSuccEquiv n)

private abbrev InvPerm (n : ℕ) :=
  {g : Equiv.Perm (Fin n) // g ^ 2 = 1}

private noncomputable def invFunEquivInvPerm (n : ℕ) : InvFun n ≃ InvPerm n where
  toFun f := ⟨Function.Involutive.toPerm f.1 f.2, by
    ext x
    simp [pow_two, f.2 x]⟩
  invFun g := ⟨g.1, by
    intro x
    have h := congrArg (fun e : Equiv.Perm (Fin n) ↦ e x) g.2
    simpa [pow_two] using h⟩
  left_inv f := by
    ext x
    rfl
  right_inv g := by
    ext x
    rfl

private lemma cycleType_two_denominator (n k : ℕ) :
    (Fintype.card (Fin n) - (Multiset.replicate k 2).sum)! *
        (Multiset.replicate k 2).prod *
        ∏ a ∈ (Multiset.replicate k 2).toFinset,
          (Multiset.count a (Multiset.replicate k 2))! =
      (n - 2 * k)! * 2 ^ k * k.factorial := by
  by_cases hk0 : k = 0
  · subst k
    simp
  · have hto : (Multiset.replicate k 2).toFinset = {2} := by
      rw [Multiset.toFinset_replicate]
      simp [hk0]
    rw [hto]
    simp [Multiset.sum_replicate, mul_comm]

private lemma cycleType_two_count_mul_factorial (n k : ℕ)
    (hk : k ∈ Finset.range (n / 2 + 1)) :
    ({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
        Finset (Equiv.Perm (Fin n))).card *
      ((n - 2 * k)! * 2 ^ k * k.factorial) = n.factorial := by
  classical
  have hle : 2 * k ≤ n := by
    simp at hk
    omega
  have hcond : (Multiset.replicate k 2).sum ≤ Fintype.card (Fin n) ∧
      ∀ a ∈ Multiset.replicate k 2, 2 ≤ a := by
    constructor
    · simpa [Multiset.sum_replicate, mul_comm] using hle
    · intro a ha
      simp [Multiset.eq_of_mem_replicate ha]
  have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin n) (Multiset.replicate k 2)
  rw [if_pos hcond] at h
  rw [cycleType_two_denominator n k] at h
  simpa using h

private lemma invPerm_filter_cycleType (n k : ℕ) :
    ({g | g ^ 2 = 1} : Finset (Equiv.Perm (Fin n))).filter
        (fun g ↦ g.cycleType.card = k) =
      ({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
        Finset (Equiv.Perm (Fin n))) := by
  classical
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hpow, hcard⟩
    have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hpow
    rw [hct, hcard]
  · intro hct
    constructor
    · rw [Equiv.Perm.pow_prime_eq_one_iff (p := 2)]
      intro c hc
      rw [hct] at hc
      exact Multiset.eq_of_mem_replicate hc
    · rw [hct]
      simp

private lemma invCount_eq_sum_cycleTypes (n : ℕ) :
    invCount n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
          Finset (Equiv.Perm (Fin n))).card := by
  classical
  have hcard : invCount n = Nat.card (InvPerm n) :=
    Nat.card_congr (invFunEquivInvPerm n)
  have hmap :
      (({g | g ^ 2 = 1} : Finset (Equiv.Perm (Fin n))) :
        Set (Equiv.Perm (Fin n))).MapsTo
        (fun g ↦ g.cycleType.card) (Finset.range (n / 2 + 1)) := by
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hg
    have hle := g.sum_cycleType_le
    rw [hct] at hle
    simp [Multiset.sum_replicate] at hle
    simp
    omega
  rw [hcard]
  calc
    Nat.card (InvPerm n) = ({g | g ^ 2 = 1} : Finset (Equiv.Perm (Fin n))).card := by
      rw [Nat.card_eq_fintype_card, Fintype.subtype_card]
    _ = ∑ k ∈ Finset.range (n / 2 + 1),
          ((({g | g ^ 2 = 1} : Finset (Equiv.Perm (Fin n))).filter
              (fun g ↦ g.cycleType.card = k))).card := by
      exact Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ k ∈ Finset.range (n / 2 + 1),
          ({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
            Finset (Equiv.Perm (Fin n))).card := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [invPerm_filter_cycleType n k]

private noncomputable def explicitTerm (x : ℝ) (n k : ℕ) : ℝ :=
  x ^ n / ((n - 2 * k).factorial * (2 : ℝ) ^ k * k.factorial)

private lemma cycleType_two_real_term (x : ℝ) (n k : ℕ)
    (hk : k ∈ Finset.range (n / 2 + 1)) :
    (({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
        Finset (Equiv.Perm (Fin n))).card : ℝ) * (x ^ n / n.factorial) =
      explicitTerm x n k := by
  have h := cycleType_two_count_mul_factorial n k hk
  have hcast_nat :
      (({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
        Finset (Equiv.Perm (Fin n))).card : ℝ) *
          (((n - 2 * k)! * 2 ^ k * k.factorial : ℕ) : ℝ) =
        (n.factorial : ℝ) := by
    exact_mod_cast h
  have hcast :
      (({g | Equiv.Perm.cycleType g = Multiset.replicate k 2} :
        Finset (Equiv.Perm (Fin n))).card : ℝ) *
          ((n - 2 * k).factorial * (2 : ℝ) ^ k * k.factorial) =
        (n.factorial : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast_nat
  have hdnz : ((n - 2 * k).factorial * (2 : ℝ) ^ k * k.factorial) ≠ 0 := by
    positivity
  have hfnz : (n.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [explicitTerm]
  field_simp [hfnz, hdnz]
  rw [← hcast]
  ring

private lemma invCount_mul_expTerm_eq_sum (x : ℝ) (n : ℕ) :
    (invCount n : ℝ) * (x ^ n / n.factorial) =
      ∑ k ∈ Finset.range (n / 2 + 1), explicitTerm x n k := by
  rw [invCount_eq_sum_cycleTypes n]
  rw [Nat.cast_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  exact cycleType_two_real_term x n k hk

private noncomputable def weightedPairEquiv :
    (ℕ × ℕ) ≃ Sigma (fun n : ℕ ↦ {k // k ∈ Finset.range (n / 2 + 1)}) where
  toFun p := ⟨p.1 + 2 * p.2, ⟨p.2, by
    simp
    omega⟩⟩
  invFun q := (q.1 - 2 * q.2.1, q.2.1)
  left_inv p := by
    ext <;> simp
  right_inv q := by
    rcases q with ⟨n, k, hk⟩
    simp at hk
    have hle : 2 * k ≤ n := by omega
    apply Sigma.subtype_ext
    · exact Nat.sub_add_cancel hle
    · rfl

private lemma product_term_eq (x : ℝ) (n k : ℕ) (hle : 2 * k ≤ n) :
    x ^ (n - 2 * k) / (n - 2 * k).factorial * ((x ^ 2 / 2) ^ k / k.factorial) =
      explicitTerm x n k := by
  have hpow : x ^ (n - 2 * k) * (x ^ 2) ^ k = x ^ n := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [explicitTerm, div_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
  exact hpow

private lemma exp_product_explicit (x : ℝ) :
    Real.exp x * Real.exp (x ^ 2 / 2) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), explicitTerm x n k := by
  let f : ℕ → ℝ := fun i ↦ x ^ i / i.factorial
  let g : ℕ → ℝ := fun k ↦ (x ^ 2 / 2) ^ k / k.factorial
  let F : Sigma (fun n : ℕ ↦ {k // k ∈ Finset.range (n / 2 + 1)}) → ℝ :=
    fun q ↦ f (weightedPairEquiv.symm q).1 * g (weightedPairEquiv.symm q).2
  have hf_has : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hg_has : HasSum g (Real.exp (x ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
  have hf_norm : Summable fun i : ℕ ↦ ‖f i‖ := by
    change Summable fun i : ℕ ↦ ‖x ^ i / (i.factorial : ℝ)‖
    exact NormedSpace.norm_expSeries_div_summable x
  have hg_norm : Summable fun k : ℕ ↦ ‖g k‖ := by
    change Summable fun k : ℕ ↦ ‖(x ^ 2 / 2 : ℝ) ^ k / (k.factorial : ℝ)‖
    exact NormedSpace.norm_expSeries_div_summable (x ^ 2 / 2 : ℝ)
  have hprod : Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 :=
    summable_mul_of_summable_norm hf_norm hg_norm
  have hFcomp : Summable (F ∘ weightedPairEquiv) := by
    have hFeq : (F ∘ weightedPairEquiv) = fun p : ℕ × ℕ ↦ f p.1 * g p.2 := by
      funext p
      simp [F, Function.comp]
    rw [hFeq]
    exact hprod
  have hF : Summable F := (weightedPairEquiv.summable_iff).mp hFcomp
  calc
    Real.exp x * Real.exp (x ^ 2 / 2) = ∑' p : ℕ × ℕ, f p.1 * g p.2 :=
      (hf_has.mul hg_has hprod).tsum_eq.symm
    _ = ∑' q : Sigma (fun n : ℕ ↦ {k // k ∈ Finset.range (n / 2 + 1)}), F q := by
      rw [← weightedPairEquiv.tsum_eq F]
      apply tsum_congr
      intro p
      simp [F]
    _ = ∑' n : ℕ, ∑' k : {k // k ∈ Finset.range (n / 2 + 1)}, F ⟨n, k⟩ :=
      hF.tsum_sigma
    _ = ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), explicitTerm x n k := by
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      trans ∑ k : {k // k ∈ Finset.range (n / 2 + 1)}, explicitTerm x n k.1
      · apply Finset.sum_congr rfl
        intro k hk_univ
        rcases k with ⟨k, hk⟩
        have hle : 2 * k ≤ n := by
          simp at hk
          omega
        change f (n - 2 * k) * g k = explicitTerm x n k
        exact product_term_eq x n k hle
      · exact Finset.sum_finset_coe (fun k ↦ explicitTerm x n k) (Finset.range (n / 2 + 1))

end Putnam1967A2

/--
Define $S_0$ to be $1$. For $n \geq 1$, let $S_n$ be the number of $n \times n$ matrices whose elements are nonnegative integers with the property that $a_{ij}=a_{ji}$, ($i,j=1,2,\dots,n$) and where $\sum_{i=1}^n a_{ij}=1$, ($j=1,2,\dots,n$). Prove
\begin{enumerate}
\item[(a)] $S_{n+1}=S_n+nS_{n-1}$
\item[(b)] $\sum_{n=0}^\infty S_n\frac{x^n}{n!} = \exp(x+x^2/2)$, where $\exp(x)=e^x$.
\end{enumerate}
-/
theorem putnam_1967_a2
    (S : ℕ → ℤ)
    (hS0 : S 0 = 1)
    (hSn : ∀ n ≥ 1, S n = {A : Matrix (Fin n) (Fin n) ℕ | (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, A i j) = 1)}.ncard) :
    (∀ n ≥ 1, S (n + 1) = S n + n * S (n - 1)) ∧
    (∀ x : ℝ, (∑' n : ℕ, S n * (x ^ n / (n)!)) = Real.exp (x + x ^ 2 / 2)) := by
  have hS_inv : ∀ m : ℕ, S m = (Putnam1967A2.invCount m : ℤ) := by
    intro m
    cases m with
    | zero =>
        rw [hS0]
        exact_mod_cast Putnam1967A2.invCount_zero.symm
    | succ m =>
        rw [hSn (m + 1) (Nat.succ_pos m)]
        exact_mod_cast Putnam1967A2.goodMatrix_ncard_eq_invCount (m + 1)
  constructor
  · intro n hn
    rw [hS_inv (n + 1), hS_inv n, hS_inv (n - 1)]
    have hrec : Putnam1967A2.invCount (n + 1) =
        Putnam1967A2.invCount n + n * Putnam1967A2.invCount (n - 1) := by
      have h := Putnam1967A2.invCount_succ_succ (n - 1)
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      have hn2 : n - 1 + 2 = n + 1 := by omega
      simpa [hn1, hn2] using h
    exact_mod_cast hrec
  · intro x
    calc
      (∑' n : ℕ, S n * (x ^ n / (n)!)) =
          ∑' n : ℕ, (Putnam1967A2.invCount n : ℝ) * (x ^ n / n.factorial) := by
        apply tsum_congr
        intro n
        rw [hS_inv n]
        norm_num
      _ = ∑' n : ℕ,
          ∑ k ∈ Finset.range (n / 2 + 1), Putnam1967A2.explicitTerm x n k := by
        apply tsum_congr
        intro n
        exact Putnam1967A2.invCount_mul_expTerm_eq_sum x n
      _ = Real.exp (x + x ^ 2 / 2) := by
        rw [Real.exp_add]
        exact (Putnam1967A2.exp_product_explicit x).symm
