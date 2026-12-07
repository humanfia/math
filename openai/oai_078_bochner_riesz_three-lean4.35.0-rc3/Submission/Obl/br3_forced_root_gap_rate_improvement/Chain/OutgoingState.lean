import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Outgoing
import Submission.Lib.BR3PacketPreparation.FiberSubdivision

/-!
# The outgoing chain state (paper (11.repayment-outgoing-credit))

The earlier retained law of a cut is a mixture over the selected classes `J` of uniform
laws on retained atom sets: every site row of the earlier test has mass
`∑_J a_J 1{O ∈ cls_J}`.  On each class the prepared subdivision gives the counting bound
`#{O ∈ cls_J : P O = p, W O = w} ≤ ε^(k-η) #{O ∈ cls_J : P O = p}` (paper
(11.prepared-velocity-probability)); `class_credit_of_regular_fibers` derives it from the
fiber-size regularity (11.velocity-fiber-regularity).  Averaging over `J` gives the
pointwise credit of the mixture (`fiberMass_mixture_le`), and
`hasGeometricCredit_of_rows` assembles the next state's `HasGeometricCredit` on the trivial
extension of the earlier test's own table, with key `P` of the site (the cut's buffered
label, `outgoing_key_eq`), its predicted unit normal, aligned apertures, and the actual
normal bin of the site velocity.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- Row sums of a mixture of uniform class laws. -/
theorem sum_ite_mixture {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (prob : Ω → ℝ) (a : ι → ℝ) (cls : ι → Finset Ω)
    (hrow : ∀ O, prob O = ∑ J, a J * (if O ∈ cls J then 1 else 0))
    (Q : Ω → Prop) [DecidablePred Q] :
    (∑ O, if Q O then prob O else 0) = ∑ J, a J * (((cls J).filter Q).card : ℝ) := by
  calc (∑ O, if Q O then prob O else 0)
      = ∑ O, ∑ J, a J * (if O ∈ cls J ∧ Q O then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro O _
        by_cases hQ : Q O
        · rw [if_pos hQ, hrow O]
          apply Finset.sum_congr rfl
          intro J _
          by_cases hc : O ∈ cls J
          · rw [if_pos hc, if_pos ⟨hc, hQ⟩]
          · rw [if_neg hc, if_neg (fun h => hc h.1)]
        · rw [if_neg hQ]
          symm
          apply Finset.sum_eq_zero
          intro J _
          rw [if_neg (fun h => hQ h.2), mul_zero]
    _ = ∑ J, ∑ O, a J * (if O ∈ cls J ∧ Q O then 1 else 0) := Finset.sum_comm
    _ = ∑ J, a J * (((cls J).filter Q).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro J _
        rw [← Finset.mul_sum, Finset.sum_boole]
        congr 3
        ext O
        simp

/-- **Credit of a mixture of uniform class laws.** -/
theorem fiberMass_mixture_le {Ω ι S : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    [DecidableEq S] (prob : Ω → ℝ) (a : ι → ℝ) (ha : ∀ J, 0 ≤ a J) (cls : ι → Finset Ω)
    (hrow : ∀ O, prob O = ∑ J, a J * (if O ∈ cls J then 1 else 0))
    (P : Ω → S) (Wb : Ω → ℤ) {c : ℝ}
    (hclass : ∀ J p w, (((cls J).filter fun O => P O = p ∧ Wb O = w).card : ℝ) ≤
      c * ((cls J).filter fun O => P O = p).card) (p : S) (w : ℤ) :
    fiberMass prob (fun O => (Wb O, P O)) (w, p) ≤ c * fiberMass prob P p := by
  have e1 : fiberMass prob (fun O => (Wb O, P O)) (w, p) =
      ∑ J, a J * (((cls J).filter fun O => P O = p ∧ Wb O = w).card : ℝ) := by
    rw [← sum_ite_mixture prob a cls hrow]
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro O _
    by_cases h : P O = p ∧ Wb O = w
    · rw [if_pos h, if_pos (show (Wb O, P O) = (w, p) by rw [h.1, h.2])]
    · rw [if_neg h, if_neg (show ¬ (Wb O, P O) = (w, p) by
        intro h'
        simp only [Prod.mk.injEq] at h'
        exact h ⟨h'.2, h'.1⟩)]
  have e2 : fiberMass prob P p = ∑ J, a J * (((cls J).filter fun O => P O = p).card : ℝ) := by
    rw [← sum_ite_mixture prob a cls hrow]
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro O _
    by_cases h : P O = p
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  rw [e1, e2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J _
  calc a J * (((cls J).filter fun O => P O = p ∧ Wb O = w).card : ℝ)
      ≤ a J * (c * ((cls J).filter fun O => P O = p).card) :=
        mul_le_mul_of_nonneg_left (hclass J p w) (ha J)
    _ = c * (a J * ((cls J).filter fun O => P O = p).card) := by ring

/-- **The class bound from fiber-size regularity** (paper (11.velocity-fiber-regularity)
⇒ (11.prepared-velocity-probability)): if every nonempty `(P, W)` fiber of a class has size
in `[s, s ε^(-ξ)]` and every represented `P` carries at least `ε^(-k+ξ)` values of `W`, then
`#(p, w) ≤ ε^(k - 2ξ) #(p)`. -/
theorem class_credit_of_regular_fibers {Ω S : Type*} [DecidableEq Ω] [DecidableEq S]
    (cls : Finset Ω) (P : Ω → S) (Wb : Ω → ℤ) {s k ξ ε : ℝ} (hε : 0 < ε)
    (hsize : ∀ O ∈ cls,
      s ≤ ((cls.filter fun O' => P O' = P O ∧ Wb O' = Wb O).card : ℝ) ∧
      ((cls.filter fun O' => P O' = P O ∧ Wb O' = Wb O).card : ℝ) ≤ s * ε ^ (-ξ))
    (hcount : ∀ O ∈ cls,
      ε ^ (-k + ξ) ≤ (((cls.filter fun O' => P O' = P O).image Wb).card : ℝ))
    (p : S) (w : ℤ) :
    (((cls.filter fun O => P O = p ∧ Wb O = w).card : ℝ)) ≤
      ε ^ (k - 2 * ξ) * ((cls.filter fun O => P O = p).card : ℝ) := by
  classical
  rcases (cls.filter fun O => P O = p ∧ Wb O = w).eq_empty_or_nonempty with hemp | ⟨O₀, hO₀⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hO₀cls, hP₀, hW₀⟩ : O₀ ∈ cls ∧ P O₀ = p ∧ Wb O₀ = w := by
    have := Finset.mem_filter.mp hO₀; exact ⟨this.1, this.2.1, this.2.2⟩
  have hs := hsize O₀ hO₀cls
  rw [hP₀, hW₀] at hs
  have hs0 : 0 ≤ s := by
    by_contra hneg
    push Not at hneg
    have h1 : s * ε ^ (-ξ) < 0 := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hε _)
    have h2 : (0 : ℝ) ≤ ((cls.filter fun O' => P O' = p ∧ Wb O' = w).card : ℝ) :=
      Nat.cast_nonneg _
    linarith [hs.2]
  -- the fiber of `p` is the union of its `(p, w')` fibers, each of size at least `s`
  set Fp := cls.filter fun O => P O = p with hFp
  set img := Fp.image Wb with himg
  have hsplit : (Fp.card : ℝ) = ∑ b ∈ img, ((Fp.filter fun O => Wb O = b).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Wb) (t := img)
      (fun O hO => Finset.mem_image_of_mem Wb hO)]
    push_cast
    rfl
  have hlow : ∀ b ∈ img, s ≤ ((Fp.filter fun O => Wb O = b).card : ℝ) := by
    intro b hb
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hb
    have hOc : O ∈ cls := (Finset.mem_filter.mp hO).1
    have hOp : P O = p := (Finset.mem_filter.mp hO).2
    have h1 := (hsize O hOc).1
    have heq : (cls.filter fun O' => P O' = P O ∧ Wb O' = Wb O) =
        Fp.filter fun O' => Wb O' = Wb O := by
      ext O'
      simp only [hFp, Finset.mem_filter, hOp]
      tauto
    rw [heq] at h1
    exact h1
  have hFp_ge : (img.card : ℝ) * s ≤ Fp.card := by
    rw [hsplit]
    calc (img.card : ℝ) * s = ∑ _b ∈ img, s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have himg_ge : ε ^ (-k + ξ) ≤ (img.card : ℝ) := by
    have := hcount O₀ hO₀cls
    rw [hP₀] at this
    exact this
  have hpow : ε ^ (k - 2 * ξ) * ε ^ (-k + ξ) = ε ^ (-ξ) := by
    rw [← Real.rpow_add hε]; congr 1; ring
  calc (((cls.filter fun O => P O = p ∧ Wb O = w).card : ℝ))
      ≤ s * ε ^ (-ξ) := hs.2
    _ = ε ^ (k - 2 * ξ) * (ε ^ (-k + ξ) * s) := by rw [← mul_assoc, hpow, mul_comm]
    _ ≤ ε ^ (k - 2 * ξ) * ((img.card : ℝ) * s) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hε _).le
        exact mul_le_mul_of_nonneg_right himg_ge hs0
    _ ≤ ε ^ (k - 2 * ξ) * (Fp.card : ℝ) :=
        mul_le_mul_of_nonneg_left hFp_ge (Real.rpow_pos_of_pos hε _).le

/-- Fiber masses of site functions on a table are fiber masses of its row sums. -/
theorem fiberMass_table_fst {m k : ℕ} {S : Type*} (π : Fin m → Fin k → ℝ) (f : Fin m → S)
    (a : S) :
    fiberMass (fun ω : Fin m × Fin k => π ω.1 ω.2) (fun ω => f ω.1) a =
      fiberMass (fun O => ∑ l, π O l) f a := by
  classical
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro O _
  by_cases h : f O = a
  · simp only [if_pos h]
  · simp only [if_neg h, Finset.sum_const_zero]

/-- **The outgoing state.** An earlier test whose site rows are a mixture of uniform class
laws, with site keys `P` on the buffered grid of its own time at depth `u - h`, predicted
unit normals, aligned apertures, bounded tags, and the class counting bound for the actual
normal bins of the site velocities at mesh `ε^u`, carries geometric credit `k` with error
`η` (on the trivial extension of its own table). -/
theorem hasGeometricCredit_of_rows {T' : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT' : T'.Valid B γ) {k η h C : ℝ} (j : Fin 16) {Key : Type} [DecidableEq Key]
    (P : Fin T'.system.m → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ)
    (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ O, 0 < ∑ l, T'.law O l →
      keyGeo (P O) = PacketSystem.bufferedKey T'.system C T'.system.t
        ((T'.system.HP - T'.system.t) / 2 - h) j (T'.system.c O) (T'.system.W O)
        (T'.system.Y O))
    (hangle : ∀ O l, 0 < T'.law O l →
      |(apertureFrame (T'.aperture l) / frame (P O)).im| ≤ C * T'.system.ε ^ h)
    (htag : ∀ O₀, (((Finset.univ.filter fun O => 0 < ∑ l, T'.law O l ∧
      keyGeo (P O) = keyGeo (P O₀)).image P).card : ℝ) ≤ C * T'.system.ε ^ (-η))
    {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ J, 0 ≤ a J)
    (cls : ι → Finset (Fin T'.system.m))
    (hrow : ∀ O, (∑ l, T'.law O l) = ∑ J, a J * (if O ∈ cls J then 1 else 0))
    (hclass : ∀ J p w, ((((cls J).filter fun O => P O = p ∧
        normalBin (frame (P O)) (T'.system.ε ^ ((T'.system.HP - T'.system.t) / 2))
          (T'.system.W O) = w).card : ℝ)) ≤
      T'.system.ε ^ (k - η) * ((cls J).filter fun O => P O = p).card) :
    HasGeometricCredit T' k η h C := by
  classical
  have hrowpos : ∀ O l, 0 < T'.law O l → 0 < ∑ l', T'.law O l' := by
    intro O l hl
    exact lt_of_lt_of_le hl (Finset.single_le_sum (fun l' _ => hT'.2.2.1 O l')
      (Finset.mem_univ l))
  refine ⟨Fin T'.system.m × Fin T'.labels, inferInstance, ofEndpointLaw hT'.2.2, j, Key,
    inferInstance, fun ω => P ω.1, keyGeo, frame, ofEndpointLaw_physicalTable hT'.2.2,
    hframe, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    exact hgeo ω.1 (hrowpos ω.1 ω.2 hω)
  · intro ω hω
    exact hangle ω.1 ω.2 hω
  · intro ω₀
    refine le_trans ?_ (htag ω₀.1)
    have hsub : ((Finset.univ.filter fun ω : Fin T'.system.m × Fin T'.labels =>
        0 < (ofEndpointLaw hT'.2.2).probability ω ∧
          keyGeo (P ω.1) = keyGeo (P ω₀.1)).image fun ω => P ω.1) ⊆
        ((Finset.univ.filter fun O => 0 < ∑ l, T'.law O l ∧
          keyGeo (P O) = keyGeo (P ω₀.1)).image P) := by
      intro κ hκ
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hκ
      obtain ⟨-, hpos, hg⟩ := Finset.mem_filter.mp hω
      exact Finset.mem_image.mpr ⟨ω.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hrowpos ω.1 ω.2 hpos, hg⟩, rfl⟩
    exact_mod_cast Finset.card_le_card hsub
  · intro ω _
    set w := T'.system.ε ^ ((T'.system.HP - T'.system.t) / 2)
    have e1 := fiberMass_table_fst T'.law
      (fun O => (normalBin (frame (P O)) w (T'.system.W O), P O))
      (normalBin (frame (P ω.1)) w (T'.system.W ω.1), P ω.1)
    have e2 := fiberMass_table_fst T'.law P (P ω.1)
    change fiberMass (fun ω : Fin T'.system.m × Fin T'.labels => T'.law ω.1 ω.2)
        (fun v => (normalBin (frame (P v.1)) w (T'.system.W v.1), P v.1))
        (normalBin (frame (P ω.1)) w (T'.system.W ω.1), P ω.1) ≤
      T'.system.ε ^ (k - η) *
        fiberMass (fun ω : Fin T'.system.m × Fin T'.labels => T'.law ω.1 ω.2)
          (fun v => P v.1) (P ω.1)
    rw [e1, e2]
    exact fiberMass_mixture_le (fun O => ∑ l, T'.law O l) a ha cls hrow P
      (fun O => normalBin (frame (P O)) w (T'.system.W O)) hclass (P ω.1) _

/-- **The class bound on a numerical subclass.** On the accepted two-tag subdivision
`FiberSubdivision.subclass base F P W a b` the class counting bound holds with credit
`(b - 1) step`, `step = log base / ℓ` (one numerical-bin step lost). -/
theorem class_credit_of_subclass {Ω S : Type*} [DecidableEq S]
    {base : ℕ} (hbase : 1 < base) (F : Finset Ω) (P : Ω → S) (Wb : Ω → ℤ) (a b : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (p : S) (w : ℤ) :
    ((((Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass base F P Wb a b).filter
        fun O => P O = p ∧ Wb O = w).card : ℝ)) ≤
      ε ^ (((b : ℝ) - 1) * (Real.log base / Real.log (1 / ε))) *
        (((Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass base F P Wb a b).filter
          fun O => P O = p).card : ℝ) := by
  classical
  set cls := Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass base F P Wb a b
  rcases (cls.filter fun O => P O = p).eq_empty_or_nonempty with hemp | ⟨t, ht⟩
  · have h0 : (cls.filter fun O => P O = p ∧ Wb O = w) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro O hO
      have : O ∈ cls.filter fun O => P O = p :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hO).1, (Finset.mem_filter.mp hO).2.1⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    rw [h0, hemp]
    simp
  obtain ⟨htcls, htp⟩ := Finset.mem_filter.mp ht
  have h := Submission.Lib.BR3PacketPreparation.FiberSubdivision.uniform_conditional_probability_le_rpow
    hbase F P Wb htcls w hε hε1
  rw [htp] at h
  have hpos : (0 : ℝ) < ((cls.filter fun O => P O = p).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
  rw [div_le_iff₀ hpos] at h
  exact h

/-- The site's own incoming key: its buffered grid label at its time, depth `u - h`. -/
noncomputable def siteKey (S : PacketSystem) (C h : ℝ) (j : Fin 16) (O : Fin S.m) :
    ℝ × (Fin 4 → ℤ) :=
  PacketSystem.bufferedKey S C S.t ((S.HP - S.t) / 2 - h) j (S.c O) (S.W O) (S.Y O)

/-- **The outgoing state with grid keys.** With the key of each site its own buffered grid
label (no tags), only the normals, the alignment, the mixture rows and the class counting
bound remain. -/
theorem hasGeometricCredit_of_rows_grid {T' : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT' : T'.Valid B γ) {k η h C : ℝ} (hC : 1 ≤ C) (hη : 0 ≤ η) (j : Fin 16)
    (frame : ℝ × (Fin 4 → ℤ) → ℂ) (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hangle : ∀ O l, 0 < T'.law O l →
      |(apertureFrame (T'.aperture l) / frame (siteKey T'.system C h j O)).im| ≤
        C * T'.system.ε ^ h)
    {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ J, 0 ≤ a J)
    (cls : ι → Finset (Fin T'.system.m))
    (hrow : ∀ O, (∑ l, T'.law O l) = ∑ J, a J * (if O ∈ cls J then 1 else 0))
    (hclass : ∀ J p w, ((((cls J).filter fun O => siteKey T'.system C h j O = p ∧
        normalBin (frame (siteKey T'.system C h j O))
          (T'.system.ε ^ ((T'.system.HP - T'.system.t) / 2)) (T'.system.W O) = w).card : ℝ)) ≤
      T'.system.ε ^ (k - η) * ((cls J).filter fun O => siteKey T'.system C h j O = p).card) :
    HasGeometricCredit T' k η h C := by
  classical
  have hε : 0 < T'.system.ε := hT'.1.1
  have hε1 : T'.system.ε ≤ 1 := hT'.1.2.1.le
  apply hasGeometricCredit_of_rows hT' j (siteKey T'.system C h j) id frame hframe
    (fun O _ => rfl) hangle _ a ha cls hrow hclass
  intro O₀
  have hone : 1 ≤ T'.system.ε ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)
  have hcard : ((Finset.univ.filter fun O => 0 < ∑ l, T'.law O l ∧
      id (siteKey T'.system C h j O) = id (siteKey T'.system C h j O₀)).image
        (siteKey T'.system C h j)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro κ hκ κ' hκ'
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨O', hO', rfl⟩ := Finset.mem_image.mp hκ'
    exact (Finset.mem_filter.mp hO).2.2.trans (Finset.mem_filter.mp hO').2.2.symm
  have : ((((Finset.univ.filter fun O => 0 < ∑ l, T'.law O l ∧
      id (siteKey T'.system C h j O) = id (siteKey T'.system C h j O₀)).image
        (siteKey T'.system C h j)).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard
  nlinarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
