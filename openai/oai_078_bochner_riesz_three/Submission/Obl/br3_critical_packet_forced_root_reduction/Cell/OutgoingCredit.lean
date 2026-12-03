import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3PacketPreparation.FiberSubdivision

/-!
# The outgoing credit of a prepared cut (paper, eq. (repayment-outgoing-credit))

The earlier retained law `μ(J, T) = π(J) 1{T ∈ 𝒯_J} / N(J)` is uniform on each retained
subclass. The fiber subdivision gives, on every subclass, the conditional bound
`P(W = w | P = p, J) ≤ ε^(k - ξ)`; since the count level is common, averaging over `J`
gives the pointwise credit `P(W = w | P = p) ≤ ε^(k - ξ)` of the next state.

* `fiber_credit_of_label_credit`: pointwise conditional credit given a label `J` implies
  the pointwise credit after forgetting `J`;
* `uniform_class_credit`: the pointwise credit of the uniform retained law, from the
  per-class fiber ratio;
* `subclass_fiber_ratio`: the fiber ratio of a literal subclass `FiberSubdivision.subclass`.
-/

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

section Averaging

variable {Ω J P W : Type*} [Fintype Ω] [Fintype J] [DecidableEq J] [DecidableEq P]
  [DecidableEq W]

/-- A fiber mass splits over the values of a label. -/
theorem fiberMass_eq_sum_label {X : Type*} [DecidableEq X] (μ : Ω → ℝ) (Jl : Ω → J)
    (Xf : Ω → X) (x : X) :
    fiberMass μ Xf x = ∑ j, fiberMass μ (fun v => (Jl v, Xf v)) (j, x) := by
  unfold fiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (Jl v)]
  · by_cases hx : Xf v = x
    · simp [hx]
    · simp [hx]
  · intro j _ hj
    have : ¬ ((Jl v, Xf v) = (j, x)) := fun h => hj (congrArg Prod.fst h).symm
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Averaging the credit over a label.** -/
theorem fiber_credit_of_label_credit (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (Jl : Ω → J)
    (Pf : Ω → P) (Wf : Ω → W) {e : ℝ} (he : 0 ≤ e)
    (hper : ∀ ω, 0 < μ ω →
      fiberMass μ (fun v => (Jl v, (Wf v, Pf v))) (Jl ω, (Wf ω, Pf ω)) ≤
        e * fiberMass μ (fun v => (Jl v, Pf v)) (Jl ω, Pf ω)) :
    ∀ ω, 0 < μ ω →
      fiberMass μ (fun v => (Wf v, Pf v)) (Wf ω, Pf ω) ≤ e * fiberMass μ Pf (Pf ω) := by
  intro ω _
  rw [fiberMass_eq_sum_label μ Jl (fun v => (Wf v, Pf v)), fiberMass_eq_sum_label μ Jl Pf,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hpos : 0 < fiberMass μ (fun v => (Jl v, (Wf v, Pf v))) (j, (Wf ω, Pf ω))
  · -- a sample of positive mass in this joint fiber
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hvq : (Jl v, (Wf v, Pf v)) = (j, (Wf ω, Pf ω)) := by
      by_contra hne; exact hv (if_neg hne)
    have hvpos : 0 < μ v := by
      rw [if_pos hvq] at hv
      exact lt_of_le_of_ne (hμ v) (Ne.symm hv)
    have h := hper v hvpos
    simp only [Prod.mk.injEq] at hvq
    obtain ⟨hj, hw, hp⟩ := hvq
    rw [hj, hw, hp] at h
    exact h
  · have h0 : fiberMass μ (fun v => (Jl v, (Wf v, Pf v))) (j, (Wf ω, Pf ω)) ≤ 0 := not_lt.mp hpos
    have h1 : 0 ≤ fiberMass μ (fun v => (Jl v, Pf v)) (j, Pf ω) :=
      Finset.sum_nonneg (fun v _ => by split_ifs; exact hμ v; exact le_rfl)
    exact h0.trans (mul_nonneg he h1)

end Averaging

section Uniform

variable {J T P W : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]
  [DecidableEq P] [DecidableEq W]

/-- The uniform retained law of a family of classes. -/
noncomputable def uniformClassLaw (π : J → ℝ) (cls : J → Finset T) (x : J × T) : ℝ :=
  if x.2 ∈ cls x.1 then π x.1 / (cls x.1).card else 0

/-- **Credit of the uniform retained law.** A per-class fiber ratio bound gives the
pointwise credit after forgetting the class. -/
theorem uniform_class_credit (π : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (cls : J → Finset T)
    (Pf : J × T → P) (Wf : J × T → W) {e : ℝ} (he : 0 ≤ e)
    (hratio : ∀ j, ∀ t ∈ cls j,
      (((cls j).filter (fun s => Pf (j, s) = Pf (j, t) ∧ Wf (j, s) = Wf (j, t))).card : ℝ) ≤
        e * ((cls j).filter (fun s => Pf (j, s) = Pf (j, t))).card) :
    ∀ x, 0 < uniformClassLaw π cls x →
      fiberMass (uniformClassLaw π cls) (fun v => (Wf v, Pf v)) (Wf x, Pf x) ≤
        e * fiberMass (uniformClassLaw π cls) Pf (Pf x) := by
  have hμ : ∀ x, 0 ≤ uniformClassLaw π cls x := by
    intro x; unfold uniformClassLaw; split_ifs
    · exact div_nonneg (hπ _) (Nat.cast_nonneg _)
    · exact le_rfl
  apply fiber_credit_of_label_credit _ hμ Prod.fst Pf Wf he
  rintro ⟨j, t⟩ hx
  have ht : t ∈ cls j := by
    by_contra h
    simp [uniformClassLaw, h] at hx
  -- both fibers are sums over the class at `j`
  have hfib : ∀ (Q : J × T → Prop) [DecidablePred Q],
      (∑ v, if (v.1 = j ∧ Q v) then uniformClassLaw π cls v else 0) =
        π j / (cls j).card * ((cls j).filter (fun s => Q (j, s))).card := by
    intro Q _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (cls j))]
      · apply Finset.sum_congr rfl
        intro s hs
        simp only [uniformClassLaw, hs, if_true, true_and]
        split_ifs <;> simp
      · intro s _ hs
        simp [uniformClassLaw, hs]
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg]
      exact fun h => hj' h.1
    · intro h; exact absurd (Finset.mem_univ _) h
  have e1 : fiberMass (uniformClassLaw π cls) (fun v => (v.1, (Wf v, Pf v))) (j, (Wf (j, t), Pf (j, t))) =
      π j / (cls j).card * ((cls j).filter (fun s => Pf (j, s) = Pf (j, t) ∧ Wf (j, s) = Wf (j, t))).card := by
    rw [← hfib (fun v => Pf v = Pf (j, t) ∧ Wf v = Wf (j, t))]
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    simp only [Prod.mk.injEq, eq_iff_iff]
    tauto
  have e2 : fiberMass (uniformClassLaw π cls) (fun v => (v.1, Pf v)) (j, Pf (j, t)) =
      π j / (cls j).card * ((cls j).filter (fun s => Pf (j, s) = Pf (j, t))).card := by
    rw [← hfib (fun v => Pf v = Pf (j, t))]
    unfold fiberMass
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    simp only [Prod.mk.injEq]
  show fiberMass (uniformClassLaw π cls) (fun v => (v.1, (Wf v, Pf v))) (j, (Wf (j, t), Pf (j, t))) ≤
    e * fiberMass (uniformClassLaw π cls) (fun v => (v.1, Pf v)) (j, Pf (j, t))
  rw [e1, e2]
  have hc : 0 ≤ π j / (cls j).card := div_nonneg (hπ j) (Nat.cast_nonneg _)
  calc π j / (cls j).card * (((cls j).filter
          (fun s => Pf (j, s) = Pf (j, t) ∧ Wf (j, s) = Wf (j, t))).card : ℝ)
      ≤ π j / (cls j).card * (e * ((cls j).filter (fun s => Pf (j, s) = Pf (j, t))).card) :=
        mul_le_mul_of_nonneg_left (hratio j t ht) hc
    _ = e * (π j / (cls j).card * ((cls j).filter (fun s => Pf (j, s) = Pf (j, t))).card) := by
        ring

end Uniform

section Subclass

open Submission.Lib.BR3PacketPreparation

variable {T P W : Type*} [DecidableEq T] [DecidableEq P] [DecidableEq W]

/-- **Fiber ratio of a literal subclass.** Labels which induce the same fibers as the
subdivision labels on the subclass inherit its uniform conditional bound. -/
theorem subclass_fiber_ratio (F : Finset T) (coarse : T → P) (fine : T → W) (a b : ℕ)
    {P' W' : Type*} [DecidableEq P'] [DecidableEq W'] (Pl : T → P') (Wl : T → W')
    (hP : ∀ s t, Pl s = Pl t ↔ coarse s = coarse t) (hW : ∀ s t, Wl s = Wl t ↔ fine s = fine t)
    (t : T) (ht : t ∈ FiberSubdivision.subclass 2 F coarse fine a b) :
    ((((FiberSubdivision.subclass 2 F coarse fine a b).filter
        (fun s => Pl s = Pl t ∧ Wl s = Wl t)).card : ℝ)) ≤
      (2 / 2 ^ b) * ((FiberSubdivision.subclass 2 F coarse fine a b).filter
        (fun s => Pl s = Pl t)).card := by
  classical
  set Sb := FiberSubdivision.subclass 2 F coarse fine a b with hSb
  have h := FiberSubdivision.uniform_conditional_probability_le (by norm_num : 1 < 2) F coarse
    fine ht (fine t)
  rw [← hSb] at h
  have hJ : Sb.filter (fun s => Pl s = Pl t ∧ Wl s = Wl t) =
      FiberSubdivision.jointFiber Sb coarse fine (coarse t) (fine t) := by
    unfold FiberSubdivision.jointFiber
    apply Finset.filter_congr
    intro s _
    rw [hP, hW]
  have hC : Sb.filter (fun s => Pl s = Pl t) = Sb.filter (fun s => coarse s = coarse t) := by
    apply Finset.filter_congr
    intro s _
    rw [hP]
  rw [hJ, hC]
  have hne : (Sb.filter (fun s => coarse s = coarse t)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  have hpos : (0 : ℝ) < (Sb.filter (fun s => coarse s = coarse t)).card := by
    exact_mod_cast Finset.card_pos.mpr hne
  rw [div_le_iff₀ hpos] at h
  push_cast at h ⊢
  linarith

end Subclass

section Mixture

variable {J O P W : Type*} [Fintype J] [Fintype O] [DecidableEq O] [DecidableEq P]
  [DecidableEq W]

/-- The physical row law of a mixture of uniform class laws. -/
noncomputable def classMixture (π : J → ℝ) (cls : J → Finset O) (o : O) : ℝ :=
  ∑ j, if o ∈ cls j then π j / (cls j).card else 0

/-- **Credit of a mixture of uniform class laws.** Classes may overlap; a per-class fiber
ratio bound gives the fiber bound for every value of the labels. -/
theorem classMixture_credit (π : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (cls : J → Finset O)
    (Pf : O → P) (Wf : O → W) {e : ℝ} (he : 0 ≤ e)
    (hratio : ∀ j, ∀ o ∈ cls j,
      (((cls j).filter (fun o' => Pf o' = Pf o ∧ Wf o' = Wf o)).card : ℝ) ≤
        e * ((cls j).filter (fun o' => Pf o' = Pf o)).card) (w : W) (p : P) :
    fiberMass (classMixture π cls) (fun o => (Wf o, Pf o)) (w, p) ≤
      e * fiberMass (classMixture π cls) Pf p := by
  -- both fiber masses are sums over the classes
  have hsum : ∀ (Q : O → Prop) [DecidablePred Q],
      (∑ o, if Q o then classMixture π cls o else 0) =
        ∑ j, π j / (cls j).card * ((cls j).filter Q).card := by
    intro Q _
    have h1 : ∀ o, (if Q o then classMixture π cls o else 0) =
        ∑ j, (if o ∈ (cls j).filter Q then π j / (cls j).card else 0) := by
      intro o
      unfold classMixture
      by_cases hq : Q o
      · simp only [hq, if_true, Finset.mem_filter, and_true]
      · simp only [hq, if_false, Finset.mem_filter, and_false, Finset.sum_const_zero]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have e1 : fiberMass (classMixture π cls) (fun o => (Wf o, Pf o)) (w, p) =
      ∑ j, π j / (cls j).card * ((cls j).filter (fun o => (Wf o, Pf o) = (w, p))).card := by
    unfold fiberMass
    exact (Finset.sum_congr rfl (fun o _ => by congr)).trans (hsum _)
  have e2 : fiberMass (classMixture π cls) Pf p =
      ∑ j, π j / (cls j).card * ((cls j).filter (fun o => Pf o = p)).card := by
    unfold fiberMass
    exact (Finset.sum_congr rfl (fun o _ => by congr)).trans (hsum _)
  rw [e1, e2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hc : 0 ≤ π j / (cls j).card := div_nonneg (hπ j) (Nat.cast_nonneg _)
  by_cases hne : ((cls j).filter (fun o => (Wf o, Pf o) = (w, p))).Nonempty
  · obtain ⟨o, ho⟩ := hne
    obtain ⟨hoc, hop⟩ := Finset.mem_filter.mp ho
    obtain ⟨hw, hp⟩ := Prod.mk.inj hop
    have h := hratio j o hoc
    have f1 : (cls j).filter (fun o' => Pf o' = Pf o ∧ Wf o' = Wf o) =
        (cls j).filter (fun o' => (Wf o', Pf o') = (w, p)) := by
      apply Finset.filter_congr
      intro o' _
      rw [hw, hp, Prod.mk.injEq]
      tauto
    have f2 : (cls j).filter (fun o' => Pf o' = Pf o) = (cls j).filter (fun o' => Pf o' = p) := by
      apply Finset.filter_congr
      intro o' _
      rw [hp]
    rw [f1, f2] at h
    calc π j / (cls j).card * ((cls j).filter (fun o => (Wf o, Pf o) = (w, p))).card
        ≤ π j / (cls j).card * (e * ((cls j).filter (fun o => Pf o = p)).card) :=
          mul_le_mul_of_nonneg_left h hc
      _ = e * (π j / (cls j).card * ((cls j).filter (fun o => Pf o = p)).card) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg he (mul_nonneg hc (Nat.cast_nonneg _))

end Mixture

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
