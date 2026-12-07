import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GenericHeightPencil

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightPencil

open Set Function

variable {V : Type*} [Fintype V]

theorem finite_events {x d : V → ℝ} (inj : Injective x) :
    {t : ℝ | ¬Injective (fun v => x v + t*d v)}.Finite := by
  let when (p : V × V) := (x p.2-x p.1)/(d p.1-d p.2)
  apply (finite_range when).subset
  intro t bad
  change ¬(∀ ⦃a b : V⦄, x a+t*d a=x b+t*d b → a=b) at bad
  push Not at bad
  obtain ⟨a,b,atTime,ne⟩ := bad
  have vel : d a ≠ d b := by intro e; apply ne; exact inj (by rwa [e,add_left_inj] at atTime)
  refine ⟨(a,b),(div_eq_iff (sub_ne_zero.mpr vel)).mpr ?_⟩
  linarith only [atTime]

private noncomputable def between (s : Finset ℝ) (a b : ℝ) := s.filter (fun c => c∈Ioo a b)

private theorem finite_pieces (S : Finset ℝ) (R : ℝ → ℝ → Prop)
    (compose : ∀ a b c, a < b → b < c → R a b → R b c → R a c)
    (short : ∀ a b, a < b → a ∉ S → b ∉ S → ((between S a b : Finset ℝ) : Set ℝ).Subsingleton → R a b)
    {a b : ℝ} (h : a < b) (ha : a ∉ S) (hb : b ∉ S) : R a b := by
  classical
  by_cases tiny : ((between S a b : Finset ℝ) : Set ℝ).Subsingleton
  · exact short a b h ha hb tiny
  · have two : ((between S a b : Finset ℝ) : Set ℝ).Nontrivial := not_subsingleton_iff.mp tiny
    obtain ⟨p,hp,q,hq,pq⟩ := two.exists_lt
    have p₀ := (Finset.mem_filter.mp hp).2
    have q₀ := (Finset.mem_filter.mp hq).2
    obtain ⟨c,hc,ok⟩ := (Ioo_infinite pq).exists_notMem_finite S.finite_toSet
    have h₁ : between S a c ⊂ between S a b := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_,fun e => ?_⟩
      · obtain ⟨hz,hleft,hright⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hz,hleft,hright.trans (hc.2.trans q₀.2)⟩
      · have hq' : q ∈ between S a c := e.symm ▸ hq
        exact hc.2.asymm (Finset.mem_filter.mp hq').2.2
    have h₂ : between S c b ⊂ between S a b := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_,fun e => ?_⟩
      · obtain ⟨hz,hleft,hright⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hz,(p₀.1.trans hc.1).trans hleft,hright⟩
      · have hp' : p ∈ between S c b := e.symm ▸ hp
        exact hc.1.asymm (Finset.mem_filter.mp hp').2.1
    exact compose a c b (p₀.1.trans hc.1) (hc.2.trans q₀.2) (finite_pieces S R compose short (p₀.1.trans hc.1) ha ok)
      (finite_pieces S R compose short (hc.2.trans q₀.2) ok hb)
termination_by (between S a b).card
decreasing_by all_goals apply Finset.card_lt_card; assumption

private theorem lt_at_ends {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    {a b : ℝ} (h : a ≤ b) (apart : ∀ t ∈ Ioo a b, f t ≠ g t) :
    (f a < g a → f b ≤ g b) ∧ (f b < g b → f a ≤ g a) := by
  let D := fun t => f t-g t
  have cont : ContinuousOn D (Icc a b) := (cf.sub cg).continuousOn
  constructor
  · intro first
    by_contra! last
    obtain ⟨t,inside,e⟩ := intermediate_value_Ioo h cont
      (show 0 ∈ Ioo (D a) (D b) from ⟨sub_neg.mpr first,sub_pos.mpr last⟩)
    exact apart t inside (sub_eq_zero.mp e)
  · intro last
    by_contra! first
    obtain ⟨t,inside,e⟩ := intermediate_value_Ioo' h cont
      (show 0 ∈ Ioo (D b) (D a) from ⟨sub_neg.mpr last,sub_pos.mpr first⟩)
    exact apart t inside (sub_eq_zero.mp e)

/-- Glue comparisons of two regular pictures that both refine the weak order
at a single intermediate time. Only finiteness of the exceptional set is used. -/
theorem connect {f : ℝ → V → ℝ} (cont : ∀ v, Continuous (fun t => f t v))
    (events : {t | ¬Injective (f t)}.Finite) (R : ℝ → ℝ → Prop)
    (compose : ∀ a b c, R a b → R b c → R a c)
    (local_join : ∀ a b c, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → c ∈ Icc a b →
      Injective (f a) → Injective (f b) →
      (∀ v w, f c v < f c w → f a v < f a w ∧ f b v < f b w) → R a b)
    (left : Injective (f 0)) (right : Injective (f 1)) : R 0 1 := by
  classical
  let S := events.toFinset
  have regular (t : ℝ) : t ∉ S ↔ Injective (f t) := by simp [S]
  let Q (a b : ℝ) := 0 ≤ a → b ≤ 1 → R a b
  suffices Q 0 1 from this le_rfl le_rfl
  refine finite_pieces S Q (fun a b c ab bc h k lo hi => compose a b c (h lo (bc.le.trans hi)) (k (lo.trans ab.le) hi)) ?_ zero_lt_one ((regular _).mpr left) ((regular _).mpr right)
  · intro a b ab ha hb single lo hi
    let T := between S a b
    obtain ⟨c,hc,unique⟩ : ∃ c ∈ Icc a b, ∀ t ∈ T, t=c := by
      by_cases ex : T.Nonempty
      · obtain ⟨c,mem⟩ := ex
        exact ⟨c,Ioo_subset_Icc_self (Finset.mem_filter.mp mem).2,fun t ht => single ht mem⟩
      · exact ⟨a,left_mem_Icc.mpr ab.le,fun t ht => (ex ⟨t,ht⟩).elim⟩
    have ac := (regular a).mp ha
    have bc := (regular b).mp hb
    apply local_join a b c ⟨lo,ab.le.trans hi⟩ ⟨lo.trans ab.le,hi⟩ hc ac bc
    intro v w h
    have vw : v ≠ w := fun e => (e ▸ h).false
    have apart (t : ℝ) (ht : t ∈ Ioo a b) (ne : t ≠ c) : f t v ≠ f t w := by
      apply Injective.ne _ vw
      exact (regular _).mp (fun mem => ne (unique _ (Finset.mem_filter.mpr ⟨mem,ht⟩)))
    have l := (lt_at_ends (cont v) (cont w) hc.1 (fun t ht => apart t
      ⟨ht.1,ht.2.trans_le hc.2⟩ ht.2.ne)).2 h
    have r := (lt_at_ends (cont v) (cont w) hc.2 (fun t ht => apart t
      ⟨hc.1.trans_lt ht.1,ht.2⟩ ht.1.ne')).1 h
    exact ⟨lt_of_le_of_ne l (ac.ne vw),lt_of_le_of_ne r (bc.ne vw)⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightPencil
