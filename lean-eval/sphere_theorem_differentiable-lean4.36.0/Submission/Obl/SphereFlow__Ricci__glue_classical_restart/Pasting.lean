import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.WithinAlgebra
import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.JetAlgebra

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg

section Pasting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c : ℝ} {V : Set E}

/-- The two smooth functions, joined at time `b`. -/
noncomputable def paste (f : smoothAlg (Icc a b ×ˢ V)) (g : smoothAlg (Icc b c ×ˢ V)) :
    ℝ × E → ℝ := fun p => if p.1 ≤ b then extU (Icc a b ×ˢ V) f p else extU (Icc b c ×ˢ V) g p

lemma paste_left (f : smoothAlg (Icc a b ×ˢ V)) (g : smoothAlg (Icc b c ×ˢ V)) :
    EqOn (paste f g) (extU (Icc a b ×ˢ V) f) (Icc a b ×ˢ V) := by
  intro p hp
  simp [paste, hp.1.2]

lemma paste_right (f : smoothAlg (Icc a b ×ˢ V)) (g : smoothAlg (Icc b c ×ˢ V))
    (heq : ∀ y ∈ V, extU (Icc a b ×ˢ V) f (b, y) = extU (Icc b c ×ˢ V) g (b, y)) :
    EqOn (paste f g) (extU (Icc b c ×ˢ V) g) (Icc b c ×ˢ V) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  by_cases h : t ≤ b
  · have : t = b := le_antisymm h ht.1
    subst t
    simpa [paste] using heq y hy
  · simp [paste, h]

lemma paste_hasFDerivWithinAt
    (hab : a < b) (hbc : b < c) (hV : IsOpen V)
    (f : smoothAlg (Icc a b ×ˢ V)) (g : smoothAlg (Icc b c ×ˢ V))
    (heq : ∀ y ∈ V, extU (Icc a b ×ˢ V) f (b, y) = extU (Icc b c ×ˢ V) g (b, y))
    (hd : ∀ y ∈ V, fderivWithin ℝ (extU (Icc a b ×ˢ V) f) (Icc a b ×ˢ V) (b, y) =
      fderivWithin ℝ (extU (Icc b c ×ˢ V) g) (Icc b c ×ˢ V) (b, y))
    {p : ℝ × E} (hp : p ∈ Icc a c ×ˢ V) :
    HasFDerivWithinAt (paste f g)
      (if p.1 ≤ b then fderivWithin ℝ (extU (Icc a b ×ˢ V) f) (Icc a b ×ˢ V) p
        else fderivWithin ℝ (extU (Icc b c ×ˢ V) g) (Icc b c ×ˢ V) p) (Icc a c ×ˢ V) p := by
  have hL (h : p ∈ Icc a b ×ˢ V) :=
    (smooth_differentiableWithinAt f h).hasFDerivWithinAt.congr' (paste_left f g) h
  have hR (h : p ∈ Icc b c ×ˢ V) :=
    (smooth_differentiableWithinAt g h).hasFDerivWithinAt.congr' (paste_right f g heq) h
  rcases lt_trichotomy p.1 b with h | h | h
  · rw [ite_eq_left h.le]
    apply (hL ⟨⟨hp.1.1, h.le⟩, hp.2⟩).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin.2
    refine ⟨{q : ℝ × E | q.1 < b}, isOpen_lt continuous_fst continuous_const, h, ?_⟩
    intro q hq
    exact ⟨⟨hq.2.1.1, hq.1.le⟩, hq.2.2⟩
  · rw [ite_eq_left h.le]
    have hP : p = (b, p.2) := Prod.ext h rfl
    have hd' : fderivWithin ℝ (extU (Icc a b ×ˢ V) f) (Icc a b ×ˢ V) p =
        fderivWithin ℝ (extU (Icc b c ×ˢ V) g) (Icc b c ×ˢ V) p := by rw [hP]; exact hd _ hp.2
    have h1 := hL ⟨⟨hp.1.1, h.le⟩, hp.2⟩
    have h2 := hR ⟨⟨h.ge, hp.1.2⟩, hp.2⟩
    rw [← hd'] at h2
    have hu : (Icc a b ×ˢ V) ∪ (Icc b c ×ˢ V) = Icc a c ×ˢ V := by
      rw [← union_prod, Icc_union_Icc_eq_Icc hab.le hbc.le]
    simpa only [hu] using h1.union h2
  · rw [ite_eq_right (not_le.mpr h)]
    apply (hR ⟨⟨h.le, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin
    apply mem_nhdsWithin.2
    refine ⟨{q : ℝ × E | b < q.1}, isOpen_lt continuous_const continuous_fst, h, ?_⟩
    intro q hq
    exact ⟨⟨hq.1.le, hq.2.1.2⟩, hq.2.2⟩

/-- A relation of smooth functions which matches boundary values and is preserved
by every directional derivative gives smooth pasting. -/
lemma contDiffOn_paste_of_relation [FiniteDimensional ℝ E]
    (hab : a < b) (hbc : b < c) (hV : IsOpen V)
    (Q : smoothAlg (Icc a b ×ˢ V) → smoothAlg (Icc b c ×ˢ V) → Prop)
    (hval : ∀ f g, Q f g → ∀ y ∈ V, extU (Icc a b ×ˢ V) f (b, y) = extU (Icc b c ×ˢ V) g (b, y))
    (hD : ∀ f g, Q f g → ∀ v : ℝ × E,
      Q (D ((uniqueDiffOn_Icc hab).prod hV.uniqueDiffOn) v f)
        (D ((uniqueDiffOn_Icc hbc).prod hV.uniqueDiffOn) v g))
    (f : smoothAlg (Icc a b ×ˢ V)) (g : smoothAlg (Icc b c ×ˢ V)) (hQ : Q f g) :
    ContDiffOn ℝ ∞ (paste f g) (Icc a c ×ˢ V) := by
  let hL := (uniqueDiffOn_Icc hab).prod hV.uniqueDiffOn
  let hR := (uniqueDiffOn_Icc hbc).prod hV.uniqueDiffOn
  have hd (f g) (h : Q f g) (y : E) (hy : y ∈ V) :
      fderivWithin ℝ (extU (Icc a b ×ˢ V) f) (Icc a b ×ˢ V) (b, y) =
        fderivWithin ℝ (extU (Icc b c ×ˢ V) g) (Icc b c ×ˢ V) (b, y) := by
    apply ContinuousLinearMap.ext
    intro v
    have H := hval _ _ (hD f g h v) y hy
    simpa only [extU, Set.mem_prod, Set.mem_Icc, le_refl, hab.le, hbc.le, hy,
      and_self, dite_eq_left, D_apply] using H
  have hfderiv (f g) (h : Q f g) (p) (hp : p ∈ Icc a c ×ˢ V) (v : ℝ × E) :
      fderivWithin ℝ (paste f g) (Icc a c ×ˢ V) p v =
        paste (D hL v f) (D hR v g) p := by
    rw [(paste_hasFDerivWithinAt hab hbc hV f g (hval f g h) (hd f g h) hp).fderivWithin
      (((uniqueDiffOn_Icc (hab.trans hbc)).prod hV.uniqueDiffOn) p hp)]
    by_cases hp' : p.1 ≤ b
    · simp only [hp', ite_eq_left, paste]
      have hpL : p ∈ Icc a b ×ˢ V := ⟨⟨hp.1.1, hp'⟩, hp.2⟩
      simp [extU, hpL, D_apply]
    · simp only [hp', ite_eq_right, paste]
      have hpR : p ∈ Icc b c ×ˢ V := ⟨⟨(le_of_not_ge hp'), hp.1.2⟩, hp.2⟩
      simp [extU, hpR, D_apply]
  have hfinite : ∀ n : ℕ, ∀ f g, Q f g → ContDiffOn ℝ n (paste f g) (Icc a c ×ˢ V) := by
    intro n
    induction n with
    | zero =>
      intro f g h
      rw [Nat.cast_zero, contDiffOn_zero]
      intro p hp
      exact (paste_hasFDerivWithinAt hab hbc hV f g
        (hval f g h) (hd f g h) hp).continuousWithinAt
    | succ n ih =>
      intro f g h
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiffOn_succ_of_fderiv_apply
      · exact fun p hp => (paste_hasFDerivWithinAt hab hbc hV f g
          (hval f g h) (hd f g h) hp).differentiableWithinAt
      · simp
      · intro v
        exact (ih _ _ (hD f g h v)).congr (fun p hp => hfderiv f g h p hp v)
  exact contDiffOn_infty.mpr (fun n => hfinite n f g hQ)

lemma slab_regular (hab : a < b) (hV : IsOpen V) :
    Icc a b ×ˢ V ⊆ closure (interior (Icc a b ×ˢ V)) := by
  rw [interior_prod_eq, interior_Icc, hV.interior_eq, closure_prod_eq, closure_Ioo hab.ne]
  exact prod_mono Subset.rfl subset_closure

/-- Matching every time jet suffices for joint smooth pasting: spatial derivatives
of boundary values agree automatically. -/
lemma contDiffOn_paste_of_time_jets [FiniteDimensional ℝ E]
    (hab : a < b) (hbc : b < c) (hV : IsOpen V)
    (f : smoothAlg (Icc a b ×ˢ V)) (g : smoothAlg (Icc b c ×ˢ V))
    (hj : ∀ n, Jets
      (D ((uniqueDiffOn_Icc hab).prod hV.uniqueDiffOn) ((1 : ℝ), (0 : E)))
      (D ((uniqueDiffOn_Icc hbc).prod hV.uniqueDiffOn) ((1 : ℝ), (0 : E)))
      (evalSlice (right_mem_Icc.mpr hab.le)) (evalSlice (left_mem_Icc.mpr hbc.le)) n f g) :
    ContDiffOn ℝ ∞ (paste f g) (Icc a c ×ˢ V) := by
  let hL := (uniqueDiffOn_Icc hab).prod hV.uniqueDiffOn
  let hR := (uniqueDiffOn_Icc hbc).prod hV.uniqueDiffOn
  let δL := D hL ((1 : ℝ), (0 : E))
  let δR := D hR ((1 : ℝ), (0 : E))
  let εL := evalSlice (V := V) (right_mem_Icc.mpr hab.le)
  let εR := evalSlice (V := V) (left_mem_Icc.mpr hbc.le)
  let Q := fun f g => ∀ n, Jets δL δR εL εR n f g
  apply contDiffOn_paste_of_relation hab hbc hV Q ?_ ?_ f g hj
  · intro f g h y hy
    have h0 := congrFun (Jets.value (h 0)) ⟨y, hy⟩
    change f.val ⟨(b, y), ⟨hab.le, le_rfl⟩, hy⟩ =
      g.val ⟨(b, y), ⟨le_rfl, hbc.le⟩, hy⟩ at h0
    simpa only [extU, Set.mem_prod, Set.mem_Icc, hab.le, hbc.le, le_refl, hy,
      and_self, dite_eq_left] using h0
  · intro f g h v n
    have hs : Jets δL δR εL εR n (D hL (0, v.2) f) (D hR (0, v.2) g) := by
      apply Jets.space (D hL (0, v.2)) (D hR (0, v.2)) (dU V v.2)
        (fun f => D_comm hL (slab_regular hab hV) _ _ f)
        (fun g => D_comm hR (slab_regular hbc hV) _ _ g)
        (evalSlice_space (uniqueDiffOn_Icc hab) hV _ v.2)
        (evalSlice_space (uniqueDiffOn_Icc hbc) hV _ v.2) (h n)
    have ht : Jets δL δR εL εR n (δL f) (δR g) := (h (n + 1)).2
    have hv : v = v.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v.2) := by
      ext <;> simp
    rw [hv, D_add_direction, D_add_direction, D_smul_direction, D_smul_direction]
    exact (ht.smul v.1).add hs

end Pasting

end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
