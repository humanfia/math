import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ClosedBands
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Topology

noncomputable section

namespace ContinuousMinimizers

/-- A continuous value of a minimizer varies continuously if all minimizers
have that same value. The minimizer itself need not be unique. -/
theorem exists_continuous_minimizer_value {B T : Type*}
    [TopologicalSpace B] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (g v : C(B × T, ℝ))
    (hunique : ∀ (b : B) (t u : T),
      (∀ s, g (b, t) ≤ g (b, s)) →
      (∀ s, g (b, u) ≤ g (b, s)) → v (b, t) = v (b, u)) :
    ∃ r : C(B, ℝ), ∀ b, ∃ t : T,
      (∀ s, g (b, t) ≤ g (b, s)) ∧ r b = v (b, t) := by
  classical
  have hmin (b : B) : ∃ t : T, ∀ s, g (b, t) ≤ g (b, s) := by
    obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set T).Nonempty)
      ((g.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
    exact ⟨t, fun s => ht (Set.mem_univ s)⟩
  choose t ht using hmin
  let S : Set (B × T) := {z | ∀ s, g z ≤ g (z.1, s)}
  have hS : IsClosed S := by
    have heq : S = ⋂ s : T, {z | g z ≤ g (z.1, s)} := by
      ext z
      simp only [S, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter (fun s => isClosed_le g.continuous
      (g.continuous.comp (continuous_fst.prodMk continuous_const)))
  let q : S → B := fun z => z.val.1
  have hq : Function.Surjective q := by
    intro b
    exact ⟨⟨(b, t b), ht b⟩, rfl⟩
  have hqc : Continuous q := continuous_fst.comp continuous_subtype_val
  have hqclosed : IsClosedMap q :=
    isClosedMap_fst_of_compactSpace.comp hS.isClosedMap_subtype_val
  have hquot : IsQuotientMap q := hqclosed.isQuotientMap hqc hq
  let r : B → ℝ := fun b => v (b, t b)
  have heq : r ∘ q = fun z : S => v z.val := by
    funext z
    exact hunique z.val.1 (t z.val.1) z.val.2 (ht z.val.1) z.property
  have hr : Continuous r := hquot.continuous_iff.mpr (by
    rw [heq]
    exact v.continuous.comp continuous_subtype_val)
  exact ⟨⟨r, hr⟩, fun b => ⟨t b, ht b, rfl⟩⟩

/-- The unique minimizer on a closed interval depends continuously on both
endpoints and on the objective, including intervals that collapse to a point. -/
theorem exists_continuous_interval_minimizer {B : Type*} [TopologicalSpace B]
    (l u : C(B, ℝ)) (hlu : ∀ b, l b ≤ u b) (g : C(B × ℝ, ℝ))
    (hunique : ∀ (b : B) (x y : ℝ), x ∈ Icc (l b) (u b) →
      y ∈ Icc (l b) (u b) →
      (∀ s ∈ Icc (l b) (u b), g (b, x) ≤ g (b, s)) →
      (∀ s ∈ Icc (l b) (u b), g (b, y) ≤ g (b, s)) → x = y) :
    ∃ r : C(B, ℝ), ∀ b, r b ∈ Icc (l b) (u b) ∧
      ∀ s ∈ Icc (l b) (u b), g (b, r b) ≤ g (b, s) := by
  let a := closedBandParam l u hlu
  let v : C(B × unitInterval, ℝ) :=
    ⟨fun z => (a z).val.2,
      continuous_snd.comp (continuous_subtype_val.comp a.continuous)⟩
  let k : C(B × unitInterval, ℝ) :=
    g.comp ⟨fun z => (z.1, v z), continuous_fst.prodMk v.continuous⟩
  have hv (b : B) (t : unitInterval) : v (b, t) ∈ Icc (l b) (u b) :=
    (a (b, t)).property
  have hall (b : B) (t : unitInterval) (ht : ∀ s, k (b, t) ≤ k (b, s)) :
      ∀ x ∈ Icc (l b) (u b), g (b, v (b, t)) ≤ g (b, x) := by
    intro x hx
    obtain ⟨⟨b', s⟩, hs⟩ := closedBandParam_surjective l u hlu ⟨(b, x), hx⟩
    have hb : b' = b := congrArg (fun z => z.val.1) hs
    subst b'
    have hvx : v (b, s) = x := congrArg (fun z => z.val.2) hs
    rw [← hvx]
    exact ht s
  obtain ⟨r, hr⟩ := exists_continuous_minimizer_value k v (by
    intro b t s ht hs
    exact hunique b (v (b, t)) (v (b, s)) (hv b t) (hv b s)
      (hall b t ht) (hall b s hs))
  refine ⟨r, fun b => ?_⟩
  obtain ⟨t, ht, hrt⟩ := hr b
  rw [hrt]
  exact ⟨hv b t, hall b t ht⟩

end ContinuousMinimizers

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
