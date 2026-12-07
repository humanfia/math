import Submission.Obl.Piccirillo__parametrizePlanarMultisection.Orientation

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Set Function Filter Topology Metric
open scoped Topology ContDiff

/-- A continuous choice among disjoint continuous graphs on a connected
set is one of those graphs on the entire set. -/
theorem connected_selection {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Finite ι] {D : Set X} (hD : IsConnected D)
    {q : X → Y} (cq : ContinuousOn q D) (f : ι → X → Y)
    (cf : ∀ i, ContinuousOn (f i) D) (sep : ∀ x ∈ D, Injective (f · x))
    (hit : ∀ x ∈ D, q x ∈ range (f · x)) : ∃ i, EqOn q (f i) D := by
  classical
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD.isPreconnected
  choose label key using fun x : D => hit x x.property
  have c : Continuous label := by
    rw [continuous_iff_continuousAt]
    intro x
    have ev : ∀ᶠ y : D in 𝓝 x, ∀ j, j ≠ label x → f j y.val ≠ q y.val := by
      apply eventually_all.mpr
      intro j
      by_cases eq : j = label x
      · exact .of_forall fun _ hc => (hc eq).elim
      have apart : f j x.val ≠ q x.val := fun h => eq (sep x x.property (h.trans (key x).symm))
      have cj : Continuous (fun y : D => f j y.val) := continuousOn_iff_continuous_domRestrict.mp (cf j)
      have cy : Continuous (fun y : D => q y.val) := continuousOn_iff_continuous_domRestrict.mp cq
      exact ((cj.continuousAt.ne_iff_eventually_ne cy.continuousAt).mp apart).mono fun _ h _ => h
    apply continuousAt_const.congr_of_eventuallyEq
    exact ev.mono fun y hy => by_contra fun ne => hy (label y) ne (key y)
  obtain ⟨x,hx⟩ := hD.nonempty
  refine ⟨label ⟨x,hx⟩, fun y hy => ?_⟩
  exact (key ⟨y,hy⟩).symm.trans (congrArg (f · y) (c.isConst_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩))

/-- After squaring the source coordinate, the two moving sheets separate
as affine functions. A continuous lift on a punctured neighborhood has
one fixed formula throughout a smaller punctured neighborhood. -/
theorem punctured_square_lift {c : ℂ} {O : Finset ℂ} (sep : c ∉ O)
    (v : ℂ ≃L[ℝ] ℂ) {q : ℂ → ℂ}
    (sel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt q z ∧
      (q z ∈ O ∨ (q z-c)^2 = (v z)^2)) :
    (∃ b ∈ O, q =ᶠ[𝓝[≠] 0] (fun _ => b)) ∨
      q =ᶠ[𝓝[≠] 0] (fun z => c+v z) ∨ q =ᶠ[𝓝[≠] 0] (fun z => c-v z) := by
  classical
  have avoid : ∀ᶠ z in 𝓝 (0 : ℂ), c + v z ∉ O ∧ c - v z ∉ O := by
    have hO := O.finite_toSet.isClosed.isOpen_compl.mem_nhds (show c ∈ (O : Set ℂ)ᶜ from sep)
    have plus := ((continuous_const (y := c)).add v.continuous).tendsto (0 : ℂ)
    have minus := ((continuous_const (y := c)).sub v.continuous).tendsto (0 : ℂ)
    have hp : ∀ᶠ z in 𝓝 (0 : ℂ), c + v z ∉ O := plus (U := (O : Set ℂ)ᶜ) (by simpa using hO)
    have hm : ∀ᶠ z in 𝓝 (0 : ℂ), c - v z ∉ O := minus (U := (O : Set ℂ)ᶜ) (by simpa using hO)
    exact hp.and hm
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (inter_mem avoid (eventually_nhdsWithin_iff.mp sel))
  let B := ball (0 : ℂ) r \ {0}
  have nh : B ∈ 𝓝[≠] 0 := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have conn : IsConnected B := ⟨nonempty_of_mem nh,
    preconnected_punctured_ball (by rw [Complex.rank_real_complex]; norm_num) 0 hr⟩
  let f : O ⊕ Bool → ℂ → ℂ
    | .inl b, _ => b.val
    | .inr true, z => c+v z
    | .inr false, z => c-v z
  have cf : ∀ i, Continuous (f i)
    | .inl _ => continuous_const
    | .inr true => continuous_const.add v.continuous
    | .inr false => continuous_const.sub v.continuous
  have both {x : ℂ} (hx : x ∈ B) : c+v x ≠ c-v x := by
    intro he
    have veq : v x = -v x := add_left_cancel (he.trans (sub_eq_add_neg ..))
    exact hx.2 (v.injective (by simpa using CharZero.eq_neg_self_iff.mp veq))
  have distinct (x : ℂ) (hx : x ∈ B) : Injective (f · x) := by
    have miss := (small hx.1).1
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · cases j
      · dsimp only [f] at eq
        exact (miss.2 (eq ▸ i.property)).elim
      · dsimp only [f] at eq
        exact (miss.1 (eq ▸ i.property)).elim
    · cases i
      · dsimp only [f] at eq
        exact (miss.2 (eq.symm ▸ j.property)).elim
      · dsimp only [f] at eq
        exact (miss.1 (eq.symm ▸ j.property)).elim
    · cases i <;> cases j
      · rfl
      · exact (both hx eq.symm).elim
      · exact (both hx eq).elim
      · rfl
  have hit (x : ℂ) (hx : x ∈ B) : q x ∈ range (f · x) := by
    rcases ((small hx.1).2 hx.2).2 with h | h
    · exact ⟨.inl ⟨q x,h⟩,rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
    · exact ⟨.inr true, by change c + v x = _; rw [← e]; abel⟩
    · exact ⟨.inr false, by change c - v x = _; linear_combination -e⟩
  obtain ⟨i,hi⟩ := connected_selection conn (fun x hx => (((small hx.1).2 hx.2).1).continuousWithinAt)
    f (fun i => (cf i).continuousOn) distinct hit
  have germ : q =ᶠ[𝓝[≠] 0] f i := mem_of_superset nh (fun _ h => hi h)
  rcases i with b | (_|_)
  · exact Or.inl ⟨b.val,b.property,germ⟩
  · exact Or.inr (Or.inr germ)
  · exact Or.inr (Or.inl germ)

/-- A condition on a punctured disk can be checked after the squaring
map, since every sufficiently small point has two small square roots. -/
theorem eventually_square_iff {P : ℂ → Prop} :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), P (z^2)) ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z := by
  constructor
  · intro h
    obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hδ)] with z hz ne
    obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
    apply small (show u ∈ ball 0 δ from ?_) (fun hu => ne (by simp [show u = 0 from hu]))
    have le := mem_ball_zero_iff.mp hz
    rw [norm_pow] at le
    exact mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg u])
  · intro h
    have ct : Tendsto (fun z : ℂ => z^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 from self_mem_nhdsWithin).mono (fun z hz => pow_ne_zero _ (show z ≠ 0 from hz))⟩
      exact (by simpa using (show Continuous (fun z : ℂ => z^2) by fun_prop).tendsto 0
        : Tendsto (fun z : ℂ => z^2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    exact ct.eventually h

theorem tendsto_neg_punctured : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 from self_mem_nhdsWithin).mono (fun z hz => neg_ne_zero.mpr (show z ≠ 0 from hz))⟩
  simpa using continuous_neg.continuousWithinAt (x := (0 : ℂ)) (s := {0}ᶜ) |>.tendsto

/-- On a source square sheet an injective lift cannot select a constant. -/
theorem punctured_branch_formula {c : ℂ} {O : Finset ℂ} (sep : c ∉ O)
    (v : ℂ ≃L[ℝ] ℂ) {q : ℂ → ℂ}
    (sel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt q z ∧
      (q z ∈ O ∨ (q z-c)^2 = (v z)^2))
    (apart : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q z ≠ q (-z)) :
    q =ᶠ[𝓝[≠] 0] (fun z => c+v z) ∨ q =ᶠ[𝓝[≠] 0] (fun z => c-v z) := by
  apply (punctured_square_lift sep v sel).resolve_left
  rintro ⟨b,_,hb⟩
  obtain ⟨z,ne,h₁,h₂⟩ := (apart.and (hb.and (hb.comp_tendsto tendsto_neg_punctured))).exists
  exact ne (h₁.trans h₂.symm)

private theorem square_germ_not_injective {Y : Type*} (q : ℂ → Y) {f : ℂ → Y} (inj : Injective f) :
    ¬ (fun z : ℂ => q (z^2)) =ᶠ[𝓝[≠] 0] f := by
  intro eq
  have punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,ne,h₁,h₂⟩ := (punct.and (eq.and (eq.comp_tendsto tendsto_neg_punctured))).exists
  change q ((-z)^2) = f (-z) at h₂
  rw [neg_sq] at h₂
  exact ne (CharZero.eq_neg_self_iff.mp (inj (h₁.symm.trans h₂)))

/-- On an ordinary source sheet the pullback to the square coordinate is
even. Its only possible target among the separated sheets is a constant. -/
theorem punctured_ordinary_formula {c : ℂ} {O : Finset ℂ} (sep : c ∉ O)
    (v : ℂ ≃L[ℝ] ℂ) {q : ℂ → ℂ}
    (sel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (fun u : ℂ => q (u^2)) z ∧
      (q (z^2) ∈ O ∨ (q (z^2)-c)^2 = (v z)^2)) :
    ∃ b ∈ O, q =ᶠ[𝓝[≠] 0] (fun _ => b) := by
  rcases punctured_square_lift sep v sel with ⟨b,hb,eq⟩ | h | h
  · exact ⟨b,hb,eventually_square_iff.mp eq⟩
  · exact (square_germ_not_injective q (fun _ _ e => v.injective (add_left_cancel e)) h).elim
  · exact (square_germ_not_injective q (fun _ _ e => v.injective (sub_right_inj.mp e)) h).elim

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
