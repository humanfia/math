import Mathlib
import Submission.Obl.hs304_sset_realization_cw.Realization

/-!
# The geometric realization of a simplicial set is Hausdorff

`t2Space_toTop X : T2Space |X|`. Two distinct points are separated by a continuous function
`sep z₀ w₀ : |X| → ℝ`, built skeleton by skeleton with the Tietze extension theorem on the
non-degenerate simplices (using the normal forms of `Realization.lean`).

Also: `simplexMap_injOn` (a simplex map is injective on the interior of a non-degenerate
simplex), `exists_face_of_notMem_interior`, `isOpen_simplexInterior`, `isClosedEmbedding_Δmap`.
-/

open CategoryTheory Simplicial Convexity Topology Opposite

namespace Submission.Obl.hs304_sset_realization_cw.NormalForms
noncomputable section

attribute [local instance] t2Space_Δt

variable {X : SSet.{0}}

theorem simplexMap_injOn {n : ℕ} {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) :
    Set.InjOn (simplexMap X x) (simplexInterior n) := by
  intro p hp p' hp' h
  have := eq_of_simplexMap_eq hx hx hp hp' h
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at this
  exact this

theorem mem_simplexInterior_zero (p : Δt 0) : p ∈ simplexInterior 0 := by
  intro i
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [StdSimplex.weights_apply_eq_one]
  exact one_pos

theorem isOpen_simplexInterior (n : ℕ) : IsOpen (simplexInterior n) := by
  have : simplexInterior n = ⋂ i, Set.ofPred (fun p : Δt n => 0 < p.weights i) := by
    ext p; simp [simplexInterior]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (StdSimplex.continuous_weights_apply ℝ i)

/-- Points on the boundary of a simplex lie on a codimension-one face. -/
theorem exists_face_of_notMem_interior {n : ℕ} {p : Δt (n + 1)}
    (hp : p ∉ simplexInterior (n + 1)) :
    ∃ (i : Fin (n + 2)) (q : Δt n), p = Δmap (SimplexCategory.δ i) q := by
  obtain ⟨k, δ, q, hδ, hq, rfl⟩ := exists_mono_interior p
  have hns : ¬ Function.Surjective δ.toOrderHom := by
    intro hs
    have : Epi δ := SimplexCategory.epi_iff_surjective.2 hs
    have : IsIso δ := isIso_of_mono_of_epi δ
    obtain rfl := SimplexCategory.eq_of_isIso δ
    rw [SimplexCategory.eq_id_of_isIso δ, Δmap_id] at hp
    exact hp hq
  obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective δ hns
  exact ⟨i, Δmap θ q, Δmap_comp θ _ q⟩

theorem Δmap_injective {k m : ℕ} (δ : ⦋k⦌ ⟶ ⦋m⦌) [Mono δ] : Function.Injective (Δmap δ) := by
  intro q q' h
  ext j
  have := congrArg (fun p : Δt m => p.weights (δ j)) h
  simp only at this
  change (StdSimplex.map δ q).weights (δ j) = (StdSimplex.map δ q').weights (δ j) at this
  rwa [weights_map_apply_of_injective (injective_of_mono δ),
    weights_map_apply_of_injective (injective_of_mono δ)] at this

theorem isClosedEmbedding_Δmap {k m : ℕ} (δ : ⦋k⦌ ⟶ ⦋m⦌) [Mono δ] :
    IsClosedEmbedding (Δmap δ) :=
  (Δmap δ).continuous.isClosedEmbedding (Δmap_injective δ)

/-- A function on the realization that is continuous on all simplices of dimension `< n` is
continuous on the boundary of every `n`-simplex. -/
theorem continuousOn_boundary {n : ℕ} (x : X _⦋n⦌) (φ : SSet.toTop.obj X → ℝ)
    (hφ : ∀ k < n, ∀ y : X _⦋k⦌, Continuous (φ ∘ simplexMap X y)) :
    ContinuousOn (φ ∘ simplexMap X x) (simplexInterior n)ᶜ := by
  cases n with
  | zero =>
    have : (simplexInterior 0)ᶜ = ∅ := by
      ext p; simp [mem_simplexInterior_zero p]
    rw [this]
    exact continuousOn_empty _
  | succ n =>
    have hsub : (simplexInterior (n + 1))ᶜ ⊆
        ⋃ i : Fin (n + 2), Set.range (Δmap (SimplexCategory.δ i)) := by
      intro p hp
      obtain ⟨i, q, rfl⟩ := exists_face_of_notMem_interior hp
      exact Set.mem_iUnion.2 ⟨i, q, rfl⟩
    refine ContinuousOn.mono ?_ hsub
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun i => (isClosedEmbedding_Δmap _).isClosed_range) (fun i => ?_)
    rw [← Set.image_univ, (isClosedEmbedding_Δmap _).isInducing.continuousOn_image_iff,
      continuousOn_univ]
    have : (φ ∘ simplexMap X x) ∘ Δmap (SimplexCategory.δ i) =
        φ ∘ simplexMap X (X.map (SimplexCategory.δ i).op x) := by
      funext q
      simp only [Function.comp_apply]
      rw [simplexMap_map]
    rw [this]
    exact hφ n (Nat.lt_succ_self n) _


/-! ### Separating two points by a continuous function

Given two points `z₀ ≠ w₀`, a continuous function `|X| → ℝ` with values `0` at `z₀` and `1`
at `w₀` is built skeleton by skeleton: on each non-degenerate `n`-simplex the function is
prescribed on the boundary (by the previous skeleton) and at the interior points over `z₀` and
`w₀`, and extended over the simplex by the Tietze extension theorem. -/

section Separation

variable (z₀ w₀ : SSet.toTop.obj X)

/-- The set of a simplex on which the separating function is prescribed. -/
def presc {n : ℕ} (x : X _⦋n⦌) : Set (Δt n) :=
  (simplexInterior n)ᶜ ∪
    {p | p ∈ simplexInterior n ∧ (simplexMap X x p = z₀ ∨ simplexMap X x p = w₀)}

open Classical in
/-- The prescribed values. -/
def prescVal (φ : SSet.toTop.obj X → ℝ) {n : ℕ} (x : X _⦋n⦌) (p : Δt n) : ℝ :=
  if p ∈ simplexInterior n then (if simplexMap X x p = z₀ then 0 else 1)
  else φ (simplexMap X x p)

/-- A continuous extension over the simplex of the prescribed values (when they are
continuous on a closed set). -/
def extend (φ : SSet.toTop.obj X → ℝ) {n : ℕ} (x : X _⦋n⦌) : Δt n → ℝ :=
  open Classical in
  if h : IsClosed (presc z₀ w₀ x) ∧ ContinuousOn (prescVal z₀ φ x) (presc z₀ w₀ x) then
    (ContinuousMap.exists_restrict_eq h.1 ⟨_, h.2.domRestrict⟩).choose
  else 0

theorem continuous_extend (φ : SSet.toTop.obj X → ℝ) {n : ℕ} (x : X _⦋n⦌) :
    Continuous (extend z₀ w₀ φ x) := by
  unfold extend
  split_ifs
  · exact ContinuousMap.continuous _
  · exact continuous_const

theorem extend_eq (φ : SSet.toTop.obj X → ℝ) {n : ℕ} (x : X _⦋n⦌)
    (h : IsClosed (presc z₀ w₀ x) ∧ ContinuousOn (prescVal z₀ φ x) (presc z₀ w₀ x))
    {p : Δt n} (hp : p ∈ presc z₀ w₀ x) : extend z₀ w₀ φ x p = prescVal z₀ φ x p := by
  unfold extend
  rw [dite_eq_left h]
  have := (ContinuousMap.exists_restrict_eq h.1 ⟨_, h.2.domRestrict⟩).choose_spec
  exact congr($this ⟨p, hp⟩)

theorem isClosed_presc {n : ℕ} {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) :
    IsClosed (presc z₀ w₀ x) := by
  refine (isOpen_simplexInterior n).isClosed_compl.union ?_
  refine Set.Finite.isClosed ?_
  have h1 : ∀ z, Set.Subsingleton {p | p ∈ simplexInterior n ∧ simplexMap X x p = z} :=
    fun z p hp p' hp' => simplexMap_injOn hx hp.1 hp'.1 (hp.2.trans hp'.2.symm)
  refine ((h1 z₀).finite.union (h1 w₀).finite).subset ?_
  rintro p ⟨hp, h | h⟩
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hp, h⟩

theorem continuousOn_prescVal (φ : SSet.toTop.obj X → ℝ) {n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ X.nonDegenerate n)
    (hφ : ∀ k < n, ∀ y : X _⦋k⦌, Continuous (φ ∘ simplexMap X y)) :
    ContinuousOn (prescVal z₀ φ x) (presc z₀ w₀ x) := by
  have hP : Set.Finite
      {p | p ∈ simplexInterior n ∧ (simplexMap X x p = z₀ ∨ simplexMap X x p = w₀)} := by
    have h1 : ∀ z, Set.Subsingleton {p | p ∈ simplexInterior n ∧ simplexMap X x p = z} :=
      fun z p hp p' hp' => simplexMap_injOn hx hp.1 hp'.1 (hp.2.trans hp'.2.symm)
    refine ((h1 z₀).finite.union (h1 w₀).finite).subset ?_
    rintro p ⟨hp, h | h⟩
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  refine ContinuousOn.union_of_isClosed ?_ (hP.continuousOn _)
    (isOpen_simplexInterior n).isClosed_compl hP.isClosed
  refine (continuousOn_boundary x φ hφ).congr fun p hp => ?_
  simp only [prescVal, Function.comp_apply]
  rw [ite_eq_right hp]

/-- One stage of the construction: redefine the function on the open `n`-cells. -/
def step (n : ℕ) (φ : SSet.toTop.obj X → ℝ) (z : SSet.toTop.obj X) : ℝ :=
  if (nf X z).1 = n then extend z₀ w₀ φ (nf X z).2.1 (nf X z).2.2 else φ z

/-- The function after the stages `0, …, n - 1`. -/
def stage (n : ℕ) : SSet.toTop.obj X → ℝ :=
  Nat.rec (motive := fun _ => SSet.toTop.obj X → ℝ) (fun _ => 0) (fun n φ => step z₀ w₀ n φ) n

theorem stage_succ_of_lt {n : ℕ} {z : SSet.toTop.obj X} (h : (nf X z).1 < n) :
    stage z₀ w₀ (n + 1) z = stage z₀ w₀ n z := by
  change step z₀ w₀ n (stage z₀ w₀ n) z = _
  rw [step, ite_eq_right h.ne]

theorem stage_eq_of_le {n : ℕ} {z : SSet.toTop.obj X} (h : (nf X z).1 < n) :
    ∀ j, n ≤ j → stage z₀ w₀ j z = stage z₀ w₀ n z := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [stage_succ_of_lt z₀ w₀ (lt_of_lt_of_le h hj), ih]

theorem stage_comp_simplexMap_of_nonDegenerate {n : ℕ} {x : X _⦋n⦌}
    (hx : x ∈ X.nonDegenerate n)
    (hφ : ∀ k < n, ∀ y : X _⦋k⦌, Continuous (stage z₀ w₀ n ∘ simplexMap X y)) :
    stage z₀ w₀ (n + 1) ∘ simplexMap X x = extend z₀ w₀ (stage z₀ w₀ n) x := by
  funext p
  simp only [Function.comp_apply]
  by_cases hp : p ∈ simplexInterior n
  · change step z₀ w₀ n (stage z₀ w₀ n) _ = _
    rw [step, nf_simplexMap_of_nonDegenerate hx hp, ite_eq_left rfl]
  · rw [stage_succ_of_lt z₀ w₀ (nf_simplexMap_fst_lt x hp),
      extend_eq z₀ w₀ _ x ⟨isClosed_presc z₀ w₀ hx, continuousOn_prescVal z₀ w₀ _ hx hφ⟩
        (Or.inl hp)]
    simp only [prescVal, ite_eq_right hp]

theorem continuous_stage (n : ℕ) :
    ∀ k < n, ∀ y : X _⦋k⦌, Continuous (stage z₀ w₀ n ∘ simplexMap X y) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk y
    obtain ⟨k', σ, hσ, ⟨y', hy'⟩, rfl⟩ := X.exists_nonDegenerate y
    have hk' : k' ≤ n := (SimplexCategory.le_of_epi σ).trans (Nat.lt_succ_iff.1 hk)
    have : stage z₀ w₀ (n + 1) ∘ simplexMap X (X.map σ.op y') =
        (stage z₀ w₀ (n + 1) ∘ simplexMap X y') ∘ Δmap σ := by
      funext q
      simp only [Function.comp_apply, simplexMap_map]
    rw [this]
    refine Continuous.comp ?_ (Δmap σ).continuous
    rcases hk'.lt_or_eq with hlt | rfl
    · have : stage z₀ w₀ (n + 1) ∘ simplexMap X y' = stage z₀ w₀ n ∘ simplexMap X y' := by
        funext q
        exact stage_succ_of_lt z₀ w₀ (lt_of_le_of_lt (nf_simplexMap_fst_le y' q) hlt)
      rw [this]
      exact ih k' hlt y'
    · rw [stage_comp_simplexMap_of_nonDegenerate z₀ w₀ hy' ih]
      exact continuous_extend z₀ w₀ _ y'

/-- The separating function. -/
def sep (z : SSet.toTop.obj X) : ℝ := stage z₀ w₀ ((nf X z).1 + 1) z

theorem continuous_sep : Continuous (sep z₀ w₀) := by
  rw [continuous_iff]
  intro k y
  have : sep z₀ w₀ ∘ simplexMap X y = stage z₀ w₀ (k + 1) ∘ simplexMap X y := by
    funext q
    simp only [Function.comp_apply, sep]
    exact (stage_eq_of_le z₀ w₀ (Nat.lt_succ_self _) (k + 1)
      (Nat.succ_le_succ (nf_simplexMap_fst_le y q))).symm
  rw [this]
  exact continuous_stage z₀ w₀ (k + 1) k (Nat.lt_succ_self k) y

open Classical in
theorem sep_eq (z : SSet.toTop.obj X) (hz : z = z₀ ∨ z = w₀) :
    sep z₀ w₀ z = if z = z₀ then 0 else 1 := by
  obtain ⟨hx, hp, hz'⟩ := nf_spec z
  have key : sep z₀ w₀ z = extend z₀ w₀ (stage z₀ w₀ (nf X z).1) (nf X z).2.1 (nf X z).2.2 := by
    change step z₀ w₀ _ (stage z₀ w₀ _) z = _
    rw [step, ite_eq_left rfl]
  rw [key, extend_eq z₀ w₀ _ _ ⟨isClosed_presc z₀ w₀ hx,
    continuousOn_prescVal z₀ w₀ _ hx (continuous_stage z₀ w₀ _)⟩
      (Or.inr ⟨hp, by rw [hz']; exact hz⟩)]
  simp only [prescVal, ite_eq_left hp, hz']

end Separation

theorem t2Space_toTop (X : SSet.{0}) : T2Space (SSet.toTop.obj X) := by
  refine ⟨fun z w h => separated_by_continuous (continuous_sep z w) ?_⟩
  rw [sep_eq z w z (Or.inl rfl), sep_eq z w w (Or.inr rfl), ite_eq_left rfl, ite_eq_right h.symm]
  norm_num

end
end Submission.Obl.hs304_sset_realization_cw.NormalForms
