-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/Vanishing.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Continuity

/-!
# Cohomological dimension of compact subsets of Euclidean space

`cube_vanish`: in the cube `[-R, R]^N`, every closed set `W` has `H q (L W) = 0` for
`q > N` (constant real coefficients). Proof: induction on the dimension of a coordinate
subspace containing `W`. Mayer-Vietoris along a coordinate hyperplane (whose trace lies in
a smaller coordinate subspace), local vanishing near points (continuity of cohomology), and
a Lebesgue-number bisection of boxes.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

theorem map_comp_apply' {C : Type*} [Category* C] (G : C ⥤ ModuleCat.{0} ℝ) {P Q R : C}
    (f : P ⟶ Q) (g : Q ⟶ R) (x : G.obj P) : G.map g (G.map f x) = G.map (f ≫ g) x := by
  rw [Functor.map_comp]; rfl

/-- In an additive functor to modules, an element of the image of a biproduct
vanishes if both components do. -/
theorem additive_biprod_ext {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    (G : C ⥤ ModuleCat.{0} ℝ) [G.Additive] {P Q : C} (y : G.obj (P ⊞ Q))
    (h₁ : G.map biprod.fst y = 0) (h₂ : G.map biprod.snd y = 0) : y = 0 := by
  have e : G.map (𝟙 (P ⊞ Q)) y = y := by rw [CategoryTheory.Functor.map_id]; rfl
  rw [← biprod.total, G.map_add] at e
  change G.map (biprod.fst ≫ biprod.inl) y + G.map (biprod.snd ≫ biprod.inr) y = y at e
  rw [← map_comp_apply', ← map_comp_apply', h₁, h₂, map_zero, map_zero, add_zero] at e
  exact e.symm

/-- Mayer-Vietoris injectivity: on a closed cover with acyclic intersection in the
previous degree, a class vanishing on both pieces vanishes. -/
theorem mv_H_injective {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (q : ℤ)
    (hz : IsZero ((H (q - 1) X).obj (L (A ∩ B)))) (c : (H q X).obj (L (A ∪ B)))
    (hcA : (H q X).map (res Set.subset_union_left) c = 0)
    (hcB : (H q X).map (res Set.subset_union_right) c = 0) : c = 0 := by
  have hS := mv_shortExact hA hB
  have hf : (H q X).map (mvF A B) c = 0 := by
    apply additive_biprod_ext (H q X)
    · rw [map_comp_apply', mvF, biprod.lift_fst]; exact hcA
    · rw [map_comp_apply', mvF, biprod.lift_snd]; exact hcB
  obtain ⟨x, rfl⟩ := H_exact₁ hS (q - 1) q (by ring) c hf
  have : x = 0 := (ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _
  subst this
  exact map_zero _

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

/-- The compact cube `[-R, R]^N` in `Fin N → ℝ`. -/
def cubeSet (N : ℕ) (R : ℝ) : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)

/-- The cube as an ambient topological space. -/
abbrev Cube (N : ℕ) (R : ℝ) : TopCat.{0} := TopCat.of (cubeSet N R)

scoped instance (N : ℕ) (R : ℝ) : CompactSpace (Cube N R) :=
  isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)

variable {N : ℕ} {R : ℝ}

/-- Restriction of a class to a smaller subset. -/
abbrev rst {X : TopCat.{0}} (q : ℤ) {W W' : Set X} (h : W' ⊆ W) (v : (H q X).obj (L W)) :
    (H q X).obj (L W') := (H q X).map (res h) v

theorem rst_rst {X : TopCat.{0}} (q : ℤ) {W W' W'' : Set X} (h : W' ⊆ W) (h' : W'' ⊆ W')
    (v : (H q X).obj (L W)) : rst q h' (rst q h v) = rst q (h'.trans h) v := by
  rw [rst, rst, map_comp_apply', res_comp]

theorem rst_self {X : TopCat.{0}} (q : ℤ) {W : Set X} (h : W ⊆ W) (v : (H q X).obj (L W)) :
    rst q h v = v := by
  change (H q X).map (res (subset_refl W)) v = v
  rw [res_id, CategoryTheory.Functor.map_id]; rfl

/-- `W` lies in the coordinate subspace where the coordinates outside `I` equal those of `a`. -/
def InSub (I : Finset (Fin N)) (a : Fin N → ℝ) (W : Set (Cube N R)) : Prop :=
  ∀ x ∈ W, ∀ i ∉ I, (x : Fin N → ℝ) i = a i

theorem isZero_L_of_subsingleton {X : TopCat.{0}} [CompactSpace X] [T2Space X] {W : Set X}
    (hW : W.Subsingleton) (q : ℤ) (hq : 0 < q) : IsZero ((H q X).obj (L W)) := by
  rcases hW.eq_empty_or_singleton with rfl | ⟨w, rfl⟩
  · exact (H q X).map_isZero isZero_L_empty
  · exact isZero_H_singleton w q hq.ne'

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {N : ℕ} {R : ℝ}

/-- Cutting along a coordinate hyperplane with acyclic trace in the previous degree:
a class vanishing on both halves vanishes. -/
theorem cut_vanish {W : Set (Cube N R)} (hW : IsClosed W) (i : Fin N) (t : ℝ) (q : ℤ)
    (hlow : IsZero ((H (q - 1) (Cube N R)).obj (L (W ∩ {x | (x : Fin N → ℝ) i = t}))))
    (v : (H q (Cube N R)).obj (L W))
    (h₁ : rst q (Set.inter_subset_left : W ∩ {x | (x : Fin N → ℝ) i ≤ t} ⊆ W) v = 0)
    (h₂ : rst q (Set.inter_subset_left : W ∩ {x | t ≤ (x : Fin N → ℝ) i} ⊆ W) v = 0) : v = 0 := by
  have hc₁ : IsClosed {x : Cube N R | (x : Fin N → ℝ) i ≤ t} :=
    isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have hc₂ : IsClosed {x : Cube N R | t ≤ (x : Fin N → ℝ) i} :=
    isClosed_le continuous_const ((continuous_apply i).comp continuous_subtype_val)
  set A := W ∩ {x : Cube N R | (x : Fin N → ℝ) i ≤ t}
  set B := W ∩ {x : Cube N R | t ≤ (x : Fin N → ℝ) i}
  have hAB : A ∪ B ⊆ W := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hWAB : W ⊆ A ∪ B := fun x hx => (le_total ((x : Fin N → ℝ) i) t).elim
    (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hI : A ∩ B = W ∩ {x | (x : Fin N → ℝ) i = t} := by
    ext x
    simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, h1⟩, -, h2⟩; exact ⟨hx, le_antisymm h1 h2⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨hx, h.le⟩, hx, h.ge⟩
  have hc : rst q hAB v = 0 := by
    apply mv_H_injective (hW.inter hc₁) (hW.inter hc₂) q (by rw [hI]; exact hlow)
    · exact (rst_rst q hAB Set.subset_union_left v).trans h₁
    · exact (rst_rst q hAB Set.subset_union_right v).trans h₂
  have := congrArg (rst q hWAB) hc
  rw [rst_rst, rst_self] at this
  rw [this]
  exact map_zero _

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {N : ℕ} {R : ℝ}

/-- Local vanishing: every positive-degree class dies near each point. -/
theorem local_vanish {W : Set (Cube N R)} (hW : IsClosed W) (q : ℤ) (hq : 0 < q)
    (v : (H q (Cube N R)).obj (L W)) (x : Cube N R) :
    ∃ r > 0, ∀ (W' : Set (Cube N R)) (h : W' ⊆ W), W' ⊆ Metric.closedBall x r →
      rst q h v = 0 := by
  let Z : ℕ → Set (Cube N R) := fun n => W ∩ Metric.closedBall x (1 / ((n : ℝ) + 1))
  have hZ : Antitone Z := by
    intro m n hmn
    apply Set.inter_subset_inter_right
    apply Metric.closedBall_subset_closedBall
    gcongr
  have hZc : ∀ n, IsClosed (Z n) := fun n => hW.inter Metric.isClosed_closedBall
  have hsub : (⋂ n, Z n).Subsingleton := by
    intro y hy z hz
    have hd : ∀ w ∈ ⋂ n, Z n, dist w x = 0 := by
      intro w hw
      apply le_antisymm _ dist_nonneg
      apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have := (Set.mem_iInter.1 hw n).2
      rw [Metric.mem_closedBall] at this
      linarith
    rw [dist_eq_zero.1 (hd y hy), dist_eq_zero.1 (hd z hz)]
  have h0 : Z 0 ⊆ W := Set.inter_subset_left
  obtain ⟨K, hK⟩ := continuity_inj hZ q hZc (rst q h0 v)
    ((ModuleCat.isZero_iff_subsingleton.1 (isZero_L_of_subsingleton hsub q hq)).elim _ _)
  refine ⟨1 / ((K : ℝ) + 1), by positivity, fun W' h hW' => ?_⟩
  have hWK : W' ⊆ Z K := fun w hw => ⟨h hw, hW' hw⟩
  have hKv : rst q (hZ (Nat.zero_le K)) (rst q h0 v) = 0 := hK
  rw [rst_rst] at hKv
  have := congrArg (rst q hWK) hKv
  rw [rst_rst] at this
  exact this.trans (map_zero _)

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {N : ℕ} {R : ℝ}

/-- A closed box in the cube. -/
def Bx (l u : Fin N → ℝ) : Set (Cube N R) :=
  {x | ∀ i, l i ≤ (x : Fin N → ℝ) i ∧ (x : Fin N → ℝ) i ≤ u i}

theorem isClosed_Bx (l u : Fin N → ℝ) : IsClosed (Bx (R := R) l u) := by
  have : Bx (R := R) l u = ⋂ i, ({x : Cube N R | l i ≤ (x : Fin N → ℝ) i} ∩
      {x | (x : Fin N → ℝ) i ≤ u i}) := by
    ext x; simp [Bx, Set.mem_iInter, forall_and]
  rw [this]
  exact isClosed_iInter fun i => (isClosed_le continuous_const
    ((continuous_apply i).comp continuous_subtype_val)).inter
    (isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const)

theorem rst_eq_zero_of_eq {X : TopCat.{0}} (q : ℤ) {S₁ S₂ W : Set X} (e : S₁ = S₂)
    (h₁ : S₁ ⊆ W) (h₂ : S₂ ⊆ W) (v : (H q X).obj (L W)) (h : rst q h₂ v = 0) :
    rst q h₁ v = 0 := by
  subst e; exact h

theorem ceil_half_lt {s c : ℝ} (hc : 0 < c) (hs : c < s) :
    ⌈s / 2 / c⌉₊ < ⌈s / c⌉₊ := by
  have hx : 1 < s / c := (one_lt_div hc).2 hs
  have hm : 2 ≤ ⌈s / c⌉₊ := by
    have := Nat.lt_ceil.2 (by exact_mod_cast hx : ((1 : ℕ) : ℝ) < s / c)
    omega
  have : ⌈s / 2 / c⌉₊ ≤ ⌈s / c⌉₊ - 1 := by
    apply Nat.ceil_le.2
    have h1 : s / c ≤ (⌈s / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ≤ (⌈s / c⌉₊ : ℝ) := by exact_mod_cast hm
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : s / 2 / c = s / c / 2 := by ring
    rw [this]
    linarith
  omega

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {N : ℕ} {R : ℝ}

theorem dist_le_of_Bx {I : Finset (Fin N)} {a : Fin N → ℝ} {W : Set (Cube N R)}
    (hsub : InSub I a W) {l u : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsmall : ∀ i ∈ I, u i - l i ≤ c) {y z : Cube N R} (hy : y ∈ W ∩ Bx l u)
    (hz : z ∈ W ∩ Bx l u) : dist z y ≤ c := by
  rw [Subtype.dist_eq, dist_pi_le_iff hc]
  intro j
  rw [Real.dist_eq]
  by_cases hj : j ∈ I
  · have h1 := hy.2 j; have h2 := hz.2 j; have h3 := hsmall j hj
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [hsub z hz.1 j hj, hsub y hy.1 j hj, sub_self, abs_zero]; exact hc

/-- Bisection with a Lebesgue number: a class that dies near every point and on every
hyperplane cut dies on the whole closed set. -/
theorem box_claim_of_cut [Nonempty (Fin N)] {W : Set (Cube N R)} (hW : IsClosed W) (I : Finset (Fin N))
    (a : Fin N → ℝ) (hsub : InSub I a W) (q : ℤ) (hq : 0 < q)
    (hcut : ∀ (l u : Fin N → ℝ) (i : Fin N), i ∈ I → ∀ (t : ℝ)
      (z : (H q (Cube N R)).obj (L (W ∩ Bx l u))),
      rst q (Set.inter_subset_left : (W ∩ Bx l u) ∩ {x | (x : Fin N → ℝ) i ≤ t} ⊆ W ∩ Bx l u) z = 0 →
      rst q (Set.inter_subset_left : (W ∩ Bx l u) ∩ {x | t ≤ (x : Fin N → ℝ) i} ⊆ W ∩ Bx l u) z = 0 → z = 0)
    (v : (H q (Cube N R)).obj (L W)) : v = 0 := by
  choose r hr hLV using fun x => local_vanish hW q hq v x
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hW.isCompact
    (c := fun x => Metric.ball x (r x)) (fun x => Metric.isOpen_ball)
    (fun y _ => Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (hr y)⟩)
  set c := δ / 2 with hcdef
  have hc : 0 < c := by positivity
  let μ : (Fin N → ℝ) → (Fin N → ℝ) → ℕ := fun l u => ∑ i ∈ I, ⌈(u i - l i) / c⌉₊
  have small : ∀ l u : Fin N → ℝ, (∀ i ∈ I, u i - l i ≤ c) →
      rst q (Set.inter_subset_left : W ∩ Bx l u ⊆ W) v = 0 := by
    intro l u hs
    by_cases hne : (W ∩ Bx l u).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, hx⟩ := hleb y hy.1
      apply hLV x
      intro z hz
      have hzy := dist_le_of_Bx hsub hc.le hs hy hz
      have : z ∈ Metric.ball y δ := by rw [Metric.mem_ball]; linarith
      exact Metric.ball_subset_closedBall (hx this)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hz : IsZero ((H q (Cube N R)).obj (L (W ∩ Bx l u))) := by
        rw [hne]; exact (H q _).map_isZero isZero_L_empty
      exact (ModuleCat.isZero_iff_subsingleton.1 hz).elim _ _
  have claim : ∀ n : ℕ, ∀ l u : Fin N → ℝ, μ l u ≤ n →
      rst q (Set.inter_subset_left : W ∩ Bx l u ⊆ W) v = 0 := by
    intro n
    induction n with
    | zero =>
      intro l u hμ
      apply small
      intro i hi
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ⌈(u i - l i) / c⌉₊ := Nat.ceil_pos.2 (div_pos (by linarith) hc)
      have hle : ⌈(u i - l i) / c⌉₊ ≤ μ l u :=
        Finset.single_le_sum (f := fun j => ⌈(u j - l j) / c⌉₊) (fun _ _ => Nat.zero_le _) hi
      omega
    | succ m ih =>
      intro l u hμ
      by_cases hs : ∀ i ∈ I, u i - l i ≤ c
      · exact small l u hs
      push Not at hs
      obtain ⟨i, hi, hlt⟩ := hs
      set t := (l i + u i) / 2 with ht
      set u₁ := Function.update u i t
      set l₂ := Function.update l i t
      have hhalf₁ : u₁ i - l i = (u i - l i) / 2 := by simp [u₁, ht]; ring
      have hhalf₂ : u i - l₂ i = (u i - l i) / 2 := by simp [l₂, ht]; ring
      have hμ₁ : μ l u₁ ≤ m := by
        have : μ l u₁ < μ l u := by
          apply Finset.sum_lt_sum
          · intro j _
            by_cases hj : j = i
            · subst hj; rw [hhalf₁]; exact (ceil_half_lt hc hlt).le
            · simp [u₁, Function.update_of_ne hj]
          · exact ⟨i, hi, by rw [hhalf₁]; exact ceil_half_lt hc hlt⟩
        omega
      have hμ₂ : μ l₂ u ≤ m := by
        have : μ l₂ u < μ l u := by
          apply Finset.sum_lt_sum
          · intro j _
            by_cases hj : j = i
            · subst hj; rw [hhalf₂]; exact (ceil_half_lt hc hlt).le
            · simp [l₂, Function.update_of_ne hj]
          · exact ⟨i, hi, by rw [hhalf₂]; exact ceil_half_lt hc hlt⟩
        omega
      have hti : t ≤ u i := by rw [ht]; linarith
      have hti' : l i ≤ t := by rw [ht]; linarith
      have e₁ : (W ∩ Bx l u) ∩ {x | (x : Fin N → ℝ) i ≤ t} = W ∩ Bx l u₁ := by
        ext x
        simp only [Bx, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxW, hxB⟩, hxt⟩
          refine ⟨hxW, fun j => ?_⟩
          by_cases hj : j = i
          · subst hj; simp only [u₁, Function.update_self]; exact ⟨(hxB j).1, hxt⟩
          · simp only [u₁, Function.update_of_ne hj]; exact hxB j
        · rintro ⟨hxW, hxB⟩
          have hxi := hxB i
          simp only [u₁, Function.update_self] at hxi
          refine ⟨⟨hxW, fun j => ?_⟩, hxi.2⟩
          by_cases hj : j = i
          · subst hj; exact ⟨hxi.1, hxi.2.trans hti⟩
          · have := hxB j; simp only [u₁, Function.update_of_ne hj] at this; exact this
      have e₂ : (W ∩ Bx l u) ∩ {x | t ≤ (x : Fin N → ℝ) i} = W ∩ Bx l₂ u := by
        ext x
        simp only [Bx, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxW, hxB⟩, hxt⟩
          refine ⟨hxW, fun j => ?_⟩
          by_cases hj : j = i
          · subst hj; simp only [l₂, Function.update_self]; exact ⟨hxt, (hxB j).2⟩
          · simp only [l₂, Function.update_of_ne hj]; exact hxB j
        · rintro ⟨hxW, hxB⟩
          have hxi := hxB i
          simp only [l₂, Function.update_self] at hxi
          refine ⟨⟨hxW, fun j => ?_⟩, hxi.1⟩
          by_cases hj : j = i
          · subst hj; exact ⟨hti'.trans hxi.1, hxi.2⟩
          · have := hxB j; simp only [l₂, Function.update_of_ne hj] at this; exact this
      apply hcut l u i hi t
      · rw [rst_rst]
        exact rst_eq_zero_of_eq q e₁ _ _ v (ih l u₁ hμ₁)
      · rw [rst_rst]
        exact rst_eq_zero_of_eq q e₂ _ _ v (ih l₂ u hμ₂)
  let l₀ : Fin N → ℝ := fun _ => -R
  let u₀ : Fin N → ℝ := fun _ => R
  have e₀ : W = W ∩ Bx l₀ u₀ := by
    ext x
    simp only [Set.mem_inter_iff, iff_self_and]
    intro _ j
    exact x.2 j (Set.mem_univ j)
  have := rst_eq_zero_of_eq q e₀ (subset_refl W) Set.inter_subset_left v
    (claim (μ l₀ u₀) l₀ u₀ le_rfl)
  rwa [rst_self] at this

/-- Compatibility with x0898's name for the same bisection extraction. -/
alias box_claim_of_cut_vanish := box_claim_of_cut

/-- The cohomological-dimension specialization of the bisection argument. -/
theorem box_claim [Nonempty (Fin N)] {W : Set (Cube N R)} (hW : IsClosed W) (I : Finset (Fin N))
    (a : Fin N → ℝ) (hsub : InSub I a W) (q : ℤ) (hq : 0 < q)
    (hlow : ∀ (W' : Set (Cube N R)), W' ⊆ W → IsClosed W' → ∀ i ∈ I, ∀ t : ℝ,
      IsZero ((H (q - 1) (Cube N R)).obj (L (W' ∩ {x | (x : Fin N → ℝ) i = t}))))
    (v : (H q (Cube N R)).obj (L W)) : v = 0 :=
  box_claim_of_cut hW I a hsub q hq (fun l u i hi t z =>
    cut_vanish (hW.inter (isClosed_Bx l u)) i t q
      (hlow _ Set.inter_subset_left (hW.inter (isClosed_Bx l u)) i hi t) z) v

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {N : ℕ} {R : ℝ}

/-- Closed sets in a `k`-dimensional coordinate subspace have no cohomology above `k`. -/
theorem dim_vanish (k : ℕ) : ∀ (I : Finset (Fin N)), I.card ≤ k → ∀ (a : Fin N → ℝ)
    (W : Set (Cube N R)), IsClosed W → InSub I a W → ∀ q : ℤ, (k : ℤ) < q →
      IsZero ((H q (Cube N R)).obj (L W)) := by
  induction k with
  | zero =>
    intro I hI a W hW hsub q hq
    have hI0 : I = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hI0
    apply isZero_L_of_subsingleton _ q (by exact_mod_cast hq)
    intro x hx y hy
    apply Subtype.ext
    funext j
    rw [hsub x hx j (Finset.notMem_empty j), hsub y hy j (Finset.notMem_empty j)]
  | succ k ih =>
    intro I hI a W hW hsub q hq
    by_cases hI' : I.card ≤ k
    · exact ih I hI' a W hW hsub q (by push_cast at hq ⊢; omega)
    have hcard : I.card = k + 1 := by omega
    obtain ⟨i₀, hi₀⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    have : Nonempty (Fin N) := ⟨i₀⟩
    have hlow : ∀ (W' : Set (Cube N R)), W' ⊆ W → IsClosed W' → ∀ i ∈ I, ∀ t : ℝ,
        IsZero ((H (q - 1) (Cube N R)).obj (L (W' ∩ {x | (x : Fin N → ℝ) i = t}))) := by
      intro W' hW'W hW' i hi t
      apply ih (I.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) (Function.update a i t)
      · exact hW'.inter (isClosed_eq ((continuous_apply i).comp continuous_subtype_val)
          continuous_const)
      · intro x hx j hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact hx.2
        · rw [Function.update_of_ne hji]
          exact hsub x (hW'W hx.1) j (fun hjI => hj (Finset.mem_erase.2 ⟨hji, hjI⟩))
      · push_cast at hq ⊢; omega
    rw [ModuleCat.isZero_iff_subsingleton]
    constructor
    intro v w
    rw [box_claim hW I a hsub q (by push_cast at hq; omega) hlow v,
      box_claim hW I a hsub q (by push_cast at hq; omega) hlow w]

/-- Every closed subset of the cube `[-R, R]^N` has no cohomology above degree `N`. -/
theorem cube_vanish (W : Set (Cube N R)) (hW : IsClosed W) (q : ℤ) (hq : (N : ℤ) < q) :
    IsZero ((H q (Cube N R)).obj (L W)) :=
  dim_vanish N Finset.univ (by simp) 0 W hW (fun _ _ j hj => absurd (Finset.mem_univ j) hj) q hq

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
