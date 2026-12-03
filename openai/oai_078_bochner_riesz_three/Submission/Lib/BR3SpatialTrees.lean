import Mathlib
import Submission.Lib.BR3ABCEnergy
import Submission.Lib.BR3PacketPreparation.BufferedGrid

/-!
Spatial tree comparison, buffering and Frostman direction-scale selection.
Adapted from: here:o119
The generic tree-mass estimates originate in session x0430, TreeMass.lean,
commit b52190a. The remaining partition, affine, buffering, heavy-path and
rounded-label adapters were written by session x0428 on this obligation.
-/

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

open Finset

section Partitions

variable {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

/-- The occupied partition cell containing a given point. -/
def cell (U : Finset X) (q : X → Y) (x : X) : Finset X :=
  U.filter (fun z => q z = q x)

/-- All occupied cells of this partition have the same population. -/
def UniformOn (U : Finset X) (q : X → Y) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, (cell U q x).card = (cell U q y).card

/-- Uniformity identifies total population with occupied cells times cell population. -/
theorem uniformOn_card (U : Finset X) (q : X → Y) (h : UniformOn U q)
    {x : X} (hx : x ∈ U) :
    (U.image q).card * (cell U q x).card = U.card := by
  rw [card_eq_sum_card_image q U]
  symm
  apply sum_const_nat
  intro c hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  exact h y hy x hx

/-- A fine cell belongs to a single coarse cell. -/
theorem cell_subset_of_nested (U : Finset X) (p : X → Y) (q : X → Z)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y)
    {x : X} (hx : x ∈ U) : cell U q x ⊆ cell U p x := by
  intro y hy
  obtain ⟨hyU,hyq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyU,hnest y hyU x hx hyq⟩

/-- Restricting to a coarse cell does not alter any of its occupied fine cells. -/
theorem cell_cell_of_nested (U : Finset X) (p : X → Y) (q : X → Z)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y)
    {x y : X} (hy : y ∈ cell U p x) :
    cell (cell U p x) q y = cell U q y := by
  ext z
  simp only [cell, mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · intro hz
    exact ⟨⟨hz.1,(hnest z hz.1 y (mem_filter.mp hy).1 hz.2).trans
      (mem_filter.mp hy).2⟩,hz.2⟩

/-- A uniform partition stays uniform within a coarser occupied cell. -/
theorem uniformOn_cell (U : Finset X) (p : X → Y) (q : X → Z)
    (h : UniformOn U q)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y)
    (x : X) : UniformOn (cell U p x) q := by
  intro y hy z hz
  rw [cell_cell_of_nested U p q hnest hy, cell_cell_of_nested U p q hnest hz]
  exact h y (mem_filter.mp hy).1 z (mem_filter.mp hz).1

/-- The number of fine children times their population is their parent's population. -/
theorem children_card_mul (U : Finset X) (p : X → Y) (q : X → Z)
    (h : UniformOn U q)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y)
    {x : X} (hx : x ∈ U) :
    ((cell U p x).image q).card * (cell U q x).card = (cell U p x).card := by
  have hxcell : x ∈ cell U p x := mem_filter.mpr ⟨hx,rfl⟩
  simpa only [cell_cell_of_nested U p q hnest hxcell] using
    uniformOn_card (cell U p x) q (uniformOn_cell U p q h hnest x) hxcell

/-- Exact uniformity at two nested levels gives the same child count at every parent. -/
theorem uniform_children_card (U : Finset X) (p : X → Y) (q : X → Z)
    (hp : UniformOn U p) (hq : UniformOn U q)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ((cell U p x).image q).card = ((cell U p y).image q).card := by
  have hxpos : 0 < (cell U q x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  apply Nat.eq_of_mul_eq_mul_right hxpos
  calc
    _ = (cell U p x).card := children_card_mul U p q hq hnest hx
    _ = (cell U p y).card := hp x hx y hy
    _ = _ := by
      rw [hq x hx y hy]
      exact (children_card_mul U p q hq hnest hy).symm

/-- Total occupied-cell counts multiply by the common number of children. -/
theorem uniformOn_image_card_mul_children (U : Finset X) (p : X → Y) (q : X → Z)
    (hp : UniformOn U p) (hq : UniformOn U q)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x = q y → p x = p y)
    {x : X} (hx : x ∈ U) :
    (U.image q).card = (U.image p).card * ((cell U p x).image q).card := by
  have hxpos : 0 < (cell U q x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  apply Nat.eq_of_mul_eq_mul_right hxpos
  calc
    _ = U.card := uniformOn_card U q hq hx
    _ = (U.image p).card * (cell U p x).card := (uniformOn_card U p hp hx).symm
    _ = _ := by rw [← children_card_mul U p q hq hnest hx, Nat.mul_assoc]

/-- A subset retaining a fraction of a uniform population retains that fraction
of its occupied cells, without needing to be uniform itself. -/
theorem uniformOn_image_retention (U V : Finset X) (q : X → Y)
    (hU : U.Nonempty) (hV : V ⊆ U) (hreg : UniformOn U q)
    {θ : ℝ} (hret : θ * U.card ≤ (V.card : ℝ)) :
    θ * (U.image q).card ≤ ((V.image q).card : ℝ) := by
  classical
  obtain ⟨x,hx⟩ := hU
  let m := (cell U q x).card
  have hm : (0 : ℝ) < m := by
    change (0 : ℝ) < (cell U q x).card
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have htotal : ((U.image q).card : ℝ) * m = U.card := by
    exact_mod_cast uniformOn_card U q hreg hx
  have hVcard : V.card ≤ (V.image q).card * m := by
    rw [card_eq_sum_card_image q V]
    calc
      _ ≤ ∑ _j ∈ V.image q, m := by
        apply sum_le_sum
        intro j hj
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
        calc
          _ ≤ (cell U q y).card := card_le_card (fun z hz =>
            mem_filter.mpr ⟨hV (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
          _ = m := hreg y (hV hy) x hx
      _ = _ := by simp
  have hVcardR : (V.card : ℝ) ≤ ((V.image q).card : ℝ) * m := by exact_mod_cast hVcard
  apply (mul_le_mul_iff_left₀ hm).mp
  calc
    (θ * (U.image q).card) * (m : ℝ) = θ * U.card := by rw [mul_assoc, htotal]
    _ ≤ V.card := hret
    _ ≤ (V.image q).card * (m : ℝ) := hVcardR

/-- Retaining a fraction of a regular set loses at most its logarithm at every prefix. -/
theorem uniformOn_log_image_retention (U V : Finset X) (q : X → Y)
    (hU : U.Nonempty) (hV : V ⊆ U) (hreg : UniformOn U q)
    {θ : ℝ} (hθ : 0 < θ) (hret : θ * U.card ≤ (V.card : ℝ)) :
    Real.log ((U.image q).card : ℝ) + Real.log θ ≤
      Real.log ((V.image q).card : ℝ) := by
  classical
  have hq : (0 : ℝ) < (U.image q).card := Nat.cast_pos.mpr (hU.image q).card_pos
  have hlog := Real.log_le_log (mul_pos hθ hq)
    (uniformOn_image_retention U V q hU hV hreg hret)
  rw [Real.log_mul hθ.ne' hq.ne'] at hlog
  linarith

end Partitions

end Submission.Lib.BR3SpatialTrees

/-!
# Mass of sets with few children in a spread tree measure

Let `cell j : α → β` be nested cell maps, where level `j+1` refines level `j`, and let
`ν` be a nonnegative weight on a finite set `Z`. Suppose that at level `j+1` every child
cell carries at most `p j` times the mass of its parent. If a set `S ⊆ Z` meets at most
`R j` children of each parent cell at level `j+1`, then

  `ν(S) ≤ ν(Z) * ∏_{j<n} min 1 (R j * p j)`.

In the ABC reduction `ν` is the law of a sum of independent rounded dilates; its
conditional child masses are small at levels where some summand branches heavily. `S` is
the near-atomic regular set produced by an inverse theorem. The bound forces such a set to
branch at almost every heavy level.
-/

namespace Submission.Lib.BR3SpatialTrees

open Finset

variable {α β : Type*} [DecidableEq β]

/-- Mass of the level-`j` cells meeting `S`. -/
noncomputable def cellMass (Z : Finset α) (ν : α → ℝ) (cell : ℕ → α → β)
    (S : Finset α) (j : ℕ) : ℝ :=
  ∑ v ∈ S.image (cell j), ∑ z ∈ Z.filter (fun z => cell j z = v), ν z

omit [DecidableEq β] in
/-- `S` is covered by its cells, so its mass is at most the mass of those cells. -/
theorem mass_le_cellMass [DecidableEq β] (Z : Finset α) (ν : α → ℝ) (hν : ∀ z, 0 ≤ ν z)
    (cell : ℕ → α → β) (S : Finset α) (hSZ : S ⊆ Z) (j : ℕ) :
    ∑ z ∈ S, ν z ≤ cellMass Z ν cell S j := by
  classical
  unfold cellMass
  rw [← sum_biUnion (fun v _ w _ hvw => by
      simp only [Function.onFun]
      exact disjoint_filter.mpr fun z _ h1 h2 => hvw (h1.symm.trans h2))]
  apply sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact mem_biUnion.mpr ⟨cell j z, mem_image_of_mem _ hz, mem_filter.mpr ⟨hSZ hz, rfl⟩⟩
  · intro z _ _; exact hν z

/-- One refinement step: `cellMass (j+1) ≤ min 1 (R * p) * cellMass j`. -/
theorem cellMass_succ_le (Z : Finset α) (ν : α → ℝ) (hν : ∀ z, 0 ≤ ν z)
    (cell : ℕ → α → β) (j : ℕ)
    -- level `j+1` refines level `j`
    (hnest : ∀ z w, cell (j + 1) z = cell (j + 1) w → cell j z = cell j w)
    (S : Finset α) (hSZ : S ⊆ Z) (R p : ℝ) (hp : 0 ≤ p)
    -- each child cell has at most `p` times its parent's mass
    (hchild : ∀ z ∈ Z, ∑ w ∈ Z.filter (fun w => cell (j + 1) w = cell (j + 1) z), ν w ≤
      p * ∑ w ∈ Z.filter (fun w => cell j w = cell j z), ν w)
    -- `S` meets at most `R` children of each parent
    (hbranch : ∀ z ∈ S, (((S.filter (fun w => cell j w = cell j z)).image (cell (j + 1))).card : ℝ) ≤ R) :
    cellMass Z ν cell S (j + 1) ≤ min 1 (R * p) * cellMass Z ν cell S j := by
  classical
  unfold cellMass
  -- group the level-`(j+1)` cells of `S` by their parent
  set P := S.image (cell j) with hP
  set Q := S.image (cell (j + 1)) with hQ
  -- parent of a child cell value, via any representative in `S`
  have hQeq : Q = P.biUnion (fun u => (S.filter (fun w => cell j w = u)).image (cell (j + 1))) := by
    ext v
    simp only [hQ, hP, mem_image, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨cell j z, ⟨z, hz, rfl⟩, z, ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨_, _, z, ⟨hz, _⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  have hdisj : (P : Set β).PairwiseDisjoint
      (fun u => (S.filter (fun w => cell j w = u)).image (cell (j + 1))) := by
    intro u _ u' _ huu'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    obtain ⟨z', hz', hzz'⟩ := mem_image.mp hv'
    obtain ⟨_, hzu⟩ := mem_filter.mp hz
    obtain ⟨_, hz'u'⟩ := mem_filter.mp hz'
    exact huu' (hzu.symm.trans ((hnest z' z hzz').symm.trans hz'u'))
  have hgroup : ∑ v ∈ Q, ∑ z ∈ Z.filter (fun z => cell (j + 1) z = v), ν z =
      ∑ u ∈ P, ∑ v ∈ (S.filter (fun w => cell j w = u)).image (cell (j + 1)),
        ∑ z ∈ Z.filter (fun z => cell (j + 1) z = v), ν z := by
    rw [hQeq, sum_biUnion hdisj]
  rw [hgroup, mul_sum]
  apply sum_le_sum
  intro u hu
  obtain ⟨z0, hz0S, rfl⟩ := mem_image.mp hu
  set parentMass := ∑ z ∈ Z.filter (fun z => cell j z = cell j z0), ν z with hpm
  set kids := (S.filter (fun w => cell j w = cell j z0)).image (cell (j + 1)) with hkids
  have hpm0 : 0 ≤ parentMass := sum_nonneg fun z _ => hν z
  -- bound 1: children are disjoint subsets of the parent
  have hb1 : ∑ v ∈ kids, ∑ z ∈ Z.filter (fun z => cell (j + 1) z = v), ν z ≤ parentMass := by
    rw [← sum_biUnion (fun v _ w _ hvw => by
        simp only [Function.onFun]
        exact disjoint_filter.mpr fun z _ h1 h2 => hvw (h1.symm.trans h2))]
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨v, hv, hzv⟩ := mem_biUnion.mp hz
      obtain ⟨hzZ, hzc⟩ := mem_filter.mp hzv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨_, hwj⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hzZ, (hnest z w hzc).trans hwj⟩
    · intro z _ _; exact hν z
  -- bound 2: at most `R` children, each of mass at most `p * parentMass`
  have hb2 : ∑ v ∈ kids, ∑ z ∈ Z.filter (fun z => cell (j + 1) z = v), ν z ≤
      R * p * parentMass := by
    calc ∑ v ∈ kids, ∑ z ∈ Z.filter (fun z => cell (j + 1) z = v), ν z
        ≤ ∑ _v ∈ kids, p * parentMass := by
          apply sum_le_sum
          intro v hv
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
          obtain ⟨hwS, hwj⟩ := mem_filter.mp hw
          have := hchild w (hSZ hwS)
          rw [hpm]
          have heq : Z.filter (fun z => cell j z = cell j w) =
              Z.filter (fun z => cell j z = cell j z0) := by
            ext x; simp only [mem_filter]; rw [hwj]
          rw [heq] at this
          exact this
      _ = kids.card * (p * parentMass) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ R * (p * parentMass) := by
          apply mul_le_mul_of_nonneg_right (hbranch z0 hz0S) (by positivity)
      _ = R * p * parentMass := by ring
  rcases le_total 1 (R * p) with h | h
  · rw [min_eq_left h, one_mul]; exact hb1
  · rw [min_eq_right h]; exact hb2

/-- **Mass of a near-atomic set.** Iterating `cellMass_succ_le` over `n` refinement
steps gives `ν(S) ≤ cellMass 0 * ∏_{j<n} min 1 (R j * p j)`. -/
theorem mass_le_prod (Z : Finset α) (ν : α → ℝ) (hν : ∀ z, 0 ≤ ν z)
    (cell : ℕ → α → β)
    (hnest : ∀ j z w, cell (j + 1) z = cell (j + 1) w → cell j z = cell j w)
    (S : Finset α) (hSZ : S ⊆ Z) (R p : ℕ → ℝ) (hR : ∀ j, 0 ≤ R j) (hp : ∀ j, 0 ≤ p j)
    (hchild : ∀ j, ∀ z ∈ Z, ∑ w ∈ Z.filter (fun w => cell (j + 1) w = cell (j + 1) z), ν w ≤
      p j * ∑ w ∈ Z.filter (fun w => cell j w = cell j z), ν w)
    (hbranch : ∀ j, ∀ z ∈ S,
      (((S.filter (fun w => cell j w = cell j z)).image (cell (j + 1))).card : ℝ) ≤ R j) :
    ∀ n, ∑ z ∈ S, ν z ≤ cellMass Z ν cell S 0 * ∏ j ∈ range n, min 1 (R j * p j) := by
  intro n
  have key : ∀ n, cellMass Z ν cell S n ≤
      cellMass Z ν cell S 0 * ∏ j ∈ range n, min 1 (R j * p j) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep := cellMass_succ_le Z ν hν cell k (hnest k) S hSZ (R k) (p k) (hp k)
        (hchild k) (hbranch k)
      rw [prod_range_succ]
      have hmin : 0 ≤ min 1 (R k * p k) :=
        le_min zero_le_one (mul_nonneg (hR k) (hp k))
      calc cellMass Z ν cell S (k + 1) ≤ min 1 (R k * p k) * cellMass Z ν cell S k := hstep
        _ ≤ min 1 (R k * p k) * (cellMass Z ν cell S 0 * ∏ j ∈ range k, min 1 (R j * p j)) :=
            mul_le_mul_of_nonneg_left ih hmin
        _ = _ := by ring
  exact (mass_le_cellMass Z ν hν cell S hSZ n).trans (key n)

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- Bounding each parent's children bounds a subset's total number of children. -/
theorem image_card_le_parents_mul_branch {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (S V : Finset X) (hV : V ⊆ S) (p : X → Y) (q : X → Z) (R : ℕ)
    (hbranch : ∀ x ∈ S, ((S.filter (fun y => p y=p x)).image q).card ≤ R) :
    (V.image q).card ≤ (V.image p).card*R := by
  classical
  let F := fun i => (S.filter (fun y => p y=i)).image q
  have hs : V.image q ⊆ (V.image p).biUnion F := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨p x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hV hx,rfl⟩,rfl⟩⟩
  calc
    _ ≤ ((V.image p).biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ i ∈ V.image p, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ V.image p, R := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact hbranch x (hV hx)
    _ = _ := by simp

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- The cells meeting a subset carry at most the whole ambient mass. -/
theorem cellMass_le_total {X Y : Type*} [DecidableEq Y]
    (Z : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (q : ℕ → X → Y) (V : Finset X) (j : ℕ) :
    cellMass Z w q V j ≤ ∑ x ∈ Z, w x := by
  classical
  unfold cellMass
  rw [← Finset.sum_biUnion (fun a _ b _ hab => by
    simp only [Function.onFun]
    exact Finset.disjoint_filter.mpr (fun x _ ha hb => hab (ha.symm.trans hb)))]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨a,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx).1
  · intro x _ _; exact hw x

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- A positive affine grid on the line. -/
noncomputable def affineGrid (u v : ℝ) (x : ℝ) : ℤ := ⌊u*x+v⌋

/-- A cell of one affine grid meets at most `M+1` cells of a second grid when
the second grid is at most `M` times finer. -/
theorem affineGrid_cell_image_card (U : Finset ℝ) {u v s t : ℝ}
    (hu : 0 < u) (hs : 0 ≤ s) (M : ℕ) (hscale : s ≤ M*u) (i : ℤ)
    (hU : ∀ x ∈ U, affineGrid u v x=i) :
    (U.image (affineGrid s t)).card ≤ M+1 := by
  classical
  let r := s/u
  let a := r*((i : ℝ)-v)+t
  have hr : 0 ≤ r := div_nonneg hs hu.le
  have hrM : r ≤ M := (div_le_iff₀ hu).mpr hscale
  have hmem : ∀ x ∈ U, affineGrid s t x ∈ Finset.Icc (⌊a⌋ : ℤ) (⌊a⌋+M) := by
    intro x hx
    have hxlo := Int.floor_le (u*x+v)
    have hxhi := Int.lt_floor_add_one (u*x+v)
    change ((affineGrid u v x : ℤ) : ℝ) ≤ u*x+v at hxlo
    change u*x+v < ((affineGrid u v x : ℤ) : ℝ)+1 at hxhi
    rw [hU x hx] at hxlo hxhi
    have he : s*x+t=a+r*(u*x+v-i) := by
      dsimp only [a,r]
      field_simp
      ring
    have hlo : a ≤ s*x+t := by rw [he]; nlinarith [mul_nonneg hr (sub_nonneg.mpr hxlo)]
    have hhi : s*x+t ≤ a+(M : ℝ) := by
      rw [he]
      have h := mul_le_mul_of_nonneg_left (show u*x+v-(i : ℝ) ≤ 1 by linarith) hr
      nlinarith
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.floor_mono hlo
    · have h := Int.floor_mono hhi
      simpa only [affineGrid,Int.floor_add_natCast] using h
  have hc := Finset.card_le_card (show U.image (affineGrid s t) ⊆
      Finset.Icc (⌊a⌋ : ℤ) (⌊a⌋+M) from fun j hj => by
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj; exact hmem x hx)
  rw [Int.card_Icc] at hc
  omega

/-- Comparing two affine grids costs only their relative mesh ratio in occupied
cell counts, uniformly in their origins. -/
theorem affineGrid_image_card_le (U : Finset ℝ) {u v s t : ℝ}
    (hu : 0 < u) (hs : 0 ≤ s) (M : ℕ) (hscale : s ≤ M*u) :
    (U.image (affineGrid s t)).card ≤ (M+1)*(U.image (affineGrid u v)).card := by
  classical
  let F := fun i => (U.filter (fun x => affineGrid u v x=i)).image (affineGrid s t)
  have hs' : U.image (affineGrid s t) ⊆ (U.image (affineGrid u v)).biUnion F := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨affineGrid u v x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
  have hc := (Finset.card_le_card hs').trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ i ∈ U.image (affineGrid u v), (F i).card := hc
    _ ≤ ∑ i ∈ U.image (affineGrid u v), (M+1) := by
      apply Finset.sum_le_sum
      intro i _
      exact affineGrid_cell_image_card _ hu hs M hscale i
        (fun x hx => (Finset.mem_filter.mp hx).2)
    _ = _ := by simp [mul_comm]

/-- An affine image of one parent, restricted to a second tree, has controlled
branching even when the two parent and child meshes do not agree. -/
theorem affineGrid_intersection_branch (B S : Finset ℝ)
    {u₀ u₁ s₀ s₁ c z : ℝ} (hu₀ : 0 < u₀) (hs₁ : 0 < s₁) (hc : 0 < c)
    (hs₀ : 0 ≤ s₀) (hu₁ : 0 ≤ u₁) (M₀ M₁ R : ℕ)
    (hparent : s₀*c ≤ M₀*u₀) (hchild : u₁ ≤ M₁*(s₁*c))
    (hS : ∀ x ∈ S, ((S.filter (fun y => affineGrid s₀ 0 y=affineGrid s₀ 0 x)).image
      (affineGrid s₁ 0)).card ≤ R) (x : ℝ) :
    (((B.filter (fun b => c*b+z ∈ S)).filter
      (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)).image (affineGrid u₁ 0)).card ≤
        (M₀+1)*(M₁+1)*R := by
  classical
  let U := (B.filter (fun b => c*b+z ∈ S)).filter
    (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)
  let V := U.image (fun b => c*b+z)
  have hVS : V ⊆ S := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have hpar : (V.image (affineGrid s₀ 0)).card ≤ M₀+1 := by
    have h := affineGrid_cell_image_card U hu₀ (mul_nonneg hs₀ hc.le) M₀ hparent
      (affineGrid u₀ 0 x) (fun b hb => (Finset.mem_filter.mp hb).2) (t := s₀*z)
    have heq : V.image (affineGrid s₀ 0)=U.image (affineGrid (s₀*c) (s₀*z)) := by
      dsimp only [V]
      rw [Finset.image_image]
      apply Finset.image_congr
      intro b _
      dsimp only [Function.comp_def,affineGrid]
      congr 1
      ring
    rw [heq]
    exact h
  have hfine := image_card_le_parents_mul_branch S V hVS (affineGrid s₀ 0) (affineGrid s₁ 0) R hS
  have hback := affineGrid_image_card_le U (mul_pos hs₁ hc) hu₁ M₁ hchild
    (v := s₁*z) (t := 0)
  have heq : U.image (affineGrid (s₁*c) (s₁*z))=V.image (affineGrid s₁ 0) := by
    dsimp only [V]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro b _
    dsimp only [Function.comp_def,affineGrid]
    congr 1
    ring
  rw [heq] at hback
  change (U.image (affineGrid u₁ 0)).card ≤ _
  calc
    _ ≤ (M₁+1)*(V.image (affineGrid s₁ 0)).card := hback
    _ ≤ (M₁+1)*((V.image (affineGrid s₀ 0)).card*R) := Nat.mul_le_mul_left _ hfine
    _ ≤ (M₁+1)*((M₀+1)*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R hpar)
    _ = (M₀+1)*(M₁+1)*R := by ring

/-- The carry-robust mass estimate for two different mesh sequences and an
arbitrary positive dilation. Mesh discrepancies appear only through `M`. -/
theorem affine_tree_mass_le_prod (B S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (u s : ℕ → ℝ) (hu : ∀ j, 0 < u j) (hs : ∀ j, 0 < s j)
    (hnest : ∀ j x y, affineGrid (u (j+1)) 0 x=affineGrid (u (j+1)) 0 y →
      affineGrid (u j) 0 x=affineGrid (u j) 0 y)
    (R M : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hchild : ∀ j, ∀ x ∈ B,
      ∑ y ∈ B.filter (fun y => affineGrid (u (j+1)) 0 y=affineGrid (u (j+1)) 0 x), w y ≤
      p j * ∑ y ∈ B.filter (fun y => affineGrid (u j) 0 y=affineGrid (u j) 0 x), w y)
    (hS : ∀ j, ∀ x ∈ S, ((S.filter (fun y => affineGrid (s j) 0 y=affineGrid (s j) 0 x)).image
      (affineGrid (s (j+1)) 0)).card ≤ R j)
    {c : ℝ} (hc : 0 < c)
    (hparent : ∀ j, s j*c ≤ M j*u j) (hchildscale : ∀ j, u (j+1) ≤ M j*(s (j+1)*c))
    (z : ℝ) (n : ℕ) :
    ∑ x ∈ B.filter (fun x => c*x+z ∈ S), w x ≤
      (∑ x ∈ B, w x) * ∏ j ∈ Finset.range n,
        min 1 (((M j : ℝ)+1)^2*(R j : ℝ)*p j) := by
  classical
  let V := B.filter (fun x => c*x+z ∈ S)
  have hb : ∀ j, ∀ x ∈ V,
      (((V.filter (fun y => affineGrid (u j) 0 y=affineGrid (u j) 0 x)).image
        (affineGrid (u (j+1)) 0)).card : ℝ) ≤ ((M j : ℝ)+1)^2*(R j : ℝ) := by
    intro j x _
    have h := affineGrid_intersection_branch B S (hu j) (hs (j+1)) hc (hs j).le
      (hu (j+1)).le (M j) (M j) (R j) (hparent j) (hchildscale j) (hS j) x (z := z)
    have he : (M j+1)*(M j+1)*(R j)= (M j+1)^2*(R j) := by ring
    rw [he] at h
    exact_mod_cast h
  have hm := mass_le_prod B w hw (fun j => affineGrid (u j) 0) hnest
    V (Finset.filter_subset _ _) (fun j => ((M j : ℝ)+1)^2*(R j : ℝ)) p
    (fun j => by positivity) hp hchild hb n
  have hprod : 0 ≤ ∏ j ∈ Finset.range n,
      min 1 (((M j : ℝ)+1)^2*(R j : ℝ)*p j) := by
    apply Finset.prod_nonneg
    intro j _
    exact le_min zero_le_one (mul_nonneg (by positivity) (hp j))
  exact hm.trans (mul_le_mul_of_nonneg_right
    (cellMass_le_total B w hw (fun j => affineGrid (u j) 0) V 0) hprod)

/-- Affine grid overlap with either orientation of both meshes. -/
theorem signed_affineGrid_cell_image_card (U : Finset ℝ) {u v s t : ℝ}
    (hu : u ≠ 0) (M : ℕ) (hscale : |s| ≤ M*|u|) (i : ℤ)
    (hU : ∀ x ∈ U, affineGrid u v x=i) :
    (U.image (affineGrid s t)).card ≤ 2*M+1 := by
  classical
  let r := s/u
  let a := r*((i : ℝ)-v)+t
  have hr : |r| ≤ M := by
    rw [show |r|=|s|/|u| by simp only [r,abs_div]]
    exact (div_le_iff₀ (abs_pos.mpr hu)).mpr hscale
  have hmem : ∀ x ∈ U, affineGrid s t x ∈ Finset.Icc
      ((⌊a⌋ : ℤ)-M) (⌊a⌋+M) := by
    intro x hx
    have hxlo := Int.floor_le (u*x+v)
    have hxhi := Int.lt_floor_add_one (u*x+v)
    change ((affineGrid u v x : ℤ) : ℝ) ≤ u*x+v at hxlo
    change u*x+v < ((affineGrid u v x : ℤ) : ℝ)+1 at hxhi
    rw [hU x hx] at hxlo hxhi
    have he : s*x+t=a+r*(u*x+v-i) := by
      dsimp only [a,r]
      field_simp
      ring
    have ht : |u*x+v-(i : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hdist : |s*x+t-a| ≤ M := by
      rw [he,add_sub_cancel_left,abs_mul]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg r)).trans (by simpa using hr)
    have hd := abs_le.mp hdist
    apply Finset.mem_Icc.mpr
    constructor
    · have h := Int.floor_mono (show a-(M : ℝ) ≤ s*x+t by linarith)
      simpa only [affineGrid,Int.floor_sub_natCast] using h
    · have h := Int.floor_mono (show s*x+t ≤ a+(M : ℝ) by linarith)
      simpa only [affineGrid,Int.floor_add_natCast] using h
  have hc := Finset.card_le_card (show U.image (affineGrid s t) ⊆
      Finset.Icc ((⌊a⌋ : ℤ)-M) (⌊a⌋+M) from fun j hj => by
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj; exact hmem x hx)
  rw [Int.card_Icc] at hc
  omega

/-- Occupied-cell comparison for signed affine grids. -/
theorem signed_affineGrid_image_card_le (U : Finset ℝ) {u v s t : ℝ}
    (hu : u ≠ 0) (M : ℕ) (hscale : |s| ≤ M*|u|) :
    (U.image (affineGrid s t)).card ≤ (2*M+1)*(U.image (affineGrid u v)).card := by
  classical
  let F := fun i => (U.filter (fun x => affineGrid u v x=i)).image (affineGrid s t)
  have hs' : U.image (affineGrid s t) ⊆ (U.image (affineGrid u v)).biUnion F := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨affineGrid u v x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
  calc
    _ ≤ ∑ i ∈ U.image (affineGrid u v), (F i).card :=
      (Finset.card_le_card hs').trans Finset.card_biUnion_le
    _ ≤ ∑ i ∈ U.image (affineGrid u v), (2*M+1) := by
      apply Finset.sum_le_sum
      intro i _
      exact signed_affineGrid_cell_image_card _ hu M hscale i
        (fun x hx => (Finset.mem_filter.mp hx).2)
    _ = _ := by simp [mul_comm]

/-- Restricting to a signed affine preimage controls branching across different
source and target meshes. -/
theorem signed_affineGrid_intersection_branch (B S : Finset ℝ)
    {u₀ u₁ s₀ s₁ c z : ℝ} (hu₀ : 0 < u₀) (hs₁ : 0 < s₁) (hc : c ≠ 0)
    (hs₀ : 0 ≤ s₀) (hu₁ : 0 ≤ u₁) (M₀ M₁ R : ℕ)
    (hparent : s₀*|c| ≤ M₀*u₀) (hchild : u₁ ≤ M₁*(s₁*|c|))
    (hS : ∀ x ∈ S, ((S.filter (fun y => affineGrid s₀ 0 y=affineGrid s₀ 0 x)).image
      (affineGrid s₁ 0)).card ≤ R) (x : ℝ) :
    (((B.filter (fun b => c*b+z ∈ S)).filter
      (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)).image (affineGrid u₁ 0)).card ≤
        (2*M₀+1)*(2*M₁+1)*R := by
  classical
  let U := (B.filter (fun b => c*b+z ∈ S)).filter
    (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)
  let V := U.image (fun b => c*b+z)
  have hVS : V ⊆ S := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have hpar : (V.image (affineGrid s₀ 0)).card ≤ 2*M₀+1 := by
    have h := signed_affineGrid_cell_image_card U hu₀.ne' M₀
      (by simpa only [abs_mul,abs_of_nonneg hs₀,abs_of_pos hu₀] using hparent)
      (affineGrid u₀ 0 x) (fun b hb => (Finset.mem_filter.mp hb).2) (s := s₀*c) (t := s₀*z)
    have heq : V.image (affineGrid s₀ 0)=U.image (affineGrid (s₀*c) (s₀*z)) := by
      dsimp only [V]
      rw [Finset.image_image]
      apply Finset.image_congr
      intro b _
      dsimp only [Function.comp_def,affineGrid]
      congr 1
      ring
    rw [heq]
    exact h
  have hfine := image_card_le_parents_mul_branch S V hVS (affineGrid s₀ 0) (affineGrid s₁ 0) R hS
  have hback := signed_affineGrid_image_card_le U (mul_ne_zero hs₁.ne' hc) M₁ (s := u₁)
    (by simpa only [abs_mul,abs_of_nonneg hu₁,abs_of_pos hs₁] using hchild)
    (v := s₁*z) (t := 0)
  have heq : U.image (affineGrid (s₁*c) (s₁*z))=V.image (affineGrid s₁ 0) := by
    dsimp only [V]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro b _
    dsimp only [Function.comp_def,affineGrid]
    congr 1
    ring
  rw [heq] at hback
  change (U.image (affineGrid u₁ 0)).card ≤ _
  calc
    _ ≤ (2*M₁+1)*(V.image (affineGrid s₁ 0)).card := hback
    _ ≤ (2*M₁+1)*((V.image (affineGrid s₀ 0)).card*R) := Nat.mul_le_mul_left _ hfine
    _ ≤ (2*M₁+1)*((2*M₀+1)*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R hpar)
    _ = (2*M₀+1)*(2*M₁+1)*R := by ring

/-- The carry-robust mass estimate for two different mesh sequences and an
arbitrary nonzero dilation. Mesh discrepancies appear only through `M`. -/
theorem signed_affine_tree_mass_le_prod (B S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (u s : ℕ → ℝ) (hu : ∀ j, 0 < u j) (hs : ∀ j, 0 < s j)
    (hnest : ∀ j x y, affineGrid (u (j+1)) 0 x=affineGrid (u (j+1)) 0 y →
      affineGrid (u j) 0 x=affineGrid (u j) 0 y)
    (R M : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hchild : ∀ j, ∀ x ∈ B,
      ∑ y ∈ B.filter (fun y => affineGrid (u (j+1)) 0 y=affineGrid (u (j+1)) 0 x), w y ≤
      p j * ∑ y ∈ B.filter (fun y => affineGrid (u j) 0 y=affineGrid (u j) 0 x), w y)
    (hS : ∀ j, ∀ x ∈ S, ((S.filter (fun y => affineGrid (s j) 0 y=affineGrid (s j) 0 x)).image
      (affineGrid (s (j+1)) 0)).card ≤ R j)
    {c : ℝ} (hc : c ≠ 0)
    (hparent : ∀ j, s j*|c| ≤ M j*u j) (hchildscale : ∀ j, u (j+1) ≤ M j*(s (j+1)*|c|))
    (z : ℝ) (n : ℕ) :
    ∑ x ∈ B.filter (fun x => c*x+z ∈ S), w x ≤
      (∑ x ∈ B, w x) * ∏ j ∈ Finset.range n,
        min 1 ((2*(M j : ℝ)+1)^2*(R j : ℝ)*p j) := by
  classical
  let V := B.filter (fun x => c*x+z ∈ S)
  have hb : ∀ j, ∀ x ∈ V,
      (((V.filter (fun y => affineGrid (u j) 0 y=affineGrid (u j) 0 x)).image
        (affineGrid (u (j+1)) 0)).card : ℝ) ≤ (2*(M j : ℝ)+1)^2*(R j : ℝ) := by
    intro j x _
    have h := signed_affineGrid_intersection_branch B S (hu j) (hs (j+1)) hc (hs j).le
      (hu (j+1)).le (M j) (M j) (R j) (hparent j) (hchildscale j) (hS j) x (z := z)
    have he : (2*M j+1)*(2*M j+1)*(R j)= (2*M j+1)^2*(R j) := by ring
    rw [he] at h
    exact_mod_cast h
  have hm := mass_le_prod B w hw (fun j => affineGrid (u j) 0) hnest
    V (Finset.filter_subset _ _) (fun j => (2*(M j : ℝ)+1)^2*(R j : ℝ)) p
    (fun j => by positivity) hp hchild hb n
  have hprod : 0 ≤ ∏ j ∈ Finset.range n,
      min 1 ((2*(M j : ℝ)+1)^2*(R j : ℝ)*p j) := by
    apply Finset.prod_nonneg
    intro j _
    exact le_min zero_le_one (mul_nonneg (by positivity) (hp j))
  exact hm.trans (mul_le_mul_of_nonneg_right
    (cellMass_le_total B w hw (fun j => affineGrid (u j) 0) V 0) hprod)

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- Coprime dilations permute the fractional phases of a rational grid. -/
theorem close_dilated_grid_boundaries_unique {Q K : ℕ} (hQ : 0 < Q)
    (hcop : Q.Coprime K) {η x : ℝ} (hη : 2*(Q : ℝ)*η < 1)
    {j j' : Fin Q} {m m' : ℤ}
    (hj : |x-((m : ℝ)+(K : ℝ)*(j : ℕ)/(Q : ℝ))| ≤ η)
    (hj' : |x-((m' : ℝ)+(K : ℝ)*(j' : ℕ)/(Q : ℝ))| ≤ η) : j=j' := by
  let phase (j : Fin Q) : Fin Q := ⟨(K*j.val)%Q,Nat.mod_lt _ hQ⟩
  have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have heq (j : Fin Q) (m : ℤ) :
      (m : ℝ)+(K : ℝ)*(j : ℕ)/(Q : ℝ) =
        ((m+((K*j.val)/Q : ℕ) : ℤ) : ℝ)+(phase j).val/(Q : ℝ) := by
    have hd : (K : ℝ)*(j : ℕ) = (Q : ℝ)*((K*j.val)/Q : ℕ)+((K*j.val)%Q : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (K*j.val) Q).symm
    dsimp only [phase]
    simp only [Int.cast_add,Int.cast_natCast]
    field_simp
    nlinarith
  rw [heq] at hj hj'
  have hp := Submission.Lib.BR3PacketPreparation.close_grid_boundaries_unique hQ hη hj hj'
  have hmul : K*j.val ≡ K*j'.val [MOD Q] := by
    exact congrArg Fin.val hp
  have hm := Nat.ModEq.cancel_left_of_coprime hcop hmul
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt j'.isLt] using hm

/-- Global phases bad for one point at one bit depth. -/
noncomputable def badBitShifts (Q : ℕ) (η : ℝ) (k : ℕ) (x : ℝ) : Finset (Fin Q) := by
  classical
  exact Finset.univ.filter (fun j => ∃ m : ℤ,
    |(2 : ℝ)^k*(x-(j : ℕ)/(Q : ℝ))-(m : ℝ)| ≤ η)

/-- At a bit depth, at most one of an odd number of global rational translates
puts a point close to a dyadic grid boundary. -/
theorem bad_bit_shifts_card {Q : ℕ} (hQ : 0 < Q) (hodd : Odd Q)
    {η : ℝ} (hη : 2*(Q : ℝ)*η < 1) (k : ℕ) (x : ℝ) :
    (badBitShifts Q η k x).card ≤ 1 := by
  classical
  unfold badBitShifts
  apply Finset.card_le_one.mpr
  intro j hj j' hj'
  obtain ⟨m,hm⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨m',hm'⟩ := (Finset.mem_filter.mp hj').2
  have hcop : Q.Coprime (2^k) := hodd.coprime_two_right.pow_right k
  apply close_dilated_grid_boundaries_unique hQ hcop hη (m := m) (m' := m')
    (x := (2 : ℝ)^k*x)
  · convert hm using 1; push_cast; congr 1; ring
  · convert hm' using 1; push_cast; congr 1; ring

/-- Bit depths at which a fixed global translate is bad for a point. -/
noncomputable def badBitLevels (Q : ℕ) (η : ℝ) (n : ℕ) (j : Fin Q) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun k => j ∈ badBitShifts Q η k x)

/-- Summing bad depths over global shifts costs at most one copy of each depth
and point. -/
theorem sum_bad_bit_levels_le {Q : ℕ} (hQ : 0 < Q) (hodd : Odd Q)
    {η : ℝ} (hη : 2*(Q : ℝ)*η < 1) (C : Finset ℝ) (n : ℕ) :
    (∑ j : Fin Q, ∑ x ∈ C, (badBitLevels Q η n j x).card) ≤ n*C.card := by
  classical
  have hd (x : ℝ) : (∑ j : Fin Q, (badBitLevels Q η n j x).card) =
      ∑ k ∈ Finset.range n, (badBitShifts Q η k x).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.univ) (t := Finset.range n) (fun j k => j ∈ badBitShifts Q η k x)
    simpa only [Finset.bipartiteAbove,Finset.bipartiteBelow,badBitLevels,
      Finset.filter_mem_eq_inter,Finset.univ_inter] using h
  rw [Finset.sum_comm]
  simp_rw [hd]
  calc
    _ ≤ ∑ _x ∈ C, ∑ _k ∈ Finset.range n, 1 := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.sum_le_sum (fun k _ => bad_bit_shifts_card hQ hodd hη k x)
    _ = n*C.card := by simp [mul_comm]

/-- One global rational translate buffers at least half the points at all but
an `ε` fraction of the bit depths. -/
theorem exists_buffered_bit_grid {Q : ℕ} (hQ : 0 < Q) (hodd : Odd Q)
    {η ε : ℝ} (hη : 2*(Q : ℝ)*η < 1) (_hε : 0 < ε) (hQε : 2 ≤ ε*Q)
    (C : Finset ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ j : Fin Q, ∃ G ⊆ C, (C.card : ℝ)/2 ≤ G.card ∧
      ∀ x ∈ G, ((badBitLevels Q η n j x).card : ℝ) ≤ ε*n := by
  classical
  let cost := fun j : Fin Q => ∑ x ∈ C, (badBitLevels Q η n j x).card
  have hsum := sum_bad_bit_levels_le hQ hodd hη C n
  have hex : ∃ j : Fin Q, Q*cost j ≤ n*C.card := by
    by_contra h
    push Not at h
    have hs := Finset.sum_lt_sum_of_nonempty
      (show (Finset.univ : Finset (Fin Q)).Nonempty from ⟨⟨0,hQ⟩,Finset.mem_univ _⟩)
      (fun j _ => h j)
    have htotal : (∑ j : Fin Q, Q*cost j)=Q*(∑ j : Fin Q, cost j) := by
      rw [Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
    rw [htotal] at hs
    have hle := Nat.mul_le_mul_left Q hsum
    exact (not_lt_of_ge hle) hs
  obtain ⟨j,hcost⟩ := hex
  let G := C.filter (fun x => ((badBitLevels Q η n j x).card : ℝ) ≤ ε*n)
  let D := C \ G
  have hDx : ∀ x ∈ D, ε*n ≤ ((badBitLevels Q η n j x).card : ℝ) := by
    intro x hx
    obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hx
    exact (lt_of_not_ge (fun h => hnot (Finset.mem_filter.mpr ⟨hx,h⟩))).le
  have hDcost : ε*n*D.card ≤ (cost j : ℝ) := by
    calc
      _ = ∑ _x ∈ D, ε*n := by simp [mul_comm]
      _ ≤ ∑ x ∈ D, ((badBitLevels Q η n j x).card : ℝ) := Finset.sum_le_sum hDx
      _ ≤ ∑ x ∈ C, ((badBitLevels Q η n j x).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; positivity)
      _ = (cost j : ℝ) := by simp only [cost,Nat.cast_sum]
  have hcost' : (Q : ℝ)*(cost j : ℝ) ≤ (n : ℝ)*C.card := by exact_mod_cast hcost
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hd : 2*(D.card : ℝ) ≤ C.card := by
    have hm := mul_le_mul_of_nonneg_left hDcost hQ'.le
    have hq := mul_le_mul_of_nonneg_right hQε (Nat.cast_nonneg D.card)
    have hq' := mul_le_mul_of_nonneg_left hq hn'.le
    nlinarith
  have he : D.card+G.card=C.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have he' : (D.card : ℝ)+(G.card : ℝ)=C.card := by exact_mod_cast he
  refine ⟨j,G,Finset.filter_subset _ _,by linarith,?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- A finite nested partition tree has a path which chooses a heaviest root and
a heaviest child at every refinement. -/
theorem exists_heavy_tree_path {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (hC : C.Nonempty) (q : ℕ → X → Y)
    (hnest : ∀ k l, k ≤ l → ∀ x y, q l x=q l y → q k x=q k y) (n : ℕ) :
    ∃ c ∈ C, (∀ y ∈ C, (cell C (q 0) y).card ≤ (cell C (q 0) c).card) ∧
      ∀ k < n, ∀ y ∈ C, q k y=q k c →
        (cell C (q (k+1)) y).card ≤ (cell C (q (k+1)) c).card := by
  classical
  induction n with
  | zero =>
    obtain ⟨c,hc,hmax⟩ := C.exists_max_image (fun x => (cell C (q 0) x).card) hC
    exact ⟨c,hc,hmax,fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,hroot,hpath⟩ := ih
    let P := cell C (q n) c
    have hP : P.Nonempty := ⟨c,Finset.mem_filter.mpr ⟨hc,rfl⟩⟩
    obtain ⟨d,hd,hmax⟩ := P.exists_max_image (fun x => (cell C (q (n+1)) x).card) hP
    have hdC := (Finset.mem_filter.mp hd).1
    have hdn := (Finset.mem_filter.mp hd).2
    refine ⟨d,hdC,?_,?_⟩
    · intro y hy
      have he := hnest 0 n (Nat.zero_le _) d c hdn
      simpa only [cell,he] using hroot y hy
    · intro k hk y hy hky
      by_cases hkn : k < n
      · have he := hnest k n hkn.le d c hdn
        have hef := hnest (k+1) n hkn d c hdn
        simpa only [cell,hef] using hpath k hkn y hy (hky.trans he)
      · have hke : k=n := by omega
        subst k
        exact hmax y (Finset.mem_filter.mpr ⟨hy,hky.trans hdn⟩)

/-- A heaviest child controls the whole parent by the number of occupied
children, without any uniformity assumption. -/
theorem heaviest_child_population {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (p q : X → Y)
    (hnest : ∀ x y, q x=q y → p x=p y) {c : X} (_hc : c ∈ C)
    (hmax : ∀ y ∈ C, p y=p c → (cell C q y).card ≤ (cell C q c).card) :
    (cell C p c).card ≤ ((cell C p c).image q).card*(cell C q c).card := by
  classical
  rw [Finset.card_eq_sum_card_image q (cell C p c)]
  calc
    _ ≤ ∑ _i ∈ (cell C p c).image q, (cell C q c).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
      have he := cell_cell_of_nested C p q (fun x _ y _ h => hnest x y h) hy
      change (cell (cell C p c) q y).card ≤ (cell C q c).card
      rw [he]
      exact hmax y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    _ = _ := by simp

/-- Branch depths of a path in a binary partition tree. -/
noncomputable def treeBranchLevels {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (q : ℕ → X → Y) (c : X) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun k => 1 < ((cell C (q k) c).image (q (k+1))).card)

/-- Only branching depths cost population along a heaviest binary-tree path. -/
theorem heavy_path_prefix_population {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (q : ℕ → X → Y)
    (hnest : ∀ k x y, q (k+1) x=q (k+1) y → q k x=q k y)
    (n : ℕ) {c : X} (hc : c ∈ C)
    (hpath : ∀ k < n, ∀ y ∈ C, q k y=q k c →
      (cell C (q (k+1)) y).card ≤ (cell C (q (k+1)) c).card)
    (hbinary : ∀ k < n, ((cell C (q k) c).image (q (k+1))).card ≤ 2) :
    (cell C (q 0) c).card ≤
      2^(treeBranchLevels C q c n).card*(cell C (q n) c).card := by
  classical
  let a := fun k => if 1 < ((cell C (q k) c).image (q (k+1))).card then 2 else 1
  have hstep : ∀ k < n, (cell C (q k) c).card ≤ a k*(cell C (q (k+1)) c).card := by
    intro k hk
    have h := heaviest_child_population C (q k) (q (k+1)) (hnest k) hc (hpath k hk)
    apply h.trans
    apply Nat.mul_le_mul_right
    dsimp only [a]
    split_ifs with ha
    · exact hbinary k hk
    · omega
  have hi : ∀ k, k ≤ n → (cell C (q 0) c).card ≤
      (∏ j ∈ Finset.range k, a j)*(cell C (q k) c).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      have h := ih (by omega)
      rw [Finset.prod_range_succ]
      exact h.trans (by simpa only [mul_assoc] using
        Nat.mul_le_mul_left (∏ j ∈ Finset.range k, a j) (hstep k (by omega)))
  have heq : (∏ j ∈ Finset.range n, a j)=2^(treeBranchLevels C q c n).card := by
    calc
      _ = ∏ _k ∈ treeBranchLevels C q c n, 2 := by
        simp only [treeBranchLevels,Finset.prod_filter,a]
      _ = _ := by simp
  simpa only [heq] using hi n le_rfl

/-- A largest root cell controls the total population by the root count. -/
theorem max_root_population {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (q : X → Y) (c : X)
    (hmax : ∀ y ∈ C, (cell C q y).card ≤ (cell C q c).card) :
    C.card ≤ (C.image q).card*(cell C q c).card := by
  classical
  rw [Finset.card_eq_sum_card_image q C]
  calc
    _ ≤ ∑ _i ∈ C.image q, (cell C q c).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
      exact hmax y hy
    _ = _ := by simp

/-- A heaviest path converts global cell bounds into branching information at
every prefix, without regularizing the original tree. -/
theorem exists_branching_path {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (hC : C.Nonempty) (q : ℕ → X → Y)
    (hnest : ∀ k l, k ≤ l → ∀ x y, q l x=q l y → q k x=q k y)
    (n : ℕ) (hbinary : ∀ k < n, ∀ c ∈ C,
      ((cell C (q k) c).image (q (k+1))).card ≤ 2) :
    ∃ c ∈ C, ∀ k ≤ n, C.card ≤ (C.image (q 0)).card*
      2^(treeBranchLevels C q c k).card*(cell C (q k) c).card := by
  obtain ⟨c,hc,hroot,hpath⟩ := exists_heavy_tree_path C hC q hnest n
  refine ⟨c,hc,?_⟩
  intro k hkn
  have hr := max_root_population C (q 0) c hroot
  have hp := heavy_path_prefix_population C q
    (fun j x y h => hnest j (j+1) (Nat.le_succ _) x y h) k hc
    (fun j hj => hpath j (hj.trans_le hkn))
    (fun j hj => hbinary j (hj.trans_le hkn) c hc)
  exact hr.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left (C.image (q 0)).card hp)

/-- A Frostman-type exponential cell bound forces a dense prefix set of branch
levels on one path of a binary tree. -/
theorem exists_dense_branching_path {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (hC : C.Nonempty) (q : ℕ → X → Y)
    (hnest : ∀ k l, k ≤ l → ∀ x y, q l x=q l y → q k x=q k y)
    (n R : ℕ) (hR : 0 < R) (hroots : (C.image (q 0)).card ≤ R)
    (hbinary : ∀ k < n, ∀ c ∈ C, ((cell C (q k) c).image (q (k+1))).card ≤ 2)
    {F g : ℝ} (hF : 0 < F)
    (hcell : ∀ k ≤ n, ∀ c ∈ C, (cell C (q k) c).card ≤ F*(2 : ℝ)^(-g*k)*C.card) :
    ∃ c ∈ C, ∀ k ≤ n,
      g*k-Real.log ((R : ℝ)*F)/Real.log 2 ≤ (treeBranchLevels C q c k).card := by
  obtain ⟨c,hc,hpath⟩ := exists_branching_path C hC q hnest n hbinary
  refine ⟨c,hc,?_⟩
  intro k hkn
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hCc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hb : (C.card : ℝ) ≤ (R : ℝ)*(2 : ℝ)^(treeBranchLevels C q c k).card*
      (cell C (q k) c).card := by
    exact_mod_cast (hpath k hkn).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hroots))
  have hm := mul_le_mul_of_nonneg_left (hcell k hkn c hc)
    (show 0 ≤ (R : ℝ)*(2 : ℝ)^(treeBranchLevels C q c k).card by positivity)
  have hh : 1 ≤ (R : ℝ)*(2 : ℝ)^(treeBranchLevels C q c k).card*F*(2 : ℝ)^(-g*k) := by
    apply (mul_le_mul_iff_right₀ hCc).mp
    convert hb.trans hm using 1 <;> ring
  have hl := Real.log_le_log (show (0 : ℝ) < 1 by norm_num) hh
  rw [Real.log_one] at hl
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hF.ne',
    Real.log_mul hRr.ne' (by positivity),Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hl
  have hRF := Real.log_mul hRr.ne' hF.ne'
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_right₀ hlog2).mp
  rw [mul_sub]
  have he : Real.log 2*(Real.log ((R : ℝ)*F)/Real.log 2)=Real.log ((R : ℝ)*F) := by
    field_simp
  rw [he]
  nlinarith

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

/-- Bit grids with one fixed global translation. -/
noncomputable def bitGrid (s : ℝ) (k : ℕ) (x : ℝ) : ℤ := ⌊(2 : ℝ)^k*(x-s)⌋

theorem bitGrid_div (s : ℝ) (k l : ℕ) (hkl : k ≤ l) (x : ℝ) :
    bitGrid s l x/(2^(l-k) : ℕ)=bitGrid s k x := by
  have he : (2 : ℝ)^l=(2 : ℝ)^(l-k)*(2 : ℝ)^k := by
    rw [← pow_add]
    congr 1
    omega
  dsimp only [bitGrid]
  rw [he,mul_assoc]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    Int.natCast_mul_floor_div_cancel (n := 2^(l-k)) (by positivity) ((2 : ℝ)^k*(x-s))

theorem bitGrid_nesting (s : ℝ) (k l : ℕ) (hkl : k ≤ l) (x y : ℝ)
    (h : bitGrid s l x=bitGrid s l y) : bitGrid s k x=bitGrid s k y := by
  rw [← bitGrid_div s k l hkl x,← bitGrid_div s k l hkl y,h]

theorem bitGrid_binary (C : Finset ℝ) (s : ℝ) (k : ℕ) (x : ℝ) :
    ((cell C (bitGrid s k) x).image (bitGrid s (k+1))).card ≤ 2 := by
  classical
  have hs : (cell C (bitGrid s k) x).image (bitGrid s (k+1)) ⊆
      Finset.Ico (2*bitGrid s k x) (2*bitGrid s k x+2) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    have hd := bitGrid_div s k (k+1) (Nat.le_succ _) y
    have he := (Finset.mem_filter.mp hy).2
    simp only [Nat.add_sub_cancel_left,pow_one,Nat.cast_ofNat] at hd
    exact Finset.mem_Ico.mpr (by omega)
  have h := Finset.card_le_card hs
  norm_num only [Int.card_Ico,add_sub_cancel_left] at h
  exact h

/-- Equal affine-grid labels place two points within one cell width. -/
theorem affineGrid_close {u v x y : ℝ} (hu : 0 < u)
    (h : affineGrid u v x=affineGrid u v y) : |x-y| < 1/u := by
  have hxlo := Int.floor_le (u*x+v)
  have hxhi := Int.lt_floor_add_one (u*x+v)
  have hylo := Int.floor_le (u*y+v)
  have hyhi := Int.lt_floor_add_one (u*y+v)
  change ((affineGrid u v x : ℤ) : ℝ) ≤ _ at hxlo
  change _ < ((affineGrid u v x : ℤ) : ℝ)+1 at hxhi
  change ((affineGrid u v y : ℤ) : ℝ) ≤ _ at hylo
  change _ < ((affineGrid u v y : ℤ) : ℝ)+1 at hyhi
  rw [h] at hxlo hxhi
  have ha : |u*(x-y)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_pos hu] at ha
  exact (lt_div_iff₀ hu).mpr (by nlinarith)

theorem bitGrid_close (s : ℝ) (k : ℕ) (x y : ℝ)
    (h : bitGrid s k x=bitGrid s k y) : |x-y| < 1/(2 : ℝ)^k := by
  apply affineGrid_close (show (0 : ℝ) < 2^k by positivity) (v := -(2 : ℝ)^k*s)
  have he (t : ℝ) : affineGrid ((2 : ℝ)^k) (-(2 : ℝ)^k*s) t=bitGrid s k t := by
    dsimp only [affineGrid,bitGrid]
    congr 1
    ring
  simpa only [he] using h

/-- A genuine branch contains a point in another child of the same parent. -/
theorem branch_has_partner {X Y : Type*} [DecidableEq Y]
    (C : Finset X) (q : ℕ → X → Y) (c : X) (k : ℕ)
    (hk : 1 < ((cell C (q k) c).image (q (k+1))).card) :
    ∃ y ∈ C, q k y=q k c ∧ q (k+1) y≠q (k+1) c := by
  classical
  by_contra h
  push Not at h
  have hs : (cell C (q k) c).image (q (k+1)) ⊆ {q (k+1) c} := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_singleton.mpr (h y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  have hc := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  omega

/-- A buffered branch supplies an actual slope difference at a comparable scale. -/
theorem buffered_branch_partner (C : Finset ℝ) (s η c : ℝ) (k : ℕ)
    (hk : 1 < ((cell C (bitGrid s k) c).image (bitGrid s (k+1))).card)
    (hbuffer : ∀ m : ℤ, η < |(2 : ℝ)^(k+1)*(c-s)-(m : ℝ)|) :
    ∃ y ∈ C, η/(2 : ℝ)^(k+1) < |y-c| ∧ |y-c| < 1/(2 : ℝ)^k := by
  obtain ⟨y,hy,hparent,hchild⟩ := branch_has_partner C (bitGrid s) c k hk
  refine ⟨y,hy,?_,bitGrid_close s k y c hparent⟩
  have hn : ¬ |(2 : ℝ)^(k+1)*(y-s)-(2 : ℝ)^(k+1)*(c-s)| ≤ η := by
    intro h
    have he := Submission.Lib.BR3PacketPreparation.floor_eq_of_no_near_boundary
      (s := 0) (fun m => by simpa only [add_zero] using hbuffer m) h
    exact hchild (by simpa only [sub_zero,bitGrid] using he.symm)
  have hd := lt_of_not_ge hn
  have he : |(2 : ℝ)^(k+1)*(y-s)-(2 : ℝ)^(k+1)*(c-s)|=
      (2 : ℝ)^(k+1)*|y-c| := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity)]
    congr 2
    ring
  rw [he] at hd
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(k+1))).mpr (by nlinarith)

/-- A scalar Frostman bound supplies one anchor and a dense prefix family of
actual direction differences, with a fixed multiplicative scale tolerance. -/
theorem exists_direction_branch_scales {Q : ℕ} (hQ : 0 < Q) (hodd : Odd Q)
    {η ε F g : ℝ} (_hη : 0 < η) (hηQ : 2*(Q : ℝ)*η < 1)
    (hε : 0 < ε) (hQε : 2 ≤ ε*Q) (hF : 0 < F)
    (C : Finset ℝ) (hC : C.Nonempty) (hbox : ∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hNC : ∀ k ≤ n, ∀ x ∈ C,
      ((C.filter (fun y => |y-x| ≤ 1/(2 : ℝ)^k)).card : ℝ) ≤ F*(2 : ℝ)^(-g*k)*C.card) :
    ∃ c ∈ C, ∃ T ⊆ Finset.range n,
      (∀ k ≤ n, g*k-Real.log (6*F)/Real.log 2-ε*(n+1) ≤
        ((T ∩ Finset.range k).card : ℝ)) ∧
      ∀ k ∈ T, ∃ y ∈ C, η/(2 : ℝ)^(k+1) < |y-c| ∧ |y-c| < 1/(2 : ℝ)^k := by
  classical
  obtain ⟨j,G,hGC,hGhalf,hGbuf⟩ := exists_buffered_bit_grid hQ hodd hηQ hε hQε C
    (n := n+1) (by omega)
  let s : ℝ := (j : ℕ)/(Q : ℝ)
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hQr.le
  have hs1 : s ≤ 1 := (div_le_iff₀ hQr).mpr (by simpa only [one_mul] using (show (j.val : ℝ) ≤ Q by exact_mod_cast j.isLt.le))
  have hG : G.Nonempty := by
    apply Finset.card_pos.mp
    have hCc : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
    exact_mod_cast (show (0 : ℝ) < G.card by linarith)
  have hroots : (G.image (bitGrid s 0)).card ≤ 3 := by
    have hsub : G.image (bitGrid s 0) ⊆ Finset.Icc (-1 : ℤ) 1 := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hx0,hx1⟩ := hbox x (hGC hx)
      have hlo := Int.floor_mono (show (-1 : ℝ) ≤ x-s by linarith)
      have hhi := Int.floor_mono (show x-s ≤ (1 : ℝ) by linarith)
      norm_num only [Int.floor_neg,Int.floor_one,Int.ceil_one] at hlo hhi
      simpa only [bitGrid,pow_zero,one_mul,Finset.mem_Icc] using And.intro hlo hhi
    have h := Finset.card_le_card hsub
    norm_num at h
    exact h
  have hcell : ∀ k ≤ n, ∀ c ∈ G,
      (cell G (bitGrid s k) c).card ≤ (2*F)*(2 : ℝ)^(-g*k)*G.card := by
    intro k hk c hc
    have hsub : cell G (bitGrid s k) c ⊆ C.filter (fun y => |y-c| ≤ 1/(2 : ℝ)^k) := by
      intro y hy
      obtain ⟨hyG,hyq⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hGC hyG,(bitGrid_close s k y c hyq).le⟩
    have hCcard : (C.card : ℝ) ≤ 2*G.card := by linarith
    calc
      _ ≤ ((C.filter (fun y => |y-c| ≤ 1/(2 : ℝ)^k)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ F*(2 : ℝ)^(-g*k)*C.card := hNC k hk c (hGC hc)
      _ ≤ F*(2 : ℝ)^(-g*k)*(2*G.card) := mul_le_mul_of_nonneg_left hCcard (by positivity)
      _ = (2*F)*(2 : ℝ)^(-g*k)*G.card := by ring
  obtain ⟨c,hc,hprefix⟩ := exists_dense_branching_path G hG (bitGrid s)
    (fun k l hkl x y h => bitGrid_nesting s k l hkl x y h)
    n 3 (by omega) hroots (fun k _ x _ => bitGrid_binary G s k x)
    (show 0 < 2*F by positivity) hcell
  let Bad := badBitLevels Q η (n+1) j c
  let T := (treeBranchLevels G (bitGrid s) c n).filter (fun k => k+1 ∉ Bad)
  have hT : T ⊆ Finset.range n := by
    intro k hk
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
  refine ⟨c,hGC hc,T,hT,?_,?_⟩
  · intro k hkn
    let P := treeBranchLevels G (bitGrid s) c k
    have hpart := Finset.card_filter_add_card_filter_not (s := P) (fun a => a+1 ∈ Bad)
    have hbadcard : (P.filter (fun a => a+1 ∈ Bad)).card ≤ Bad.card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => a+1)
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a _ b _ hab; exact Nat.add_right_cancel hab
    have heq : P.filter (fun a => a+1 ∉ Bad)=T ∩ Finset.range k := by
      ext a
      simp only [P,T,treeBranchLevels,Finset.mem_filter,Finset.mem_inter,Finset.mem_range]
      constructor
      · rintro ⟨⟨ha,hbr⟩,hnb⟩
        exact ⟨⟨⟨ha.trans_le hkn,hbr⟩,hnb⟩,ha⟩
      · rintro ⟨⟨⟨_,hbr⟩,hnb⟩,ha⟩
        exact ⟨⟨ha,hbr⟩,hnb⟩
    have hcount : P.card ≤ (T ∩ Finset.range k).card+Bad.card := by
      rw [← heq]
      omega
    have hp := hprefix k hkn
    have hb : (Bad.card : ℝ) ≤ ε*((n : ℝ)+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hGbuf c hc
    have hc' : (P.card : ℝ) ≤ ((T ∩ Finset.range k).card : ℝ)+Bad.card := by exact_mod_cast hcount
    have hconst : (3 : ℝ)*(2*F)=6*F := by ring
    norm_num only [Nat.cast_ofNat] at hp
    rw [hconst] at hp
    change g*k-Real.log (6*F)/Real.log 2 ≤ (P.card : ℝ) at hp
    linarith
  · intro k hk
    obtain ⟨hkB,hkbuf⟩ := Finset.mem_filter.mp hk
    have hbr := (Finset.mem_filter.mp hkB).2
    have hkn : k < n := Finset.mem_range.mp (hT hk)
    have hbuffer : ∀ m : ℤ, η < |(2 : ℝ)^(k+1)*(c-s)-(m : ℝ)| := by
      intro m
      by_contra h
      apply hkbuf
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega),?_⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,m,le_of_not_gt h⟩
    obtain ⟨y,hy,hl,hu⟩ := buffered_branch_partner G s η c k hbr hbuffer
    exact ⟨y,hGC hy,hl,hu⟩

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- Matching parent and child labels suffices for a branching comparison. -/
theorem image_card_le_parents_mul_branch_of_labels {X Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z] (S V : Finset X) (p : X → Y) (q : X → Z) (R : ℕ)
    (hlabels : ∀ v ∈ V, ∃ s ∈ S, p v=p s ∧ q v=q s)
    (hbranch : ∀ x ∈ S, ((S.filter (fun y => p y=p x)).image q).card ≤ R) :
    (V.image q).card ≤ (V.image p).card*R := by
  classical
  let F := fun i => (S.filter (fun y => p y=i)).image q
  have hs : V.image q ⊆ (V.image p).biUnion F := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨s,hs,hp,hq⟩ := hlabels v hv
    exact Finset.mem_biUnion.mpr ⟨p v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,
      Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hp.symm⟩,hq.symm⟩⟩
  calc
    _ ≤ ((V.image p).biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ i ∈ V.image p, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ V.image p, R := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨s,hs,hp,_⟩ := hlabels v hv
      simpa only [F,hp] using hbranch s hs
    _ = _ := by simp

/-- The affine intersection estimate only needs realizable target labels. -/
theorem signed_affineGrid_branch_of_labels (W S : Finset ℝ)
    {u₀ u₁ s₀ s₁ c z : ℝ} (hu₀ : 0 < u₀) (hs₁ : 0 < s₁) (hc : c ≠ 0)
    (hs₀ : 0 ≤ s₀) (hu₁ : 0 ≤ u₁) (M₀ M₁ R : ℕ)
    (hparent : s₀*|c| ≤ M₀*u₀) (hchild : u₁ ≤ M₁*(s₁*|c|))
    (hlabels : ∀ b ∈ W, ∃ t ∈ S,
      affineGrid s₀ 0 (c*b+z)=affineGrid s₀ 0 t ∧
      affineGrid s₁ 0 (c*b+z)=affineGrid s₁ 0 t)
    (hS : ∀ x ∈ S, ((S.filter (fun y => affineGrid s₀ 0 y=affineGrid s₀ 0 x)).image
      (affineGrid s₁ 0)).card ≤ R) (x : ℝ) :
    ((W.filter (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)).image (affineGrid u₁ 0)).card ≤
        (2*M₀+1)*(2*M₁+1)*R := by
  classical
  let U := W.filter (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)
  let V := U.image (fun b => c*b+z)
  have hV : ∀ v ∈ V, ∃ t ∈ S,
      affineGrid s₀ 0 v=affineGrid s₀ 0 t ∧ affineGrid s₁ 0 v=affineGrid s₁ 0 t := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact hlabels b (Finset.mem_filter.mp hb).1
  have hpar : (V.image (affineGrid s₀ 0)).card ≤ 2*M₀+1 := by
    have h := signed_affineGrid_cell_image_card U hu₀.ne' M₀
      (by simpa only [abs_mul,abs_of_nonneg hs₀,abs_of_pos hu₀] using hparent)
      (affineGrid u₀ 0 x) (fun b hb => (Finset.mem_filter.mp hb).2) (s := s₀*c) (t := s₀*z)
    have heq : V.image (affineGrid s₀ 0)=U.image (affineGrid (s₀*c) (s₀*z)) := by
      dsimp only [V]
      rw [Finset.image_image]
      apply Finset.image_congr
      intro b _
      dsimp only [Function.comp_def,affineGrid]
      congr 1
      ring
    rw [heq]
    exact h
  have hfine := image_card_le_parents_mul_branch_of_labels S V (affineGrid s₀ 0)
    (affineGrid s₁ 0) R hV hS
  have hback := signed_affineGrid_image_card_le U (mul_ne_zero hs₁.ne' hc) M₁ (s := u₁)
    (by simpa only [abs_mul,abs_of_nonneg hu₁,abs_of_pos hs₁] using hchild)
    (v := s₁*z) (t := 0)
  have heq : U.image (affineGrid (s₁*c) (s₁*z))=V.image (affineGrid s₁ 0) := by
    dsimp only [V]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro b _
    dsimp only [Function.comp_def,affineGrid]
    congr 1
    ring
  rw [heq] at hback
  change (U.image (affineGrid u₁ 0)).card ≤ _
  calc
    _ ≤ (2*M₁+1)*(V.image (affineGrid s₁ 0)).card := hback
    _ ≤ (2*M₁+1)*((V.image (affineGrid s₀ 0)).card*R) := Nat.mul_le_mul_left _ hfine
    _ ≤ (2*M₁+1)*((2*M₀+1)*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R hpar)
    _ = (2*M₀+1)*(2*M₁+1)*R := by ring

/-- Rounding commutes exactly with every integer coarsening of the grid. -/
theorem affineGrid_recip_nat_floor (m : ℕ) (x : ℝ) :
    affineGrid (1/(m : ℝ)) 0 x=(⌊x⌋ : ℤ)/(m : ℤ) := by
  simpa only [affineGrid,one_div,mul_comm,div_eq_mul_inv,add_zero,mul_one] using Int.floor_div_natCast x m

theorem affineGrid_recip_nat_intCast (m : ℕ) (z : ℤ) :
    affineGrid (1/(m : ℝ)) 0 (z : ℝ)=z/(m : ℤ) := by
  rw [affineGrid_recip_nat_floor,Int.floor_intCast]

/-- Rounded membership in an integer tree has the same branching control as
exact membership, including negative slopes and additive carries. -/
theorem rounded_affineGrid_intersection_branch (B : Finset ℝ) (S : Finset ℤ)
    {u₀ u₁ c z : ℝ} (hu₀ : 0 < u₀) (hu₁ : 0 ≤ u₁) (hc : c ≠ 0)
    (m₀ m₁ : ℕ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (M₀ M₁ R : ℕ)
    (hparent : |c|/(m₀ : ℝ) ≤ M₀*u₀)
    (hchild : u₁ ≤ M₁*(|c|/(m₁ : ℝ)))
    (hS : ∀ t ∈ S, ((S.filter (fun y => y/(m₀ : ℤ)=t/(m₀ : ℤ))).image
      (fun y => y/(m₁ : ℤ))).card ≤ R) (x : ℝ) :
    (((B.filter (fun b => (⌊c*b+z⌋ : ℤ) ∈ S)).filter
      (fun b => affineGrid u₀ 0 b=affineGrid u₀ 0 x)).image (affineGrid u₁ 0)).card ≤
        (2*M₀+1)*(2*M₁+1)*R := by
  classical
  let Sr := S.image (fun t : ℤ => (t : ℝ))
  have hbranch : ∀ t ∈ Sr,
      ((Sr.filter (fun y => affineGrid (1/(m₀ : ℝ)) 0 y=affineGrid (1/(m₀ : ℝ)) 0 t)).image
        (affineGrid (1/(m₁ : ℝ)) 0)).card ≤ R := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    have hs : (Sr.filter (fun y => affineGrid (1/(m₀ : ℝ)) 0 y=
          affineGrid (1/(m₀ : ℝ)) 0 (a : ℝ))).image (affineGrid (1/(m₁ : ℝ)) 0) ⊆
          (S.filter (fun y => y/(m₀ : ℤ)=a/(m₀ : ℤ))).image (fun y => y/(m₁ : ℤ)) := by
      intro v hv
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
      simp only [affineGrid_recip_nat_intCast] at he ⊢
      exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩,rfl⟩
    exact (Finset.card_le_card hs).trans (hS a ha)
  refine signed_affineGrid_branch_of_labels (B.filter (fun b => (⌊c*b+z⌋ : ℤ) ∈ S)) Sr
    hu₀ (by positivity) hc (by positivity) hu₁ M₀ M₁ R
    (s₀ := 1/(m₀ : ℝ)) (s₁ := 1/(m₁ : ℝ)) (c := c) (z := z)
    (by simpa only [one_div,div_eq_mul_inv,mul_one,mul_comm,mul_left_comm,mul_assoc] using hparent)
    (by simpa only [one_div,div_eq_mul_inv,mul_one,mul_comm,mul_left_comm,mul_assoc] using hchild) ?_ hbranch x
  intro b hb
  refine ⟨(⌊c*b+z⌋ : ℤ),Finset.mem_image.mpr ⟨⌊c*b+z⌋,(Finset.mem_filter.mp hb).2,rfl⟩,?_,?_⟩
  · simp only [affineGrid_recip_nat_floor,Int.floor_intCast]
  · simp only [affineGrid_recip_nat_floor,Int.floor_intCast]

/-- A spread spatial tree controls rounded hits in an integer tree, uniformly
in the other summands of a convolution. -/
theorem rounded_affine_tree_mass_le_prod (B : Finset ℝ) (S : Finset ℤ) (w : ℝ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (u : ℕ → ℝ) (hu : ∀ j, 0 < u j)
    (hnest : ∀ j x y, affineGrid (u (j+1)) 0 x=affineGrid (u (j+1)) 0 y →
      affineGrid (u j) 0 x=affineGrid (u j) 0 y)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (R M : ℕ → ℕ) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hchild : ∀ j, ∀ x ∈ B,
      ∑ y ∈ B.filter (fun y => affineGrid (u (j+1)) 0 y=affineGrid (u (j+1)) 0 x), w y ≤
      p j * ∑ y ∈ B.filter (fun y => affineGrid (u j) 0 y=affineGrid (u j) 0 x), w y)
    (hS : ∀ j, ∀ t ∈ S, ((S.filter (fun y => y/(m j : ℤ)=t/(m j : ℤ))).image
      (fun y => y/(m (j+1) : ℤ))).card ≤ R j)
    {c : ℝ} (hc : c ≠ 0)
    (hparent : ∀ j, |c|/(m j : ℝ) ≤ M j*u j)
    (hchildscale : ∀ j, u (j+1) ≤ M j*(|c|/(m (j+1) : ℝ))) (z : ℝ) (n : ℕ) :
    ∑ x ∈ B.filter (fun x => (⌊c*x+z⌋ : ℤ) ∈ S), w x ≤
      (∑ x ∈ B, w x) * ∏ j ∈ Finset.range n,
        min 1 ((2*(M j : ℝ)+1)^2*(R j : ℝ)*p j) := by
  classical
  let V := B.filter (fun x => (⌊c*x+z⌋ : ℤ) ∈ S)
  have hb : ∀ j, ∀ x ∈ V,
      (((V.filter (fun y => affineGrid (u j) 0 y=affineGrid (u j) 0 x)).image
        (affineGrid (u (j+1)) 0)).card : ℝ) ≤ (2*(M j : ℝ)+1)^2*(R j : ℝ) := by
    intro j x _
    have h := rounded_affineGrid_intersection_branch B S (hu j) (hu (j+1)).le hc
      (m j) (m (j+1)) (hm j) (hm (j+1)) (M j) (M j) (R j)
      (hparent j) (hchildscale j) (hS j) x (z := z)
    have he : (2*M j+1)*(2*M j+1)*(R j)= (2*M j+1)^2*(R j) := by ring
    rw [he] at h
    exact_mod_cast h
  have hmass := mass_le_prod B w hw (fun j => affineGrid (u j) 0) hnest
    V (Finset.filter_subset _ _) (fun j => (2*(M j : ℝ)+1)^2*(R j : ℝ)) p
    (fun j => by positivity) hp hchild hb n
  have hprod : 0 ≤ ∏ j ∈ Finset.range n,
      min 1 ((2*(M j : ℝ)+1)^2*(R j : ℝ)*p j) := by
    apply Finset.prod_nonneg
    intro j _
    exact le_min zero_le_one (mul_nonneg (by positivity) (hp j))
  exact hmass.trans (mul_le_mul_of_nonneg_right
    (cellMass_le_total B w hw (fun j => affineGrid (u j) 0) V 0) hprod)

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators

/-- An exponential lower bound for a product limits how many factors can have
a fixed exponential deficit. -/
theorem product_deficit_budget {I : Type*} (T S : Finset I) (hST : S ⊆ T)
    (f : I → ℝ) (hf0 : ∀ i ∈ T, 0 ≤ f i) (hf1 : ∀ i ∈ T, f i ≤ 1)
    {r E τ : ℝ} (hr : 1 < r) (hret : r^(-E) ≤ ∏ i ∈ T, f i)
    (hbad : ∀ i ∈ S, f i ≤ r^(-τ)) : τ*S.card ≤ E := by
  have hdrop := Finset.prod_le_prod_of_subset_of_le_one₀ hST hf0 (fun i hi _ => hf1 i hi)
  have hprod : ∏ i ∈ S, f i ≤ (r^(-τ))^S.card := by
    calc
      _ ≤ ∏ _i ∈ S, r^(-τ) := Finset.prod_le_prod₀ (fun i hi => hf0 i (hST hi)) hbad
      _ = _ := by simp
  have hchain := hret.trans (hdrop.trans hprod)
  rw [← Real.rpow_natCast,← Real.rpow_mul (show 0 ≤ r by linarith)] at hchain
  have h := (Real.rpow_le_rpow_left_iff hr).mp hchain
  linarith

/-- The variable-deficit version controls total branching entropy across a
chosen collection of output levels. -/
theorem product_exponent_budget {I : Type*} (T S : Finset I) (hST : S ⊆ T)
    (f a b : I → ℝ) (hf0 : ∀ i ∈ T, 0 ≤ f i) (hf1 : ∀ i ∈ T, f i ≤ 1)
    {r E : ℝ} (hr : 1 < r) (hret : r^(-E) ≤ ∏ i ∈ T, f i)
    (hbad : ∀ i ∈ S, f i ≤ r^(a i-b i)) :
    (∑ i ∈ S, b i) ≤ E+∑ i ∈ S, a i := by
  have hdrop := Finset.prod_le_prod_of_subset_of_le_one₀ hST hf0 (fun i hi _ => hf1 i hi)
  have hprod : ∏ i ∈ S, f i ≤ r^((∑ i ∈ S, a i)-(∑ i ∈ S, b i)) := by
    calc
      _ ≤ ∏ i ∈ S, r^(a i-b i) := Finset.prod_le_prod₀ (fun i hi => hf0 i (hST hi)) hbad
      _ = r^(∑ i ∈ S, (a i-b i)) :=
        (Real.rpow_sum_of_pos (show 0 < r by linarith) (fun i => a i-b i) S).symm
      _ = _ := by rw [Finset.sum_sub_distrib]
  have h := (Real.rpow_le_rpow_left_iff hr).mp (hret.trans (hdrop.trans hprod))
  linarith

end Submission.Lib.BR3SpatialTrees

namespace Submission.Lib.BR3SpatialTrees

/-- Normalized interval nonconcentration gives the dyadic ball bound used in
finite direction-scale selection. -/
theorem dyadic_ball_bound_of_frostman {δ h g : ℝ} (_hδ : 0 < δ)
    (C : Finset ℝ) (n : ℕ) (hscale : δ ≤ 1/(2 : ℝ)^n)
    (hNC : ∀ z r : ℝ, δ ≤ r → r ≤ 1 →
      ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ^(-h)*r^g*C.card) :
    ∀ k ≤ n, ∀ x ∈ C, ((C.filter (fun y => |y-x| ≤ 1/(2 : ℝ)^k)).card : ℝ) ≤
      δ^(-h)*(2 : ℝ)^(-g*k)*C.card := by
  intro k hkn x _
  have hpow : (2 : ℝ)^k ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) hkn
  have hδr : δ ≤ 1/(2 : ℝ)^k := hscale.trans (one_div_le_one_div_of_le (by positivity) hpow)
  have hr1 : 1/(2 : ℝ)^k ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^k)).mpr
    simpa only [one_mul] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2^k)
  have he : (1/(2 : ℝ)^k)^g=(2 : ℝ)^(-g*k) := by
    have hp : 1/(2 : ℝ)^k=(2 : ℝ)^(-(k : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_natCast]
      simp only [one_div]
    rw [hp,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  simpa only [he] using hNC x (1/(2 : ℝ)^k) hδr hr1

/-- The scale tolerance in direction selection depends only on the allowed
fraction of bad bit depths, before the resolution or the direction set. -/
theorem direction_scale_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ h g : ℝ, 0 < δ → ∀ C : Finset ℝ,
      C.Nonempty → (∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ z r : ℝ, δ ≤ r → r ≤ 1 →
        ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ^(-h)*r^g*C.card) →
      ∀ n : ℕ, δ ≤ 1/(2 : ℝ)^n →
      ∃ c ∈ C, ∃ T ⊆ Finset.range n,
        (∀ k ≤ n, g*k-Real.log (6*δ^(-h))/Real.log 2-ε*(n+1) ≤
          ((T ∩ Finset.range k).card : ℝ)) ∧
        ∀ k ∈ T, ∃ y ∈ C, η/(2 : ℝ)^(k+1) < |y-c| ∧ |y-c| < 1/(2 : ℝ)^k := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2/ε)
  let Q := 2*q+1
  have hQ : 0 < Q := by dsimp only [Q]; omega
  have hodd : Odd Q := ⟨q,rfl⟩
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQε : 2 ≤ ε*Q := by
    have h := (div_lt_iff₀ hε).mp hq
    dsimp only [Q]
    push_cast
    nlinarith
  let η : ℝ := 1/(4*Q)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηQ : 2*(Q : ℝ)*η < 1 := by
    have he : 2*(Q : ℝ)*η=1/2 := by dsimp only [η]; field_simp; norm_num
    rw [he]
    norm_num
  refine ⟨η,hη,?_⟩
  intro δ h g hδ C hC hbox hNC n hscale
  exact exists_direction_branch_scales hQ hodd hη hηQ hε hQε
    (Real.rpow_pos_of_pos hδ _) C hC hbox n (dyadic_ball_bound_of_frostman hδ C n hscale hNC)

end Submission.Lib.BR3SpatialTrees


namespace Submission.Lib.BR3SpatialTrees

open scoped BigOperators
open Submission.Lib.BR3ABCEnergy

/-- Logarithmic branching between arbitrary nested regular levels is the
corresponding difference of global prefix entropies. -/
theorem uniformOn_log_children {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (U : Finset X) (p : X → Y) (q : X → Z) (hp : UniformOn U p) (hq : UniformOn U q)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, q x=q y → p x=p y) {x : X} (hx : x ∈ U) :
    Real.log (((cell U p x).image q).card : ℝ)=
      Real.log ((U.image q).card : ℝ)-Real.log ((U.image p).card : ℝ) := by
  have hcoarse : (0 : ℝ) < (U.image p).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩)
  have hchild : (0 : ℝ) < ((cell U p x).image q).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q x,Finset.mem_image.mpr
      ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩)
  have he : ((U.image q).card : ℝ)=
      (U.image p).card*(((cell U p x).image q).card : ℝ) := by
    exact_mod_cast uniformOn_image_card_mul_children U p q hp hq hnest hx
  rw [he,Real.log_mul hcoarse.ne' hchild.ne']
  ring

/-- Coarse levels with entropy at least a prescribed fraction of their width. -/
noncomputable def heavyProfile (f : ℕ → ℝ) (n r : ℕ) (β : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun j => β*r ≤ f j)

/-- Prefix entropy forces a lower count of heavy coarse levels. -/
theorem heavyProfile_prefix_lower (f : ℕ → ℝ) (n r : ℕ) {β b E : ℝ}
    (hβ : 0 ≤ β) (hcap : ∀ j < n, f j ≤ r)
    (hprefix : ∀ k ≤ n, b*r*k-E ≤ ∑ j ∈ Finset.range k, f j) :
    ∀ k ≤ n, (b-β)*r*k-E ≤ (r : ℝ)*((heavyProfile f n r β ∩ Finset.range k).card : ℝ) := by
  classical
  intro k hkn
  let H := heavyProfile f n r β
  have hup : ∑ j ∈ Finset.range k, f j ≤
      (r : ℝ)*((H ∩ Finset.range k).card : ℝ)+β*r*k := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, ((if j ∈ H then (r : ℝ) else 0)+β*r) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j < n := (Finset.mem_range.mp hj).trans_le hkn
        by_cases hH : j ∈ H
        · simp only [ite_eq_left hH]
          have hnon : 0 ≤ β*r := mul_nonneg hβ (Nat.cast_nonneg r)
          linarith [hcap j hjn]
        · simp only [ite_eq_right hH,zero_add]
          have hnot : ¬ β*r ≤ f j := by
            intro h
            exact hH (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn,h⟩)
          exact (lt_of_not_ge hnot).le
      _ = (r : ℝ)*((H ∩ Finset.range k).card : ℝ)+β*r*k := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have he : (Finset.range k).filter (fun j => j ∈ H)=H ∩ Finset.range k := by
          ext j
          simp only [Finset.mem_filter,Finset.mem_inter]
          tauto
        rw [he]
        simp [mul_comm,mul_assoc]
  have hlo := hprefix k hkn
  change (b-β)*r*k-E ≤ (r : ℝ)*((H ∩ Finset.range k).card : ℝ)
  nlinarith

/-- Every complete block before a bit depth lies inside its bit prefix. -/
theorem blockBits_prefix_card_lower (r t : ℕ) (H : Finset ℕ) :
    r*(H ∩ Finset.range (t/r)).card ≤ (blockBits r H ∩ Finset.range t).card := by
  have hs : blockBits r (H ∩ Finset.range (t/r)) ⊆ blockBits r H ∩ Finset.range t := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hjH,hjr⟩ := Finset.mem_inter.mp hj
    obtain ⟨hx0,hx1⟩ := Finset.mem_Ico.mp hx
    have hj : j+1 ≤ t/r := Nat.succ_le_of_lt (Finset.mem_range.mp hjr)
    have hmul := Nat.mul_le_mul_left r hj
    have hdiv : r*(t/r) ≤ t := by simpa only [mul_comm] using Nat.div_mul_le_self t r
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hjH,Finset.mem_Ico.mpr ⟨hx0,hx1⟩⟩,
      Finset.mem_range.mpr (hx1.trans_le (hmul.trans hdiv))⟩
  simpa only [blockBits_card] using Finset.card_le_card hs

/-- Switching from a zero-based bit prefix to a positive prefix costs one point. -/
theorem range_prefix_card_le_positivePrefix (H : Finset ℕ) (t : ℕ) :
    (H ∩ Finset.range t).card ≤ (positivePrefix H t).card+1 := by
  have hs : H ∩ Finset.range t ⊆ positivePrefix H t ∪ {0} := by
    intro x hx
    obtain ⟨hxH,hxt⟩ := Finset.mem_inter.mp hx
    by_cases hx0 : x=0
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hx0)
    · exact Finset.mem_union_left _ (mem_positivePrefix.mpr
        ⟨hxH,by omega,(Finset.mem_range.mp hxt).le⟩)
  exact (Finset.card_le_card hs).trans (by simpa only [Finset.card_singleton] using Finset.card_union_le (positivePrefix H t) {0})

/-- Heavy blocks thickened to their bit positions inherit all Frostman prefix
bounds, with losses only from the threshold and one incomplete block. -/
theorem heavyProfile_bit_prefix_lower (f : ℕ → ℝ) (n r : ℕ) (hr : 0 < r)
    {β b E : ℝ} (hβ : 0 ≤ β) (hb : b ≤ 1) (hcap : ∀ j < n, f j ≤ r)
    (hprefix : ∀ k ≤ n, b*r*k-E ≤ ∑ j ∈ Finset.range k, f j) :
    ∀ t : ℕ, t ≤ r*n → (b-β)*t-E-r-1 ≤
      ((positivePrefix (blockBits r (heavyProfile f n r β)) t).card : ℝ) := by
  intro t htn
  have hk : t/r ≤ n := by
    have h := Nat.div_le_div_right htn (c := r)
    simpa only [Nat.mul_div_right _ hr] using h
  have hp := heavyProfile_prefix_lower f n r hβ hcap hprefix (t/r) hk
  have hc := blockBits_prefix_card_lower r t (heavyProfile f n r β)
  have hrange := range_prefix_card_le_positivePrefix (blockBits r (heavyProfile f n r β)) t
  have hc' : (r : ℝ)*((heavyProfile f n r β ∩ Finset.range (t/r)).card : ℝ) ≤
      ((blockBits r (heavyProfile f n r β) ∩ Finset.range t).card : ℝ) := by exact_mod_cast hc
  have hrange' : ((blockBits r (heavyProfile f n r β) ∩ Finset.range t).card : ℝ) ≤
      ((positivePrefix (blockBits r (heavyProfile f n r β)) t).card : ℝ)+1 := by exact_mod_cast hrange
  have hmul : r*(t/r) ≤ t := by simpa only [mul_comm] using Nat.div_mul_le_self t r
  have hrem : t < r*(t/r)+r := by
    have h := Nat.mod_lt t hr
    have he := Nat.mod_add_div t r
    nlinarith
  have hmul' : (r : ℝ)*(t/r : ℕ) ≤ t := by exact_mod_cast hmul
  have hrem' : (t : ℝ) < (r : ℝ)*(t/r : ℕ)+r := by exact_mod_cast hrem
  have hcoef := mul_le_mul_of_nonneg_right (show b-β ≤ 1 by linarith)
    (show 0 ≤ (t : ℝ)-(r : ℝ)*(t/r : ℕ) by linarith)
  nlinarith

end Submission.Lib.BR3SpatialTrees
