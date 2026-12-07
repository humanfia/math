-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, RelativeRank.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, RelativeRank.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseLocalization

/-! Uniqueness of a nonboundary in a filtered mod-two chain group. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open Set Topology
open Submission.Lib.ModTwoSingularChains
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains
attribute [local instance] chainGroup chainModule

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a vector space over two elements, every two nonzero classes agree
precisely when the space has dimension at most one. -/
def AtMostOne {G : Type*} [AddCommGroup G] [Module F G] (Z B : Submodule F G) : Prop :=
  ∀ ⦃x y⦄, x ∈ Z → y ∈ Z → x ∉ B → y ∉ B → x-y ∈ B

abbrev RankPair (U A : Set X) (k : ℕ) := AtMostOne (pairCycles U A k) (pairBounds U A k)

theorem atMostOne_of_exact {G : Type*} [AddCommGroup G] [Module F G] {Z B : Submodule F G}
    (h : Z ≤ B) : AtMostOne Z B := by
  intro x y hx _ hn
  exact (hn (h hx)).elim

/-- A chain map surjecting on homology preserves the upper rank bound. -/
theorem atMostOne_image {G H : Type*} [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
    {Z B : Submodule F G} {W D : Submodule F H} (f : G →ₗ[F] H)
    (hb : ∀ x ∈ B, f x ∈ D) (hs : ∀ y ∈ W, ∃ x ∈ Z, y-f x ∈ D)
    (h : AtMostOne Z B) : AtMostOne W D := by
  intro u v hu hv hnu hnv
  obtain ⟨x,hx,hu'⟩ := hs u hu
  obtain ⟨y,hy,hv'⟩ := hs v hv
  have hn (w z) (hw : w ∉ D) (hz : w-f z ∈ D) : z ∉ B :=
    fun hz' => hw (by simpa only [sub_add_cancel] using D.add_mem hz (hb z hz'))
  have he := hb _ (h hx hy (hn _ _ hnu hu') (hn _ _ hnv hv'))
  rw [map_sub] at he
  convert D.add_mem (D.sub_mem hu' hv') he using 1
  abel

/-- An inclusion reflecting boundaries gives the reverse rank bound. -/
theorem atMostOne_preimage {G H : Type*} [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
    {Z B : Submodule F G} {W D : Submodule F H} (f : G →ₗ[F] H)
    (hc : ∀ x ∈ Z, f x ∈ W) (hb : ∀ x ∈ Z, f x ∈ D → x ∈ B) (h : AtMostOne W D) :
    AtMostOne Z B := by
  intro x y hx hy hnx hny
  apply hb _ (Z.sub_mem hx hy)
  rw [map_sub]
  exact h (hc x hx) (hc y hy) (fun hh => hnx (hb x hx hh)) (fun hh => hny (hb y hy hh))

theorem rank_of_classifies {U A : Set X} {k : ℕ} {r : F → C X (k+1)}
    (h : PairClassifies U A k r) : RankPair U A k := by
  intro x y hx hy hnx hny
  let B := pairBounds U A k
  obtain ⟨i,h₀,_⟩ := h.2 0 (Submodule.zero_mem _)
  change 0-r i ∈ B at h₀
  rw [zero_sub,Submodule.neg_mem_iff] at h₀
  obtain ⟨j,hx',_⟩ := h.2 x hx
  obtain ⟨k',hy',_⟩ := h.2 y hy
  have hn (z a) (hz : z ∉ B) (ha : z-r a ∈ B) : a ≠ i := by
    rintro rfl
    exact hz (by simpa using B.add_mem ha h₀)
  have hj := hn x j hnx hx'
  have hk := hn y k' hny hy'
  have eqn : j = k' := by
    fin_cases i <;> fin_cases j <;> fin_cases k' <;> first | rfl | contradiction
  rw [← eqn] at hy'
  convert B.sub_mem hx' hy' using 1
  abel

private theorem old_fill {A P U : Set X} {k : ℕ} (hp : P ⊆ U) (h : ExactPair P A k)
    {z : C X (k+1)} (hz : z ∈ pairCycles U A k) (hb : z ∈ pairBounds U P k) :
    z ∈ pairBounds U A k := by
  obtain ⟨b,hb,hu⟩ := (bounds_iff z).mp hb
  have hc : d X k (z-d X (k+1) b) ∈ carrier A k := by
    rw [map_sub,d_d,sub_zero]; exact hz.2
  obtain ⟨c,hc',hv⟩ := (bounds_iff _).mp (h ⟨hu,hc⟩)
  refine (bounds_iff _).mpr ⟨b+c,(carrier U _).add_mem hb (carrier_mono hp _ hc'),?_⟩
  rwa [map_add,sub_add_eq_sub_sub]

theorem rank_add_lower {A P U : Set X} (ha : A ⊆ P) (hp : P ⊆ U) {k : ℕ}
    (hl : ExactPair P A k) (hc : RankPair U P k) : RankPair U A k := by
  apply atMostOne_preimage (LinearMap.id : C X (k+1) →ₗ[F] C X (k+1)) _ _ hc
  · exact fun _ hx => ⟨hx.1,carrier_mono ha _ hx.2⟩
  · exact fun _ hx => old_fill hp hl hx

theorem rank_add_upper {A P U : Set X} (ha : A ⊆ P) (hp : P ⊆ U) {k : ℕ}
    (hu : ExactPair U P k) (hc : RankPair P A k) : RankPair U A k := by
  apply atMostOne_image (LinearMap.id : C X (k+1) →ₗ[F] C X (k+1)) _ _ hc
  · intro x hx
    obtain ⟨b,hb,hd⟩ := (bounds_iff _).mp hx
    exact (bounds_iff x).mpr ⟨b,carrier_mono hp _ hb,hd⟩
  · intro x hx
    obtain ⟨b,hb,hd⟩ := (bounds_iff x).mp (hu ⟨hx.1,carrier_mono ha _ hx.2⟩)
    refine ⟨x-d X (k+1) b,⟨hd,?_⟩,?_⟩
    · change d X k (x-d X (k+1) b) ∈ carrier A k
      rw [map_sub,d_d,sub_zero]; exact hx.2
    · change x-(x-d X (k+1) b) ∈ pairBounds U A k
      rw [sub_sub_cancel]
      exact le_sup_left (α := Submodule F (C X (k+1))) ⟨b,hb,rfl⟩

/-- When only one layer can contribute in degree k and that layer is at
most one-dimensional, the entire truncated reference group is at most one-dimensional. -/
theorem rank_filtration (S : ℕ → Set X) (hS : Monotone S) {k i N : ℕ} (hi : i < N)
    (hc : RankPair (S (i+1)) (S i) k)
    (hex : ∀ j < N, j ≠ i → ExactPair (S (j+1)) (S j) k) : RankPair (S N) (S 0) k := by
  have lo (j : ℕ) (hj : j ≤ i) : ExactPair (S j) (S 0) k := by
    induction j with
    | zero => exact exactPair_self _ _
    | succ j ih =>
      exact attach (hS (Nat.zero_le j)) (hS (Nat.le_succ j)) (hex _ (by omega) (by omega))
        (ih (by omega))
  have hr : RankPair (S (i+1)) (S 0) k := rank_add_lower (hS (Nat.zero_le i))
    (hS (Nat.le_succ i)) (lo i le_rfl) hc
  induction N,hi using Nat.le_induction with
  | base => exact hr
  | succ j hj ih =>
    exact rank_add_upper (hS (Nat.zero_le j)) (hS (Nat.le_succ j))
      (hex j (Nat.lt_succ_self _) (by omega)) (ih (fun p hp => hex p (by omega)))

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration
