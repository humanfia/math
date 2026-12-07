import Submission.Lib.ModTwoRectangleHomology.Suspension

-- Adapted from: here:o017
-- x0074, commit 01ce592, BoxShell.lean

/-! # The reduced homology of rectangular shells -/

namespace Submission.Lib.ModTwoRectangleHomology.BoxShell

open Set Function Submission.Lib.ModTwoSingularChains
open Submission.Lib.ModTwoRectangleHomology.ReducedChains
attribute [local instance] ReducedChains.chainGroup ReducedChains.chainModule
open scoped Topology

noncomputable section

variable {ι : Type*}

/-- A closed rectangle in the interior of a larger open box. The sides of the inner
rectangle may collapse, and the outer coordinate intervals may be unbounded. -/
structure Box (ι : Type*) where
  window : ι → Set ℝ
  isOpen_window : ∀ j, IsOpen (window j)
  convex_window : ∀ j, Convex ℝ (window j)
  lo : ι → ℝ
  hi : ι → ℝ
  le : ∀ j, lo j ≤ hi j
  below : ∀ j, ∃ a ∈ window j, a < lo j
  above : ∀ j, ∃ b ∈ window j, hi j < b

namespace Box

variable (B : Box ι)

def domain := univ.pi B.window

def exterior (J : Finset ι) : Set (ι → ℝ) :=
  {x | ∃ i ∈ J, x i < B.lo i ∨ B.hi i < x i}

def shell (J : Finset ι) : Set (ι → ℝ) := B.domain ∩ B.exterior J

private def side (J : Finset ι) (j : ι) (W : Set ℝ) : Set (ι → ℝ) :=
  B.domain ∩ (B.exterior J ∪ (fun x => x j) ⁻¹' W)

private abbrev lower (J : Finset ι) (j : ι) := B.side J j (Iio (B.lo j))
private abbrev upper (J : Finset ι) (j : ι) := B.side J j (Ioi (B.hi j))

theorem open_domain [Fintype ι] : IsOpen B.domain := isOpen_set_pi (Set.toFinite _) (fun i _ => B.isOpen_window i)

theorem convex_domain : Convex ℝ B.domain := convex_pi (fun i _ => B.convex_window i)

theorem open_exterior (J : Finset ι) : IsOpen (B.exterior J) := by
  have he : B.exterior J = ⋃ i ∈ J, (fun x : ι → ℝ => x i) ⁻¹' (Iio (B.lo i) ∪ Ioi (B.hi i)) := by
    ext x; simp [exterior]
  rw [he]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => (isOpen_Iio.union isOpen_Ioi).preimage (continuous_apply i)

private theorem open_side [Fintype ι] (J : Finset ι) (j : ι) {W : Set ℝ} (h : IsOpen W) :
    IsOpen (B.side J j W) :=
  B.open_domain.inter ((B.open_exterior J).union (h.preimage (continuous_apply j)))

private theorem convex_mem {E : Type*} [AddCommMonoid E] [Module ℝ E] {A : Set E} {x y : E}
    (hA : Convex ℝ A) (hx : x ∈ A) (hy : y ∈ A) (a : unitInterval) :
    (1 - (a : ℝ)) • x + (a : ℝ) • y ∈ A :=
  hA hx hy (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel _ _)

private theorem contractible_side [DecidableEq ι] (J : Finset ι) (j : ι) (hj : j ∉ J) {W : Set ℝ}
    (hw : Convex ℝ W) (p : ι → ℝ) (hp : p ∈ B.domain) (hpj : p j ∈ W) :
    ContractibleSpace (B.side J j W) := by
  let S := B.side J j W
  let flat (x : ι → ℝ) := update x j (p j)
  have hf (x : ι → ℝ) (hx : x ∈ B.domain) : flat x ∈ B.domain := by
    intro i _
    by_cases h : i = j
    · subst i; simpa [flat] using hp j (mem_univ j)
    · simpa [flat, h] using hx i (mem_univ i)
  have fmem (x : S) : flat x.val ∈ S := ⟨hf x.val x.property.1, Or.inr (by simpa [flat] using hpj)⟩
  have fc : Continuous flat := continuous_pi (fun i => by
    by_cases h : i = j
    · subst i; simpa [flat] using (continuous_const (X := ι → ℝ) (y := p j))
    · simpa [flat, h] using (continuous_apply i : Continuous (fun x : ι → ℝ => x i)))
  let f : C(S,S) := ⟨fun x => ⟨flat x.val, fmem x⟩, (fc.comp continuous_subtype_val).subtype_mk _⟩
  let q : S := ⟨p, hp, Or.inr hpj⟩
  let interp (a : unitInterval) (x y : ι → ℝ) := (1 - (a : ℝ)) • x + (a : ℝ) • y
  have hm (a : unitInterval) (x : S) : interp a x.val (flat x.val) ∈ S := by
    refine ⟨convex_mem B.convex_domain x.property.1 (hf _ x.property.1) a, ?_⟩
    rcases x.property.2 with ⟨i, hi, h⟩ | h
    · refine Or.inl ⟨i, hi, ?_⟩
      have hij : i ≠ j := fun he => hj (he ▸ hi)
      have he : interp a x.val (flat x.val) i = x.val i := by
        simp [interp, flat, hij]; ring
      rw [he]; exact h
    · apply Or.inr
      change (1 - (a : ℝ)) • x.val j + (a : ℝ) • flat x.val j ∈ W
      exact convex_mem hw h (by simpa [flat] using hpj) a
  let H : (.id S : ContinuousMap S S).Homotopy f := {
    toFun := fun z => ⟨interp z.1 z.2.val (flat z.2.val), hm _ _⟩
    continuous_toFun := Continuous.subtype_mk (by dsimp [interp]; fun_prop) _
    map_zero_left := fun x => Subtype.ext (by simp [interp])
    map_one_left := fun x => Subtype.ext (by simp [interp, f]) }
  have hm' (a : unitInterval) (x : S) : interp a (flat x.val) p ∈ S :=
    ⟨convex_mem B.convex_domain (hf _ x.property.1) hp a,
      Or.inr (convex_mem hw (by simpa [flat] using hpj : flat x.val j ∈ W) hpj a)⟩
  let H' : f.Homotopy (.const S q) := {
    toFun := fun z => ⟨interp z.1 (flat z.2.val) p, hm' _ _⟩
    continuous_toFun := Continuous.subtype_mk (by dsimp [interp]; fun_prop) _
    map_zero_left := fun x => Subtype.ext (by simp [interp, f])
    map_one_left := fun x => Subtype.ext (by simp [interp, q]) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨q, ⟨H.trans H'⟩⟩

private theorem lower_contractible [DecidableEq ι] (J : Finset ι) {j : ι} (hj : j ∉ J) :
    ContractibleSpace (B.lower J j) := by
  choose p hp hjp using B.below
  exact B.contractible_side J j hj (convex_Iio _) p (fun i _ => hp i) (hjp j)

private theorem upper_contractible [DecidableEq ι] (J : Finset ι) {j : ι} (hj : j ∉ J) :
    ContractibleSpace (B.upper J j) := by
  choose p hp hjp using B.above
  exact B.contractible_side J j hj (convex_Ioi _) p (fun i _ => hp i) (hjp j)

private theorem union_side [DecidableEq ι] (J : Finset ι) (j : ι) :
    B.lower J j ∪ B.upper J j = B.shell (insert j J) := by
  ext x
  simp only [shell, side, exterior, mem_union, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_ofPred_eq,
    Finset.mem_insert]
  grind

private theorem inter_side (J : Finset ι) (j : ι) :
    B.lower J j ∩ B.upper J j = B.shell J := by
  ext x
  simp only [shell, side, mem_union, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi]
  have := B.le j
  grind

@[local simp] private theorem shell_empty : B.shell ∅ = ∅ := by ext; simp [shell, exterior]

private theorem shell_nonempty {J : Finset ι} (hJ : J.Nonempty) : (B.shell J).Nonempty := by
  obtain ⟨j, hj⟩ := hJ
  choose p hp hpl using B.below
  exact ⟨p, fun i _ => hp i, j, hj, Or.inl (hpl j)⟩

/-- Increasing the outer box and decreasing the closed inner rectangle enlarges all the
shells in the computation. -/
def Nested (D : Box ι) : Prop := (∀ j, B.window j ⊆ D.window j) ∧
  (∀ j, B.lo j ≤ D.lo j) ∧ ∀ j, D.hi j ≤ B.hi j

private theorem side_mono {D : Box ι} (h : B.Nested D) (J : Finset ι) (j : ι) {W W' : Set ℝ}
    (hh : W ⊆ W') : B.side J j W ⊆ D.side J j W' := by
  rintro x ⟨hx, e⟩
  refine ⟨fun i hi => h.1 i (hx i hi), ?_⟩
  rcases e with ⟨i, hi, lo | up⟩ | hw
  · exact Or.inl ⟨i, hi, Or.inl (lo.trans_le (h.2.1 i))⟩
  · exact Or.inl ⟨i, hi, Or.inr ((h.2.2 i).trans_lt up)⟩
  · exact Or.inr (hh hw)

/-- There are exactly two top reduced homology classes. For two nested rectangular shells,
one and the same pair of ambient chains represents both groups. -/
theorem classify_nested [Fintype ι] [DecidableEq ι] {D : Box ι} (h : B.Nested D) (J : Finset ι) :
    ∃ r : F → C (ι → ℝ) J.card,
      Classifies (B.shell J) J.card r ∧ Classifies (D.shell J) J.card r := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, shell_empty]
    exact ⟨_, empty_bottom, empty_bottom⟩
  | insert j J hj ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    rw [Finset.card_insert_of_notMem hj, ← B.union_side, ← D.union_side]
    rw [← B.inter_side J j] at hr
    rw [← D.inter_side J j] at hr'
    let := B.lower_contractible J hj
    let := B.upper_contractible J hj
    let := D.lower_contractible J hj
    let := D.upper_contractible J hj
    obtain ⟨u, v, hu, hv, hdu, hdv⟩ := exists_fillings hr.1
    refine ⟨_, classifies_difference (B.open_side J j isOpen_Iio) (B.open_side J j isOpen_Ioi)
      _ hr hu hv hdu hdv, classifies_difference (D.open_side J j isOpen_Iio) (D.open_side J j isOpen_Ioi)
      _ hr' ?_ ?_ hdu hdv⟩
    · exact fun i => carrier_mono (B.side_mono h J j (Iio_subset_Iio (h.2.1 j))) _ (hu i)
    · exact fun i => carrier_mono (B.side_mono h J j (Ioi_subset_Ioi (h.2.2 j))) _ (hv i)

/-- All the other reduced homology groups of the shell vanish. -/
theorem fill_except_top [Fintype ι] [DecidableEq ι] (J : Finset ι) (n : ℕ) (hn : n ≠ J.card) :
    cycles (B.shell J) n ≤ boundaries (B.shell J) n := by
  induction J using Finset.induction_on generalizing n with
  | empty =>
    rw [shell_empty]
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact exact_empty_succ n
  | insert j J hj ih =>
    cases n with
    | zero => exact exact_bottom_of_nonempty (B.shell_nonempty (Finset.insert_nonempty j J))
    | succ n =>
      have hn' : n ≠ J.card := by simpa only [Finset.card_insert_of_notMem hj, Nat.succ_ne_succ_iff] using hn
      let := B.lower_contractible J hj
      let := B.upper_contractible J hj
      have hr := classifies_zero (ih n hn')
      rw [← B.inter_side J j] at hr
      rw [← B.union_side]
      obtain ⟨r, hr⟩ := suspension (B.open_side J j isOpen_Iio) (B.open_side J j isOpen_Ioi) n hr
      exact exact_of_classifies_unit hr

end Box
end
end Submission.Lib.ModTwoRectangleHomology.BoxShell
