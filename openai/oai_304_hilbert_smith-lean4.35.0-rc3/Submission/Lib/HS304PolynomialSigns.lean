-- Adapted from: here:o197
import Mathlib
import Submission.Lib.HS304SphereWittInputs
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Elementary topology of literal Boolean polynomial sets

Finite sign descriptions, dense open sign regions, and open-piece extraction
from finite covers. The relative-topology lemmas apply after continuous pullback
to any space, including spheres. No projection closure, semialgebraic
triangulation, or fibre trivialization is assumed or asserted.
-/

set_option autoImplicit false

namespace Submission.Lib.HS304PolynomialSigns

open TopologicalSpace
open Submission.Lib.HS304SphereWittInputs

/-- A literal Boolean polynomial set is determined by finitely many strict
polynomial sign tests. Identically zero polynomials can be omitted. -/
theorem polynomialSet_finite_sign_data {ι : Type} {S : Set (ι → ℝ)}
    (hS : PolynomialSet ι S) :
    ∃ P : Finset (MvPolynomial ι ℝ), (∀ p ∈ P, p ≠ 0) ∧
      ∀ x y : ι → ℝ,
        (∀ p ∈ P, (0 < MvPolynomial.eval x p ↔ 0 < MvPolynomial.eval y p)) →
        (x ∈ S ↔ y ∈ S) := by
  classical
  induction hS with
  | positive p =>
      by_cases hp : p = 0
      · exact ⟨∅, by simp, by simp [hp]⟩
      · exact ⟨{p}, by simpa using hp, fun x y h => h p (by simp)⟩
  | compl h ih =>
      obtain ⟨P, hP, hsign⟩ := ih
      exact ⟨P, hP, fun x y hxy => not_congr (hsign x y hxy)⟩
  | inter h₁ h₂ ih₁ ih₂ =>
      obtain ⟨P, hP, hsignP⟩ := ih₁
      obtain ⟨Q, hQ, hsignQ⟩ := ih₂
      refine ⟨P ∪ Q, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hP p hp
        · exact hQ p hp
      · intro x y hxy
        exact and_congr (hsignP x y (fun p hp => hxy p (Finset.mem_union_left Q hp)))
          (hsignQ x y (fun p hp => hxy p (Finset.mem_union_right P hp)))
  | union h₁ h₂ ih₁ ih₂ =>
      obtain ⟨P, hP, hsignP⟩ := ih₁
      obtain ⟨Q, hQ, hsignQ⟩ := ih₂
      refine ⟨P ∪ Q, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hP p hp
        · exact hQ p hp
      · intro x y hxy
        exact or_congr (hsignP x y (fun p hp => hxy p (Finset.mem_union_left Q hp)))
          (hsignQ x y (fun p hp => hxy p (Finset.mem_union_right P hp)))

/-- Outside finitely many nonzero polynomial zero loci, membership in a
Boolean polynomial set is constant on a neighborhood. This is an elementary
sign fact; it does not assert projection closure or Hardt triviality. -/
theorem polynomialSet_locally_constant_off_zeros {ι : Type} {S : Set (ι → ℝ)}
    (hS : PolynomialSet ι S) :
    ∃ P : Finset (MvPolynomial ι ℝ), (∀ p ∈ P, p ≠ 0) ∧
      ∀ x : ι → ℝ, (∀ p ∈ P, MvPolynomial.eval x p ≠ 0) →
        ∃ U : Opens (ι → ℝ), x ∈ U ∧ ∀ y ∈ U, (y ∈ S ↔ x ∈ S) := by
  classical
  obtain ⟨P, hP, hsign⟩ := polynomialSet_finite_sign_data hS
  refine ⟨P, hP, ?_⟩
  intro x hzero
  have hp (p : P) : ∀ᶠ y in nhds x,
      (0 < MvPolynomial.eval x p.val ↔ 0 < MvPolynomial.eval y p.val) := by
    rcases lt_or_gt_of_ne (hzero p.val p.property) with hn | hp
    · filter_upwards [(isOpen_lt p.val.continuous_eval continuous_const).mem_nhds hn]
        with y hy
      exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge hy.le)
    · filter_upwards [(isOpen_lt continuous_const p.val.continuous_eval).mem_nhds hp]
        with y hy
      exact iff_of_true hp hy
  have hall : ∀ᶠ y in nhds x, ∀ p : P,
      (0 < MvPolynomial.eval x p.val ↔ 0 < MvPolynomial.eval y p.val) :=
    Filter.eventually_all.mpr hp
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hall
  refine ⟨⟨U, hUopen⟩, hxU, ?_⟩
  intro y hy
  exact (hsign x y (fun p hp => hU hy ⟨p, hp⟩)).symm

/-- A nonzero polynomial cannot vanish on a nonempty Euclidean open. The
proof uses a product ball and polynomial uniqueness on infinite-sided boxes. -/
theorem polynomial_zero_interior_empty {ι : Type} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    interior {x : ι → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxN := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hxN
  apply hp
  apply MvPolynomial.funext_set (fun i => Metric.ball (x i) r) (fun i =>
    Set.Infinite.of_accPt (Metric.isOpen_ball.preperfect (x i) (Metric.mem_ball_self hr)))
  intro y hy
  have hyB : y ∈ Metric.ball x r := by rwa [ball_pi x hr]
  simpa only [Set.mem_ofPred_eq, map_zero] using hball hyB

/-- The complement of finitely many nonzero polynomial zero loci is open
and dense, in every finite-dimensional real coordinate space. -/
theorem polynomial_nonzero_region_open_dense {ι : Type} [Fintype ι]
    (P : Finset (MvPolynomial ι ℝ)) (hP : ∀ p ∈ P, p ≠ 0) :
    IsOpen {x : ι → ℝ | ∀ p ∈ P, MvPolynomial.eval x p ≠ 0} ∧
      Dense {x : ι → ℝ | ∀ p ∈ P, MvPolynomial.eval x p ≠ 0} := by
  let f : MvPolynomial ι ℝ → Set (ι → ℝ) := fun p => {x | MvPolynomial.eval x p ≠ 0}
  have hopen (p : MvPolynomial ι ℝ) : IsOpen (f p) :=
    (isClosed_eq p.continuous_eval continuous_const).isOpen_compl
  have hdense (p : MvPolynomial ι ℝ) (hp : p ∈ P) : Dense (f p) :=
    interior_eq_empty_iff_dense_compl.mp (polynomial_zero_interior_empty p (hP p hp))
  have heq : {x : ι → ℝ | ∀ p ∈ P, MvPolynomial.eval x p ≠ 0} =
      ⋂₀ (f '' (P : Set (MvPolynomial ι ℝ))) := by
    ext x
    simp [f]
  rw [heq]
  exact ⟨(P.finite_toSet.image f).isOpen_sInter (by
    rintro _ ⟨p, hp, rfl⟩
    exact hopen p), (P.finite_toSet.image f).dense_sInter (by
      rintro _ ⟨p, hp, rfl⟩
      exact hopen p) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hdense p hp)⟩

/-- A Boolean polynomial set and its complement have interiors whose union
is dense. This supplies the elementary dense-open part of semialgebraic
sign stratification; no projection or fibre triviality is asserted. -/
theorem polynomialSet_dense_interiors {ι : Type} [Fintype ι] {S : Set (ι → ℝ)}
    (hS : PolynomialSet ι S) : Dense (interior S ∪ interior Sᶜ) := by
  obtain ⟨P, hP, hlocal⟩ := polynomialSet_locally_constant_off_zeros hS
  apply (polynomial_nonzero_region_open_dense P hP).2.mono
  intro x hx
  obtain ⟨W, hxW, hW⟩ := hlocal x hx
  by_cases hxS : x ∈ S
  · exact Or.inl ((W.isOpen.subset_interior_iff.mpr
      (fun y hy => (hW y hy).mpr hxS)) hxW)
  · exact Or.inr ((W.isOpen.subset_interior_iff.mpr
      (fun y hy hyS => hxS ((hW y hy).mp hyS))) hxW)

/-- Boolean combinations of open inequalities have nowhere dense frontier
after pullback to any topological space. In particular this applies to the
relative topology of a sphere, even when a polynomial vanishes on the whole sphere. -/
theorem polynomialSet_preimage_frontier_nowhereDense {ι : Type} {S : Set (ι → ℝ)}
    (hS : PolynomialSet ι S) {X : Type} [TopologicalSpace X]
    (g : X → (ι → ℝ)) (hg : Continuous g) : IsNowhereDense (frontier (g ⁻¹' S)) := by
  induction hS with
  | positive p =>
      have ho : IsOpen (g ⁻¹' {x | 0 < MvPolynomial.eval x p}) :=
        (isOpen_lt continuous_const p.continuous_eval).preimage hg
      apply isClosed_frontier.isNowhereDense_iff.mpr
      rw [← frontier_compl]
      exact interior_frontier ho.isClosed_compl
  | compl h ih => simpa only [Set.preimage_compl, frontier_compl] using ih
  | inter h₁ h₂ ih₁ ih₂ =>
      rw [Set.preimage_inter]
      apply (ih₁.union ih₂).mono
      exact (frontier_inter_subset _ _).trans (Set.union_subset_union
        Set.inter_subset_left Set.inter_subset_right)
  | union h₁ h₂ ih₁ ih₂ =>
      rw [Set.preimage_union]
      apply (ih₁.union ih₂).mono
      exact (frontier_union_subset _ _).trans (Set.union_subset_union
        Set.inter_subset_left Set.inter_subset_right)

/-- Every finite Boolean-polynomial cover has a piece containing a nonempty
open subregion of any prescribed nonempty open. This extracts an open stratum
from a finite semialgebraic partition without semialgebraic dimension theory. -/
theorem polynomialSet_finite_cover_has_open_piece {ι α : Type}
    (s : Finset α) (S : α → Set (ι → ℝ))
    (hS : ∀ a ∈ s, PolynomialSet ι (S a))
    {X : Type} [TopologicalSpace X] (g : X → (ι → ℝ)) (hg : Continuous g)
    (V : Opens X) (hV : (V : Set X).Nonempty)
    (hcover : ∀ x ∈ V, ∃ a ∈ s, g x ∈ S a) :
    ∃ a ∈ s, ∃ W : Opens X, (W : Set X).Nonempty ∧ W ≤ V ∧
      (W : Set X) ⊆ g ⁻¹' S a := by
  have hn : IsNowhereDense (⋃ a ∈ s, frontier (g ⁻¹' S a)) :=
    IsNowhereDense.biUnion (fun a ha =>
      polynomialSet_preimage_frontier_nowhereDense (hS a ha) g hg)
  have hd : Dense (closure (⋃ a ∈ s, frontier (g ⁻¹' S a)))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp hn
  obtain ⟨x, hxC, hxV⟩ := hd.exists_mem_open V.isOpen hV
  obtain ⟨a, ha, hxa⟩ := hcover x hxV
  have hxn : x ∉ frontier (g ⁻¹' S a) := by
    intro hx
    exact hxC (subset_closure (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hx⟩⟩))
  have hxi : x ∈ interior (g ⁻¹' S a) :=
    (mem_interior_iff_notMem_frontier (s := g ⁻¹' S a) (x := x) hxa).mpr hxn
  exact ⟨a, ha, ⟨(V : Set X) ∩ interior (g ⁻¹' S a), V.isOpen.inter isOpen_interior⟩,
    ⟨x, hxV, hxi⟩, (fun _ hx => hx.1), (fun _ hx => interior_subset hx.2)⟩

end Submission.Lib.HS304PolynomialSigns
