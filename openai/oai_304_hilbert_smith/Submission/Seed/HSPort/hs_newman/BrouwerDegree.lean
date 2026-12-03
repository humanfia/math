-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/BrouwerDegree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.AmbientDomain
public import Submission.Seed.HSPort.hs_newman.LocalDegreeAdditivity

/-!
# A Brouwer degree function on Euclidean open sets
-/

public section

namespace Submission.Seed.HSPort.hs_newman

open Set Function
open scoped unitInterval BigOperators

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : Set E} {n : ℕ}

/-- Admissibility for the degree of a continuous map on an open domain. -/
def DegreeAdmissible (f : A → E) (W : Set A) (y : E) : Prop :=
  Continuous f ∧ IsOpen W ∧ IsCompact (closure W) ∧ y ∉ f '' frontier W

/-- An integer degree function; its value outside admissible triples is set to zero. -/
def brouwerDegree (hA : IsOpen A) (e : HomologyCoordinate (OnePoint E) n)
    (f : A → E) (W : Set A) (y : E) : ℤ := by
  classical
  exact if h : DegreeAdmissible f W y then
    (Classical.choice (nonempty_compactifiedLocalMap_ambient hA W h.2.1 h.2.2.1
      ⟨f, h.1⟩ y h.2.2.2)).degree e
  else 0

/-- Any admissible compactification computes the chosen degree function. -/
theorem brouwerDegree_eq (hA : IsOpen A) (e : HomologyCoordinate (OnePoint E) n)
    (f : A → E) (hf : Continuous f) (W : Set A) (hW : IsOpen W)
    (hK : IsCompact (closure W)) (y : E) (hy : y ∉ f '' frontier W)
    (D : CompactifiedLocalMap (ambientSet W) (ambientClosureMap W hK ⟨f, hf⟩) y) :
    brouwerDegree hA e f W y = D.degree e := by
  rw [brouwerDegree, dite_eq_left (show DegreeAdmissible f W y from ⟨hf, hW, hK, hy⟩)]
  exact CompactifiedLocalMap.degree_eq _ D (isOpen_ambientSet hA hW)
    (isCompact_closure_ambientSet W hK) e

/-- Identity normalization. -/
theorem brouwerDegree_identity (hA : IsOpen A) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 2))
    (W : Set A) (hW : IsOpen W) (hK : IsCompact (closure W)) (z : A) (hz : z ∈ W) :
    brouwerDegree hA e (fun x : A => (x : E)) W (z : E) = 1 := by
  have hy : (z : E) ∉ (Subtype.val : A → E) '' frontier W := by
    rintro ⟨x, hx, hxz⟩
    have hxz' : x = z := Subtype.ext hxz
    subst x
    exact hx.2 (by rwa [hW.interior_eq])
  let D := Classical.choice (nonempty_compactifiedLocalMap_ambient hA W hW hK
    ⟨Subtype.val, continuous_subtype_val⟩ (z : E) hy)
  rw [brouwerDegree_eq hA e _ continuous_subtype_val W hW hK _ hy D]
  exact D.degree_eq_one (ambientSet W) (isOpen_ambientSet hA hW)
    ⟨z, hz, rfl⟩ Subset.rfl (fun _ _ => rfl) (fun _ _ hx => hx) k e

/-- Homotopy invariance, including a continuously moving target. -/
theorem brouwerDegree_homotopy (hA : IsOpen A) (e : HomologyCoordinate (OnePoint E) n)
    (W : Set A) (hW : IsOpen W) (hK : IsCompact (closure W))
    (H : I × A → E) (hH : Continuous H) (q : I → E) (hq : Continuous q)
    (havoid : ∀ t : I, q t ∉ (fun x : A => H (t, x)) '' frontier W) :
    brouwerDegree hA e (fun x => H (0, x)) W (q 0) =
      brouwerDegree hA e (fun x => H (1, x)) W (q 1) := by
  have hf₀ : Continuous (fun x : A => H (0, x)) := by fun_prop
  have hf₁ : Continuous (fun x : A => H (1, x)) := by fun_prop
  let D₀ := Classical.choice (nonempty_compactifiedLocalMap_ambient hA W hW hK
    ⟨fun x => H (0, x), hf₀⟩ (q 0) (havoid 0))
  let D₁ := Classical.choice (nonempty_compactifiedLocalMap_ambient hA W hW hK
    ⟨fun x => H (1, x), hf₁⟩ (q 1) (havoid 1))
  rw [brouwerDegree_eq hA e _ hf₀ W hW hK _ (havoid 0) D₀,
    brouwerDegree_eq hA e _ hf₁ W hW hK _ (havoid 1) D₁]
  let F : C(I × closure (ambientSet W), E) :=
    ⟨fun z => H (z.1, ambientClosureLift W hK z.2),
      hH.comp (continuous_fst.prodMk ((continuous_ambientClosureLift W hK).comp continuous_snd))⟩
  apply D₀.degree_homotopy D₁ (isOpen_ambientSet hA hW) (isCompact_closure_ambientSet W hK)
    F ⟨q, hq⟩ (fun _ => rfl) (fun _ => rfl) rfl rfl _ e
  intro t x hx
  exact ambientClosureMap_boundary_avoids W hK ⟨fun x => H (t, x), by fun_prop⟩
    (q t) (havoid t) x hx

/-- Disjoint open pieces covering an admissible fiber are themselves admissible. -/
theorem avoids_frontier_of_disjoint_cover {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) (W : Set X) (y : Y) (hy : y ∉ f '' frontier W)
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hUW : ∀ i, U i ⊆ W)
    (hd : Pairwise (Disjoint on U))
    (hcover : ∀ x ∈ W, f x = y → ∃ i, x ∈ U i) : ∀ i, y ∉ f '' frontier (U i) := by
  intro i
  rintro ⟨x, hx, hfx⟩
  have hxW : x ∈ W := by
    by_contra hn
    exact hy ⟨x, ⟨closure_mono (hUW i) hx.1, fun hi => hn (interior_subset hi)⟩, hfx⟩
  obtain ⟨j, hj⟩ := hcover x hxW hfx
  by_cases hji : j = i
  · exact hx.2 (by simpa only [(hU i).interior_eq] using hji ▸ hj)
  · exact disjoint_left.mp ((hd (Ne.symm hji)).closure_left (hU j)) hx.1 hj

/-- Finite additivity of Brouwer degree. -/
theorem brouwerDegree_sum {ι : Type} [Fintype ι]
    (hA : IsOpen A) (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 1))
    (f : A → E) (hf : Continuous f) (W : Set A) (hW : IsOpen W)
    (hK : IsCompact (closure W)) (y : E) (hy : y ∉ f '' frontier W)
    (U : ι → Set A) (hU : ∀ i, IsOpen (U i)) (hUW : ∀ i, U i ⊆ W)
    (hd : Pairwise (Disjoint on U))
    (hcover : ∀ x ∈ W, f x = y → ∃ i, x ∈ U i) :
    brouwerDegree hA e f W y = ∑ i, brouwerDegree hA e f (U i) y := by
  classical
  have hKU : ∀ i, IsCompact (closure (U i)) := fun i =>
    hK.of_isClosed_subset isClosed_closure (closure_mono (hUW i))
  have hyU : ∀ i, y ∉ f '' frontier (U i) :=
    avoids_frontier_of_disjoint_cover f W y hy U hU hUW hd hcover
  let D := Classical.choice (nonempty_compactifiedLocalMap_ambient hA W hW hK ⟨f, hf⟩ y hy)
  let DU := fun i => Classical.choice
    (nonempty_compactifiedLocalMap_ambient hA (U i) (hU i) (hKU i) ⟨f, hf⟩ y (hyU i))
  have hdisj : Pairwise (Disjoint on (fun i => ambientSet (U i))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    have hzz : z' = z := Subtype.ext he
    exact disjoint_left.mp (hd hij) hz (hzz ▸ hz')
  rw [brouwerDegree_eq hA e f hf W hW hK y hy D]
  calc
    D.degree e = ∑ i, (DU i).degree e := by
      apply D.degree_sum (isOpen_ambientSet hA hW) (isCompact_closure_ambientSet W hK)
        (fun i => ambientSet (U i)) (fun i => isOpen_ambientSet hA (hU i))
        (fun i => image_mono (hUW i)) hdisj
        (fun i => ambientClosureMap (U i) (hKU i) ⟨f, hf⟩) DU (fun _ _ => rfl) _ k e
      intro x hx hfx
      obtain ⟨i, hi⟩ := hcover (ambientClosureLift W hK x)
        ((ambientClosureLift_mem_iff W hK x).mpr hx) hfx
      exact ⟨i, ambientClosureLift W hK x, hi, rfl⟩
    _ = ∑ i, brouwerDegree hA e f (U i) y := by
      apply Finset.sum_congr rfl
      intro i _
      exact (brouwerDegree_eq hA e f hf (U i) (hU i) (hKU i) y (hyU i) (DU i)).symm

/-- Binary additivity in the usual Brouwer degree axioms. -/
theorem brouwerDegree_add (hA : IsOpen A) (k : ℕ)
    (e : HomologyCoordinate (OnePoint E) (k + 1))
    (f : A → E) (hf : Continuous f) (W : Set A) (hW : IsOpen W)
    (hK : IsCompact (closure W)) (y : E) (hy : y ∉ f '' frontier W)
    (U V : Set A) (hU : IsOpen U) (hV : IsOpen V) (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hd : Disjoint U V) (hcover : ∀ x ∈ W, f x = y → x ∈ U ∪ V) :
    brouwerDegree hA e f W y = brouwerDegree hA e f U y + brouwerDegree hA e f V y := by
  let S : Bool → Set A := fun b => cond b V U
  have hS : ∀ b, IsOpen (S b) := by intro b; cases b; exact hU; exact hV
  have hSW : ∀ b, S b ⊆ W := by intro b; cases b; exact hUW; exact hVW
  have hdS : Pairwise (Disjoint on S) := by
    intro b c hbc
    cases b <;> cases c
    · exact False.elim (hbc rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hbc rfl)
  have hcS : ∀ x ∈ W, f x = y → ∃ b, x ∈ S b := by
    intro x hx hfx
    rcases hcover x hx hfx with hu | hv
    · exact ⟨false, hu⟩
    · exact ⟨true, hv⟩
  simpa [S, add_comm] using brouwerDegree_sum hA k e f hf W hW hK y hy S hS hSW hdS hcS

/-- Existence of an integer Brouwer degree with normalization, additivity,
and homotopy invariance for both maps and targets. -/
theorem exists_brouwer_degree_three (A : Set (EuclideanSpace ℝ (Fin 3))) (hA : IsOpen A) :
    ∃ d : (A → EuclideanSpace ℝ (Fin 3)) → Set A → EuclideanSpace ℝ (Fin 3) → ℤ,
      (∀ W : Set A, IsOpen W → IsCompact (closure W) → ∀ z ∈ W,
        d (fun x : A => (x : EuclideanSpace ℝ (Fin 3))) W z.val = 1) ∧
      (∀ f : A → EuclideanSpace ℝ (Fin 3), Continuous f →
        ∀ W : Set A, IsOpen W → IsCompact (closure W) →
        ∀ y, y ∉ f '' frontier W → ∀ U V : Set A,
        IsOpen U → IsOpen V → U ⊆ W → V ⊆ W → Disjoint U V →
        (∀ x ∈ W, f x = y → x ∈ U ∪ V) → d f W y = d f U y + d f V y) ∧
      (∀ W : Set A, IsOpen W → IsCompact (closure W) →
        ∀ H : I × A → EuclideanSpace ℝ (Fin 3), Continuous H →
        ∀ q : I → EuclideanSpace ℝ (Fin 3), Continuous q →
        (∀ t : I, q t ∉ (fun x : A => H (t, x)) '' frontier W) →
        d (fun x => H (0, x)) W (q 0) = d (fun x => H (1, x)) W (q 1)) := by
  let e := euclideanHomologyCoordinate 2
  refine ⟨brouwerDegree hA e, ?_, ?_, ?_⟩
  · exact brouwerDegree_identity hA 1 e
  · exact brouwerDegree_add hA 2 e
  · exact brouwerDegree_homotopy hA e

end

end Submission.Seed.HSPort.hs_newman
