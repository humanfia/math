import Submission.Seed.HSPort.hs_newman.BrouwerDegree
import Submission.Seed.HSPort.hs_newman.DegreeAxioms

/-!
The degree-one argument from `Submission.Seed.HSPort.hs_newman.DegreeOne`
uses only the degree axioms and a normed real target. Here it is stated
without the seed's restriction to dimension three.
-/

open Set Function Topology
open Submission.Seed.HSPort.hs_newman

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A singleton identity fiber normalizes any degree satisfying the usual axioms. -/
theorem degree_one_of_axioms (A : Set E)
    (d : (A → E) → Set A → E → ℤ)
    (hnorm : ∀ (W : Set A), IsOpen W → IsCompact (closure W) →
      ∀ z ∈ W, d (fun x : A => (x : E)) W (z : E) = 1)
    (hadd : Additivity d) (hhom : HomotopyInvariance d)
    (f : A → E) (hf : Continuous f)
    (W : Set A) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (D : Set E) (hD : IsConnected D) (havoid : Disjoint D (f '' frontier W))
    (z : A) (hzW : z ∈ W) (hfzD : f z ∈ D)
    (hsingle : ∀ x ∈ W, f x = f z → x = z)
    (hlocal : ∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : E)) :
    ∀ y ∈ D, d f W y = 1 := by
  intro y hyD
  obtain ⟨U, hU, hzU, hUW, hidentity⟩ := hlocal
  have hfz : f z = (z : E) := hidentity z hzU
  have hUc : IsCompact (closure U) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono hUW)
  have hagree : EqOn f (fun x : A => (x : E)) (closure U) :=
    Set.EqOn.closure hidentity hf continuous_subtype_val
  have hfrontW : f z ∉ f '' frontier W := Set.disjoint_left.mp havoid hfzD
  have hfrontU : f z ∉ f '' frontier U := by
    rintro ⟨x, hx, hfx⟩
    have hxz : x = z := Subtype.coe_injective
      ((hagree (frontier_subset_closure hx)).symm.trans (hfx.trans hfz))
    subst x
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hx hzU
  calc
    d f W y = d f W (f z) :=
      degree_eq_on_preconnected hhom hf hW hWc hD.isPreconnected havoid hyD hfzD
    _ = d f U (f z) :=
      degree_excision hadd hf hW hWc hfrontW hU hUW
        (fun x hx hfx => (hsingle x hx hfx).symm ▸ hzU)
    _ = d (fun x : A => (x : E)) U (f z) :=
      degree_eq_of_eqOn_frontier hhom hf continuous_subtype_val hU hUc
        (hagree.mono frontier_subset_closure) hfrontU
    _ = 1 := by rw [hfz]; exact hnorm U hU hUc z hzU

/-- The compactified degree is one over the connected admissible target set. -/
theorem compactified_degree_one [FiniteDimensional ℝ E]
    (k : ℕ) (e : HomologyCoordinate (OnePoint E) (k + 2))
    (A : Set E) (hA : IsOpen A) (f : A → E) (hf : Continuous f)
    (W : Set A) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (B : Set E) (hB : IsConnected B) (havoid : Disjoint B (f '' frontier W))
    (z : A) (hzW : z ∈ W) (hfzB : f z ∈ B)
    (hsingle : ∀ x ∈ W, f x = f z → x = z)
    (hlocal : ∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = (x : E))
    (y : E) (hy : y ∈ B)
    (D : CompactifiedLocalMap (ambientSet W) (ambientClosureMap W hWc ⟨f, hf⟩) y) :
    D.degree e = 1 := by
  have hy' : y ∉ f '' frontier W := disjoint_left.mp havoid hy
  rw [← brouwerDegree_eq hA e f hf W hW hWc y hy' D]
  exact degree_one_of_axioms A (brouwerDegree hA e)
    (brouwerDegree_identity hA k e) (brouwerDegree_add hA (k + 1) e)
    (brouwerDegree_homotopy hA e) f hf W hW hWc B hB havoid z hzW hfzB hsingle hlocal y hy

end Submission.Obl.hs304_newman_cyclic_rigidity
