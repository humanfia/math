-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainGerms.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSupport
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.LocallyFiniteGerms

/-!
Patching locally represented singular-cochain germs by choosing values on
small simplices. Local finiteness is used to make the choice agree with a
single representative throughout one neighbourhood of each point.
-/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory TopologicalSpace Opposite Set Filter Topology
open scoped Simplicial

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- Every locally represented family of singular-cochain germs has one
global cochain representative on a regular paracompact space. -/
theorem exists_global_cochain_of_locally_global [RegularSpace X] [ParacompactSpace X]
    (n : ℕ) (s : ∀ x : X, (presheaf R X n).stalk x)
    (c : X → (presheaf R X n).obj (op ⊤))
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (hc : ∀ (i x : X), x ∈ U i → (presheaf R X n).Γgerm x (c i) = s x) :
    ∃ a : (presheaf R X n).obj (op ⊤),
      ∀ x : X, (presheaf R X n).Γgerm x a = s x := by
  classical
  let P := presheaf R X n
  obtain ⟨O, hOo, hcover, hfinite, hOU⟩ :=
    exists_locallyFinite_open_closure_refinement U hU hxU
  let eligible (σ : OpenSimplex X ⊤ n) : Prop := ∃ i : X, simplexRange X σ ⊆ O i
  let a : P.obj (op ⊤) := fun σ =>
    if h : eligible σ then c h.choose σ else 0
  refine ⟨a, ?_⟩
  intro x
  obtain ⟨i₀, hxi₀⟩ := iUnion_eq_univ_iff.mp hcover x
  have hxi₀U : x ∈ U i₀ := hOU i₀ (subset_closure hxi₀)
  have hN : ∀ i : X, ∃ N : Opens X,
      x ∈ closure (O i) → x ∈ N ∧
        P.map (Opens.leTop N).op (c i) = P.map (Opens.leTop N).op (c i₀) := by
    intro i
    by_cases hi : x ∈ closure (O i)
    · have he : P.Γgerm x (c i) = P.Γgerm x (c i₀) :=
        (hc i x (hOU i hi)).trans (hc i₀ x hxi₀U).symm
      obtain ⟨N, hxN, iN, jN, heq⟩ := P.germ_eq x (by trivial) (by trivial) _ _ he
      refine ⟨N, fun _ => ⟨hxN, ?_⟩⟩
      simpa only [Subsingleton.elim iN (Opens.leTop N),
        Subsingleton.elim jN (Opens.leTop N)] using heq
    · exact ⟨⊤, fun h => (hi h).elim⟩
  choose N hN using hN
  obtain ⟨V, hVo, hxV, hV⟩ := LocallyFinite.exists_uniform_neighbourhood
    hfinite.closure (fun _ => isClosed_closure) x (fun i => (N i : Set X))
    (fun i hi => (N i).isOpen.mem_nhds (hN i hi).1)
  let A : Opens X := ⟨V ∩ O i₀, hVo.inter (hOo i₀)⟩
  have hxA : x ∈ A := ⟨hxV, hxi₀⟩
  have hres : P.map (Opens.leTop A).op a = P.map (Opens.leTop A).op (c i₀) := by
    funext σ
    let τ : OpenSimplex X ⊤ n :=
      (TopCat.toSSet.map ((Opens.toTopCat X).map (Opens.leTop A))).app (op ⦋n⦌) σ
    have hτA : simplexRange X τ ⊆ A := by
      rw [simplexRange_map]
      exact simplexRange_subset X σ
    have hτ : eligible τ := ⟨i₀, fun y hy => (hτA hy).2⟩
    change a τ = c i₀ τ
    dsimp only [a]
    rw [dif_pos hτ]
    let i : X := hτ.choose
    have hτO : simplexRange X τ ⊆ O i := hτ.choose_spec
    have hmeet : (V ∩ closure (O i)).Nonempty := by
      obtain ⟨z, hz⟩ := simplexRange_nonempty X τ
      exact ⟨z, (hτA hz).1, subset_closure (hτO hz)⟩
    obtain ⟨hxi, hVNi⟩ := hV i hmeet
    exact cochain_eq_of_restriction_eq X R (Opens.leTop (N i)) n (c i) (c i₀)
      (hN i hxi).2 τ (fun z hz => hVNi (hτA hz).1)
  have he : P.Γgerm x a = P.Γgerm x (c i₀) :=
    P.germ_ext A hxA (Opens.leTop A) (Opens.leTop A) hres
  exact he.trans (hc i₀ x hxi₀U)

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
