module

/- Adapted from the seed's `Submission/Seed/HSPort/hs_newman/Cyclic/Good.lean` (three-space):
   the top degree is generalized from `3` to `k + 2`. `atPoint` and its lemmas are imported from
   the seed. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Good
public import Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.ConvexLocal

/-!
# Good subspaces (Hatcher, Lemma 3.27) in degree `k + 2`

A subspace `U ⊆ X` is *good* when `H_n(X, U) = 0` for `n > k + 2` and a class in
`H_{k+2}(X, U)` vanishes as soon as it vanishes in `H_{k+2}(X, X ∖ x)` for every `x ∉ U`.
Goodness passes from `U`, `V`, `U ∪ V` to `U ∩ V` for open `U, V` (relative Mayer–Vietoris),
and complements of compact convex sets in `ℝ^(k+2)` are good.
-/

public section

set_option autoImplicit false

open CategoryTheory Set Function
open Submission.Seed.HSPort.hs_newman.Cyclic.Relative

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

/-- Hatcher's Lemma 3.27(a) property of `U = Kᶜ`, in top degree `k + 2`. -/
@[expose] def Good (k : ℕ) (U : Set X) : Prop :=
  (∀ n, k + 2 < n → Subsingleton (homology U n)) ∧
    ∀ a : homology U (k + 2), (∀ x (hx : x ∉ U), atPoint hx (k + 2) a = 0) → a = 0

/-- **Mayer–Vietoris step.** -/
theorem Good.inter {k : ℕ} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hGU : Good k U)
    (hGV : Good k V) (hGUV : Good k (U ∪ V)) : Good k (U ∩ V) := by
  refine ⟨fun n hn => ⟨fun a b => ?_⟩, fun a ha => ?_⟩
  · have key : ∀ c : homology (U ∩ V) n, c = 0 := by
      intro c
      apply mv_injective hU hV n (hGUV.1 (n + 1) (by omega)) c
      · exact (hGU.1 n hn).elim _ _
      · exact (hGV.1 n hn).elim _ _
    rw [key a, key b]
  · apply mv_injective hU hV (k + 2) (hGUV.1 (k + 2 + 1) (by omega)) a
    · apply hGU.2
      intro x hx
      rw [atPoint_res]
      exact ha x (fun h => hx h.1)
    · apply hGV.2
      intro x hx
      rw [atPoint_res]
      exact ha x (fun h => hx h.2)

theorem good_univ (k : ℕ) : Good k (univ : Set X) :=
  ⟨fun n _ => homology_univ_subsingleton n,
    fun _ _ => (homology_univ_subsingleton (k + 2)).elim _ _⟩

/-- Complements of compact convex sets in `ℝ^(k+2)` are good. -/
theorem good_compl_convex (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hK : Convex ℝ K)
    (hKc : IsCompact K) : Good k Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [compl_empty]; exact good_univ k
  · refine ⟨fun n hn => ?_, fun a ha => ?_⟩
    · have hb := convex_toPoint_bijective k hK hKc hx n
      have := point_homology_subsingleton k x (n := n) (by omega)
      exact hb.1.subsingleton
    · have hb := convex_toPoint_bijective k hK hKc hx (k + 2)
      apply hb.1
      rw [map_zero, toPoint_eq_atPoint]
      exact ha x (fun h => h hx)

end Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative
