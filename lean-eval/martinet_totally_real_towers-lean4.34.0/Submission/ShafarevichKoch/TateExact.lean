import Mathlib

/-!
# Connecting isomorphisms in low-degree Tate cohomology

This file packages the exact-sequence step used twice in the arithmetic
descent.  If the middle representation in a short exact sequence has
vanishing Tate cohomology in two adjacent degrees, the connecting morphism is
an isomorphism.  The result is stated directly for Mathlib's ordinary Tate
cohomology carriers, so later idèle and class-group sequences do not need to
repeat the categorical argument.
-/

namespace Submission.ShafarevichKoch

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {R G : Type} [CommRing R] [Group G] [Fintype G]

/-- The Tate connecting morphism is an isomorphism when the two adjacent
Tate groups of the middle representation vanish. -/
def tateConnectingIsoOfMiddleIsZero
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (hn : IsZero (tateCohomology S.X₂ n))
    (hsucc : IsZero (tateCohomology S.X₂ (n + 1))) :
    tateCohomology S.X₃ n ≅ tateCohomology S.X₁ (n + 1) :=
  (TateCohomology.map_tateComplexFunctor_shortExact hS).δIso
    n (n + 1) rfl hn hsucc

@[simp]
theorem tateConnectingIsoOfMiddleIsZero_hom
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (hn : IsZero (tateCohomology S.X₂ n))
    (hsucc : IsZero (tateCohomology S.X₂ (n + 1))) :
    (tateConnectingIsoOfMiddleIsZero hS n hn hsucc).hom =
      TateCohomology.δ hS n :=
  rfl

/-- If the quotient term has zero Tate cohomology in degrees n and n+1,
the map induced by inclusion is an isomorphism in degree n+1. -/
def tateInclusionIsoOfQuotientIsZero
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (hn : IsZero (tateCohomology S.X₃ n))
    (hsucc : IsZero (tateCohomology S.X₃ (n + 1))) :
    tateCohomology S.X₁ (n + 1) ≅
      tateCohomology S.X₂ (n + 1) := by
  haveI : Mono ((tateCohomologyFunctor (n + 1)).map S.f) :=
    (TateCohomology.exact₁ hS n).mono_g_iff.mpr
      (hn.eq_of_src _ _)
  haveI : Epi ((tateCohomologyFunctor (n + 1)).map S.f) :=
    ((TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂
      (n + 1)).epi_f_iff.mpr
      (hsucc.eq_of_tgt _ _)
  haveI : IsIso ((tateCohomologyFunctor (n + 1)).map S.f) :=
    isIso_of_mono_of_epi _
  exact asIso ((tateCohomologyFunctor (n + 1)).map S.f)

@[simp]
theorem tateInclusionIsoOfQuotientIsZero_hom
    {S : ShortComplex (Rep R G)} (hS : S.ShortExact) (n : ℤ)
    (hn : IsZero (tateCohomology S.X₃ n))
    (hsucc : IsZero (tateCohomology S.X₃ (n + 1))) :
    (tateInclusionIsoOfQuotientIsZero hS n hn hsucc).hom =
      (tateCohomologyFunctor (n + 1)).map S.f :=
  rfl

/-- The low-degree chase used in the arithmetic descent. For short exact
sequences `0 → E → U → D → 0` and `0 → D → C → A → 0`,
vanishing of the two adjacent Tate groups of `U` and `A` identifies
`Ĥ⁻¹(C)` with `Ĥ⁰(E)`. -/
def tateTwoSequenceDescentIso
    {E U D C A : Rep R G}
    (f : E ⟶ U) (g : U ⟶ D) (hfg : f ≫ g = 0)
    (i : D ⟶ C) (q : C ⟶ A) (hiq : i ≫ q = 0)
    (hUnit : (ShortComplex.mk f g hfg).ShortExact)
    (hClass : (ShortComplex.mk i q hiq).ShortExact)
    (hUnegOne : IsZero (tateCohomology U (-1)))
    (hUzero : IsZero (tateCohomology U 0))
    (hAnegTwo : IsZero (tateCohomology A (-2)))
    (hAnegOne : IsZero (tateCohomology A (-1))) :
    tateCohomology C (-1) ≅ tateCohomology E 0 :=
  (tateInclusionIsoOfQuotientIsZero
      hClass (-2) hAnegTwo hAnegOne).symm.trans
    (tateConnectingIsoOfMiddleIsZero
      hUnit (-1) hUnegOne hUzero)

end

end Submission.ShafarevichKoch
