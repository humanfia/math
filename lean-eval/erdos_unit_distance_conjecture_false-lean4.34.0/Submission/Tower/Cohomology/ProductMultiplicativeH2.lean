import Submission.Tower.Cohomology.MultiplicativeH2Coboundary

/-!
# Degree-two multiplicative coboundaries in products

For a possibly infinite product of multiplicative modules, a two-cocycle is
a coboundary as soon as each coordinate has vanishing degree-two
cohomology.  The primitive is chosen coordinatewise.  This explicit lemma
avoids needing a categorical theorem that derived invariants preserve
arbitrary products.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits

variable {G I : Type} [Group G]
  (M : I → Type) [∀ i, CommGroup (M i)]
  [∀ i, MulDistribMulAction G (M i)]

/-- Assemble coordinatewise degree-two primitives in an arbitrary product
of multiplicative modules. -/
theorem isMulCoboundary₂_pi_of_hTwo_isZero
    (c : G × G → ∀ i, M i)
    (hc : groupCohomology.IsMulCocycle₂ c)
    (hzero : ∀ i, IsZero
      (groupCohomology (Rep.ofMulDistribMulAction G (M i)) 2)) :
    groupCohomology.IsMulCoboundary₂ c := by
  have hcoord (i : I) : groupCohomology.IsMulCocycle₂
      (fun gh : G × G ↦ c gh i) := by
    intro g h j
    exact congrFun (hc g h j) i
  have hcb (i : I) : groupCohomology.IsMulCoboundary₂
      (fun gh : G × G ↦ c gh i) :=
    isMulCoboundary₂_of_hTwo_isZero _ (hcoord i) (hzero i)
  choose b hb using fun i ↦ hcb i
  refine ⟨fun g i ↦ b i g, ?_⟩
  intro g h
  funext i
  exact hb i g h

end Submission.Tower.Cohomology
