module

public import Mathlib
public import Submission.Obl.hs304_polyhedral_primary_obstruction.HomotopyCochain
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
import all Submission.Obl.hs304_polyhedral_higher_extension.KExtension
import all Submission.Obl.hs304_polyhedral_higher_extension.HigherExtension
import all Submission.Obl.hs304_polyhedral_primary_obstruction.FinalStage
import all Submission.Obl.hs304_polyhedral_primary_obstruction.YSide

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open Submission.Obl.hs304_polyhedral_higher_extension

noncomputable section

variable {N : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)}
variable {Y : Type} [TopologicalSpace Y]

/-- The simplex over a face is based once the preceding skeleton is constant. -/
theorem face_based_of_constOn {g : C(K.space, Y)} {y : Y} {n : ℕ}
    (hg : ConstOn g y n) (f : KFace K (n + 1)) :
    ∀ s ∈ SecondHurewicz.SimplyConnected.simplexBoundary (n + 1),
      (g.comp f.σ) s = y := by
  intro s hs
  obtain ⟨i, t, ht⟩ := simplexBoundary_exists_face n ⟨s, hs⟩
  have he : FirstHurewicz.simplexFace n i t = s := congrArg Subtype.val ht
  rw [← he]
  change g (f.σ (FirstHurewicz.simplexFace n i t)) = y
  rw [KFace.σ_face]
  exact hg n le_rfl (f.face i) t

/-- Zero normalized cocycle values on all `r`-faces remove the last obstruction. -/
theorem stage_of_zero_cocycle (d : ℕ) (hK : K.faces.Finite) (g : C(K.space, Y))
    (y : Y) (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ) (hc : NormalizedCochain d y e q c)
    (hg : ConstOn g y (d + 1))
    (hz : ∀ f : KFace K (d + 2), legacyCochain c (g.comp f.σ) = 0) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y (d + 2) := by
  apply stage_of_relative_contractions hK g y (d + 2)
    (fun k hk f x => hg k (by omega) f x)
  intro f
  exact ⟨legacyCochain_nullHomotopy y e q hq c hc (g.comp f.σ)
    (face_based_of_constOn hg f) (hz f)⟩

/-- Normalize below `r` while retaining a primitive for the pulled-back cocycle. -/
theorem normalize_coboundary (d : ℕ) (hK : K.faces.Finite) (g : C(K.space, Y)) (y : Y)
    (hπ : ∀ k, k < d + 2 → Subsingleton (HomotopyGroup.Pi k Y y))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ)
    (hc : c.comp ((rationalSingularComplex Y).d (d + 3) (d + 2)).hom = 0)
    (hb : ∃ b : RationalChains K.space (d + 1) →ₗ[ℚ] ℚ,
      c.comp ((rationalSingularMap g).f (d + 2)).hom =
        b.comp ((rationalSingularComplex K.space).d (d + 2) (d + 1)).hom) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y (d + 1) ∧
      ∃ b : RationalChains K.space (d + 1) →ₗ[ℚ] ℚ,
        c.comp ((rationalSingularMap g').f (d + 2)).hom =
          b.comp ((rationalSingularComplex K.space).d (d + 2) (d + 1)).hom := by
  obtain ⟨g', H, hg'⟩ := normalize_through hK g y (d + 1) (fun k hk => hπ k (by omega))
  exact ⟨g', H, hg', rational_coboundary_of_homotopic H (d + 1) c hc hb⟩

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
