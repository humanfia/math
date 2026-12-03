module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
import all Submission.Obl.hs304_polyhedral_higher_extension.KExtension
import all Submission.Obl.hs304_polyhedral_primary_obstruction.YSide
import all Submission.Obl.hs304_polyhedral_primary_obstruction.ZeroObstruction
import all Submission.Obl.hs304_polyhedral_primary_obstruction.ConeBoundary
import all Submission.Obl.hs304_polyhedral_primary_obstruction.TopCones

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open Mathoverflow1973 HigherHurewicz.SimplexGeometry
open Submission.Obl.hs304_polyhedral_higher_extension

noncomputable section

/-- Realize the primitive on one-lower faces and fill the resulting top cones. -/
theorem cancel_primary_obstruction (d : ℕ) {N : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)} {Y : Type} [TopologicalSpace Y]
    (hK : K.faces.Finite) (g : C(K.space, Y))
    (y : Y) (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ)
    (hc : c.comp ((rationalSingularComplex Y).d (d + 3) (d + 2)).hom = 0)
    (hnorm : NormalizedCochain d y e q c)
    (hg : ConstOn g y (d + 1)) (b : RationalChains K.space (d + 1) →ₗ[ℚ] ℚ)
    (hb : c.comp ((rationalSingularMap g).f (d + 2)).hom =
      b.comp ((rationalSingularComplex K.space).d (d + 2) (d + 1)).hom) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y (d + 2) := by
  classical
  have hreal : ∀ f : KFace K (d + 1),
      ∃ τ : BasedSimplex (d + 2) y,
        legacyCochain c τ.val = (-1 : ℚ) ^ (d + 2) * legacyCochain b f.σ := by
    intro f
    obtain ⟨τ, hτ, hval⟩ := legacyCochain_realizes y e q hq c hnorm
      ((-1 : ℚ) ^ (d + 2) * legacyCochain b f.σ)
    exact ⟨⟨τ, hτ⟩, hval⟩
  choose S hS using hreal
  have hfill : ∀ f : KFace K (d + 2),
      ∃ G : C(FirstHurewicz.Simplex (d + 3), Y),
        G.comp (FirstHurewicz.simplexFace (d + 2) (Fin.last (d + 3))) = g.comp f.σ ∧
        ∀ i : Fin (d + 3),
          G.comp (FirstHurewicz.simplexFace (d + 2) i.castSucc) = (S (f.face i)).val := by
    intro f
    have hfaces (i : Fin (d + 3)) :
        f.σ.comp (FirstHurewicz.simplexFace (d + 1) i) = (f.face i).σ := by
      apply ContinuousMap.ext
      intro x
      exact KFace.σ_face f i x
    apply exists_cone_boundary_filler d y e q hq c hc hnorm
      (⟨g.comp f.σ, face_based_of_constOn hg f⟩ : BasedSimplex (d + 2) y)
      (fun i => S (f.face i)) (fun i => legacyCochain b (f.face i).σ)
      (fun i => hS (f.face i))
    simpa only [hfaces] using legacyCochain_coboundary (d + 1) g c b hb f.σ
  choose T hTbase hTside using hfill
  exact Cone.deformation_of_top_cones d hK g y hg S T
    (fun f x => ContinuousMap.congr_fun (hTbase f) x)
    (fun f i x => ContinuousMap.congr_fun (hTside f i) x)

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
