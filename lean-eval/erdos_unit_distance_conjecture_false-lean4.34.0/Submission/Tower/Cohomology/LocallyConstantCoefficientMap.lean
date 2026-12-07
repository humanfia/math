import Submission.Tower.Cohomology.LocallyConstantGroupPullback

/-!
# Functoriality in locally constant coefficients

An additive coefficient homomorphism induces a map on the concrete
cocycle-modulo-boundary model.  In degree two this map commutes with
inflation along a continuous group homomorphism.
-/

set_option linter.unusedSectionVars false

namespace Submission.Tower.LocallyConstantCoefficientMap

open LocallyConstantCochains
open LocallyConstantClassAPI
open LocallyConstantGroupPullback

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A B : Type) [AddCommGroup A] [AddCommGroup B]

/-- Postcomposition by an additive homomorphism on locally constant
cocycles. -/
def cocycleMap (phi : A →+ B) (n : ℕ) :
    Cocycles G A n →ₗ[ℤ] Cocycles G B n where
  toFun c :=
    ⟨LocallyConstantCochains.map G A phi n c.1, by
      change d G B n (LocallyConstantCochains.map G A phi n c.1) = 0
      have h := LinearMap.congr_fun (d_map G A phi n) c.1
      simp only [LinearMap.comp_apply] at h
      rw [c.2] at h
      simpa using h⟩
  map_add' _ _ := by
    apply Subtype.ext
    apply Cochain.ext
    intro x
    exact phi.map_add _ _
  map_smul' _ _ := by
    apply Subtype.ext
    apply Cochain.ext
    intro x
    exact phi.map_zsmul _ _

@[simp]
theorem cocycleMap_apply (phi : A →+ B) (n : ℕ)
    (c : Cocycles G A n) (x : Fin n → G) :
    (cocycleMap G A B phi n c : Cochain G B n) x = phi (c.1 x) :=
  rfl

/-- In degree two, postcomposition sends coboundaries to coboundaries. -/
theorem cocycleMap_preserves_degreeTwoBoundaries (phi : A →+ B) :
    coboundariesInCocycles G A 2 ≤
      (coboundariesInCocycles G B 2).comap
        (cocycleMap G A B phi 2) := by
  intro c hc
  change (c.1 : Cochain G A 2) ∈ Coboundaries G A 2 at hc
  change LocallyConstantCochains.map G A phi 2 c.1 ∈ Coboundaries G B 2
  change _ ∈ LinearMap.range (d G B 1)
  change (c.1 : Cochain G A 2) ∈ LinearMap.range (d G A 1) at hc
  rcases hc with ⟨b, hb⟩
  refine ⟨LocallyConstantCochains.map G A phi 1 b, ?_⟩
  have h := LinearMap.congr_fun (d_map G A phi 1) b
  simp only [LinearMap.comp_apply] at h
  exact h.trans (congrArg (LocallyConstantCochains.map G A phi 2) hb)

/-- The induced coefficient map on concrete degree-two cohomology. -/
noncomputable def cohomologyMapTwo (phi : A →+ B) :
    Cohomology G A 2 →ₗ[ℤ] Cohomology G B 2 :=
  (coboundariesInCocycles G A 2).mapQ
    (coboundariesInCocycles G B 2)
    (cocycleMap G A B phi 2)
    (cocycleMap_preserves_degreeTwoBoundaries G A B phi)

@[simp]
theorem cohomologyMapTwo_classMap (phi : A →+ B)
    (c : Cocycles G A 2) :
    cohomologyMapTwo G A B phi (classMap G A 2 c) =
      classMap G B 2 (cocycleMap G A B phi 2 c) := by
  exact LinearMap.congr_fun
    (Submodule.mapQ_mkQ
      (p := coboundariesInCocycles G A 2)
      (q := coboundariesInCocycles G B 2)
      (f := cocycleMap G A B phi 2)
      (h := cocycleMap_preserves_degreeTwoBoundaries G A B phi)) c

variable (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Pullback in the group and postcomposition in the coefficients commute
on cochains. -/
theorem cochainPullback_map (f : G →* H) (hf : Continuous f)
    (phi : A →+ B) (n : ℕ) (c : Cochain H A n) :
    cochainPullback G H B f hf n
        (LocallyConstantCochains.map H A phi n c) =
      LocallyConstantCochains.map G A phi n
        (cochainPullback G H A f hf n c) := by
  apply Cochain.ext
  intro x
  rfl

/-- Pullback in the group and postcomposition in the coefficients commute
on cocycles. -/
theorem cocyclePullback_cocycleMap (f : G →* H) (hf : Continuous f)
    (phi : A →+ B) (n : ℕ) (c : Cocycles H A n) :
    cocyclePullback G H B f hf n (cocycleMap H A B phi n c) =
      cocycleMap G A B phi n
        (cocyclePullback G H A f hf n c) := by
  apply Subtype.ext
  exact cochainPullback_map (G := G) (H := H) (A := A) (B := B)
    f hf phi n c.1

/-- In degree two, inflation commutes with an additive change of
coefficients. -/
theorem cohomologyMapTwo_inflationTwo (f : G →* H) (hf : Continuous f)
    (phi : A →+ B) (x : Cohomology H A 2) :
    cohomologyMapTwo G A B phi
        (inflationTwo G H A f hf x) =
      inflationTwo G H B f hf
        (cohomologyMapTwo H A B phi x) := by
  obtain ⟨c, hc⟩ :=
    Submodule.mkQ_surjective (coboundariesInCocycles H A 2) x
  change classMap H A 2 c = x at hc
  rw [← hc]
  rw [inflationTwo_classMap, cohomologyMapTwo_classMap,
    cohomologyMapTwo_classMap, inflationTwo_classMap]
  congr 1

end Submission.Tower.LocallyConstantCoefficientMap
