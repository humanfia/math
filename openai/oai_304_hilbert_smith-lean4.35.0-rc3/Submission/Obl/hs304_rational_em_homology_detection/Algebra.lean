module

public import Mathlib

@[expose] public section

/-!
# Linear algebra for rational homology detection

The universal coefficient argument over a field can be stated directly: the
pullback of a cocycle along a map inducing zero on homology is a coboundary.
-/

namespace Submission.Obl.hs304_rational_em_homology_detection

open CategoryTheory

universe u v w

/-- A linear map which vanishes on the kernel of another linear map factors
through it, since maps on subspaces of vector spaces extend. -/
theorem exists_comp_of_ker_le {F : Type u} [DivisionRing F]
    {V : Type v} {W : Type w} {A : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A]
    (d : V →ₗ[F] W) (c : V →ₗ[F] A) (hc : d.ker ≤ c.ker) :
    ∃ b : W →ₗ[F] A, b.comp d = c := by
  let e := d.quotKerEquivRange
  let a : d.range →ₗ[F] A := (d.ker.liftQ c hc).comp e.symm.toLinearMap
  obtain ⟨b, hb⟩ := a.exists_extend
  refine ⟨b, ?_⟩
  ext x
  have hx := LinearMap.congr_fun hb (d.rangeRestrict x)
  change b (d x) = d.ker.liftQ c hc (d.quotKerEquivRange.symm ⟨d x, _⟩) at hx
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at hx
  exact hx

/-- Over a division ring, pulling a cocycle back along a morphism which is
zero on homology produces a coboundary. -/
theorem cocycle_comp_eq_coboundary_of_homologyMap_eq_zero
    {F : Type u} [DivisionRing F]
    {S T : ShortComplex (ModuleCat.{v} F)} (φ : S ⟶ T)
    (hφ : ShortComplex.homologyMap φ = 0)
    {A : ModuleCat.{v} F} (c : T.X₂ ⟶ A) (hc : T.f ≫ c = 0) :
    ∃ b : S.X₃ ⟶ A, φ.τ₂ ≫ c = S.g ≫ b := by
  let k : T.cycles ⟶ A := T.iCycles ≫ c
  have hk : T.toCycles ≫ k = 0 := by
    simpa [k, ← Category.assoc] using hc
  let q : T.homology ⟶ A := T.descHomology k hk
  have hcycle : S.iCycles ≫ φ.τ₂ ≫ c = 0 := by
    calc
      S.iCycles ≫ φ.τ₂ ≫ c = ShortComplex.cyclesMap φ ≫ k := by
        simp [k, ← Category.assoc]
      _ = ShortComplex.cyclesMap φ ≫ T.homologyπ ≫ q := by
        simp [q]
      _ = S.homologyπ ≫ ShortComplex.homologyMap φ ≫ q := by
        rw [ShortComplex.homologyπ_naturality_assoc]
      _ = 0 := by simp [hφ]
  have hker : S.g.hom.ker ≤ (c.hom.comp φ.τ₂.hom).ker := by
    intro x hx
    change c (φ.τ₂ x) = 0
    have h := CategoryTheory.congr_fun hcycle (S.cyclesMk x hx)
    change c (φ.τ₂ (S.iCycles (S.cyclesMk x hx))) = 0 at h
    have hi : S.iCycles (S.cyclesMk x hx) = x := S.i_cyclesMk x hx
    rwa [hi] at h
  obtain ⟨b, hb⟩ := exists_comp_of_ker_le S.g.hom (c.hom.comp φ.τ₂.hom) hker
  exact ⟨ModuleCat.ofHom b, ModuleCat.hom_ext hb.symm⟩

end Submission.Obl.hs304_rational_em_homology_detection
