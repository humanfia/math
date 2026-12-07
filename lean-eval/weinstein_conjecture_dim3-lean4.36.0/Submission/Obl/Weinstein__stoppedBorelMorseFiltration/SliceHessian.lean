-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, SliceHessian.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, SliceHessian.lean.
import Mathlib
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CriticalBranch

/-! Nondegeneracy of the Hessian on a transverse phase slice. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SliceHessian

open Module Set
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def pre (S : Submodule ℝ V) : (V →L[ℝ] ℝ) →L[ℝ] (S →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ S V ℝ).flip S.subtypeL

def restrict (S : Submodule ℝ V) (B : V →L[ℝ] V →L[ℝ] ℝ) : S →L[ℝ] S →L[ℝ] ℝ :=
  (pre S).comp (B.comp S.subtypeL)

theorem hessian_restrict (S : Submodule ℝ V) (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (x : S) :
    fderiv ℝ (fderiv ℝ (fun z : S => f z.val)) x = restrict S (fderiv ℝ (fderiv ℝ f) x.val) := by
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have form : fderiv ℝ (fun y : S => f y.val) = fun y : S => pre S (fderiv ℝ f y.val) := by
    funext y
    exact ((hf.differentiable h₀ y.val).hasFDerivAt.comp y S.subtypeL.hasFDerivAt).fderiv
  rw [form]
  have hg := ((hf.fderiv_right (m := ∞) (by simp)).differentiable h₀ x.val).hasFDerivAt
  exact ((pre S).hasFDerivAt.comp x (hg.comp x S.subtypeL.hasFDerivAt)).fderiv

/-- Finite-dimensional nondegeneracy is invertibility into the continuous dual. -/
theorem invertible_of_ker [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ x, B x = 0 → x = 0) : B.IsInvertible := by
  have inj : Function.Injective B := fun x y e =>
    sub_eq_zero.mp (h (x-y) (by rw [map_sub,e,sub_self]))
  have e : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have hd' : finrank ℝ (V →ₗ[ℝ] ℝ) = finrank ℝ V := Subspace.dual_finrank_eq
  have hd : finrank ℝ V = finrank ℝ (V →L[ℝ] ℝ) := hd'.symm.trans e.finrank_eq
  exact ⟨(B.toLinearMap.linearEquivOfInjective inj hd).toContinuousLinearEquiv,rfl⟩

/-- The invariant Hessian with radical spanned by p is nonsingular on the
kernel of any scalar gauge condition detecting p. -/
theorem restrict_invertible [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) (p : V)
    (symm : ∀ x y, B x y = B y x) (rad : ∀ x, B x = 0 ↔ x ∈ Submodule.span ℝ {p})
    (l : V →L[ℝ] ℝ) (transverse : l p ≠ 0) : (restrict l.ker B).IsInvertible := by
  apply invertible_of_ker
  intro x hx
  have bp : B p = 0 := (rad p).mpr (Submodule.subset_span (mem_singleton p))
  have right : B x.val p = 0 := by rw [symm,bp]; rfl
  have full : B x.val = 0 := by
    ext y
    change B x.val y = 0
    let c := l y/l p
    have hy : y-c • p ∈ l.ker := by
      change l (y-c • p) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ transverse,sub_self]
    have hz := congrArg (fun b : l.ker →L[ℝ] ℝ => b ⟨y-c • p,hy⟩) hx
    change B x.val (y-c • p) = 0 at hz
    simpa only [map_sub,map_smul,right,smul_zero,sub_zero] using hz
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((rad x.val).mp full)
  have hz : c*l p = 0 := by
    rw [← smul_eq_mul,← map_smul,hc]
    exact x.property
  have hc₀ : c = 0 := (mul_eq_zero.mp hz).resolve_right transverse
  apply Subtype.ext
  change x.val = 0
  simpa only [hc₀,zero_smul] using hc.symm

/-- The implicit-function condition for an actual invariant potential on
the linear chart, expressed directly by the radical test of the full Hessian. -/
theorem hessian_slice [FiniteDimensional ℝ V] (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (p : V)
    (l : V →L[ℝ] ℝ) (hl : l p ≠ 0) (x : l.ker)
    (rad : ∀ v, fderiv ℝ (fderiv ℝ f) x.val v = 0 ↔ v ∈ Submodule.span ℝ {p}) :
    (fderiv ℝ (fderiv ℝ (fun z : l.ker => f z.val)) x).IsInvertible := by
  rw [hessian_restrict l.ker f hf]
  exact restrict_invertible _ p (hf.contDiffAt.isSymmSndFDerivAt (by simp)) rad l hl

/-- The maximal real dimension of a subspace on which the bilinear form
is negative definite, using the index convention of the finite family. -/
def negativeIndex (B : V →L[ℝ] V →L[ℝ] ℝ) : ℕ :=
  sSup {n | ∃ S : Submodule ℝ V, finrank ℝ S = n ∧ ∀ v ∈ S, v ≠ 0 → B v v < 0}

/-- Removing the phase radical leaves the negative index unchanged. -/
theorem negativeIndex_slice (B : V →L[ℝ] V →L[ℝ] ℝ) (p : V)
    (bp : B p = 0) (symm : ∀ x y, B x y = B y x) (l : V →L[ℝ] ℝ) (hl : l p ≠ 0) :
    negativeIndex (restrict l.ker B) = negativeIndex B := by
  unfold negativeIndex
  congr 1
  ext n
  constructor
  · rintro ⟨S,hs,hn⟩
    let F : S →ₗ[ℝ] V := l.ker.subtype.comp S.subtype
    have inj : Function.Injective F := Subtype.val_injective.comp Subtype.val_injective
    refine ⟨F.range,(LinearEquiv.ofInjective F inj).finrank_eq.symm.trans hs,?_⟩
    rintro _ ⟨x,rfl⟩ hx
    exact hn x.val x.property (fun he => hx (by change (x.val : V) = 0; rw [he]; rfl))
  · rintro ⟨S,hs,hn⟩
    let proj : V →ₗ[ℝ] V := LinearMap.id - ((l p)⁻¹ • l.toLinearMap).smulRight p
    have formula (x : V) : proj x = x-((l p)⁻¹*l x) • p := rfl
    have hker (x : V) : proj x ∈ l.ker := by
      change l (proj x) = 0
      rw [formula,map_sub,map_smul,smul_eq_mul]
      field_simp
      ring
    let F : S →ₗ[ℝ] l.ker := (proj.codRestrict l.ker hker).comp S.subtype
    have form (x : V) : B (proj x) (proj x) = B x x := by
      have hxp : B x p = 0 := by rw [symm,bp]; rfl
      simp [formula,map_sub,map_smul,bp,hxp]
    have inj : Function.Injective F := by
      intro x y he
      have hz : F (x-y) = 0 := by rw [map_sub,he,sub_self]
      by_contra hxy
      have ne : (x-y).val ≠ 0 := fun h => hxy (sub_eq_zero.mp (Subtype.ext h))
      have hneg := hn _ (x-y).property ne
      have hz' : proj (x-y).val = 0 := congrArg Subtype.val hz
      rw [← form, hz',map_zero] at hneg
      exact lt_irrefl _ hneg
    refine ⟨F.range,(LinearEquiv.ofInjective F inj).finrank_eq.symm.trans hs,?_⟩
    rintro _ ⟨x,rfl⟩ hx
    change B (proj x.val) (proj x.val) < 0
    rw [form]
    exact hn x.val x.property (fun h => hx ((show x = 0 from Subtype.ext h) ▸ F.map_zero))

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SliceHessian
