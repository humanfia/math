-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Lib.TorsionAbscissas.TorsionLift
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ComplexKernel
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.ModularField
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularTorsionCover
open Polynomial WeierstrassCurve
open Submission.Lib Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
noncomputable section
variable {F : Type*} [Field F]
private theorem velu_ratio (f : F →+* ℂ) (W : WeierstrassCurve F) (E : WeierstrassCurve ℂ)
    (hE : E = W.map f) (H : AddSubgroup E.toAffine.Point) [Fintype H]
    (hx : ∀ P : H, P.val ≠ 0 → P.val.xRep 0 ∈ f.fieldRange) :
    (Velu.model E H).c₄^3/(Velu.model E H).Δ ∈ f.fieldRange := by
  have term (P : H) : (Velu.coeffTerm E P.val).1 ∈ f.fieldRange ∧
      (Velu.coeffTerm E P.val).2 ∈ f.fieldRange := by
    cases he : P.val with
    | zero => exact ⟨f.fieldRange.zero_mem,f.fieldRange.zero_mem⟩
    | some x y h =>
      obtain ⟨u,hu⟩ := hx P (he ▸ Affine.Point.some_ne_zero _)
      rw [he] at hu
      change f u = x at hu
      subst x
      simp only [Velu.coeffTerm,hE,map_b₂,map_b₄,map_b₆]
      have hv : 6*(f u)^2+f W.b₂*(f u)+f W.b₄ ∈ f.fieldRange :=
        ⟨6*u^2+W.b₂*u+W.b₄,by simp only [map_add,map_mul,map_pow,map_ofNat]⟩
      refine ⟨hv,f.fieldRange.add_mem ?_ (f.fieldRange.mul_mem ⟨u,rfl⟩ hv)⟩
      exact ⟨4*u^3+W.b₂*u^2+2*W.b₄*u+W.b₆,by simp only [map_add,map_mul,map_pow,map_ofNat]⟩
  obtain ⟨c,hc⟩ := f.fieldRange.sum_mem (t := Finset.univ) fun P _ ↦ (term P).1
  obtain ⟨e,he⟩ := f.fieldRange.sum_mem (t := Finset.univ) fun P _ ↦ (term P).2
  let D : WeierstrassCurve F := ⟨W.a₁,W.a₂,W.a₃,W.a₄-5*(c/2),W.a₆-W.b₂*(c/2)-7*(e/2)⟩
  have heq : Velu.model E H = D.map f := by
    dsimp only [Velu.model]
    rw [Prod.fst_sum,Prod.snd_sum,← hc,← he,hE]
    ext <;> simp [D,map_b₂,map_ofNat]
  exact ⟨D.c₄^3/D.Δ,by rw [heq,map_c₄,map_Δ,map_div₀,map_pow]⟩
universe v
variable {R K : Type*} [CommRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
/-- One finite étale equation over R supplies a root of the prime modular polynomial
in its generic splitting field, for any generalized Weierstrass curve with good reduction. -/
theorem modular_root (p : ℕ) [Fact p.Prime] (hp : IsUnit (p:R))
    (W : WeierstrassCurve R) [W.IsElliptic] (c : K →+* ℂ) :
    ∃ f : R[X], f.Monic ∧ f.Separable ∧
      ∀ (F : Type v) [Field F] [Algebra K F] [IsSplittingField K F (f.map (algebraMap R K))],
        ∃ y : F, bivarEval (phi p) (algebraMap K F (algebraMap R K W.j)) y = 0 := by
  classical
  let := c.toAlgebra
  let i := c.comp (algebraMap R K)
  let := i.toAlgebra
  have : IsScalarTower R K ℂ := .of_algebraMap_eq' rfl
  have := c.charZero
  let E := W.map i
  obtain ⟨H,hH,hord,hmod⟩ := exists_modular_kernel p E
  let s := (Finset.univ.filter fun P : H ↦ P.val ≠ 0).image fun P ↦ P.val.xRep 0
  obtain ⟨f,hm,hs,hf⟩ := TorsionAbscissas.equation_in_overfield K W hp s (by
    intro x hx
    obtain ⟨P,hp',rfl⟩ := Finset.mem_image.mp hx
    have hP := (Finset.mem_filter.mp hp').2
    exact ⟨P.val,hP,(addOrderOf_dvd_iff_nsmul_eq_zero).mp ((hord _ P.property hP) ▸ dvd_refl p),rfl⟩)
  refine ⟨f,hm,hs,?_⟩
  intro F _ _ hsplit
  let g := f.map (algebraMap R K)
  have := IsSplittingField.finiteDimensional F g
  let b := IsAlgClosed.lift (R := K) (S := F) (M := ℂ)
  let a := (algebraMap K F).comp (algebraMap R K)
  have hba : b.toRingHom.comp a = i := RingHom.ext fun x ↦ b.commutes _
  have he : E = (W.map a).map b.toRingHom := by rw [WeierstrassCurve.map_map,hba]
  have hxs (P : H) (hP : P.val ≠ 0) : P.val.xRep 0 ∈ b.toRingHom.fieldRange := by
    have hz := hf _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ P,hP⟩))
    let q := g.map (algebraMap K F)
    have hq : q.map b.toRingHom = f.map i := by
      dsimp only [q,g]
      simp only [Polynomial.map_map]
      exact congrArg (fun z ↦ f.map z) hba
    have root : (q.map b.toRingHom).IsRoot (P.val.xRep 0) := by
      rwa [hq,IsRoot,eval_map]
    have hne := (((hm.map (algebraMap R K)).map (algebraMap K F)).map b.toRingHom).ne_zero
    have hr := (mem_roots hne).mpr root
    rw [(IsSplittingField.splits F g).roots_map b.toRingHom] at hr
    obtain ⟨z,_,hh⟩ := Multiset.mem_map.mp hr
    exact ⟨z,hh⟩
  obtain ⟨y,hy⟩ := velu_ratio b.toRingHom _ E he H hxs
  refine ⟨y,b.injective ?_⟩
  change b.toRingHom (bivarEval _ _ _) = b.toRingHom 0
  rw [map_bivarEval,map_zero,hy]
  rw [show b.toRingHom (algebraMap K F (algebraMap R K W.j)) = E.j by
    rw [show E.j = i W.j from W.map_j i]; exact b.commutes _]
  exact hmod
/-- Over the same splitting field one obtains the marked prime-level modular
function field, with its finite j-coordinate equal to the invariant of W. -/
theorem modular_embedding (p : ℕ) [Fact p.Prime] (hp : IsUnit (p:R))
    (W : WeierstrassCurve R) [W.IsElliptic] [CharZero K] (c : K →+* ℂ)
    (hj : Transcendental ℚ (algebraMap R K W.j)) :
    ∃ f : R[X], f.Monic ∧ f.Separable ∧
      ∀ (F : Type v) [Field F] [Algebra K F] [IsSplittingField K F (f.map (algebraMap R K))],
        ∃ φ : functionField p →+* F,
          φ (sourceParameter p)⁻¹ = algebraMap K F (algebraMap R K W.j) := by
  obtain ⟨f,hm,hs,h⟩ := modular_root.{v} p hp W c
  refine ⟨f,hm,hs,?_⟩
  intro F _ _ hsplit
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨y,hy⟩ := h F
  have htr : Transcendental ℚ (algebraMap K F (algebraMap R K W.j)) :=
    fun he ↦ hj ((isAlgebraic_algHom_iff (algebraMap K F).toRatAlgHom (algebraMap K F).injective).mp he)
  obtain ⟨φ,hφ,_⟩ := embedding_of_modular_root p htr hy
  exact ⟨φ,hφ⟩
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularTorsionCover
