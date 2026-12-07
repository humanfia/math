import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.FieldTheory.Galois.Infinite
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open groupCohomology
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
/-- Hilbert 90 for a cocycle on a possibly infinite Galois group that
depends only on restriction to a finite Galois subfield. The weighted trace
uses the embeddings of that subfield into the full coefficient field. -/
theorem coboundary_of_finite_restriction (c : Gal(L/K) → Lˣ) (hc : IsMulCocycle₁ c)
    (E : FiniteGaloisIntermediateField K L)
    (he : ∀ g h : Gal(L/K), AlgEquiv.restrictNormalHom E g = AlgEquiv.restrictNormalHom E h →
      c g = c h) : IsMulCoboundary₁ c := by
  classical
  let res : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  obtain ⟨s, hs⟩ := (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L).hasRightInverse
  let a (i : Gal(E/K)) : L := c (s i)
  let e (i : Gal(E/K)) : E →* L := E.1.subtype.toMonoidHom.comp i.toMonoidHom
  have indep : LinearIndependent L (fun i : Gal(E/K) ↦ (e i : E → L)) := by
    apply (linearIndependent_monoidHom E L).comp e
    intro i j h
    ext z
    exact DFunLike.congr_fun h z
  obtain ⟨z, hz⟩ : ∃ z : E, ∑ i, a i * e i z ≠ 0 := by
    by_contra! h
    have H := (Fintype.linearIndependent_iff.mp indep) a (by
      ext z
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h z) 1
    exact (c (s 1)).ne_zero H
  let b := ∑ i, a i * e i z
  have hc' (g : Gal(L/K)) (i : Gal(E/K)) : g (a i) * c g = a (res g * i) := by
    have H := he (g * s i) (s (res g * i)) (by
      change res (g * s i) = res (s _)
      rw [map_mul, hs, hs])
    exact congrArg Units.val ((hc g (s i)).symm.trans H)
  have hb (g : Gal(L/K)) : g b * c g = b := by
    change g (∑ i, a i * e i z) * c g = _
    rw [map_sum, Finset.sum_mul]
    calc
      _ = ∑ i, a (res g * i) * e (res g * i) z := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, mul_right_comm, hc']
        exact congrArg (_ * ·) (AlgEquiv.restrictNormalHom_apply E.1 g (i z)).symm
      _ = b := Equiv.sum_comp (Equiv.mulLeft (res g)) (fun i ↦ a i * e i z)
  refine ⟨(Units.mk0 b hz)⁻¹, fun g ↦ ?_⟩
  apply Units.ext
  simp only [AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
  change g (b⁻¹) / b⁻¹ = c g
  rw [map_inv₀, div_inv_eq_mul, inv_mul_eq_iff_eq_mul₀ ((map_ne_zero _).mpr hz)]
  exact (hb g).symm
/-- A fixed unit over a Galois extension has a unique value in the base field. -/
theorem unit_descends (y : Lˣ) (hy : ∀ g : Gal(L/K), g • y = y) :
    ∃ b : Kˣ, Units.map (algebraMap K L).toMonoidHom b = y := by
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (y : L)).mpr
    (fun g ↦ congrArg Units.val (hy g))
  exact ⟨Units.mk0 b (fun e ↦ y.ne_zero (by simpa [e] using hb.symm)), Units.ext hb⟩
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
