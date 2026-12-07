import Submission.Lib.DiskGraphForms
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product normalization for the graph propagator

On independent linking three-spheres, the graph form evaluates on the
product frame as the product of the individual normalized edge forms.
-/

namespace Submission.Lib.DiskGraphCalculus

open Equiv MeasureTheory
open Submission.Lib.FixedDisk Submission.Lib.DiskGraphForms Submission.Lib.DiskAngular

noncomputable section

variable {k : ℕ}

private theorem blockPerm_injective : Function.Injective
    (Equiv.prodCongrRight : (Fin k → Perm (Fin 3)) → Perm (Fin k × Fin 3)) := by
  intro π ρ h
  funext i
  apply Equiv.ext
  intro j
  exact congrArg (fun σ : Perm (Fin k × Fin 3) ↦ (σ (i,j)).2) h

private theorem exists_blockPerm {σ : Perm (Fin k × Fin 3)}
    (h : ∀ i j, (σ (i,j)).1 = i) : ∃ π, Equiv.prodCongrRight π = σ := by
  let q (i : Fin k) (j : Fin 3) := (σ (i,j)).2
  have hq (i) : Function.Injective (q i) := by
    intro j l he
    exact congrArg Prod.snd (σ.injective (Prod.ext ((h i j).trans (h i l).symm) he))
  let π i := Equiv.ofBijective (q i) (Finite.injective_iff_bijective.mp (hq i))
  exact ⟨π, Equiv.ext fun ⟨i,j⟩ ↦ Prod.ext (h i j).symm rfl⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Evaluating an exterior product on frames tangent to its independent
factors gives the ordinary product, with no combinatorial coefficient. -/
theorem edgeWedge_productFrame (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k → Fin 3 → P) :
    edgeWedge (fun i ↦ (η i).compContinuousLinearMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ P) i))
      (fun s ↦ Pi.single s.1 (v s.1 s.2)) = ∏ i, η i (v i) := by
  classical
  let V (s : Fin k × Fin 3) : Fin k → P := Pi.single s.1 (v s.1 s.2)
  let t (σ : Perm (Fin k × Fin 3)) := Perm.sign σ • ∏ i, η i (fun j ↦ V (σ (i,j)) i)
  have hzero (σ : Perm (Fin k × Fin 3)) (h : σ ∉ Finset.univ.image
      (Equiv.prodCongrRight : (Fin k → Perm (Fin 3)) → Perm (Fin k × Fin 3))) : t σ = 0 := by
    have hn : ¬ ∀ i j, (σ (i,j)).1 = i := by
      intro hall
      obtain ⟨π, rfl⟩ := exists_blockPerm hall
      exact h (Finset.mem_image_of_mem _ (Finset.mem_univ π))
    push Not at hn
    obtain ⟨i,j,hij⟩ := hn
    have hz : η i (fun l ↦ V (σ (i,l)) i) = 0 :=
      (η i).map_coord_zero j (Pi.single_eq_of_ne hij.symm _)
    exact (congrArg (Perm.sign σ • ·) (Finset.prod_eq_zero (Finset.mem_univ i) hz)).trans (smul_zero _)
  have hblock (π : Fin k → Perm (Fin 3)) : t (Equiv.prodCongrRight π) = ∏ i, η i (v i) := by
    have he (i : Fin k) : η i (fun j ↦ V (Equiv.prodCongrRight π (i,j)) i) =
        Perm.sign (π i) • η i (v i) := by
      simp only [Equiv.prodCongrRight_apply, V, Pi.single_eq_same]
      exact (η i).toAlternatingMap.map_perm (v i) (π i)
    have hcast : ((∏ i, Perm.sign (π i) : ℤˣ) : ℤ) = ∏ i, (Perm.sign (π i) : ℤ) :=
      map_prod (Units.coeHom ℤ) _ _
    simp only [t, Perm.sign_prodCongrRight, he, Units.smul_def, zsmul_eq_mul,
      Finset.prod_mul_distrib, hcast, Int.cast_prod]
    have hs : (∏ i, ((Perm.sign (π i) : ℤ) : ℝ)) * (∏ i, ((Perm.sign (π i) : ℤ) : ℝ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      have heq : (Perm.sign (π i) : ℤ) * (Perm.sign (π i) : ℤ) = 1 :=
        congrArg (fun u : ℤˣ ↦ (u : ℤ)) (Int.units_mul_self (Perm.sign (π i)))
      exact_mod_cast heq
    rw [← mul_assoc, hs, one_mul]
  have hsum : ∑ σ, t σ = ∑ π : Fin k → Perm (Fin 3), t (Equiv.prodCongrRight π) :=
    (Finset.sum_subset (Finset.subset_univ _) (fun σ _ h ↦ hzero σ h)).symm.trans
      (Finset.sum_image blockPerm_injective.injOn)
  rw [edgeWedge_apply]
  change (6 ^ k : ℝ)⁻¹ * (∑ σ, t σ) = _
  rw [hsum]
  simp_rw [hblock]
  simp [Fintype.card_perm, Nat.factorial, nsmul_eq_mul]

local notation "E" => V 4
local notation "S" => Metric.sphere (0 : E) 1

/-- On a product of independent linking spheres the ordered product of
normalized angular forms has integral one in the product orientation. -/
theorem linkingSpheres_integral (k : ℕ) :
    (∫ x : Fin k → S, edgeWedge (fun i ↦ (normalizedAngular (x i).val).compContinuousLinearMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) i))
      (fun s ↦ Pi.single s.1 (sphereFrame (x s.1).val s.2))
        ∂Measure.pi (fun _ ↦ (volume : Measure E).toSphere)) = 1 := by
  trans ∫ x : Fin k → S, ∏ i, normalizedAngular (x i).val (sphereFrame (x i).val)
      ∂Measure.pi (fun _ ↦ (volume : Measure E).toSphere)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      edgeWedge_productFrame (fun i ↦ normalizedAngular (x i).val) (fun i ↦ sphereFrame (x i).val))
  rw [integral_fintype_prod_eq_prod (fun _ x ↦ normalizedAngular (x : S).val (sphereFrame x.val))]
  simp only [normalizedAngular_sphere_integral, Finset.prod_const_one]

end

end Submission.Lib.DiskGraphCalculus
