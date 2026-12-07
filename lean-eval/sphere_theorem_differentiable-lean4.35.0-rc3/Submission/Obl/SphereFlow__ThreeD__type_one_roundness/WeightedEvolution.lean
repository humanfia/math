import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ

/-! Scalar curvature evolution after a smooth change of the time variable. -/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter
open scoped Topology ContDiff
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LocAlg

/-- A spatially constant multiple of the time derivation gives the same scalar evolution
identity when that multiple converts the metric equation to the Ricci-flow equation. -/
theorem scalar_evolution_rescaled_derivation
    {A : Type*} [CommRing A] [Algebra ℝ A] {n : ℕ}
    (d : Fin n → Derivation ℝ A A) (dt : Derivation ℝ A A) (a : A)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f)) (ha : ∀ i, d i a = 0)
    (g P : Fin n → Fin n → A) (hg : ∀ i j, g i j = g j i)
    (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
    (hflow : ∀ i j, a * dt (g i j) =
      -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i)) :
    a * dt (scal (fun k => ⇑(d k)) g P) =
      lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P) +
        2 * ricSq (fun k => ⇑(d k)) g P := by
  have hcomm : ∀ i f, (a • dt) (d i f) = d i ((a • dt) f) := by
    intro i f
    simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, ha, mul_zero,
      add_zero, hdt]
  exact scal_evolution_abstract d (a • dt) hd hcomm g P hg hP hgP hPg hflow

/-- Coordinate form of scalar evolution with a reciprocal time speed `a`. -/
theorem scalar_evolution_at_rescaled
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (s : Set (ℝ × E)) (p : ℝ × E) (hs : s ∈ 𝓝 p) (b : Fin n → E)
    (g : Fin n → Fin n → ℝ × E → ℝ) (a : ℝ × E → ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) s) (ha : ContDiffOn ℝ ∞ a s)
    (hsym : ∀ i j, ∀ q ∈ s, g i j q = g j i q)
    (hdet : ∀ q ∈ s, (Matrix.of fun i j => g i j q).det ≠ 0)
    (hspace : ∀ i, ∀ q ∈ s, pd s ((0 : ℝ), b i) a q = 0)
    (hflow : ∀ q ∈ s, ∀ i j, a q * pd s ((1 : ℝ), (0 : E)) (g i j) q =
      -(ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) i j q +
        ricci (fun k => pd s ((0 : ℝ), b k)) g (invMat g) j i q)) :
    a p * pd s ((1 : ℝ), (0 : E))
        (scal (fun k => pd s ((0 : ℝ), b k)) g (invMat g)) p =
      lap (fun k => pd s ((0 : ℝ), b k)) g (invMat g)
        (scal (fun k => pd s ((0 : ℝ), b k)) g (invMat g)) p +
          2 * ricSq (fun k => pd s ((0 : ℝ), b k)) g (invMat g) p := by
  let U := interior s
  have hU : IsOpen U := isOpen_interior
  have hUs : U ⊆ s := interior_subset
  have hp : p ∈ U := mem_interior_iff_mem_nhds.mpr hs
  have hgU : ∀ i j, ContDiffOn ℝ ∞ (g i j) U := fun i j => (hg i j).mono hUs
  have hdetU : ∀ q ∈ U, (Matrix.of fun i j => g i j q).det ≠ 0 :=
    fun q hq => hdet q (hUs hq)
  have hsymU : ∀ i j, ∀ q ∈ U, g i j q = g j i q :=
    fun i j q hq => hsym i j q (hUs hq)
  let aU : smoothAlg U := ⟨resU U a, resU_mem_of_contDiffOn (ha.mono hUs)⟩
  have haU : ∀ i, dDer hU ((0 : ℝ), b i) aU = 0 := by
    intro i
    apply eq_of_val_eq
    rw [val_dDer]
    change dU U ((0 : ℝ), b i) (resU U a) = 0
    rw [← resU_pd hU hUs]
    funext q
    exact hspace i q (hUs q.2)
  have heq : ∀ i j, aU * dDer hU ((1 : ℝ), (0 : E)) (gLoc hgU i j) =
      -(ricci (fun k => ⇑(dDer hU ((0 : ℝ), b k))) (gLoc hgU) (PLoc hgU hdetU) i j +
        ricci (fun k => ⇑(dDer hU ((0 : ℝ), b k))) (gLoc hgU) (PLoc hgU hdetU) j i) := by
    intro i j
    apply eq_of_val_eq
    rw [map_mul, map_neg, map_add, val_dDer, val_gLoc, ← resU_pd hU hUs,
      val_ricci_loc hU hUs, val_ricci_loc hU hUs]
    funext q
    exact hflow q (hUs q.2) i j
  have hevolution := scalar_evolution_rescaled_derivation
    (fun k => dDer hU ((0 : ℝ), b k)) (dDer hU ((1 : ℝ), (0 : E))) aU
    (fun i j f => dDer_comm hU _ _ f) (fun i f => dDer_comm hU _ _ f) haU
    (gLoc hgU) (PLoc hgU hdetU) (gLoc_symm hgU hsymU) (PLoc_symm hgU hdetU hsymU)
    (gLoc_mul_PLoc hgU hdetU) (PLoc_mul_gLoc hgU hdetU) heq
  have hv := congrArg (smoothAlg U).val hevolution
  rw [map_mul, val_dDer, val_scal_loc hU hUs, ← resU_pd hU hUs, map_add,
    map_mul, map_ofNat, val_lap_scal_loc hU hUs, val_ricSq_loc hU hUs] at hv
  exact congrFun hv ⟨p, hp⟩

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
