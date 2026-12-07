import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CurvatureTensorOperations
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateCurvatureBounds
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherRicci

/-! Curvature symmetries and its Ricci trace at every covariant derivative order. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type u} [Fintype ι]

theorem higher_four_symmetries
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (C : ι → ι → ι → ι → R)
    (hfirst : ∀ i j k l, C i j k l = -C j i k l)
    (hlast : ∀ i j k l, C i j k l = -C i j l k)
    (hpair : ∀ i j k l, C i j k l = C k l i j)
    (n : ℕ) (v : Fin n → ι) :
    let D := fun i j k l => jetSection d (covFourConnection Γ) Γ
      (fun p => C p.1 p.2.1 p.2.2.1 p.2.2.2) n (jetIndexAt v (i,(j,(k,l))))
    (∀ i j k l, D i j k l = -D j i k l) ∧
    (∀ i j k l, D i j k l = -D i j l k) ∧
    (∀ i j k l, D i j k l = D k l i j) := by
  let U := fun p : ι × (ι × (ι × ι)) => C p.1 p.2.1 p.2.2.1 p.2.2.2
  have h1 : arrayLinear (permutationCoeff (R := R) fourSwapFirst) U = (-1:ℝ) • U := by
    funext ⟨i,j,k,l⟩
    simpa only [permutationCoeff_apply, fourSwapFirst, U, Pi.smul_apply, neg_one_smul]
      using hfirst j i k l
  have h2 : arrayLinear (permutationCoeff (R := R) fourSwapLast) U = (-1:ℝ) • U := by
    funext ⟨i,j,k,l⟩
    simpa only [permutationCoeff_apply, fourSwapLast, U, Pi.smul_apply, neg_one_smul]
      using hlast i j l k
  have h3 : arrayLinear (permutationCoeff (R := R) fourSwapPairs) U = (1:ℝ) • U := by
    funext ⟨i,j,k,l⟩
    simpa only [permutationCoeff_apply, fourSwapPairs, U, Pi.smul_apply, one_smul]
      using hpair k l i j
  refine ⟨?_,?_,?_⟩
  · intro i j k l
    have hh := parallelLinear_eigen_slice d (covFourConnection Γ) Γ _
      (fourSwapFirst_parallel d Γ) U (-1) h1 n v (j,(i,(k,l)))
    simpa only [permutationCoeff_apply, fourSwapFirst, neg_one_smul, U] using hh
  · intro i j k l
    have hh := parallelLinear_eigen_slice d (covFourConnection Γ) Γ _
      (fourSwapLast_parallel d Γ) U (-1) h2 n v (i,(j,(l,k)))
    simpa only [permutationCoeff_apply, fourSwapLast, neg_one_smul, U] using hh
  · intro i j k l
    have hh := parallelLinear_eigen_slice d (covFourConnection Γ) Γ _
      (fourSwapPairs_parallel d Γ) U 1 h3 n v (k,(l,(i,j)))
    simpa only [permutationCoeff_apply, fourSwapPairs, one_smul, U] using hh

theorem higher_curvature_trace
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (C : ι → ι → ι → ι → R) (n : ℕ) (v : Fin n → ι) (j k : ι) :
    jetSection d (covTwoConnection Γ) Γ
      (Function.uncurry (fun j k => ∑ i, ∑ l, P i l * C i j k l)) n (jetIndexAt v (j,k)) =
      ∑ i, ∑ l, P i l * jetSection d (covFourConnection Γ) Γ
        (fun p => C p.1 p.2.1 p.2.2.1 p.2.2.2) n (jetIndexAt v (i,(j,(k,l)))) := by
  let U := fun p : ι × (ι × (ι × ι)) => C p.1 p.2.1 p.2.2.1 p.2.2.2
  have he : Function.uncurry (fun j k => ∑ i, ∑ l, P i l * C i j k l) =
      arrayLinear (curvatureTraceCoeff P) U := by
    funext ⟨j,k⟩
    exact (curvatureTraceCoeff_apply P U j k).symm
  rw [he, parallelLinear_jetSection (curvatureTraceCoeff_parallel d Γ P hP),
    linearJetCoeff_slice_apply, curvatureTraceCoeff_apply]

theorem higher_curvature_trace_bound
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (P : Fin 3 → Fin 3 → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R)
    (hfirst : ∀ i j k l, C i j k l = -C j i k l)
    (hlast : ∀ i j k l, C i j k l = -C i j l k)
    (hpair : ∀ i j k l, C i j k l = C k l i j)
    (φ : R →ₐ[ℝ] ℝ) (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hRc : ∀ p, |φ (jetSection d (covTwoConnection Γ) Γ
      (Function.uncurry (fun j k => ∑ i, ∑ l, P i l * C i j k l)) n p)| ≤ B)
    (p : JetIndex (Fin 3) (Fin 3 × (Fin 3 × (Fin 3 × Fin 3))) n) :
    |φ (jetSection d (covFourConnection Γ) Γ
      (fun p => C p.1 p.2.1 p.2.2.1 p.2.2.2) n p)| ≤ 6*B := by
  obtain ⟨v,⟨i,j,k,l⟩,rfl⟩ := jetIndexAt_surjective n p
  let D := fun i j k l => jetSection d (covFourConnection Γ) Γ
    (fun p => C p.1 p.2.1 p.2.2.1 p.2.2.2) n (jetIndexAt v (i,(j,(k,l))))
  have hs := higher_four_symmetries d Γ C hfirst hlast hpair n v
  have h1 (i j k l) : φ (D i j k l) = -φ (D j i k l) := by
    simpa only [map_neg] using congrArg φ (hs.1 i j k l)
  have h2 (i j k l) : φ (D i j k l) = -φ (D i j l k) := by
    simpa only [map_neg] using congrArg φ (hs.2.1 i j k l)
  have h3 (i j k l) : φ (D i j k l) = φ (D k l i j) :=
    congrArg φ (hs.2.2 i j k l)
  apply abs_riemann_le_of_ricci_bound rfl (fun i j k l => φ (D i j k l)) h1 h2 h3 hB
  intro a b
  have hh := congrArg φ (higher_curvature_trace d Γ P hP C n v a b)
  simp only [map_sum, map_mul, hP0, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true] at hh
  change _ = ∑ i, φ (D i a b i) at hh
  rw [← hh]
  exact hRc _

theorem higher_lower_end2
    (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R) (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (F : ι → ι → ι → ι → R) (n : ℕ) (v : Fin n → ι) (i j k l : ι) :
    jetSection d (covFourConnection Γ) Γ
      (fun p => ∑ a, g p.2.2.2 a * F p.1 p.2.1 a p.2.2.1) n
        (jetIndexAt v (i,(j,(k,l)))) =
      ∑ a, g l a * jetSection d
        (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 2) Γ
        (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) n (jetIndexAt v (i,(j,(a,k)))) := by
  let U := fun p : ι × (ι × (ι × ι)) => F p.1 p.2.1 p.2.2.1 p.2.2.2
  let L := linearJetCoeff (ι := ι) (lowerEndCoeff g) 2
  have he : (fun p : ι × (ι × (ι × ι)) => ∑ a, g p.2.2.2 a * F p.1 p.2.1 a p.2.2.1) =
      arrayLinear L U := by
    funext ⟨i,j,k,l⟩
    simp only [L, U, linearJetCoeff, linearLift_apply, lowerEndCoeff_apply]
  rw [he]
  change jetSection d (jetConnection (covTwoConnection Γ) Γ 2) Γ (arrayLinear L U) n _ = _
  rw [parallelLinear_jetSection ((lowerEndCoeff_parallel d Γ g hmet).jet Γ 2),
    linearJetCoeff_slice_apply]
  simp only [L, U, linearJetCoeff, linearLift_apply, lowerEndCoeff_apply]

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime in
theorem higher_coordinate_curvature_bound
    (d : Fin 3 → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hRc : ∀ p, |φ (jetSection d (covTwoConnection (christ (fun a => ⇑(d a)) g P))
      (christ (fun a => ⇑(d a)) g P) (Function.uncurry (ricci (fun a => ⇑(d a)) g P)) n p)| ≤ B)
    (p : JetIndex (Fin 3) (Fin 3 × (Fin 3 × (Fin 3 × Fin 3))) n) :
    let Γ := christ (fun a => ⇑(d a)) g P
    |φ (jetSection d (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 2) Γ
      (fun p => baseCurvature d Γ p.2.2.1 p.1 p.2.1 p.2.2.2) n p)| ≤ 6*B := by
  let Γ := christ (fun a => ⇑(d a)) g P
  let C := riemLow (fun a => ⇑(d a)) g P
  obtain ⟨v,⟨i,j,a,b⟩,rfl⟩ := jetIndexAt_surjective n p
  have hb := higher_curvature_trace_bound d Γ P (christ_inverse_compatible d g P hg hP hgP hPg)
    C (coordinate_riemLow_first d g P) (coordinate_riemLow_last d hd g P hg hP)
    (coordinate_riemLow_pair d hd g P hg hP) φ hP0 n hB hRc (jetIndexAt v (i,(j,(b,a))))
  have he : (fun p : Fin 3 × (Fin 3 × (Fin 3 × Fin 3)) => C p.1 p.2.1 p.2.2.1 p.2.2.2) =
      (fun p => ∑ q, g p.2.2.2 q * baseCurvature d Γ q p.1 p.2.1 p.2.2.1) := by
    funext ⟨i,j,k,l⟩
    exact coordinate_riemLow_eq_lower d g P hg hP hgP hPg i j k l
  rw [he, higher_lower_end2 d Γ g (christ_metric_compatible d g P hg hP hgP hPg)
    (fun i j a b => baseCurvature d Γ a i j b) n v i j b a] at hb
  simpa only [map_sum, map_mul, hg0, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true] using hb

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
