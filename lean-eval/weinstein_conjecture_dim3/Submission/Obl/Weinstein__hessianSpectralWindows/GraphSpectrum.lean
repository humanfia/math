-- Adapted from this LOT tree, o008/x0023 at cdadef8, GraphSpectrum.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GraphResolvent

/-! # Spectral consequences of compact graph embedding and elliptic regularity -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

open UniformSpace Set Module CompactSelfAdjoint
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- Compactness of the graph embedding alone forces bounded smooth spectral
bands to have finite dimension. -/
theorem finite_band_of_compact (h : A.IsSymmetric) (hc : IsCompactOperator (inclusion A))
    (J : Set ℝ) (R : ℝ) (hR : ∀ e ∈ J, |e| ≤ R) : FiniteDimensional ℝ (DiscreteSpectral.band A J) := by
  let T := resolvent A
  let b := (1+R^2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let S := largeEigenspace T b
  let : FiniteDimensional ℝ S := finiteDimensional_largeEigenspace_of_isCompactOperator_of_isSelfAdjoint
    T (resolvent_selfAdjoint A) (resolvent_compact A hc) hb
  let j : V →ₗᵢ[ℝ] Completion V := Completion.toComplₗᵢ
  have leS : DiscreteSpectral.band A J ≤ S.comap j.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro v ⟨e,he,hv⟩
    change j v ∈ S
    by_cases hz : v = 0
    · simp [hz]
    let μ := (1+e^2)⁻¹
    have hpos : 0 < μ := by dsimp [μ]; positivity
    have hμ : Module.End.HasEigenvector T.toLinearMap μ (j v) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (resolvent_eigen A h hv),fun H => hz (j.injective (H.trans j.map_zero.symm))⟩
    have hlo : b ≤ ‖μ‖ := by
      rw [Real.norm_of_nonneg hpos.le]
      apply (inv_le_inv₀ (by positivity : 0 < 1+R^2) (by positivity : 0 < 1+e^2)).mpr
      have hsq := pow_le_pow_left₀ (abs_nonneg e) (hR e he) 2
      simpa only [sq_abs,add_le_add_iff_left] using (add_le_add_right hsq 1)
    exact Submodule.mem_iSup_of_mem (p := fun i : {μ : ℝ // b ≤ ‖μ‖ ∧ Module.End.HasEigenvalue T.toLinearMap μ} =>
      Module.End.eigenspace T.toLinearMap i.1) ⟨μ,hlo,Module.End.hasEigenvalue_of_hasEigenvector hμ⟩ hμ.1
  let F := (j.toLinearMap.comp (DiscreteSpectral.band A J).subtype).codRestrict S (fun v => leS v.property)
  exact FiniteDimensional.of_injective F fun x y e => Subtype.ext (j.injective (congrArg Subtype.val e))

/-- A smooth eigenvector of the square of a symmetric operator splits into
vectors of opposite real eigenvalues. -/
theorem mem_full_band_of_square (h : A.IsSymmetric) {v : V} {Λ : ℝ} (hv : A (A v) = Λ • v) :
    v ∈ DiscreteSpectral.band A univ := by
  let S := DiscreteSpectral.band A univ
  by_cases hz : v = 0
  · simp [hz]
  have eqn := h (A v) v
  rw [hv,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at eqn
  have hnorm := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hΛ : 0 ≤ Λ := nonneg_of_mul_nonneg_left (eqn.trans_ge (sq_nonneg _)) hnorm
  by_cases h₀ : Λ = 0
  · rw [h₀,zero_mul] at eqn
    have ha : A v = 0 := by simpa using eqn.symm
    exact Submodule.subset_span ⟨0,mem_univ _,by simpa using ha⟩
  let c := Real.sqrt Λ
  have hc : 0 < c := Real.sqrt_pos.mpr (lt_of_le_of_ne hΛ (Ne.symm h₀))
  have hsq : c*c = Λ := Real.mul_self_sqrt hΛ
  have hp : c•v + A v ∈ S := by
    apply Submodule.subset_span
    refine ⟨c,mem_univ _,?_⟩
    rw [map_add,map_smul,hv,smul_add,smul_smul,hsq,add_comm]
  have hm : c•v - A v ∈ S := by
    apply Submodule.subset_span
    refine ⟨-c,mem_univ _,?_⟩
    rw [map_sub,map_smul,hv,neg_smul,smul_sub,smul_smul,hsq,neg_sub]
  apply (S.smul_mem_iff (s := c+c) (by positivity)).mp
  rw [add_smul]
  convert S.add_mem hp hm using 1
  abel

/-- If weak squared eigenvectors are smooth, the test-domain eigenvectors
of the original first-order operator have dense span in the physical Hilbert space. -/
theorem dense_band_of_regular (h : A.IsSymmetric) (hc : IsCompactOperator (inclusion A))
    (hr : WeakSquareRegular A) :
    ((DiscreteSpectral.band A univ).map (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap).topologicalClosure = ⊤ := by
  let T := resolvent A
  let S := (DiscreteSpectral.band A univ).map (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap
  obtain ⟨ι,μ,b,heb⟩ := exists_hilbertBasis_hasEigenvector_of_isCompactOperator_of_isSelfAdjoint
    T (resolvent_selfAdjoint A) (resolvent_compact A hc)
  have hmem (i : ι) : b i ∈ S := by
    have he : T (b i) = μ i • b i := (heb i).apply_eq_smul
    have hm : μ i ≠ 0 := by
      intro hμ
      rw [hμ,zero_smul] at he
      exact (heb i).2 (resolvent_injective A h (he.trans T.map_zero.symm))
    have hw := weak_of_eigen A hm he
    obtain ⟨v,hv⟩ := hr _ _ hw
    have hs := mem_full_band_of_square A h (square_eigen_of_weak A h hw hv)
    apply (S.smul_mem_iff hm).mp
    rw [← he]
    exact ⟨v,hs,hv⟩
  apply top_unique
  rw [← b.dense_span]
  apply Submodule.topologicalClosure_mono
  exact Submodule.span_le.mpr (range_subset_iff.mpr hmem)

end Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
