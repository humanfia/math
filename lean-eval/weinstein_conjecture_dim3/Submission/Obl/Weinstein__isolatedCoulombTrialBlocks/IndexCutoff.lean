-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, IndexCutoff.lean.
-- Adapted from this LOT tree, o060/x0156 at 5f01301, IndexCutoff.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, IndexCutoff.lean.
-- Adapted from this LOT tree, o019/x0134, SpectralCutoff.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralPaths
import Submission.Obl.Weinstein__hessianSpectralWindows.SmoothResolution
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Spectral cutoffs on the smooth domain of a first-order operator with a
discrete resolution. A bounded zeroth-order term has uniformly small
high-frequency output on sets bounded in the reference graph norm. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Module Set Filter
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Reference (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  op : End ℝ V
  symmetric : op.IsSymmetric
  resolution : Resolution op

variable (D : Reference V)

/-- The reference modes of absolute eigenvalue at most the cutoff. -/
def space (n : ℕ) : Submodule ℝ V := band D.op {e | |e| ≤ n}

scoped instance (n : ℕ) : FiniteDimensional ℝ (space D n) :=
  D.resolution.finite_band D.symmetric fun _ he => he

/-- The Galerkin matrix of the full operator on a reference spectral band. -/
def compress (n : ℕ) (A : End ℝ V) : End ℝ (space D n) :=
  (space D n).orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ (space D n).subtype

theorem symmetric_compress (n : ℕ) {A : End ℝ V} (hA : A.IsSymmetric) :
    (compress D n A).IsSymmetric := by
  intro x y
  change ⟪(space D n).orthogonalProjectionOnto (A x), y⟫ =
    ⟪x, (space D n).orthogonalProjectionOnto (A y)⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hA]

theorem preserves_band (A : End ℝ V) (J : Set ℝ) {v : V} (hv : v ∈ band A J) :
    A v ∈ band A J := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, h⟩ := hx
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, h⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul k x _ hx => simpa only [map_smul] using Submodule.smul_mem _ k hx

theorem project_reference (n : ℕ) (v : V) :
    (space D n).starProjection (D.op v) = D.op ((space D n).starProjection v) := by
  let P := (space D n).starProjection
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact preserves_band _ _ ((space D n).starProjection_apply_mem v)
  intro w hw
  rw [← map_sub, D.symmetric]
  exact (space D n).starProjection_inner_eq_zero _ _ (preserves_band _ _ hw)

/-- The tail of a smooth section costs at most one inverse power of the cutoff. -/
theorem tail_bound (n : ℕ) (v : V) :
    n * ‖v - (space D n).starProjection v‖ ≤ ‖D.op v‖ := by
  have h := D.resolution.band_lower D.symmetric (c := 0) (D := n)
    ((space D n).sub_starProjection_mem_orthogonal v) (Nat.cast_nonneg n)
    (fun i hi => by simpa only [sub_zero] using (not_le.mp hi).le)
  simp only [sub_zero, zero_smul, map_sub, ← project_reference] at h
  exact h.trans (by simpa only [Submodule.starProjection_orthogonal_val] using
    (space D n)ᗮ.norm_starProjection_apply_le (D.op v))

/-- A zeroth-order term on the smooth domain maps the graph unit ball into
sets approximable, in physical norm, by a fixed finite band. -/
theorem perturbation_tail (K : End ℝ V) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, ‖K v‖ ≤ M * ‖v‖) {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v : V, ‖D.op v‖ ≤ C * ‖v‖ →
      ‖K v - (space D n).starProjection (K v)‖ ≤ ε * ‖v‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (2 * M * C / ε))
  have hm₀ : 0 < (m : ℝ) := (le_max_left ..).trans_lt hm
  have hmC : M * C ≤ ε / 2 * m := by
    have := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hm)
    linarith
  let P := (space D m).orthogonalProjectionOnto
  let L := (D.op ∘ₗ K ∘ₗ (space D m).subtype).toContinuousLinearMap
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖L‖ / ε)
  filter_upwards [eventually_ge_atTop k] with n hn v hv
  let Q := (space D n)ᗮ.starProjection
  have hn' : 2 * ‖L‖ / ε < (n : ℝ) := hk.trans_le (by exact_mod_cast hn)
  have hn₀ : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn'
  have hnL : ‖L‖ ≤ ε/2 * n := by linarith only [(div_lt_iff₀ hε).mp hn']
  have first : ‖Q (K (P v))‖ ≤ ε / 2 * ‖v‖ := by
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ hn₀
    calc
      (n : ℝ) * ‖Q (K (P v))‖ ≤ ‖D.op (K (P v))‖ := by
        simpa only [Q, Submodule.starProjection_orthogonal_val] using tail_bound D n (K (P v))
      _ = ‖L (P v)‖ := rfl
      _ ≤ ‖L‖ * ‖P v‖ := L.le_opNorm _
      _ ≤ (ε/2 * n) * ‖v‖ := mul_le_mul hnL ((space D m).norm_orthogonalProjectionOnto_apply_le _)
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have rest : ‖Q (K (v - P v))‖ ≤ ε / 2 * ‖v‖ := by
    apply le_of_mul_le_mul_left (a := (m : ℝ)) _ hm₀
    have hs : (m : ℝ) * ‖v - P v‖ ≤ C * ‖v‖ := (tail_bound D m v).trans hv
    have hb := ((space D n)ᗮ.norm_starProjection_apply_le _).trans (bound (v - P v))
    calc
      (m : ℝ) * ‖Q (K (v - P v))‖ ≤ m * (M * ‖v - P v‖) :=
        mul_le_mul_of_nonneg_left hb hm₀.le
      _ = M * (m * ‖v - P v‖) := by ring
      _ ≤ M * (C * ‖v‖) := mul_le_mul_of_nonneg_left hs hM
      _ ≤ m * (ε / 2 * ‖v‖) := by nlinarith only [mul_le_mul_of_nonneg_right hmC (norm_nonneg v)]
  rw [← Submodule.starProjection_orthogonal_val]
  change ‖Q (K v)‖ ≤ _
  have hsplit : Q (K v) = Q (K (P v)) + Q (K (v - P v)) := by simp
  rw [hsplit]
  linarith only [norm_add_le (Q (K (P v))) (Q (K (v - P v))), first, rest]

theorem finite_resolution [FiniteDimensional ℝ V] {A : End ℝ V} (hA : A.IsSymmetric) :
    Nonempty (Resolution A) := by
  have full : band A univ = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro v
    rw [← (hA.eigenvectorBasis rfl).sum_repr v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, mem_univ _, hA.apply_eigenvectorBasis rfl i⟩)
  apply resolution_of_dense A hA (fun _ => inferInstance)
  rw [full, Submodule.map_top, ← Submodule.dense_iff_topologicalClosure_eq_top]
  exact UniformSpace.Completion.denseRange_coe

private theorem reference_mem (n : ℕ) (v : space D n) : D.op v ∈ space D n :=
  preserves_band _ _ v.property

theorem compress_reference (n : ℕ) (v : space D n) :
    (compress D n D.op v : V) = D.op v :=
  (space D n).starProjection_eq_self_iff.mpr (reference_mem D n v)

/-- A low-energy vector of the compressed operator has bounded graph norm
for the uncompressed reference, uniformly in the cutoff. -/
theorem reference_bound_of_compressed (n : ℕ) {A : End ℝ V} {c C M : ℝ}
    (hM : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖)
    (v : space D n) (hv : ‖compress D n A v - c • v‖ ≤ C * ‖v‖) :
    ‖D.op v‖ ≤ (C + |c| + M) * ‖v‖ := by
  let P := (space D n).starProjection
  have hproj : P (D.op v) = D.op v := compress_reference D n v
  have error := (space D n).norm_starProjection_apply_le (A v - D.op v)
  rw [map_sub] at error
  change ‖P (A v) - P (D.op v)‖ ≤ _ at error
  rw [hproj] at error
  change ‖P (A v) - c • (v : V)‖ ≤ _ at hv
  have h₁ := norm_le_norm_sub_add (P (A v)) (c • (v : V))
  have h₂ := norm_le_norm_sub_add (D.op v) (P (A v))
  rw [norm_sub_rev] at h₂
  rw [norm_smul, Real.norm_eq_abs] at h₁
  change ‖P (A v)‖ ≤ _ + |c| * ‖v‖ at h₁
  have hMv : ‖A v - D.op v‖ ≤ M * ‖v‖ := hM v
  linarith only [error, hMv, hv, h₁, h₂]

/-- On compressed vectors of bounded shifted energy the discarded residual
of the full operator tends uniformly to zero, relative to the vector norm. -/
theorem lift_residual {A : End ℝ V} {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖) (c C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v : space D n, ‖compress D n A v - c • v‖ ≤ C * ‖v‖ →
      ‖A v - c • (v : V)‖ ≤ ‖compress D n A v - c • v‖ + ε * ‖v‖ := by
  filter_upwards [perturbation_tail D (A - D.op) hM bound (C := C + |c| + M) hε] with n hn v hv
  have h := hn v (reference_bound_of_compressed D n bound v hv)
  simp only [LinearMap.sub_apply, map_sub] at h
  rw [(show (space D n).starProjection (D.op v) = D.op v from compress_reference D n v),
    sub_sub_sub_cancel_right] at h
  have htri := norm_add_le ((space D n).starProjection (A v) - c • (v : V))
    (A v - (space D n).starProjection (A v))
  rw [add_comm, sub_add_sub_cancel] at htri
  exact le_trans htri (add_le_add le_rfl h)

/-- Projecting a test vector changes its shifted residual by at most the
norm of the bounded perturbation times the discarded part of the vector. -/
theorem project_residual (n : ℕ) {A : End ℝ V} {M : ℝ}
    (bound : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖) (c : ℝ) (v : V) :
    let p := (space D n).orthogonalProjectionOnto v
    ‖compress D n A p - c • p‖ ≤ ‖A v - c • v‖ + M * ‖v - p‖ := by
  let P := (space D n).starProjection
  have hD : P (D.op (v - P v)) = 0 := by
    rw [project_reference, map_sub]
    have hp : P (P v) = P v := (space D n).starProjection_eq_self_iff.mpr
      ((space D n).starProjection_apply_mem v)
    rw [hp, sub_self, map_zero]
  have h := (space D n).norm_starProjection_apply_le (A (v - P v) - D.op (v - P v))
  change ‖P _‖ ≤ _ at h
  rw [map_sub, hD, sub_zero] at h
  have iden : P (A v - c • v) - P (A (v - P v)) = P (A (P v)) - c • P v := by
    simp only [map_sub, map_smul]
    abel
  change ‖P (A (P v)) - c • P v‖ ≤ _
  rw [← iden]
  exact (norm_sub_le _ _).trans (add_le_add ((space D n).norm_starProjection_apply_le _)
    (h.trans (bound _)))

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
