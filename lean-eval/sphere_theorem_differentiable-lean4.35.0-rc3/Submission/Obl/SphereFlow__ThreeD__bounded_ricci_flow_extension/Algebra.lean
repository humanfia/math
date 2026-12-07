import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension

section ThreeDimensions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- In an orthonormal three-frame, a sectional curvature is half the sum of the two
corresponding Ricci diagonal entries minus the remaining entry. -/
lemma sectional_eq_ricci_combination
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (hdiag : ∀ v, R v v v = 0)
    (hswap : ∀ u v, inner ℝ (R u v v) u = inner ℝ (R v u u) v) :
    2 * inner ℝ (R (b 0) (b 1) (b 1)) (b 0) =
      LinearMap.trace ℝ V ((R.flip (b 0)).flip (b 0)) +
      LinearMap.trace ℝ V ((R.flip (b 1)).flip (b 1)) -
      LinearMap.trace ℝ V ((R.flip (b 2)).flip (b 2)) := by
  let K (i j : Fin 3) := inner ℝ (R (b i) (b j) (b j)) (b i)
  have hk (i : Fin 3) : K i i = 0 := by simp [K, hdiag]
  have hks (i j : Fin 3) : K i j = K j i := hswap (b i) (b j)
  have htr (j : Fin 3) : LinearMap.trace ℝ V ((R.flip (b j)).flip (b j)) =
      ∑ i, K i j := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have h0 := htr 0
  have h1 := htr 1
  have h2 := htr 2
  norm_num [Fin.sum_univ_succ] at h0 h1 h2
  rw [hk 0, hks 1 0, hks 2 0] at h0
  rw [hk 1, hks 2 1] at h1
  rw [hk 2] at h2
  change 2 * K 0 1 = _
  linarith

/-- A Ricci quadratic bound bounds the sectional curvature of a plane in a three-frame. -/
lemma sectional_bound_basis
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (hdiag : ∀ v, R v v v = 0)
    (hswap : ∀ u v, inner ℝ (R u v v) u = inner ℝ (R v u u) v)
    {B : ℝ}
    (hb : ∀ v, |LinearMap.trace ℝ V ((R.flip v).flip v)| ≤ B * inner ℝ v v) :
    |inner ℝ (R (b 0) (b 1) (b 1)) (b 0)| ≤ 3 * B / 2 := by
  have h := sectional_eq_ricci_combination R b hdiag hswap
  have h0 := hb (b 0)
  have h1 := hb (b 1)
  have h2 := hb (b 2)
  have hbii (i : Fin 3) : inner ℝ (b i) (b i) = 1 := by simp
  simp only [hbii, mul_one] at h0 h1 h2
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith

/-- An orthonormal pair in dimension three extends to an indexed orthonormal basis. -/
lemma exists_basis_of_orthonormal_pair (hdim : Module.finrank ℝ V = 3)
    {u v : V} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V, b 0 = u ∧ b 1 = v := by
  classical
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  let f : Fin 3 → V := ![u, v, 0]
  have ho : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [Set.domRestrict, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu, hv, huv, hvu, Subtype.mk.injEq, ite_true,
        show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide, ite_false]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simpa using hdim)
  exact ⟨b, by simpa [f] using hb 0 (by simp), by simpa [f] using hb 1 (by simp)⟩

/-- In dimension three, a Ricci quadratic bound controls every unit sectional curvature. -/
lemma sectional_bound_of_ricci_bound
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (hdim : Module.finrank ℝ V = 3)
    (hdiag : ∀ v, R v v v = 0)
    (hswap : ∀ u v, inner ℝ (R u v v) u = inner ℝ (R v u u) v)
    {B : ℝ}
    (hb : ∀ v, |LinearMap.trace ℝ V ((R.flip v).flip v)| ≤ B * inner ℝ v v)
    {u v : V} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    |inner ℝ (R u v v) u| ≤ 3 * B / 2 := by
  obtain ⟨b, hb0, hb1⟩ := exists_basis_of_orthonormal_pair hdim hu hv huv
  simpa only [hb0, hb1] using sectional_bound_basis R b hdiag hswap hb

end ThreeDimensions

end Submission.Obl.SphereFlow__ThreeD__bounded_ricci_flow_extension
