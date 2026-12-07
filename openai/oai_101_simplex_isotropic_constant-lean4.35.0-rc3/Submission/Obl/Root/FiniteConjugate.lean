import Submission.Lib.Brenier.CyclicPotential

open Set InnerProductSpace MeasureTheory

namespace Submission.Obl.Root.FenchelReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The effective domain of the conjugate, expressed without extended arithmetic. -/
def domain (φ : E → ℝ) : Set E :=
  {y | BddAbove (range (fun x : E => inner ℝ x y - φ x))}

noncomputable def conjugate (φ : E → ℝ) (y : E) : ℝ :=
  sSup (range (fun x : E => inner ℝ x y - φ x))

lemma domain_convex (φ : E → ℝ) : Convex ℝ (domain φ) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := hy
  refine ⟨a*A+b*B, ?_⟩
  rintro t ⟨z, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hA (mem_range_self z)) ha
  have h2 := mul_le_mul_of_nonneg_left (hB (mem_range_self z)) hb
  simp only [inner_add_right, inner_smul_right]
  linear_combination h1 + h2 + φ z * hab

lemma mem_domain_of_support {φ : E → ℝ} {x y : E}
    (hxy : ∀ z, φ x + inner ℝ y (z-x) ≤ φ z) : y ∈ domain φ := by
  refine ⟨inner ℝ x y - φ x, ?_⟩
  rintro t ⟨z, rfl⟩
  have h := hxy z
  rw [inner_sub_right, real_inner_comm z y, real_inner_comm x y] at h
  linarith

/-- A dense set of supporting slopes makes the real conjugate finite everywhere. -/
theorem domain_eq_univ_of_dense_support [FiniteDimensional ℝ E]
    {φ : E → ℝ} {R : Set (E × E)}
    (hR : ∀ p ∈ R, ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z)
    (hdense : Dense (Prod.snd '' R)) : domain φ = univ := by
  apply Submission.Lib.Brenier.CyclicPotential.convex_dense_eq_univ (domain_convex φ)
  apply hdense.mono
  rintro y ⟨p, hp, rfl⟩
  exact mem_domain_of_support (hR p hp)

lemma le_conjugate {φ : E → ℝ} {y : E} (hy : y ∈ domain φ) (x : E) :
    inner ℝ x y - φ x ≤ conjugate φ y := le_csSup hy (mem_range_self x)

lemma conjugate_eq_of_support {φ : E → ℝ} {x y : E}
    (hxy : ∀ z, φ x + inner ℝ y (z-x) ≤ φ z) :
    conjugate φ y = inner ℝ x y - φ x := by
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro t ⟨z, rfl⟩
    have h := hxy z
    rw [inner_sub_right, real_inner_comm z y, real_inner_comm x y] at h
    linarith
  · exact le_conjugate (mem_domain_of_support hxy) x

lemma conjugate_convex {φ : E → ℝ} (hdom : domain φ = univ) :
    ConvexOn ℝ univ (conjugate φ) := by
  have hd (y : E) : y ∈ domain φ := hdom.symm ▸ mem_univ y
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  apply csSup_le (range_nonempty _)
  rintro t ⟨z, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (le_conjugate (hd x) z) ha
  have h2 := mul_le_mul_of_nonneg_left (le_conjugate (hd y) z) hb
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]
  linear_combination h1 + h2 + φ z * hab

/-- The full original subgradient graph is also a reverse subgradient graph. -/
lemma support_conjugate {φ : E → ℝ} (hdom : domain φ = univ) {x y : E}
    (hxy : ∀ z, φ x + inner ℝ y (z-x) ≤ φ z) :
    ∀ z, conjugate φ y + inner ℝ x (z-y) ≤ conjugate φ z := by
  intro z
  rw [conjugate_eq_of_support hxy, inner_sub_right]
  have h := le_conjugate (hdom.symm ▸ mem_univ z) x
  linarith

/-- A positive quadratic lower envelope makes the conjugate finite everywhere. -/
lemma domain_eq_univ_of_quadratic_lower {φ : E → ℝ} {c B : ℝ}
    (hc : 0 < c) (hlower : ∀ x, c*‖x‖^2-B ≤ φ x) : domain φ = univ := by
  apply eq_univ_of_forall
  intro y
  refine ⟨B+‖y‖^2/(4*c),?_⟩
  rintro t ⟨x,rfl⟩
  have hyoung : ‖x‖*‖y‖-c*‖x‖^2 ≤ ‖y‖^2/(4*c) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*c)).mpr
    nlinarith [sq_nonneg (2*c*‖x‖-‖y‖)]
  have hi := real_inner_le_norm x y
  linarith [hlower x]

/-- A full-support second marginal is enough for dense target projection of
any relation carrying a coupling. -/
lemma dense_target_projection [MeasurableSpace E] [BorelSpace E]
    {π : Measure (E × E)} {ν : Measure E}
    (hsnd : Measure.map Prod.snd π = ν) (hsupp : ν.support = univ)
    {R : Set (E × E)} (hR : ∀ᵐ p ∂π, p ∈ R) : Dense (Prod.snd '' R) := by
  rw [dense_iff_closure_eq]
  apply eq_univ_of_univ_subset
  rw [← hsupp]
  apply Measure.support_subset_of_isClosed isClosed_closure
  rw [← hsnd]
  apply (ae_map_iff measurable_snd.aemeasurable isClosed_closure.measurableSet).mpr
  filter_upwards [hR] with p hp
  exact subset_closure ⟨p, hp, rfl⟩

end Submission.Obl.Root.FenchelReal
