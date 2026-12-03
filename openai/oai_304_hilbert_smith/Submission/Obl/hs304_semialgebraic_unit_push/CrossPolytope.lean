import Mathlib
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

/-!
# The boundary of the cross-polytope as a finite model of the sphere

The faces are the convex hulls of the vertices `σ i • e i`, `i ∈ I`, for a sign
vector `σ` and a nonempty set of coordinates `I`. The space of this finite
simplicial complex is the unit sphere of the `ℓ¹`-norm, and radial projection
`x ↦ x / ‖x‖₂` is a homeomorphism onto the Euclidean unit sphere, with inverse
`y ↦ y / ‖y‖₁`. That sphere is also cut out by polynomial inequalities.
-/

namespace Submission.Obl.hs304_semialgebraic_unit_push

open Set Finset Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

/-- The sign attached to a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> norm_num [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> norm_num [sgn]

/-- The vertex `σ i • e i` of the cross-polytope. -/
def vertex {n : ℕ} (σ : Fin n → Bool) (i : Fin n) : Fin n → ℝ := Pi.single i (sgn (σ i))

theorem vertex_apply {n : ℕ} (σ : Fin n → Bool) (i j : Fin n) :
    vertex σ i j = if j = i then sgn (σ i) else 0 := by
  simp only [vertex, Pi.single_apply]

theorem sum_smul_vertex_apply {n : ℕ} (σ : Fin n → Bool) (I : Finset (Fin n))
    (c : Fin n → ℝ) (j : Fin n) :
    (∑ i ∈ I, c i • vertex σ i) j = if j ∈ I then c j * sgn (σ j) else 0 := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, vertex_apply, mul_ite, mul_zero]
  exact Finset.sum_ite_eq I j (fun i => c i * sgn (σ i))

theorem vertex_injective {n : ℕ} (σ : Fin n → Bool) : Function.Injective (vertex σ) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  rw [vertex_apply, vertex_apply, ite_eq_left rfl, ite_eq_right hij] at this
  exact sgn_ne_zero _ this

theorem linearIndependent_vertex {n : ℕ} (σ : Fin n → Bool) :
    LinearIndependent ℝ (vertex σ) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have := congrFun hc i
  rw [sum_smul_vertex_apply, ite_eq_left hi] at this
  exact (mul_eq_zero.mp this).resolve_right (sgn_ne_zero _)

/-- The face spanned by the vertices `σ i • e i`, `i ∈ I`. -/
def face {n : ℕ} (σ : Fin n → Bool) (I : Finset (Fin n)) : Finset (Fin n → ℝ) :=
  I.image (vertex σ)

/-- The convex hull of a face, in coordinates. -/
theorem mem_convexHull_face {n : ℕ} (σ : Fin n → Bool) (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ convexHull ℝ (face σ I : Set (Fin n → ℝ)) ↔
      (∀ j ∉ I, x j = 0) ∧ (∀ i ∈ I, 0 ≤ sgn (σ i) * x i) ∧
        ∑ i ∈ I, sgn (σ i) * x i = 1 := by
  classical
  have hinj : ∀ i ∈ I, ∀ j ∈ I, vertex σ i = vertex σ j → i = j :=
    fun i _ j _ h => vertex_injective σ h
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, hw1, hx⟩
    rw [face, Finset.sum_image hinj] at hw1 hx
    have hxj : ∀ j, x j = if j ∈ I then w (vertex σ j) * sgn (σ j) else 0 := by
      intro j
      rw [← hx]
      exact sum_smul_vertex_apply σ I (fun i => w (vertex σ i)) j
    have hsx : ∀ i ∈ I, sgn (σ i) * x i = w (vertex σ i) := by
      intro i hi
      rw [hxj i, ite_eq_left hi, mul_comm, mul_assoc, sgn_mul_self, mul_one]
    refine ⟨fun j hj => by rw [hxj j, ite_eq_right hj], fun i hi => ?_, ?_⟩
    · rw [hsx i hi]
      exact hw0 _ (Finset.mem_image_of_mem _ hi)
    · rw [Finset.sum_congr rfl hsx, hw1]
  · rintro ⟨h0, hpos, hsum⟩
    refine ⟨fun y => ∑ k, y k * x k, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have : ∑ k, vertex σ i k * x k = sgn (σ i) * x i := by
        simp only [vertex_apply, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ _)]
      show 0 ≤ ∑ k, vertex σ i k * x k
      rw [this]
      exact hpos i hi
    · rw [face, Finset.sum_image hinj]
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vertex_apply, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ _)]
    · rw [face, Finset.sum_image hinj]
      funext j
      have hw : ∀ i, ∑ k, vertex σ i k * x k = sgn (σ i) * x i := by
        intro i
        simp only [vertex_apply, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ _)]
      simp only [hw]
      rw [sum_smul_vertex_apply σ I (fun i => sgn (σ i) * x i) j]
      split_ifs with hj
      · rw [mul_comm, ← mul_assoc, sgn_mul_self, one_mul]
      · exact (h0 j hj).symm

/-- The boundary of the cross-polytope in `Fin n → ℝ`. -/
def crossPolytope (n : ℕ) : Geometry.SimplicialComplex ℝ (Fin n → ℝ) where
  faces := {s | ∃ (σ : Fin n → Bool) (I : Finset (Fin n)), I.Nonempty ∧ s = face σ I}
  isRelLowerSet_faces := by
    classical
    rintro s ⟨σ, I, hI, rfl⟩
    refine ⟨hI.image _, fun t hts ht => ?_⟩
    refine ⟨σ, I.filter (fun i => vertex σ i ∈ t), ?_, ?_⟩
    · obtain ⟨y, hy⟩ := ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hy⟩⟩
    · ext y
      constructor
      · intro hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hts hy)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hy⟩)
      · intro hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hi).2
  indep := by
    rintro s ⟨σ, I, -, rfl⟩
    apply LinearIndependent.affineIndependent
    have h := ((linearIndependent_vertex σ).linearIndepOn (I : Set (Fin n))).id_image
    rw [← Finset.coe_image] at h
    exact h
  inter_subset_convexHull := by
    classical
    rintro s t ⟨σ, I, -, rfl⟩ ⟨τ, J, -, rfl⟩ x ⟨hxs, hxt⟩
    rw [mem_convexHull_face] at hxs hxt
    obtain ⟨hs0, hspos, hssum⟩ := hxs
    obtain ⟨ht0, htpos, -⟩ := hxt
    let I' := I.filter (fun i => i ∈ J ∧ σ i = τ i)
    have hsub : (face σ I' : Set (Fin n → ℝ)) ⊆ ↑(face σ I) ∩ ↑(face τ J) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hiI, hiJ, hστ⟩ := Finset.mem_filter.mp hi
      refine ⟨Finset.mem_image_of_mem _ hiI, ?_⟩
      have : vertex σ i = vertex τ i := by simp only [vertex, hστ]
      rw [this]
      exact Finset.mem_image_of_mem _ hiJ
    have hzero : ∀ j ∉ I', x j = 0 := by
      intro j hj
      by_cases hjI : j ∈ I
      · by_cases hjJ : j ∈ J
        · have hne : σ j ≠ τ j := fun h => hj (Finset.mem_filter.mpr ⟨hjI, hjJ, h⟩)
          have hτ : τ j = !σ j := by
            cases h1 : σ j <;> cases h2 : τ j <;> simp_all
          have h1 := hspos j hjI
          have h2 := htpos j hjJ
          rw [hτ, sgn_not] at h2
          have h3 : sgn (σ j) * x j = 0 := by linarith
          exact (mul_eq_zero.mp h3).resolve_left (sgn_ne_zero _)
        · exact ht0 j hjJ
      · exact hs0 j hjI
    refine convexHull_mono hsub ((mem_convexHull_face σ I' x).mpr ⟨hzero, ?_, ?_⟩)
    · intro i hi
      exact hspos i (Finset.mem_filter.mp hi).1
    · rw [← hssum]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      rw [hzero i hi, mul_zero]

theorem crossPolytope_faces_finite (n : ℕ) : (crossPolytope n).faces.Finite := by
  refine (Set.finite_range (fun p : (Fin n → Bool) × Finset (Fin n) => face p.1 p.2)).subset ?_
  rintro s ⟨σ, I, -, rfl⟩
  exact ⟨(σ, I), rfl⟩

/-- The space of the cross-polytope is the unit sphere of the `ℓ¹`-norm. -/
theorem mem_crossPolytope_space {n : ℕ} (x : Fin n → ℝ) :
    x ∈ (crossPolytope n).space ↔ ∑ i, |x i| = 1 := by
  classical
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨σ, I, -, rfl⟩, hx⟩
    obtain ⟨h0, hpos, hsum⟩ := (mem_convexHull_face σ I x).mp hx
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ I)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [← abs_of_nonneg (hpos i hi), abs_mul, abs_sgn, one_mul]
    · intro i _ hi
      rw [h0 i hi, abs_zero]
  · intro hx
    let σ : Fin n → Bool := fun i => decide (0 ≤ x i)
    let I : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
    have hσ : ∀ i, sgn (σ i) * x i = |x i| := by
      intro i
      by_cases h : 0 ≤ x i
      · simp [σ, sgn, h, abs_of_nonneg h]
      · simp [σ, sgn, h, abs_of_neg (lt_of_not_ge h)]
    have hsum : ∑ i ∈ I, |x i| = ∑ i, |x i| := by
      refine Finset.sum_subset (Finset.subset_univ I) ?_
      intro i _ hi
      have : x i = 0 := by
        by_contra h
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [this, abs_zero]
    have hI : I.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty, hx] at hsum
      exact zero_ne_one hsum
    refine ⟨face σ I, ⟨σ, I, hI, rfl⟩, (mem_convexHull_face σ I x).mpr ⟨?_, ?_, ?_⟩⟩
    · intro j hj
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro i _
      rw [hσ]
      exact abs_nonneg _
    · rw [Finset.sum_congr rfl fun i _ => hσ i, hsum, hx]

theorem sq_sum_pos_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ (crossPolytope n).space) :
    0 < ∑ k, x k ^ 2 := by
  rw [mem_crossPolytope_space] at hx
  have hne : ∃ k, x k ≠ 0 := by
    by_contra! h
    simp [h] at hx
  obtain ⟨k, hk⟩ := hne
  exact lt_of_lt_of_le (pow_pos (abs_pos.mpr hk) 2 |>.trans_eq (sq_abs _))
    (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ k))

end
end Submission.Obl.hs304_semialgebraic_unit_push

namespace Submission.Obl.hs304_semialgebraic_unit_push

open Set Finset Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304LocalInterfaces (Sphere)

noncomputable section

/-! ### Radial projection to the Euclidean sphere -/

theorem norm_toLp {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (∑ k, x k ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

theorem toLp_ne_zero_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ (crossPolytope n).space) :
    (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toLp]
  exact (Real.sqrt_pos.mpr (sq_sum_pos_of_mem hx)).ne'

theorem abs_sum_pos_of_mem_sphere {d : ℕ} (y : Sphere d) : 0 < ∑ k, |y.val k| := by
  have hy : y.val ≠ 0 := by
    intro h
    have := y.2
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨k, hk⟩ : ∃ k, y.val k ≠ 0 := by
    by_contra! h
    exact hy (WithLp.ofLp_injective 2 (funext h))
  exact lt_of_lt_of_le (abs_pos.mpr hk)
    (Finset.single_le_sum (fun i _ => abs_nonneg (y.val i)) (Finset.mem_univ k))

/-- Radial projection from the `ℓ¹`-sphere to the Euclidean sphere. -/
def toSphere (d : ℕ) (x : ↥(crossPolytope (d + 1)).space) : Sphere d :=
  ⟨‖(WithLp.toLp 2 x.val : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • WithLp.toLp 2 x.val, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (toLp_ne_zero_of_mem x.2)⟩

/-- Radial projection from the Euclidean sphere to the `ℓ¹`-sphere. -/
def fromSphere (d : ℕ) (y : Sphere d) : ↥(crossPolytope (d + 1)).space :=
  ⟨(∑ k, |y.val k|)⁻¹ • WithLp.ofLp y.val, by
    rw [mem_crossPolytope_space]
    have hpos := abs_sum_pos_of_mem_sphere y
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']⟩

theorem continuous_toSphere (d : ℕ) : Continuous (toSphere d) := by
  have hv : Continuous fun x : ↥(crossPolytope (d + 1)).space =>
      (WithLp.toLp 2 x.val : EuclideanSpace ℝ (Fin (d + 1))) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  refine Continuous.subtype_mk (((continuous_norm.comp hv).inv₀ fun x => ?_).smul hv) _
  exact norm_ne_zero_iff.mpr (toLp_ne_zero_of_mem x.2)

theorem continuous_fromSphere (d : ℕ) : Continuous (fromSphere d) := by
  have hv : Continuous fun y : Sphere d => WithLp.ofLp y.val :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hs : Continuous fun y : Sphere d => ∑ k, |y.val k| :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hv).abs
  exact Continuous.subtype_mk ((hs.inv₀ fun y => (abs_sum_pos_of_mem_sphere y).ne').smul hv) _

theorem fromSphere_toSphere (d : ℕ) (x : ↥(crossPolytope (d + 1)).space) :
    fromSphere d (toSphere d x) = x := by
  apply Subtype.ext
  have hx := (mem_crossPolytope_space x.val).mp x.2
  have hn : 0 < ‖(WithLp.toLp 2 x.val : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
    norm_pos_iff.mpr (toLp_ne_zero_of_mem x.2)
  have hc : ∀ k, (toSphere d x).val k =
      ‖(WithLp.toLp 2 x.val : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ * x.val k := fun k => rfl
  change (∑ k, |(toSphere d x).val k|)⁻¹ • (fun k => (toSphere d x).val k) = x.val
  simp only [hc, abs_mul, abs_inv, abs_norm]
  rw [← Finset.mul_sum, hx, mul_one, inv_inv]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

theorem toSphere_fromSphere (d : ℕ) (y : Sphere d) : toSphere d (fromSphere d y) = y := by
  apply Subtype.ext
  have hpos := abs_sum_pos_of_mem_sphere y
  have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hval : (WithLp.toLp 2 (fromSphere d y).val : EuclideanSpace ℝ (Fin (d + 1))) =
      (∑ k, |y.val k|)⁻¹ • y.val := rfl
  change ‖(WithLp.toLp 2 (fromSphere d y).val : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ •
      (WithLp.toLp 2 (fromSphere d y).val : EuclideanSpace ℝ (Fin (d + 1))) = y.val
  rw [hval, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_inv,
    smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Radial projection is a homeomorphism from the space of the cross-polytope
onto the Euclidean unit sphere. -/
def radialHomeomorph (d : ℕ) : ↥(crossPolytope (d + 1)).space ≃ₜ Sphere d where
  toFun := toSphere d
  invFun := fromSphere d
  left_inv := fromSphere_toSphere d
  right_inv := toSphere_fromSphere d
  continuous_toFun := continuous_toSphere d
  continuous_invFun := continuous_fromSphere d

theorem radialHomeomorph_apply (d : ℕ) (x : ↥(crossPolytope (d + 1)).space)
    (i : Fin (d + 1)) :
    (radialHomeomorph d x).val i = x.val i / Real.sqrt (∑ k, x.val k ^ 2) := by
  change ‖(WithLp.toLp 2 x.val : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ * x.val i = _
  rw [norm_toLp, div_eq_inv_mul]

end
end Submission.Obl.hs304_semialgebraic_unit_push

namespace Submission.Obl.hs304_semialgebraic_unit_push

open Set Finset Submission.Lib.HS304SphereWittInputs

/-! ### The `ℓ¹`-sphere is cut out by polynomial inequalities -/

theorem polynomialSet_univ (ι : Type) : PolynomialSet ι Set.univ := by
  have h := PolynomialSet.positive (ι := ι) 1
  simp only [map_one, zero_lt_one, Set.ofPred_true] at h
  exact h

theorem polynomialSet_empty (ι : Type) : PolynomialSet ι ∅ := by
  have h := (polynomialSet_univ ι).compl
  rwa [Set.compl_univ] at h

theorem polynomialSet_biInter {ι α : Type} (s : Finset α) (f : α → Set (ι → ℝ))
    (h : ∀ a ∈ s, PolynomialSet ι (f a)) : PolynomialSet ι (⋂ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialSet_univ ι
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem polynomialSet_biUnion {ι α : Type} (s : Finset α) (f : α → Set (ι → ℝ))
    (h : ∀ a ∈ s, PolynomialSet ι (f a)) : PolynomialSet ι (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialSet_empty ι
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A nonstrict polynomial inequality. -/
theorem polynomialSet_le {ι : Type} (p q : MvPolynomial ι ℝ) :
    PolynomialSet ι {x | MvPolynomial.eval x p ≤ MvPolynomial.eval x q} := by
  have h := (PolynomialSet.positive (ι := ι) (p - q)).compl
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, map_sub, sub_pos, not_lt]

theorem sgn_mul_le_abs (b : Bool) (a : ℝ) : sgn b * a ≤ |a| := by
  calc sgn b * a ≤ |sgn b * a| := le_abs_self _
    _ = |a| := by rw [abs_mul, abs_sgn, one_mul]

theorem sgn_decide_mul (a : ℝ) : sgn (decide (0 ≤ a)) * a = |a| := by
  by_cases h : 0 ≤ a
  · simp [sgn, h, abs_of_nonneg h]
  · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]

/-- The unit sphere of the `ℓ¹`-norm on some of the coordinates. -/
theorem polynomialSet_l1Sphere {ι : Type} (n : ℕ) (e : Fin n → ι) :
    PolynomialSet ι {w | ∑ i, |w (e i)| = 1} := by
  classical
  let p : (Fin n → Bool) → MvPolynomial ι ℝ := fun ε =>
    ∑ i, MvPolynomial.C (sgn (ε i)) * MvPolynomial.X (e i)
  have hp : ∀ ε (w : ι → ℝ), MvPolynomial.eval w (p ε) = ∑ i, sgn (ε i) * w (e i) := by
    intro ε w
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hset : {w : ι → ℝ | ∑ i, |w (e i)| = 1} =
      (⋂ ε ∈ (Finset.univ : Finset (Fin n → Bool)),
        {w | MvPolynomial.eval w (p ε) ≤ MvPolynomial.eval w 1}) ∩
      (⋃ ε ∈ (Finset.univ : Finset (Fin n → Bool)),
        {w | MvPolynomial.eval w 1 ≤ MvPolynomial.eval w (p ε)}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Finset.mem_univ, true_imp_iff, exists_true_left, hp, map_one]
    constructor
    · intro hw
      refine ⟨fun ε => ?_, ⟨fun i => decide (0 ≤ w (e i)), ?_⟩⟩
      · rw [← hw]
        exact Finset.sum_le_sum fun i _ => sgn_mul_le_abs _ _
      · rw [← hw]
        exact (Finset.sum_congr rfl fun i _ => sgn_decide_mul (w (e i))).ge
    · rintro ⟨hle, ε, hge⟩
      apply le_antisymm
      · have := hle (fun i => decide (0 ≤ w (e i)))
        rwa [Finset.sum_congr rfl fun i _ => sgn_decide_mul (w (e i))] at this
      · exact hge.trans (Finset.sum_le_sum fun i _ => sgn_mul_le_abs _ _)
  rw [hset]
  exact (polynomialSet_biInter _ _ fun ε _ => polynomialSet_le _ _).inter
    (polynomialSet_biUnion _ _ fun ε _ => polynomialSet_le _ _)

end Submission.Obl.hs304_semialgebraic_unit_push
