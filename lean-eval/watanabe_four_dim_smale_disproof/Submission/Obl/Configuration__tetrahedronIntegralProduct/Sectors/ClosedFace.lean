-- Adapted from o003/x0008, 4cf9069, Submission/Obl/Disk__nontrivialFundamentalGroup/ClosedFace.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.TotalFace
import Submission.Lib.GraphCutoffFlux

/-!
# Signed normal coefficients on closed sector boxes

Projection to a coordinate face fixes every tangential basis vector. The
proper and total trace theorems give vanishing on the relative interiors.
Continuity along a segment in the face gives the same value at every corner.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.DiskGraphCalculus Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open Set Filter Topology Function
open scoped ContDiff

noncomputable section

def eraseCoordinate {n : ℕ} (i : Fin n) : Coord n →L[ℝ] Coord n :=
  ContinuousLinearMap.pi (fun j ↦ if j = i then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)

theorem eraseCoordinate_apply {n : ℕ} (i j : Fin n) (x : Coord n) :
    eraseCoordinate i x j = if j = i then 0 else x j := by
  by_cases h : j = i <;> simp [eraseCoordinate,h]

theorem eraseCoordinate_eq_self {n : ℕ} (i : Fin n) {x : Coord n} (hx : x i = 0) : eraseCoordinate i x = x := by
  funext j
  by_cases h : j = i <;> simp [eraseCoordinate_apply,h,hx]

theorem eraseCoordinate_frame {n : ℕ} {i j : Fin n} (h : j ≠ i) : eraseCoordinate i (coordinateFrame j) = coordinateFrame j :=
  eraseCoordinate_eq_self _ (by simp [coordinateFrame,Ne.symm h])

theorem tangential_coefficient_zero (A : Coord 19 [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ) (i : Fin 19)
    (h : A.compContinuousLinearMap (eraseCoordinate i) = 0) :
    (reindexSlots (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) A) (i.removeNth coordinateFrame) = 0 := by
  let t (j : Fin 6 × Fin 3) : Coord 19 := coordinateFrame (i.succAbove (finProdFinEquiv j))
  have h' := congrArg (fun B : Coord 19 [⋀^(Fin 6 × Fin 3)]→L[ℝ] ℝ ↦ B t) h
  change A (fun j ↦ eraseCoordinate i (t j)) = 0 at h'
  have he : (fun j ↦ eraseCoordinate i (t j)) = t :=
    funext (fun _ ↦ eraseCoordinate_frame (Fin.succAbove_ne _ _))
  rw [he] at h'
  exact h'

/-- A continuous face coefficient is determined at all corners by the
points with all the other radial slots positive. -/
theorem face_zero_of_positive {n : ℕ} {a b : Coord n} (slots : Fin 3 ↪ Fin n)
    (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k)) (k : Fin 3)
    {f : Coord n → ℝ} (hf : ContinuousOn f (Icc a b))
    (hzero : ∀ x ∈ Icc a b, x (slots k) = 0 → (∀ l ≠ k, 0 < x (slots l)) → f x = 0)
    {x : Coord n} (hx : x ∈ Icc a b) (hx₀ : x (slots k) = 0) : f x = 0 := by
  let z := update b (slots k) 0
  have hz : z ∈ Icc a b := by
    constructor <;> intro i <;> by_cases h : i = slots k
    · simp [z,h,ha]
    · simpa [z,h] using (hx.1.trans hx.2 i)
    · simp [z,h,(hb k).le]
    · simp [z,h]
  let path (t : ℝ) : Coord n := (1-t) • x + t • z
  have hcontinuous : Continuous path := by dsimp [path]; fun_prop
  have hpath (t : ℝ) (ht : t ∈ Ioo 0 1) : path t ∈ Icc a b :=
    (convex_Icc a b) hx hz (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, path t ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht using hpath t ht
  have him : Tendsto path (𝓝[>] (0:ℝ)) (𝓝 (path 0)) := (hcontinuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpath₀ : path 0 = x := by simp [path]
  rw [hpath₀] at him
  have htend := tendsto_nhdsWithin_iff.mpr ⟨him,hevent⟩
  have heq : (f ∘ path) =ᶠ[𝓝[>] 0] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    apply hzero _ (hpath t ht)
    · simp [path,z,hx₀]
    · intro l hl
      have hbase : 0 ≤ x (slots l) := ha l ▸ hx.1 (slots l)
      have hne := slots.injective.ne hl
      simp only [path,z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,update_of_ne hne]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hbase) (mul_pos ht.1 (hb l))
  exact tendsto_nhds_unique ((hf x hx).tendsto.comp htend) (tendsto_const_nhds.congr' heq.symm)

private theorem continuousOn_normalCoefficient {n : ℕ} {K : Set (Coord (n+1))}
    {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ} (hA : ContinuousOn A K) (i : Fin (n+1)) :
    ContinuousOn (normalCoefficients A i) K :=
  continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp_continuousOn hA)

namespace CylinderSector

variable (s : CylinderSector (Coord 19))
variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

def numberedGraph (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) : Coord 19 [⋀^Fin 18]→L[ℝ] ℝ :=
  reindexSlots (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) (s.graph A x)

theorem smoothAt_numberedGraph (w : Extension H u v) {x : Coord 19} (hx : s.valid x) :
    ContDiffAt ℝ ∞ (s.numberedGraph w.form) x :=
  (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)).contDiff.contDiffAt.comp x (s.smoothAt_graph w hx)

private theorem normalCoefficient_regular (w : Extension H u v) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {k : Fin 3} {x : Coord 19} (hx : s.valid x)
    (hzero : x (slots k) = 0) (hpos : ∀ l ≠ k, 0 < s.ratios x l) :
    normalCoefficients (s.numberedGraph w.form) (slots k) x = 0 := by
  let L := eraseCoordinate (slots k)
  have hL : L x = x := eraseCoordinate_eq_self _ hzero
  have hx' : s.valid (L x) := by rwa [hL]
  have hface (y) : s.ratios (L y) k = 0 := by simp [hr,L,eraseCoordinate_apply]
  have Ht : (s.graph w.form (L x)).compContinuousLinearMap (fderiv ℝ L x) = 0 := by
    by_cases hk : k = 0
    · subst k
      exact s.graph_trace_total w L.differentiableAt hx' hface (by simpa only [hL] using hpos)
    · apply s.graph_trace_radial_proper w L.differentiableAt hx' hface
      simpa only [hL] using hpos 0 (Ne.symm hk)
  rw [hL,L.fderiv] at Ht
  unfold normalCoefficients numberedGraph
  rw [tangential_coefficient_zero _ _ Ht,mul_zero]

/-- Signed face coefficients in the exact format of
GraphCutoffFlux.bounded_sectorLog_flux. This covers all closed-box corners. -/
theorem normalCoefficient_zero (w : Extension H u v) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19}
    (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k))
    (hdom : ∀ x ∈ Icc a b, s.valid x) (k : Fin 3) {x : Coord 19} (hx : x ∈ Icc a b) (hz : x (slots k) = 0) :
    normalCoefficients (s.numberedGraph w.form) (slots k) x = 0 := by
  apply face_zero_of_positive slots ha hb k _ _ hx hz
  · exact continuousOn_normalCoefficient (fun y hy ↦
      (s.smoothAt_numberedGraph w (hdom y hy)).continuousAt.continuousWithinAt) _
  · intro y hy h0 hp
    exact s.normalCoefficient_regular w slots hr (hdom y hy) h0 (fun l hl ↦ hr y l ▸ hp l hl)

end CylinderSector

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
