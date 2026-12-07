import Submission.PolygonSymmetries

namespace Submission.PolygonAdjacency

open LeanEval.Geometry.PlatonicClassification
open Submission.PolygonModels
open Submission.PolygonFaces
open Submission.PolygonSymmetries

open scoped Topology

/-- The positive central angle between consecutive polygon vertices. -/
noncomputable def stepAngle (k : ℕ) : ℝ :=
  2 * Real.pi / (4 * (k + 1))

theorem stepAngle_pos (k : ℕ) :
    0 < stepAngle k := by
  apply div_pos
  · positivity
  · positivity

theorem stepAngle_mul_order (k : ℕ) :
    stepAngle k * (4 * (k + 1)) = 2 * Real.pi := by
  rw [stepAngle, div_mul_cancel₀]
  positivity

/-- Explicit sine/cosine coordinates for a naturally indexed vertex. -/
theorem cyclicVertex_natCast (k r : ℕ)
    (hr : r < 4 * (k + 1)) :
    cyclicVertex k
        (r : ZMod (4 * (k + 1))) =
      Real.cos (r * stepAngle k) • complexToEuclidean 1 +
        Real.sin (r * stepAngle k) • complexToEuclidean Complex.I := by
  apply complexToEuclidean.symm.injective
  simp only [cyclicVertex, rootVertex,
    LinearIsometryEquiv.symm_apply_apply, map_add, map_smul]
  rw [cyclicRoot_val, ZMod.val_natCast_of_lt hr]
  have harg :
      (2 * Real.pi * Complex.I * (r : ℕ) /
          (4 * (k + 1) : ℕ) : ℂ) =
        ((r * stepAngle k : ℝ) : ℂ) * Complex.I := by
    have hcast :
        ((4 * (k + 1) : ℕ) : ℂ) =
          (((4 * (k + 1) : ℕ) : ℝ) : ℂ) := by
      norm_num
    rw [div_eq_mul_inv, hcast, ← Complex.ofReal_inv]
    let denomInv : ℝ :=
      (((4 * (k + 1) : ℕ) : ℝ)⁻¹)
    change
      2 * Real.pi * Complex.I * (r : ℕ) *
          (denomInv : ℂ) =
        ((r * stepAngle k : ℝ) : ℂ) * Complex.I
    calc
      2 * Real.pi * Complex.I * (r : ℕ) *
            (denomInv : ℂ) =
          ((2 * Real.pi * r * denomInv : ℝ) : ℂ) *
            Complex.I := by
        push_cast
        ring
      _ = ((r * stepAngle k : ℝ) : ℂ) *
            Complex.I := by
        congr 1
        dsimp only [denomInv]
        simp only [stepAngle, div_eq_mul_inv]
        push_cast
        ring
  rw [harg, Complex.exp_ofReal_mul_I (r * stepAngle k)]
  apply Complex.ext <;> simp

theorem linearMap_cyclicVertex_natCast (k r : ℕ)
    (hr : r < 4 * (k + 1)) (L : E 2 →ₗ[ℝ] ℝ) :
    L (cyclicVertex k
        (r : ZMod (4 * (k + 1)))) =
      Real.cos (r * stepAngle k) *
          L (complexToEuclidean 1) +
        Real.sin (r * stepAngle k) *
          L (complexToEuclidean Complex.I) := by
  rw [cyclicVertex_natCast k r hr, map_add, map_smul,
    map_smul]
  rfl

@[simp]
theorem linearMap_cyclicVertex_zero (k : ℕ)
    (L : E 2 →ₗ[ℝ] ℝ) :
    L (cyclicVertex k 0) = L (complexToEuclidean 1) := by
  have h :=
    linearMap_cyclicVertex_natCast k 0 (by omega) L
  simpa using h

theorem linearMap_cyclicVertex_one (k : ℕ)
    (L : E 2 →ₗ[ℝ] ℝ) :
    L (cyclicVertex k 1) =
      Real.cos (stepAngle k) * L (complexToEuclidean 1) +
        Real.sin (stepAngle k) *
          L (complexToEuclidean Complex.I) := by
  have h :=
    linearMap_cyclicVertex_natCast k 1 (by omega) L
  simpa using h

theorem linearMap_cyclicVertex_last (k : ℕ)
    (L : E 2 →ₗ[ℝ] ℝ) :
    L (cyclicVertex k
        ((4 * (k + 1) - 1 : ℕ) :
          ZMod (4 * (k + 1)))) =
      Real.cos (stepAngle k) * L (complexToEuclidean 1) -
        Real.sin (stepAngle k) *
          L (complexToEuclidean Complex.I) := by
  have h :=
    linearMap_cyclicVertex_natCast k
      (4 * (k + 1) - 1) (by omega) L
  have hangle :
      ((4 * (k + 1) - 1 : ℕ) : ℝ) * stepAngle k =
        2 * Real.pi - stepAngle k := by
    have horder := stepAngle_mul_order k
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    calc
      (↑(4 * (k + 1)) - 1) * stepAngle k =
          stepAngle k * (4 * (k + 1)) -
            stepAngle k := by push_cast; ring
      _ = 2 * Real.pi - stepAngle k := by rw [horder]
  rw [hangle, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub] at h
  linarith

theorem stepAngle_lt_pi (k : ℕ) :
    stepAngle k < Real.pi := by
  have horder := stepAngle_mul_order k
  have hpos := stepAngle_pos k
  have hm : (4 : ℝ) ≤ (4 * (k + 1) : ℕ) := by
    exact_mod_cast (show 4 ≤ 4 * (k + 1) by omega)
  nlinarith [Real.pi_pos]

theorem sin_stepAngle_pos (k : ℕ) :
    0 < Real.sin (stepAngle k) :=
  Real.sin_pos_of_pos_of_lt_pi
    (stepAngle_pos k) (stepAngle_lt_pi k)

theorem cos_stepAngle_lt_one (k : ℕ) :
    Real.cos (stepAngle k) < 1 := by
  have h :=
    Real.cos_lt_cos_of_nonneg_of_le_pi
      (show (0 : ℝ) ≤ 0 by positivity)
      (stepAngle_lt_pi k).le (stepAngle_pos k)
  simpa using h

private theorem trig_support_gap_pos (k q : ℕ)
    (hq : 2 ≤ q) (hqlt : 2 * q < 4 * (k + 1)) :
    0 <
      (1 - Real.cos (q * stepAngle k)) *
          Real.sin (stepAngle k) -
        Real.sin (q * stepAngle k) *
          (1 - Real.cos (stepAngle k)) := by
  let θ := stepAngle k
  have hθ : 0 < θ := stepAngle_pos k
  have hqθ : 0 < q * θ := by positivity
  have hqθlt : q * θ < Real.pi := by
    have horder := stepAngle_mul_order k
    have hcast :
        ((2 * q : ℕ) : ℝ) <
          ((4 * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hqlt
    have hscaled :
        2 * (q * θ) < 2 * Real.pi := by
      calc
        2 * (q * θ) = ((2 * q : ℕ) : ℝ) * θ := by
          push_cast
          ring
        _ < ((4 * (k + 1) : ℕ) : ℝ) * θ :=
          mul_lt_mul_of_pos_right hcast hθ
        _ = stepAngle k * (4 * (k + 1)) := by
          dsimp only [θ]
          push_cast
          ring
        _ = 2 * Real.pi := horder
    linarith
  have hsinQ :
      0 < Real.sin (q * θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsinStep :
      0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by have := stepAngle_lt_pi k; dsimp only [θ] at *; linarith)
  have hsinDiff :
      0 < Real.sin (((q : ℝ) - 1) * θ / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hqReal : (1 : ℝ) < q := by exact_mod_cast hq
      positivity
    · nlinarith
  have hid :
      (1 - Real.cos (q * θ)) * Real.sin θ -
          Real.sin (q * θ) * (1 - Real.cos θ) =
        4 * Real.sin (q * θ / 2) * Real.sin (θ / 2) *
          Real.sin (((q : ℝ) - 1) * θ / 2) := by
    have hcosQ :
        1 - Real.cos (q * θ) =
          2 * Real.sin (q * θ / 2) ^ 2 := by
      calc
        1 - Real.cos (q * θ) =
            1 - Real.cos (2 * (q * θ / 2)) := by
          congr 2
          ring
        _ = 2 * Real.sin (q * θ / 2) ^ 2 := by
          rw [Real.cos_two_mul']
          nlinarith
            [Real.sin_sq_add_cos_sq (q * θ / 2)]
    have hsinQFull :
        Real.sin (q * θ) =
          2 * Real.sin (q * θ / 2) *
            Real.cos (q * θ / 2) := by
      calc
        Real.sin (q * θ) =
            Real.sin (2 * (q * θ / 2)) := by
          congr 1
          ring
        _ = _ := Real.sin_two_mul (q * θ / 2)
    have hcosStep :
        1 - Real.cos θ =
          2 * Real.sin (θ / 2) ^ 2 := by
      calc
        1 - Real.cos θ =
            1 - Real.cos (2 * (θ / 2)) := by
          congr 2
          ring
        _ = 2 * Real.sin (θ / 2) ^ 2 := by
          rw [Real.cos_two_mul']
          nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsinStepFull :
        Real.sin θ =
          2 * Real.sin (θ / 2) *
            Real.cos (θ / 2) := by
      calc
        Real.sin θ = Real.sin (2 * (θ / 2)) := by
          congr 1
          ring
        _ = _ := Real.sin_two_mul (θ / 2)
    have hsinDiffFull :
        Real.sin (((q : ℝ) - 1) * θ / 2) =
          Real.sin (q * θ / 2) * Real.cos (θ / 2) -
            Real.cos (q * θ / 2) *
              Real.sin (θ / 2) := by
      rw [show ((q : ℝ) - 1) * θ / 2 =
          q * θ / 2 - θ / 2 by ring,
        Real.sin_sub]
    rw [hcosQ, hsinQFull, hcosStep, hsinStepFull,
      hsinDiffFull]
    ring
  dsimp only [θ] at hid ⊢
  rw [hid]
  positivity

private theorem linearMap_eq_zero_of_complex_basis
    (L : E 2 →ₗ[ℝ] ℝ)
    (hone : L (complexToEuclidean 1) = 0)
    (hI : L (complexToEuclidean Complex.I) = 0) :
    L = 0 := by
  ext x
  let z : ℂ := complexToEuclidean.symm x
  have hz :
      z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have hx :
      x =
        z.re • complexToEuclidean 1 +
          z.im • complexToEuclidean Complex.I := by
    calc
      x = complexToEuclidean z :=
        (complexToEuclidean.apply_symm_apply x).symm
      _ = complexToEuclidean
          (z.re • (1 : ℂ) + z.im • Complex.I) := by rw [← hz]
      _ = z.re • complexToEuclidean 1 +
          z.im • complexToEuclidean Complex.I := by
        rw [map_add, map_smul, map_smul]
  rw [hx, map_add, map_smul, map_smul, hone, hI]
  simp

/-- A nonzero functional supported at vertices `0` and `q` cannot
dominate both neighboring vertices unless `q = 1`, provided `q` is on
the shorter half of the cyclic index range. -/
theorem supported_index_eq_one (k q : ℕ)
    (hqpos : 0 < q)
    (hqhalf : 2 * q ≤ 4 * (k + 1))
    (L : E 2 →ₗ[ℝ] ℝ) (hL : L ≠ 0)
    (heq :
      L (cyclicVertex k
          (q : ZMod (4 * (k + 1)))) =
        L (cyclicVertex k 0))
    (hplus :
      L (cyclicVertex k 1) ≤
        L (cyclicVertex k 0))
    (hlast :
      L (cyclicVertex k
          ((4 * (k + 1) - 1 : ℕ) :
            ZMod (4 * (k + 1)))) ≤
        L (cyclicVertex k 0)) :
    q = 1 := by
  have hqOrder : q < 4 * (k + 1) := by omega
  let a := L (complexToEuclidean 1)
  let b := L (complexToEuclidean Complex.I)
  have heq' :
      Real.cos (q * stepAngle k) * a +
          Real.sin (q * stepAngle k) * b = a := by
    rw [linearMap_cyclicVertex_natCast k q hqOrder L,
      linearMap_cyclicVertex_zero] at heq
    exact heq
  have hplus' :
      Real.cos (stepAngle k) * a +
          Real.sin (stepAngle k) * b ≤ a := by
    rw [linearMap_cyclicVertex_one,
      linearMap_cyclicVertex_zero] at hplus
    exact hplus
  have hlast' :
      Real.cos (stepAngle k) * a -
          Real.sin (stepAngle k) * b ≤ a := by
    rw [linearMap_cyclicVertex_last,
      linearMap_cyclicVertex_zero] at hlast
    exact hlast
  have ha : 0 < a := by
    by_contra hapos
    have haNonpos : a ≤ 0 := le_of_not_gt hapos
    have hs := sin_stepAngle_pos k
    have hc := cos_stepAngle_lt_one k
    have hfactor : 0 < 1 - Real.cos (stepAngle k) := by
      linarith
    have hprod :
        0 ≤ a * (1 - Real.cos (stepAngle k)) := by
      nlinarith [hplus', hlast']
    have haZero : a = 0 := by
      rcases haNonpos.eq_or_lt with ha0 | halt
      · exact ha0
      · exact
          ((not_lt_of_ge hprod)
            (mul_neg_of_neg_of_pos halt hfactor)).elim
    have hbZero : b = 0 := by
      nlinarith
    exact hL
      (linearMap_eq_zero_of_complex_basis L
        (by simpa [a] using haZero)
        (by simpa [b] using hbZero))
  by_contra hqne
  have hq : 2 ≤ q := by omega
  rcases hqhalf.eq_or_lt with hmid | hstrict
  · have hangle :
        q * stepAngle k = Real.pi := by
      have horder := stepAngle_mul_order k
      have hmidReal :
          ((2 * q : ℕ) : ℝ) =
            ((4 * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hmid
      have hscaled :
          2 * (q * stepAngle k) = 2 * Real.pi := by
        calc
          2 * (q * stepAngle k) =
              ((2 * q : ℕ) : ℝ) * stepAngle k := by
            push_cast
            ring
          _ = ((4 * (k + 1) : ℕ) : ℝ) *
              stepAngle k := by rw [hmidReal]
          _ = stepAngle k * (4 * (k + 1)) := by
            push_cast
            ring
          _ = 2 * Real.pi := horder
      linarith
    rw [hangle, Real.cos_pi, Real.sin_pi] at heq'
    nlinarith
  · have hgap := trig_support_gap_pos k q hq hstrict
    have hqAnglePos :
        0 < q * stepAngle k :=
      mul_pos (by exact_mod_cast hqpos) (stepAngle_pos k)
    have hqAngleLt :
        q * stepAngle k < Real.pi := by
      have horder := stepAngle_mul_order k
      have hstrictReal :
          ((2 * q : ℕ) : ℝ) <
            ((4 * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hstrict
      have hscaled :
          2 * (q * stepAngle k) < 2 * Real.pi := by
        calc
          2 * (q * stepAngle k) =
              ((2 * q : ℕ) : ℝ) * stepAngle k := by
            push_cast
            ring
          _ < ((4 * (k + 1) : ℕ) : ℝ) *
              stepAngle k :=
            mul_lt_mul_of_pos_right hstrictReal
              (stepAngle_pos k)
          _ = stepAngle k * (4 * (k + 1)) := by
            push_cast
            ring
          _ = 2 * Real.pi := horder
      linarith
    have hsinQ :
        0 < Real.sin (q * stepAngle k) :=
      Real.sin_pos_of_pos_of_lt_pi hqAnglePos hqAngleLt
    have hgapMul :
        0 <
          a *
            ((1 - Real.cos (q * stepAngle k)) *
                Real.sin (stepAngle k) -
              Real.sin (q * stepAngle k) *
                (1 - Real.cos (stepAngle k))) :=
      mul_pos ha hgap
    have hbound :
        b * Real.sin (stepAngle k) ≤
          a * (1 - Real.cos (stepAngle k)) := by
      nlinarith [hplus']
    have heqFactor :
        a * (1 - Real.cos (q * stepAngle k)) =
          Real.sin (q * stepAngle k) * b := by
      nlinarith [heq']
    have hrewrite :
        a *
            ((1 - Real.cos (q * stepAngle k)) *
                Real.sin (stepAngle k) -
              Real.sin (q * stepAngle k) *
                (1 - Real.cos (stepAngle k))) =
          Real.sin (q * stepAngle k) *
            (b * Real.sin (stepAngle k) -
              a * (1 - Real.cos (stepAngle k))) := by
      rw [mul_sub]
      calc
        a * ((1 - Real.cos (q * stepAngle k)) *
              Real.sin (stepAngle k)) -
            a * (Real.sin (q * stepAngle k) *
              (1 - Real.cos (stepAngle k))) =
          (a * (1 - Real.cos (q * stepAngle k))) *
              Real.sin (stepAngle k) -
            Real.sin (q * stepAngle k) *
              (a * (1 - Real.cos (stepAngle k))) := by ring
        _ = _ := by rw [heqFactor]; ring
    rw [hrewrite] at hgapMul
    have hdiffNonpos :
        b * Real.sin (stepAngle k) -
            a * (1 - Real.cos (stepAngle k)) ≤ 0 :=
      sub_nonpos.mpr hbound
    exact
      (not_lt_of_ge
        (mul_nonpos_of_nonneg_of_nonpos
          hsinQ.le hdiffNonpos) hgapMul)

private theorem oriented_flagEdge_difference_eq_one {k : ℕ}
    (F : (polygon k).Flag)
    (i j : ZMod (4 * (k + 1)))
    (hi : cyclicVertex k i ∈ F.face 1)
    (hj : cyclicVertex k j ∈ F.face 1)
    (hij : i ≠ j)
    (hhalf :
      2 * (j - i).val ≤ 4 * (k + 1)) :
    j = i + 1 := by
  rcases (F.isFace (1 : Fin 2)).1
      (F.isFace (1 : Fin 2)).2 with
    ⟨l, hface⟩
  have hl : l ≠ 0 := by
    intro hlzero
    have hfaceTop :
        F.face 1 = (polygon k).toSet := by
      simpa [hlzero] using hface
    have hdim := F.dim_eq (1 : Fin 2)
    have hfull := polygon_isFullDim k
    rw [ConvexPolytope.IsFullDim,
      ConvexPolytope.dim] at hfull
    rw [hfaceTop, ConvexPolytope.faceDim, hfull] at hdim
    omega
  let L : E 2 →ₗ[ℝ] ℝ :=
    l.toLinearMap.comp (cyclicRotation k i).toLinearMap
  have hL : L ≠ 0 := by
    intro hLzero
    apply hl
    ext x
    rcases (cyclicRotation k i).surjective x with ⟨y, rfl⟩
    have hy := LinearMap.congr_fun hLzero y
    simpa [L] using hy
  have hiData := hi
  have hjData := hj
  rw [hface] at hiData hjData
  have vertex_mem_toSet
      (r : ZMod (4 * (k + 1))) :
      cyclicVertex k r ∈ (polygon k).toSet := by
    rw [polygon_toSet]
    exact subset_convexHull ℝ
      (polygonVertices k : Set (E 2))
      (cyclicVertex_mem_polygonVertices k r)
  let q := (j - i).val
  have hqpos : 0 < q := by
    rw [Nat.pos_iff_ne_zero]
    intro hqzero
    have hdiff : j - i = 0 :=
      (ZMod.val_eq_zero (j - i)).mp hqzero
    apply hij
    exact (sub_eq_zero.mp hdiff).symm
  have hqcast :
      (q : ZMod (4 * (k + 1))) = j - i :=
    ZMod.natCast_zmod_val (j - i)
  have heq :
      L (cyclicVertex k
          (q : ZMod (4 * (k + 1)))) =
        L (cyclicVertex k 0) := by
    change
      l (cyclicRotation k i
          (cyclicVertex k
            (q : ZMod (4 * (k + 1))))) =
        l (cyclicRotation k i (cyclicVertex k 0))
    rw [cyclicRotation_cyclicVertex,
      cyclicRotation_cyclicVertex, hqcast]
    have hleft :
        i + (j - i) = j := by abel
    rw [hleft, add_zero]
    exact le_antisymm
      (hiData.2 _ (vertex_mem_toSet j))
      (hjData.2 _ (vertex_mem_toSet i))
  have hplus :
      L (cyclicVertex k 1) ≤
        L (cyclicVertex k 0) := by
    change
      l (cyclicRotation k i (cyclicVertex k 1)) ≤
        l (cyclicRotation k i (cyclicVertex k 0))
    rw [cyclicRotation_cyclicVertex,
      cyclicRotation_cyclicVertex, add_zero]
    exact hiData.2 _ (vertex_mem_toSet (i + 1))
  have hlast :
      L (cyclicVertex k
          ((4 * (k + 1) - 1 : ℕ) :
            ZMod (4 * (k + 1)))) ≤
        L (cyclicVertex k 0) := by
    change
      l (cyclicRotation k i
          (cyclicVertex k
            ((4 * (k + 1) - 1 : ℕ) :
              ZMod (4 * (k + 1))))) ≤
        l (cyclicRotation k i (cyclicVertex k 0))
    rw [cyclicRotation_cyclicVertex,
      cyclicRotation_cyclicVertex, add_zero]
    exact hiData.2 _
      (vertex_mem_toSet
        (i + ((4 * (k + 1) - 1 : ℕ) :
          ZMod (4 * (k + 1)))))
  have hq : q = 1 :=
    supported_index_eq_one k q hqpos hhalf
      L hL heq hplus hlast
  rw [hq] at hqcast
  have : j - i = 1 := hqcast.symm
  calc
    j = 1 + i := (sub_eq_iff_eq_add).mp this
    _ = i + 1 := add_comm _ _

/-- The two vertices of a rank-one polygon flag face have consecutive
cyclic indices. -/
theorem flagEdge_indices_adjacent {k : ℕ}
    (F : (polygon k).Flag)
    (i j : ZMod (4 * (k + 1)))
    (hi : cyclicVertex k i ∈ F.face 1)
    (hj : cyclicVertex k j ∈ F.face 1)
    (hij : i ≠ j) :
    j = i + 1 ∨ i = j + 1 := by
  by_cases hhalf :
      2 * (j - i).val ≤ 4 * (k + 1)
  · exact Or.inl
      (oriented_flagEdge_difference_eq_one
        F i j hi hj hij hhalf)
  · apply Or.inr
    apply oriented_flagEdge_difference_eq_one
      F j i hj hi hij.symm
    have hdiffNe : j - i ≠ 0 := by
      simpa [sub_eq_zero] using hij.symm
    have hnegVal :
        (i - j).val =
          4 * (k + 1) - (j - i).val := by
      rw [show i - j = -(j - i) by abel,
        ZMod.neg_val, if_neg hdiffNe]
    rw [hnegVal]
    have hval := (j - i).val_lt
    omega

end Submission.PolygonAdjacency
