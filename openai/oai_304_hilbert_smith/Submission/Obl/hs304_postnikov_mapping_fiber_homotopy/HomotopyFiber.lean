import Mathlib
import Submission.Lib.HS304HomotopyMaps

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# A path model for homotopy fibers

The homotopy fiber of `f` over `y` consists of a point `x` together with a
path from `f x` to `y`. We use the compact-open topology on its path coordinate.
This file supplies constructions on the actual cubical homotopy groups.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

open scoped Topology unitInterval

universe u

namespace HomotopyFiber

noncomputable section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The path model for the homotopy fiber over `y`. -/
abbrev Fiber (f : C(X, Y)) (y : Y) :=
  {z : X × C(unitInterval, Y) // z.2 0 = f z.1 ∧ z.2 1 = y}

/-- The projection of the homotopy fiber to the original domain. -/
def projection (f : C(X, Y)) (y : Y) : C(Fiber f y, X) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

/-- The fiber is based using a constant path at the image of the basepoint. -/
def basepoint (f : C(X, Y)) (x : X) : Fiber f (f x) :=
  ⟨(x, ContinuousMap.const _ (f x)), rfl, rfl⟩

@[simp] theorem projection_basepoint (f : C(X, Y)) (x : X) :
    projection f (f x) (basepoint f x) = x := rfl

/-- The path recorded by a point of the fiber. -/
def path (f : C(X, Y)) (y : Y) (z : Fiber f y) : Path (f z.val.1) y :=
  ⟨z.val.2, z.property.1, z.property.2⟩

/-- A loop in the target gives a point of the fiber over a fixed domain point. -/
def inclusion (f : C(X, Y)) (x : X) : C(Path (f x) (f x), Fiber f (f x)) :=
  ⟨fun p => ⟨(x, p.toContinuousMap), p.source, p.target⟩, by fun_prop⟩

@[simp] theorem inclusion_refl (f : C(X, Y)) (x : X) :
    inclusion f x (Path.refl (f x)) = basepoint f x := rfl

/-- Insert an initial constant segment in the path coordinate, continuously. -/
def padding (f : C(X, Y)) (y : Y) : C(unitInterval × Fiber f y, Fiber f y) where
  toFun z := ⟨(z.2.val.1,
    ⟨fun t => (path f y z.2).extend ((1 + (z.1 : ℝ)) * (t : ℝ) - z.1), by fun_prop⟩), by
      change (path f y z.2).extend ((1 + (z.1 : ℝ)) * (0 : ℝ) - z.1) = f z.2.val.1
      simpa only [mul_zero, zero_sub] using
        (path f y z.2).extend_of_le_zero (neg_nonpos.mpr z.1.property.1), by
      change (path f y z.2).extend ((1 + (z.1 : ℝ)) * (1 : ℝ) - z.1) = y
      convert (path f y z.2).extend_one using 1
      congr 1
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (unitInterval × Fiber f y) × unitInterval =>
        (path f y z.1.2).extend ((1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - z.1.1))
      have hext : Continuous (fun z : Fiber f y × ℝ => (path f y z.1).extend z.2) :=
        Path.continuous_uncurry_extend_of_continuous_family (path f y) (by
          change Continuous (fun z : Fiber f y × unitInterval => z.1.val.2 z.2)
          fun_prop)
      exact hext.comp (show Continuous (fun z : (unitInterval × Fiber f y) × unitInterval =>
        (z.1.2, (1 + (z.1.1 : ℝ)) * (z.2 : ℝ) - z.1.1)) by fun_prop)

@[simp] theorem padding_zero (f : C(X, Y)) (y : Y) (z : Fiber f y) :
    padding f y (0, z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply ContinuousMap.ext
    intro t
    change (path f y z).extend ((1 + (0 : ℝ)) * (t : ℝ) - 0) = z.val.2 t
    simp only [add_zero, one_mul, sub_zero]
    exact Path.extend_apply _ t.property

@[simp] theorem padding_basepoint (f : C(X, Y)) (x : X) (s : unitInterval) :
    padding f (f x) (s, basepoint f x) = basepoint f x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply ContinuousMap.ext
    intro t
    rfl

/-- At time one, padding is concatenation with a constant path. -/
theorem padding_one_path (f : C(X, Y)) (y : Y) (z : Fiber f y) :
    (padding f y (1, z)).val.2 =
      ((Path.refl (f z.val.1)).trans (path f y z)).toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  change (path f y z).extend ((1 + (1 : ℝ)) * (t : ℝ) - 1) =
    ((Path.refl (f z.val.1)).trans (path f y z)) t
  simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, Path.refl_extend,
    ContinuousMap.const_apply]
  split_ifs with ht
  · exact (path f y z).extend_of_le_zero (by linarith)
  · congr 1
    ring

/-- The path coordinate contracts the composite of projection and `f`. -/
def projectionNullhomotopy (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x)) :
    ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n x f (GenLoop.inducedMap n (basepoint f x)
        (projection f (f x)) q)).val
      (ContinuousMap.const _ (f x)) (Cube.boundary (Fin n)) where
  toFun z := (q z.2).val.2 z.1
  continuous_toFun := by fun_prop
  map_zero_left z := (q z).property.1
  map_one_left z := (q z).property.2
  prop' t z hz := by
    change (q z).val.2 t = f ((q z).val.1)
    have hq : q z = basepoint f x := q.property z hz
    exact (congrArg (fun w : Fiber f (f x) => w.val.2 t) hq).trans
      (congrArg (fun w : Fiber f (f x) => f w.val.1) hq).symm

/-- A relative nullhomotopy of `f ∘ p` is the path coordinate of a lift of `p`. -/
def liftNullhomotopy (f : C(X, Y)) (x : X) (n : ℕ) (p : GenLoop (Fin n) X x)
    (H : ContinuousMap.HomotopyRel (GenLoop.inducedMap n x f p).val
      (ContinuousMap.const _ (f x)) (Cube.boundary (Fin n))) :
    GenLoop (Fin n) (Fiber f (f x)) (basepoint f x) :=
  ⟨⟨fun z => ⟨(p z, ⟨fun t => H (t, z), by fun_prop⟩),
      H.apply_zero z, H.apply_one z⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact p.val.continuous
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (Fin n → unitInterval) × unitInterval => H (z.2, z.1))
      fun_prop⟩, by
    intro z hz
    apply Subtype.ext
    apply Prod.ext
    · exact p.property z hz
    · apply ContinuousMap.ext
      intro t
      exact (H.prop t z hz).trans (congrArg f (p.property z hz))⟩

@[simp] theorem projection_liftNullhomotopy (f : C(X, Y)) (x : X) (n : ℕ)
    (p : GenLoop (Fin n) X x)
    (H : ContinuousMap.HomotopyRel (GenLoop.inducedMap n x f p).val
      (ContinuousMap.const _ (f x)) (Cube.boundary (Fin n))) :
    GenLoop.inducedMap n (basepoint f x) (projection f (f x))
      (liftNullhomotopy f x n p H) = p := by
  ext z
  rfl

/-- Exactness at `πₙ(X)` of the homotopy-fiber sequence, including degree zero. -/
theorem image_projection_iff (f : C(X, Y)) (x : X) (n : ℕ)
    (a : HomotopyGroup.Pi n X x) :
    (∃ b : HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x),
      HomotopyGroup.inducedMap n (basepoint f x) (projection f (f x)) b = a) ↔
      HomotopyGroup.inducedMap n x f a = default := by
  constructor
  · rintro ⟨b, rfl⟩
    induction b using Quotient.inductionOn with
    | h q =>
      exact Quotient.sound ⟨projectionNullhomotopy f x n q⟩
  · induction a using Quotient.inductionOn with
    | h p =>
      intro h
      obtain ⟨H⟩ := Quotient.exact h
      exact ⟨⟦liftNullhomotopy f x n p H⟧,
        congrArg Quotient.mk'' (projection_liftNullhomotopy f x n p H)⟩

/-- Insert a constant initial segment in every path of a fiber-valued cube. -/
def paddedLoop (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x)) :
    GenLoop (Fin n) (Fiber f (f x)) (basepoint f x) :=
  ⟨⟨fun z => padding f (f x) (1, q z), by fun_prop⟩, by
    intro z hz
    exact (congrArg (fun w => padding f (f x) (1, w)) (q.property z hz)).trans
      (padding_basepoint f x 1)⟩

/-- Padding leaves the relative homotopy class unchanged. -/
def paddingHomotopy (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x)) :
    ContinuousMap.HomotopyRel q.val (paddedLoop f x n q).val (Cube.boundary (Fin n)) where
  toFun z := padding f (f x) (z.1, q z.2)
  continuous_toFun := by fun_prop
  map_zero_left z := padding_zero f (f x) (q z)
  map_one_left _ := rfl
  prop' t z hz := by
    exact ((congrArg (fun w => padding f (f x) (t, w)) (q.property z hz)).trans
      (padding_basepoint f x t)).trans (q.property z hz).symm

/-- The reverse of the part of a projected nullhomotopy already traversed. -/
def transportPrefix (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n)))
    (z : unitInterval × (Fin n → unitInterval)) :
    Path (f (H z)) (f (q z.2).val.1) where
  toFun t := f (H (z.1 * unitInterval.symm t, z.2))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    rw [unitInterval.symm_one, mul_zero]
    exact congrArg f (H.apply_zero z.2)

/-- Correct the path coordinate as the projected point moves along a nullhomotopy. -/
def transportPath (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n)))
    (z : unitInterval × (Fin n → unitInterval)) : Path (f (H z)) (f x) :=
  (transportPrefix f x n q H z).trans (path f (f x) (q z.2))

/-- The transported paths depend continuously on all parameters. -/
theorem continuous_transportPath (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n))) :
    Continuous (fun z : (unitInterval × (Fin n → unitInterval)) × unitInterval =>
      transportPath f x n q H z.1 z.2) := by
  exact Path.trans_continuous_family (transportPrefix f x n q H)
    (by
      change Continuous (fun z : (unitInterval × (Fin n → unitInterval)) × unitInterval =>
        f (H (z.1.1 * unitInterval.symm z.2, z.1.2)))
      fun_prop)
    (fun z => path f (f x) (q z.2))
    (by
      change Continuous (fun z : (unitInterval × (Fin n → unitInterval)) × unitInterval =>
        (q z.1.2).val.2 z.2)
      fun_prop)

/-- The resulting family in the homotopy fiber. -/
def transport (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n))) :
    C(unitInterval × (Fin n → unitInterval), Fiber f (f x)) where
  toFun z := ⟨(H z, (transportPath f x n q H z).toContinuousMap),
    (transportPath f x n q H z).source, (transportPath f x n q H z).target⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact H.continuous
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_transportPath f x n q H)

/-- Transport starts at the padded original cube. -/
theorem transport_zero (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n))) (z : Fin n → unitInterval) :
    transport f x n q H (0, z) = paddedLoop f x n q z := by
  apply Subtype.ext
  apply Prod.ext
  · exact H.apply_zero z
  · change (transportPath f x n q H (0, z)).toContinuousMap =
      (padding f (f x) (1, q z)).val.2
    rw [padding_one_path]
    apply ContinuousMap.ext
    intro t
    change (transportPrefix f x n q H (0, z)).trans (path f (f x) (q z)) t =
      ((Path.refl (f (q z).val.1)).trans (path f (f x) (q z))) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change f (H (0 * unitInterval.symm _, z)) = f (q z).val.1
      rw [zero_mul]
      exact congrArg f (H.apply_zero z)
    · rfl

/-- Transport fixes the boundary of the cube. -/
theorem transport_boundary (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n)))
    (s : unitInterval) (z : Fin n → unitInterval) (hz : z ∈ Cube.boundary (Fin n)) :
    transport f x n q H (s, z) = basepoint f x := by
  have hq : q z = basepoint f x := q.property z hz
  have hH (t : unitInterval) : H (t, z) = x :=
    (H.prop t z hz).trans (congrArg (fun w : Fiber f (f x) => w.val.1) hq)
  apply Subtype.ext
  apply Prod.ext
  · exact hH s
  · apply ContinuousMap.ext
    intro t
    change (transportPrefix f x n q H (s, z)).trans (path f (f x) (q z)) t = f x
    rw [Path.trans_apply]
    split_ifs
    · exact congrArg f (hH _)
    · exact congrArg (fun w : Fiber f (f x) => w.val.2 _) hq

/-- At the terminal time the transported paths are based loops in the target. -/
def terminalLoop (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n))) :
    GenLoop (Fin n) (Path (f x) (f x)) (Path.refl (f x)) :=
  ⟨⟨fun z => ⟨(transport f x n q H (1, z)).val.2,
      (transport f x n q H (1, z)).property.1.trans (congrArg f (H.apply_one z)),
      (transport f x n q H (1, z)).property.2⟩, by
    apply continuous_induced_rng.mpr
    change Continuous (fun z : Fin n → unitInterval => (transport f x n q H (1, z)).val.2)
    exact (continuous_snd.comp continuous_subtype_val).comp
      ((transport f x n q H).continuous.comp (continuous_const.prodMk continuous_id))⟩, by
    intro z hz
    apply Path.ext
    funext t
    exact congrArg (fun w : Fiber f (f x) => w.val.2 t)
      (transport_boundary f x n q H 1 z hz)⟩

/-- Transport ends at the inclusion of the terminal target-loop cube. -/
theorem transport_one (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n))) (z : Fin n → unitInterval) :
    transport f x n q H (1, z) = inclusion f x (terminalLoop f x n q H z) := by
  apply Subtype.ext
  apply Prod.ext
  · exact H.apply_one z
  · rfl

/-- A nullhomotopy of the projection deforms a fiber cube into the target loop space. -/
def transportHomotopy (f : C(X, Y)) (x : X) (n : ℕ)
    (q : GenLoop (Fin n) (Fiber f (f x)) (basepoint f x))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (basepoint f x) (projection f (f x)) q).val
      (ContinuousMap.const _ x) (Cube.boundary (Fin n))) :
    ContinuousMap.HomotopyRel (paddedLoop f x n q).val
      (GenLoop.inducedMap n (Path.refl (f x)) (inclusion f x)
        (terminalLoop f x n q H)).val (Cube.boundary (Fin n)) where
  toContinuousMap := transport f x n q H
  map_zero_left z := transport_zero f x n q H z
  map_one_left z := transport_one f x n q H z
  prop' t z hz := (transport_boundary f x n q H t z hz).trans
    ((paddedLoop f x n q).property z hz).symm

/-- Exactness at the homotopy group of the fiber, including degree zero. -/
theorem image_inclusion_iff (f : C(X, Y)) (x : X) (n : ℕ)
    (b : HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x)) :
    (∃ c : HomotopyGroup.Pi n (Path (f x) (f x)) (Path.refl (f x)),
      HomotopyGroup.inducedMap n (Path.refl (f x)) (inclusion f x) c = b) ↔
      HomotopyGroup.inducedMap n (basepoint f x) (projection f (f x)) b = default := by
  constructor
  · rintro ⟨c, rfl⟩
    induction c using Quotient.inductionOn with
    | h r =>
      have hr : GenLoop.inducedMap n (basepoint f x) (projection f (f x))
          (GenLoop.inducedMap n (Path.refl (f x)) (inclusion f x) r) = GenLoop.const := by
        ext z
        rfl
      exact congrArg Quotient.mk'' hr
  · induction b using Quotient.inductionOn with
    | h q =>
      intro h
      obtain ⟨H⟩ := Quotient.exact h
      refine ⟨⟦terminalLoop f x n q H⟧, Quotient.sound ?_⟩
      exact ⟨((paddingHomotopy f x n q).trans (transportHomotopy f x n q H)).symm⟩

/-- The positive-degree homotopy-fiber sequence is exact at the domain group. -/
theorem range_projection (f : C(X, Y)) (x : X) (n : ℕ) :
    (Submission.Lib.HS304HomotopyMaps.inducedMapHom n (basepoint f x)
      (projection f (f x))).range =
    (Submission.Lib.HS304HomotopyMaps.inducedMapHom n x f).ker := by
  ext a
  exact image_projection_iff f x (n + 1) a

/-- The positive-degree homotopy-fiber sequence is exact at the fiber group. -/
theorem range_inclusion (f : C(X, Y)) (x : X) (n : ℕ) :
    (Submission.Lib.HS304HomotopyMaps.inducedMapHom n (Path.refl (f x))
      (inclusion f x)).range =
    (Submission.Lib.HS304HomotopyMaps.inducedMapHom n (basepoint f x)
      (projection f (f x))).ker := by
  ext b
  exact image_inclusion_iff f x (n + 1) b

/-- The map on based path spaces induced by a continuous map. -/
def loopMap (f : C(X, Y)) (x : X) : C(Path x x, Path (f x) (f x)) :=
  ⟨fun p => p.map f.continuous, by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : Path x x × unitInterval => f (z.1 z.2))
    fun_prop⟩

@[simp] theorem loopMap_refl (f : C(X, Y)) (x : X) :
    loopMap f x (Path.refl x) = Path.refl (f x) := rfl

/-- Interpolate a suffix of a path; this time is `s + (1-s)t`. -/
def suffixTime (s t : unitInterval) : unitInterval :=
  unitInterval.symm (unitInterval.symm s * unitInterval.symm t)

@[simp] theorem suffixTime_zero_left (t : unitInterval) : suffixTime 0 t = t := by
  simp [suffixTime]

@[simp] theorem suffixTime_one_left (t : unitInterval) : suffixTime 1 t = 1 := by
  simp [suffixTime]

@[simp] theorem suffixTime_zero_right (s : unitInterval) : suffixTime s 0 = s := by
  simp [suffixTime]

@[simp] theorem suffixTime_one_right (s : unitInterval) : suffixTime s 1 = 1 := by
  simp [suffixTime]

/-- A loop in the domain gives a nullhomotopy after inclusion in the fiber. -/
def inclusionLoopMapNullhomotopy (f : C(X, Y)) (x : X) (n : ℕ)
    (p : GenLoop (Fin n) (Path x x) (Path.refl x)) :
    ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (Path.refl (f x)) (inclusion f x)
        (GenLoop.inducedMap n (Path.refl x) (loopMap f x) p)).val
      (ContinuousMap.const _ (basepoint f x)) (Cube.boundary (Fin n)) where
  toFun z := ⟨(p z.2 z.1, ⟨fun t => f (p z.2 (suffixTime z.1 t)), by
      dsimp only [suffixTime]
      fun_prop⟩), by simp, by simp⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (unitInterval × (Fin n → unitInterval)) × unitInterval =>
        f (p z.1.2 (suffixTime z.1.1 z.2)))
      dsimp only [suffixTime]
      fun_prop
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (p z).source
    · apply ContinuousMap.ext
      intro t
      exact congrArg (fun s => f (p z s)) (suffixTime_zero_left t)
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (p z).target
    · apply ContinuousMap.ext
      intro t
      change f (p z (suffixTime 1 t)) = f x
      rw [suffixTime_one_left]
      exact congrArg f (p z).target
  prop' t z hz := by
    have hp : p z = Path.refl x := p.property z hz
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun r : Path x x => r t) hp
    · apply ContinuousMap.ext
      intro s
      exact (congrArg (fun r : Path x x => f (r (suffixTime t s))) hp).trans
        (congrArg (fun r : Path x x => f (r s)) hp).symm

/-- A nullhomotopy in the fiber projects to a cube of loops in the domain. -/
def projectedLoop (f : C(X, Y)) (x : X) (n : ℕ)
    (c : GenLoop (Fin n) (Path (f x) (f x)) (Path.refl (f x)))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (Path.refl (f x)) (inclusion f x) c).val
      (ContinuousMap.const _ (basepoint f x)) (Cube.boundary (Fin n))) :
    GenLoop (Fin n) (Path x x) (Path.refl x) :=
  ⟨⟨fun z => ⟨⟨fun t => (H (t, z)).val.1, by fun_prop⟩,
      congrArg (fun w : Fiber f (f x) => w.val.1) (H.apply_zero z),
      congrArg (fun w : Fiber f (f x) => w.val.1) (H.apply_one z)⟩, by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (Fin n → unitInterval) × unitInterval => (H (z.2, z.1)).val.1)
    fun_prop⟩, by
    intro z hz
    apply Path.ext
    funext t
    exact congrArg (fun w : Fiber f (f x) => w.val.1) (H.prop t z hz)⟩

/-- First coordinate for sweeping a square from its bottom edge to its left edge. -/
def squareA (s : unitInterval) : unitInterval :=
  ⟨min (2 * (s : ℝ)) 1,
    le_min (mul_nonneg (by norm_num) s.property.1) zero_le_one, min_le_right _ _⟩

/-- Second coordinate for the same square sweep. -/
def squareB (s : unitInterval) : unitInterval := squareA (unitInterval.symm s)

@[simp] theorem squareA_zero : squareA 0 = 0 := by
  apply Subtype.ext
  norm_num [squareA]

@[simp] theorem squareA_one : squareA 1 = 1 := by
  apply Subtype.ext
  norm_num [squareA]

@[simp] theorem squareB_zero : squareB 0 = 1 := by simp [squareB]

@[simp] theorem squareB_one : squareB 1 = 0 := by simp [squareB]

/-- The far endpoint of every sweeping path lies on a constant edge. -/
theorem squareA_one_or_squareB_one (s : unitInterval) : squareA s = 1 ∨ squareB s = 1 := by
  rcases le_total (1 / 2 : ℝ) (s : ℝ) with hs | hs
  · left
    apply Subtype.ext
    exact min_eq_right (by linarith)
  · right
    apply Subtype.ext
    change min (2 * (1 - (s : ℝ))) 1 = 1
    exact min_eq_right (by linarith)

/-- Sweep the square recorded by a fiber nullhomotopy to compare its two free edges. -/
def squareHomotopy (f : C(X, Y)) (x : X) (n : ℕ)
    (c : GenLoop (Fin n) (Path (f x) (f x)) (Path.refl (f x)))
    (H : ContinuousMap.HomotopyRel
      (GenLoop.inducedMap n (Path.refl (f x)) (inclusion f x) c).val
      (ContinuousMap.const _ (basepoint f x)) (Cube.boundary (Fin n))) :
    ContinuousMap.HomotopyRel c.val
      (GenLoop.inducedMap n (Path.refl x) (loopMap f x)
        (projectedLoop f x n c H)).val (Cube.boundary (Fin n)) where
  toFun z := ⟨⟨fun t => (H (squareA z.1 * t, z.2)).val.2 (squareB z.1 * t), by
      dsimp only [squareB, squareA]
      fun_prop⟩, by
        change (H (squareA z.1 * 0, z.2)).val.2 (squareB z.1 * 0) = f x
        simp only [mul_zero]
        exact (H (0, z.2)).property.1.trans
          (congrArg (fun w : Fiber f (f x) => f w.val.1) (H.apply_zero z.2)), by
        change (H (squareA z.1 * 1, z.2)).val.2 (squareB z.1 * 1) = f x
        simp only [mul_one]
        rcases squareA_one_or_squareB_one z.1 with ha | hb
        · rw [ha]
          exact congrArg (fun w : Fiber f (f x) => w.val.2 (squareB z.1)) (H.apply_one z.2)
        · rw [hb]
          exact (H (squareA z.1, z.2)).property.2⟩
  continuous_toFun := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous (fun z : (unitInterval × (Fin n → unitInterval)) × unitInterval =>
      (H (squareA z.1.1 * z.2, z.1.2)).val.2 (squareB z.1.1 * z.2))
    dsimp only [squareB, squareA]
    fun_prop
  map_zero_left z := by
    apply Path.ext
    funext t
    change (H (squareA 0 * t, z)).val.2 (squareB 0 * t) = c z t
    simp only [squareA_zero, squareB_zero, zero_mul, one_mul]
    exact congrArg (fun w : Fiber f (f x) => w.val.2 t) (H.apply_zero z)
  map_one_left z := by
    apply Path.ext
    funext t
    change (H (squareA 1 * t, z)).val.2 (squareB 1 * t) = f (H (t, z)).val.1
    simp only [squareA_one, squareB_one, zero_mul, one_mul]
    exact (H (t, z)).property.1
  prop' t z hz := by
    have hc : c z = Path.refl (f x) := c.property z hz
    apply Path.ext
    funext s
    change (H (squareA t * s, z)).val.2 (squareB t * s) = c z s
    exact (congrArg (fun w : Fiber f (f x) => w.val.2 (squareB t * s))
      (H.prop (squareA t * s) z hz)).trans
      ((congrArg (fun r : Path (f x) (f x) => r (squareB t * s)) hc).trans
        (congrArg (fun r : Path (f x) (f x) => r s) hc).symm)

/-- Exactness at the homotopy group of the target loop space. -/
theorem image_loopMap_iff (f : C(X, Y)) (x : X) (n : ℕ)
    (c : HomotopyGroup.Pi n (Path (f x) (f x)) (Path.refl (f x))) :
    (∃ a : HomotopyGroup.Pi n (Path x x) (Path.refl x),
      HomotopyGroup.inducedMap n (Path.refl x) (loopMap f x) a = c) ↔
      HomotopyGroup.inducedMap n (Path.refl (f x)) (inclusion f x) c = default := by
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with
    | h p => exact Quotient.sound ⟨inclusionLoopMapNullhomotopy f x n p⟩
  · induction c using Quotient.inductionOn with
    | h q =>
      intro h
      obtain ⟨H⟩ := Quotient.exact h
      exact ⟨⟦projectedLoop f x n q H⟧, Quotient.sound ⟨(squareHomotopy f x n q H).symm⟩⟩

/-- The positive-degree homotopy-fiber sequence is exact at the target loop group. -/
theorem range_loopMap (f : C(X, Y)) (x : X) (n : ℕ) :
    (Submission.Lib.HS304HomotopyMaps.inducedMapHom n (Path.refl x)
      (loopMap f x)).range =
    (Submission.Lib.HS304HomotopyMaps.inducedMapHom n (Path.refl (f x))
      (inclusion f x)).ker := by
  ext c
  exact image_loopMap_iff f x (n + 1) c

end

end HomotopyFiber

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
