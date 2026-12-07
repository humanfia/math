-- Adapted from o003/x0014, 95c74f4, Submission/Obl/Disk__nontrivialFundamentalGroup/PairCollision.lean.
import Mathlib
import Submission.Lib.FixedDisk

/-!
# The direction of approach of two points under a disk diffeomorphism

In radial coordinates the second point is `x + r • u`, where `u` has norm
one. At `r = 0` the points coincide and `u` records their infinitesimal
direction. Integrating the derivative along the segment gives one formula for
the transformed direction on both the interior and the collision face.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision

open Set MeasureTheory NormedSpace
open scoped Manifold ContDiff NNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The divided difference of `f` along the line from `x` in direction `u`,
including its derivative value at radius zero. -/
def secant (f : E → F) (x : E) (r : ℝ) (u : E) : F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + (t * r) • u) u

theorem secant_zero [CompleteSpace F] (f : E → F) (x u : E) :
    secant f x 0 u = fderiv ℝ f x u := by simp [secant]

/-- Multiplying the divided difference by the radius recovers the chord. -/
theorem smul_secant [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (x : E) (r : ℝ) (u : E) :
    r • secant f x r u = f (x + r • u) - f x := by
  let v := r • u
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ ↦ f (x + s • v))
      (fderiv ℝ f (x + t • v) v) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hc : Continuous (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
    (hc.intervalIntegrable 0 1)
  simpa [v, secant, smul_smul] using h

/-- In a smooth family the divided difference is jointly smooth in the base,
point of collision, signed radius, and direction. -/
theorem contDiff_secant {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → E → F} (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun z : P × E × ℝ × E ↦ secant (f z.1) z.2.1 z.2.2.1 z.2.2.2) := by
  apply ContDiff.parametric_intervalIntegral (n := ⊤) (a := 0) (b := 1) (μ := volume)
    (f := fun z : (P × E × ℝ × E) × ℝ ↦
      fderiv ℝ (f z.1.1) (z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2) z.1.2.2.2)
  change ContDiff ℝ ∞ (fun z : (P × E × ℝ × E) × ℝ ↦
    fderiv ℝ (f z.1.1) (z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2) z.1.2.2.2)
  apply ContDiff.fderiv_apply (f := fun z : (P × E × ℝ × E) × ℝ ↦ f z.1.1)
    (m := ∞) (n := ∞)
  · exact hf.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ((P × E × ℝ × E) × ℝ) × E ↦
      (z.1.1.1, z.2)))
  all_goals first | fun_prop | simp

/-- Joint continuity of a family's spatial derivative also suffices for
joint continuity of the divided difference. -/
theorem continuous_secant {P : Type*} [TopologicalSpace P] {f : P → E → F}
    (hf : Continuous (fun z : P × E ↦ fderiv ℝ (f z.1) z.2)) :
    Continuous (fun z : P × E × ℝ × E ↦ secant (f z.1) z.2.1 z.2.2.1 z.2.2.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun z : (P × E × ℝ × E) × ℝ ↦
    fderiv ℝ (f z.1.1) (z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2) z.1.2.2.2)
  apply Continuous.clm_apply _ (by fun_prop)
  exact hf.comp (by fun_prop : Continuous (fun z : (P × E × ℝ × E) × ℝ ↦
    (z.1.1, z.1.2.1 + (z.2 * z.1.2.2.1) • z.1.2.2.2)))

/-- The two-point real blow-up of the diagonal, in global radial coordinates. -/
abbrev Pair (E : Type*) [NormedAddCommGroup E] := E × ℝ≥0 × Metric.sphere (0 : E) 1

/-- The underlying ordered pair of a point of the blow-up. -/
def blowDown (z : Pair E) : E × E := (z.1, z.1 + (z.2.1 : ℝ) • (z.2.2 : E))

theorem continuous_blowDown : Continuous (blowDown (E := E)) := by
  unfold blowDown
  fun_prop

/-- The canonical lift of an ordinary ordered pair of distinct points. -/
def ofDistinct (x y : E) (h : x ≠ y) : Pair E :=
  (x, ‖y - x‖₊, ⟨normalize (y - x), by
    simpa [Metric.mem_sphere] using norm_normalize (sub_ne_zero.mpr h.symm)⟩)

theorem blowDown_ofDistinct (x y : E) (h : x ≠ y) :
    blowDown (ofDistinct x y h) = (x, y) := by
  simp [blowDown, ofDistinct]

theorem ne_blowDown_of_radius_ne_zero {z : Pair E} (h : z.2.1 ≠ 0) :
    (blowDown z).1 ≠ (blowDown z).2 := by
  intro he
  have hs : (z.2.1 : ℝ) • (z.2.2 : E) = 0 := by simpa [blowDown] using he.symm
  exact (smul_ne_zero (NNReal.coe_ne_zero.mpr h) (ne_zero_of_mem_unit_sphere z.2.2)) hs

theorem ofDistinct_blowDown {z : Pair E} (h : z.2.1 ≠ 0) :
    ofDistinct (blowDown z).1 (blowDown z).2 (ne_blowDown_of_radius_ne_zero h) = z := by
  rcases z with ⟨x, r, u⟩
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero h)
  dsimp [blowDown, ofDistinct]
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · apply NNReal.eq
    simp [norm_smul, abs_of_pos hr]
  · apply Subtype.ext
    simp [normalize_smul_of_pos hr, normalize_eq_self_of_norm_eq_one]

/-- Continuous maps on the blow-up are determined by their values on the
ordered configurations of two distinct points. -/
theorem ext_ofDistinct {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : Pair E → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y (hne : x ≠ y), f (ofDistinct x y hne) = g (ofDistinct x y hne)) : f = g := by
  funext ⟨x, r, u⟩
  let c (s : ℝ≥0) : Pair E := (x, s, u)
  have hc : Continuous c := by dsimp [c]; fun_prop
  apply congrFun (a := r)
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ≥0)) (hf.comp hc) (hg.comp hc)
  intro s hs
  let z := c s
  have hs' : z.2.1 ≠ 0 := hs
  change f z = g z
  rw [← ofDistinct_blowDown hs']
  apply h

/-- Exchanging the two points reverses the direction of approach on the
collision face. -/
def swap (z : Pair E) : Pair E :=
  ((blowDown z).2, z.2.1, ⟨-(z.2.2 : E), by simp⟩)

theorem continuous_swap : Continuous (swap (E := E)) :=
  continuous_blowDown.snd.prodMk (continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp continuous_snd.snd).neg.subtype_mk _))

theorem swap_ofDistinct (x y : E) (h : x ≠ y) :
    swap (ofDistinct x y h) = ofDistinct y x h.symm := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg Prod.snd (blowDown_ofDistinct x y h)
  · change ‖y - x‖₊ = ‖x - y‖₊
    exact NNReal.eq (norm_sub_rev _ _)
  · apply Subtype.ext
    change -normalize (y - x) = normalize (x - y)
    rw [← normalize_neg, neg_sub]

theorem swap_involutive : Function.Involutive (swap (E := E)) := by
  have h : (swap ∘ swap : Pair E → Pair E) = id := by
    apply ext_ofDistinct (continuous_swap.comp continuous_swap) continuous_id
    intro x y h
    simp [swap_ofDistinct]
  exact congrFun h

variable [CompleteSpace E]

theorem secant_ne_zero (e : E ≃ₘ[ℝ] E) (x : E) (r : ℝ) {u : E} (hu : u ≠ 0) :
    secant e x r u ≠ 0 := by
  by_cases hr : r = 0
  · subst r
    rw [secant_zero, ← show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x = fderiv ℝ e x from mfderiv_eq_fderiv]
    obtain ⟨A, hA⟩ := e.isInvertible_mfderiv (x := x) (by simp)
    rw [← hA]
    intro hz
    exact hu (A.injective (hz.trans A.map_zero.symm))
  · intro hs
    have h := smul_secant (e.contMDiff.contDiff.of_le (by simp)) x r u
    rw [hs, smul_zero] at h
    have hx := e.injective (sub_eq_zero.mp h.symm)
    exact smul_ne_zero hr hu (by simpa using hx)

/-- A diffeomorphism acts on a collision by its normalized derivative. Away
from collisions the same formula maps both endpoints by the diffeomorphism. -/
def lift (e : E ≃ₘ[ℝ] E) (z : Pair E) : Pair E :=
  let w := secant e z.1 z.2.1 z.2.2
  (e z.1, z.2.1 * ‖w‖₊, ⟨normalize w, by
    simpa [Metric.mem_sphere] using norm_normalize
      (secant_ne_zero e z.1 (z.2.1 : ℝ) (ne_zero_of_mem_unit_sphere z.2.2))⟩)

theorem continuous_lift_family {P : Type*} [TopologicalSpace P] (e : P → E ≃ₘ[ℝ] E)
    (he : Continuous (fun z : P × E ↦ e z.1 z.2))
    (hD : Continuous (fun z : P × E ↦ fderiv ℝ (e z.1) z.2)) :
    Continuous (fun z : P × Pair E ↦ lift (e z.1) z.2) := by
  let w (z : P × Pair E) := secant (e z.1) z.2.1 (z.2.2.1 : ℝ) (z.2.2.2 : E)
  have hcoords : Continuous (fun z : P × Pair E ↦
      (z.1, z.2.1, (z.2.2.1 : ℝ), (z.2.2.2 : E))) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((NNReal.continuous_coe.comp continuous_snd.snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd.snd)))
  have hw := (continuous_secant (f := fun p ↦ (e p : E → E)) hD).comp hcoords
  change Continuous w at hw
  have hne (z : P × Pair E) : w z ≠ 0 :=
    secant_ne_zero _ _ _ (ne_zero_of_mem_unit_sphere _)
  apply Continuous.prodMk
  · exact he.comp (by fun_prop : Continuous (fun z : P × Pair E ↦ (z.1, z.2.1)))
  apply Continuous.prodMk
  · exact (by fun_prop : Continuous (fun z : P × Pair E ↦ z.2.2.1)).mul hw.nnNorm
  apply Continuous.subtype_mk
  exact (hw.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (hne z))).smul hw

theorem continuous_lift (e : E ≃ₘ[ℝ] E) : Continuous (lift e) := by
  let c (_ : E) := e
  have hc := continuous_lift_family c (e.continuous.comp continuous_snd)
    ((e.contMDiff.contDiff.continuous_fderiv (by simp)).comp continuous_snd)
  exact hc.comp (continuous_const (y := (0 : E)) |>.prodMk continuous_id)

theorem blowDown_lift (e : E ≃ₘ[ℝ] E) (z : Pair E) :
    blowDown (lift e z) = Prod.map e e (blowDown z) := by
  refine Prod.ext ?_ ?_
  · rfl
  change e z.1 + (((z.2.1 : ℝ) * ‖secant e z.1 z.2.1 z.2.2‖) •
    normalize (secant e z.1 z.2.1 z.2.2)) = e (z.1 + (z.2.1 : ℝ) • (z.2.2 : E))
  rw [mul_smul, norm_smul_normalize, smul_secant (e.contMDiff.contDiff.of_le (by simp))]
  abel

theorem lift_ofDistinct (e : E ≃ₘ[ℝ] E) (x y : E) (h : x ≠ y) :
    lift e (ofDistinct x y h) = ofDistinct (e x) (e y) (e.injective.ne h) := by
  let z := lift e (ofDistinct x y h)
  have hdown : blowDown z = (e x, e y) := by simp [z, blowDown_lift, blowDown_ofDistinct]
  have hr : z.2.1 ≠ 0 := by
    intro hz
    have hxy : (blowDown z).1 = (blowDown z).2 := by simp [blowDown, hz]
    rw [hdown] at hxy
    exact h (e.injective hxy)
  change z = _
  rw [← ofDistinct_blowDown hr]
  congr 1
  simp [hdown]

theorem lift_refl :
    lift (Diffeomorph.refl 𝓘(ℝ, E) E ∞) = id := by
  apply ext_ofDistinct (continuous_lift _) continuous_id
  intro x y h
  rw [lift_ofDistinct]
  rfl

theorem lift_trans (e g : E ≃ₘ[ℝ] E) : lift (e.trans g) = lift g ∘ lift e := by
  apply ext_ofDistinct (continuous_lift _) ((continuous_lift g).comp (continuous_lift e))
  intro x y h
  simp [lift_ofDistinct]

theorem lift_swap (e : E ≃ₘ[ℝ] E) : lift e ∘ swap = swap ∘ lift e := by
  apply ext_ofDistinct ((continuous_lift e).comp continuous_swap)
    (continuous_swap.comp (continuous_lift e))
  intro x y h
  simp [lift_ofDistinct, swap_ofDistinct]

/-- The homeomorphism on the blow-up covering a diffeomorphism. -/
def liftHomeomorph (e : E ≃ₘ[ℝ] E) : Pair E ≃ₜ Pair E where
  toFun := lift e
  invFun := lift e.symm
  left_inv z := by
    change (lift e.symm ∘ lift e) z = z
    rw [← lift_trans]
    have he : e.trans e.symm = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by ext x; simp
    rw [he, lift_refl]
    rfl
  right_inv z := by
    change (lift e ∘ lift e.symm) z = z
    rw [← lift_trans]
    have he : e.symm.trans e = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by ext x; simp
    rw [he, lift_refl]
    rfl
  continuous_toFun := continuous_lift e
  continuous_invFun := continuous_lift e.symm

/-- On the collision face the normalized tangent action gives the new direction. -/
theorem lift_collision (e : E ≃ₘ[ℝ] E) (x : E) (u : Metric.sphere (0 : E) 1) :
    ((lift e (x, 0, u)).2.2 : E) = normalize (fderiv ℝ e x u) := by
  simp [lift, secant_zero]

/-- Signed radial coordinates extend the lifted action smoothly across the
boundary of the blow-up. The direction can vary in the ambient space near any
nonzero vector, so this formula restricts in particular to the unit sphere. -/
theorem contDiffAt_lift_coordinates {P H : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : P → H ≃ₘ[ℝ] H) (he : ContDiff ℝ ∞ (fun z : P × H ↦ e z.1 z.2))
    (z : P × H × ℝ × H) (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun b : P × H × ℝ × H ↦
      let w := secant (e b.1) b.2.1 b.2.2.1 b.2.2.2
      (e b.1 b.2.1, b.2.2.1 * ‖w‖, normalize w)) z := by
  let w (b : P × H × ℝ × H) := secant (e b.1) b.2.1 b.2.2.1 b.2.2.2
  have hw : ContDiffAt ℝ ∞ w z := (contDiff_secant (f := fun p ↦ (e p : H → H)) he).contDiffAt
  have hn : w z ≠ 0 := secant_ne_zero _ _ _ hu
  have hnorm := hw.norm ℝ hn
  refine ((he.comp (by fun_prop : ContDiff ℝ ∞ (fun b : P × H × ℝ × H ↦
    (b.1, b.2.1)))).contDiffAt).prodMk ?_
  exact ((by fun_prop : ContDiffAt ℝ ∞ (fun b : P × H × ℝ × H ↦ b.2.2.1) z).mul hnorm).prodMk
    ((hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hw)

open Submission.Lib.FixedDisk

/-- The diffeomorphism determined by a displacement. -/
def representative {n : ℕ} (g : Space n) : V n ≃ₘ[ℝ] V n := g.property.choose

theorem representative_apply {n : ℕ} (g : Space n) (x : V n) :
    representative g x = eval g x := g.property.choose_spec x

theorem continuous_disk_eval {n : ℕ} : Continuous (fun z : Space n × V n ↦ eval z.1 z.2) := by
  change Continuous (fun z : Space n × V n ↦ z.2 + z.1.val z.2)
  exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)

theorem continuous_disk_fderiv {n : ℕ} :
    Continuous (fun z : Space n × V n ↦ fderiv ℝ (eval z.1) z.2) := by
  let L := ContDiffMapSupportedIn.fderivCLM (E := V n) (F := V n) (K := ball n) ℝ ⊤ ⊤
  have hL : Continuous (fun z : Space n × V n ↦ (L z.1.val) z.2) :=
    ((L.continuous.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd)
  convert (continuous_const (y := ContinuousLinearMap.id ℝ (V n))).add hL using 1
  funext z
  change fderiv ℝ (id + (z.1.val : V n → V n)) z.2 = _
  rw [fderiv_add (differentiableAt_id) (z.1.val.contDiff.differentiable (by simp) _), fderiv_id]
  simp [L]

/-- The action is jointly continuous for the exact topology on displacements
used by the frozen disk theorem. -/
theorem continuous_disk_lift {n : ℕ} :
    Continuous (fun z : Space n × Pair (V n) ↦ lift (representative z.1) z.2) := by
  apply continuous_lift_family
  · simpa only [representative_apply] using continuous_disk_eval (n := n)
  · have he (g : Space n) : (representative g : V n → V n) = eval g := funext (representative_apply g)
    simpa only [he] using continuous_disk_fderiv (n := n)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.PairCollision
