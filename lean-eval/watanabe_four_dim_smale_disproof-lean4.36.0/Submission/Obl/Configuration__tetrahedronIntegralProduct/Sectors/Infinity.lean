-- Adapted from o003/x0008, 6395eba, Submission/Obl/Disk__nontrivialFundamentalGroup/Infinity.lean.
import Submission.Lib.DiskGraphCalculus

/-!
# The angular form at infinity

For an escaping point with position the direction divided by the inverse
radius, the edge from a finite point is the angular form of the direction
minus the inverse radius times that finite point. This formula is smooth
through inverse radius zero. All such edges have the same tangential trace.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular Submission.Lib.DiskGraphForms
open scoped ContDiff
open Filter Topology

noncomputable section

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem contDiffAt_comp_forms {x : P} {r : WithTop ℕ∞} {k : ℕ}
    {f : P → Q [⋀^Fin k]→L[ℝ] ℝ} {L : P → P →L[ℝ] Q}
    (hf : ContDiffAt ℝ r f x) (hL : ContDiffAt ℝ r L x) :
    ContDiffAt ℝ r (fun y ↦ (f y).compContinuousLinearMap (L y)) x := by
  let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin k ↦ P) (fun _ ↦ Q) ℝ
  let A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P) ℝ →L[ℝ] (P [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.alternatizationL
  have hM₀ : ContDiff ℝ r (fun f₀ : Fin k → (P →L[ℝ] Q) ↦ M f₀) :=
    ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin k) (E := fun _ : Fin k ↦ P →L[ℝ] Q) (n := r)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Q) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ P) ℝ) M
  have hM := hM₀.contDiffAt.comp x (contDiffAt_pi.mpr (fun _ : Fin k ↦ hL))
  have hF := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM (ι := Fin k) (E := Q) (F := ℝ)
    (𝕜 := ℝ) ℝ).contDiff.contDiffAt.comp x hf
  let c : ℝ := Nat.factorial k
  have H := (A.contDiff.contDiffAt.comp x (hM.clm_apply hF)).const_smul c⁻¹
  have he (y : P) : c⁻¹ • A (M (fun _ ↦ L y) (f y).toContinuousMultilinearMap) =
      (f y).compContinuousLinearMap (L y) := by
    let w := (f y).compContinuousLinearMap (L y)
    change c⁻¹ • w.toContinuousMultilinearMap.alternatization = w
    rw [w.alternatization_toContinuousMultilinearMap, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) w
  exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ (he y).symm)

/-- Pullback of a smooth three-form by a smooth Euclidean map is smooth. -/
theorem smoothAt_pull {f : P → Q} {η : ThreeForm Q} {x : P}
    (hf : ContDiffAt ℝ ∞ f x) (hη : ContDiffAt ℝ ∞ η (f x)) : ContDiffAt ℝ ∞ (pull f η) x :=
  contDiffAt_comp_forms (hη.comp x hf) (hf.fderiv_right (by simp))

private theorem smoothAt_normalizedAngular {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ normalizedAngular x :=
  (smoothAt_angular hx).const_smul (2 * Real.pi ^ 2)⁻¹

theorem normalizedAngular_pull_pos_smul {r : P → ℝ} {d : P → E} {x : P}
    (hr : DifferentiableAt ℝ r x) (hd : DifferentiableAt ℝ d x) (hpos : 0 < r x) (hn : d x ≠ 0) :
    pull (fun y ↦ r y • d y) normalizedAngular x = pull d normalizedAngular x := by
  let f (y : P) := r y • d y
  have hf : DifferentiableAt ℝ f x := hr.smul hd
  have hn' : f x ≠ 0 := smul_ne_zero hpos.ne' hn
  have h₁ := pairForm_polar (c := fun _ : P ↦ (0 : E)) (r := fun _ ↦ (1 : ℝ))
    (p := x) (differentiableAt_const _) (differentiableAt_const _) hf zero_lt_one hn'
  have h₂ := pairForm_polar (c := fun _ : P ↦ (0 : E))
    (p := x) (differentiableAt_const _) hr hd hpos hn
  simp only [zero_add, one_smul] at h₁ h₂
  have h := h₁.symm.trans h₂
  ext v
  exact congrArg (fun form : P [⋀^Fin 3]→L[ℝ] ℝ ↦ (2 * Real.pi ^ 2)⁻¹ • form v) h

/-- Inverse-radius coordinates for the exterior edge, also defined at zero. -/
def infinityEdge (r : P → ℝ) (u c : P → E) : ThreeForm P :=
  pull (fun y ↦ u y - r y • c y) normalizedAngular

theorem smoothAt_infinityEdge {r : P → ℝ} {u c : P → E} {x : P}
    (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ u x) (hc : ContDiffAt ℝ ∞ c x)
    (hn : u x - r x • c x ≠ 0) : ContDiffAt ℝ ∞ (infinityEdge r u c) x :=
  smoothAt_pull (hu.sub (hr.smul hc)) (smoothAt_normalizedAngular hn)

theorem extDeriv_infinityEdge {r : P → ℝ} {u c : P → E} {x : P}
    (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ u x) (hc : ContDiffAt ℝ ∞ c x)
    (hn : u x - r x • c x ≠ 0) : extDeriv (infinityEdge r u c) x = 0 := by
  delta infinityEdge pull
  rw [extDeriv_pullback (f := fun y ↦ u y - r y • c y) (x := x) ((smoothAt_normalizedAngular hn).differentiableAt (by simp))
    (hu.sub (hr.smul hc)) (by simp), extDeriv_normalizedAngular hn]
  ext
  rfl

/-- The extension agrees with the original angular form of the long chord
whenever the inverse radius is positive. -/
theorem infinityEdge_eq_longChord {r : P → ℝ} {u c : P → E} {x : P}
    (hr : DifferentiableAt ℝ r x) (hu : DifferentiableAt ℝ u x) (hc : DifferentiableAt ℝ c x)
    (hpos : 0 < r x) (hn : u x - r x • c x ≠ 0) :
    infinityEdge r u c x = pull (fun y ↦ (r y)⁻¹ • u y - c y) normalizedAngular x := by
  let d (y : P) := u y - r y • c y
  let d' (y : P) := (r y)⁻¹ • u y - c y
  have he : (fun y ↦ (r y)⁻¹ • d y) =ᶠ[𝓝 x] d' := by
    filter_upwards [hr.continuousAt.eventually_ne hpos.ne'] with y hy
    simp [d, d', smul_sub, inv_smul_smul₀ hy]
  have h := normalizedAngular_pull_pos_smul (r := fun y ↦ (r y)⁻¹) (d := d) (hr.inv hpos.ne') (hu.fun_sub (hr.fun_smul hc))
    (inv_pos.mpr hpos) hn
  change pull d normalizedAngular x = pull d' normalizedAngular x
  rw [← h]
  delta pull
  rw [he.self_of_nhds, he.fderiv_eq]

/-- Restriction to any parameter family in the infinity face only depends
on the direction. The bounded endpoint may vary arbitrarily there. -/
theorem infinityEdge_trace {r : P → ℝ} {u c : P → E} {g : Q → P} {x : Q}
    (hr : DifferentiableAt ℝ r (g x)) (hu : DifferentiableAt ℝ u (g x))
    (hc : DifferentiableAt ℝ c (g x)) (hg : DifferentiableAt ℝ g x) (hzero : ∀ y, r (g y) = 0) :
    pull g (infinityEdge r u c) x = pull (u ∘ g) normalizedAngular x := by
  let d (y : P) := u y - r y • c y
  have hd : DifferentiableAt ℝ d (g x) := hu.sub (hr.smul hc)
  have he : d ∘ g = u ∘ g := by funext y; simp [d, hzero]
  have hD := fderiv_comp x hd hg
  rw [he] at hD
  change ((normalizedAngular (d (g x))).compContinuousLinearMap (fderiv ℝ d (g x))).compContinuousLinearMap
    (fderiv ℝ g x) = (normalizedAngular (u (g x))).compContinuousLinearMap _
  rw [hD, show d (g x) = u (g x) from congrFun he x]
  rfl

/-- A smooth polar propagator gives a smooth form on the ordinary
distinct-pair chart. -/
theorem smoothAt_interior {p : SmoothLoop} (w : Propagator p) {z : PairChart}
    (hb : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) : ContDiffAt ℝ ∞ (interior w.form) z := by
  let d (y : PairChart) := y.2.2 - y.2.1
  let F (y : PairChart) : PolarChart := (y.1, y.2.1, ‖d y‖, NormedSpace.normalize (d y))
  have hn : d z ≠ 0 := sub_ne_zero.mpr hd.symm
  have hd' : ContDiffAt ℝ ∞ d z := (contDiff_snd.comp contDiff_snd).contDiffAt.sub
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y ↦ ‖d y‖) z := (contDiffAt_norm ℝ hn).comp z hd'
  have hu : ContDiffAt ℝ ∞ (fun y ↦ NormedSpace.normalize (d y)) z :=
    (hnorm.inv (norm_ne_zero_iff.mpr hn)).smul hd'
  have hF : ContDiffAt ℝ ∞ F z := contDiffAt_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk (hnorm.prodMk hu))
  exact smoothAt_pull (η := w.form) hF (w.smooth (F z) hb (norm_nonneg (d z))
    (NormedSpace.norm_normalize_eq_one_iff.mpr hn))

/-- Two edges ending at the same point at infinity have identical traces.
Their occurrence in the full product therefore forces zero on that face. -/
theorem infinityFace_edgeWedge_zero {k : ℕ} (η : Fin k → ThreeForm P)
    {i j : Fin k} (hij : i ≠ j) {r : P → ℝ} {u c d : P → E} {g : Q → P} {x : Q}
    (hr : DifferentiableAt ℝ r (g x)) (hu : DifferentiableAt ℝ u (g x))
    (hc : DifferentiableAt ℝ c (g x)) (hd : DifferentiableAt ℝ d (g x))
    (hg : DifferentiableAt ℝ g x) (hzero : ∀ y, r (g y) = 0)
    (hi : η i (g x) = infinityEdge r u c (g x)) (hj : η j (g x) = infinityEdge r u d (g x)) :
    (edgeWedge (fun l ↦ η l (g x))).compContinuousLinearMap (fderiv ℝ g x) = 0 := by
  rw [← edgeWedge_pullback]
  apply edgeWedge_zero_of_repeat hij
  rw [hi, hj]
  exact (infinityEdge_trace hr hu hc hg hzero).trans (infinityEdge_trace hr hu hd hg hzero).symm

/-- The actual exterior prescription agrees with the inverse-radius chart
for a smooth family with one escaping vertex and a bounded endpoint. -/
theorem infinityEdge_agrees_propagator {p : SmoothLoop} (w : Propagator p) :
    ∃ R > (1 : ℝ), ∀ (b : P → Base) (r : P → ℝ) (u c : P → E) (x : P),
      DifferentiableAt ℝ b x → DifferentiableAt ℝ r x → DifferentiableAt ℝ u x →
      DifferentiableAt ℝ c x → (∀ᶠ y in 𝓝 x, b y ∈ square) → 0 < r x →
      R < ‖(r x)⁻¹ • u x‖ → c x ≠ (r x)⁻¹ • u x →
      u x - r x • (c x + (b x).1 • (p.motion ((b x).2,c x) - c x)) ≠ 0 →
      pull (fun y ↦ (b y, c y, (r y)⁻¹ • u y)) (interior w.form) x =
        infinityEdge r u (fun y ↦ c y + (b y).1 • (p.motion ((b y).2,c y) - c y)) x := by
  obtain ⟨R,hR,hfar⟩ := w.exterior
  obtain ⟨s,hs,hcollar⟩ := p.collar
  refine ⟨R,hR,?_⟩
  intro b r u c x hb hr hu hc hbase hpos hlarge hsep hn
  let Y (y : P) := (r y)⁻¹ • u y
  let X (y : P) := c y + (b y).1 • (p.motion ((b y).2,c y) - c y)
  let F (y : P) : PairChart := (b y, c y, Y y)
  have hY : DifferentiableAt ℝ Y x := (hr.inv hpos.ne').smul hu
  have hF : DifferentiableAt ℝ F x := hb.prodMk (hc.prodMk hY)
  have hX : DifferentiableAt ℝ X x := hc.add (hb.fst.smul
    (((p.smooth_motion.differentiable (by simp) _).comp x (hb.snd.prodMk hc)).sub hc))
  have hD : DifferentiableAt ℝ (exteriorDifference p) (F x) := by
    delta exteriorDifference
    dsimp only
    have H := p.smooth_motion.differentiable (by simp)
    fun_prop
  have hagree : exteriorDifference p ∘ F =ᶠ[𝓝 x] fun y ↦ Y y - X y := by
    have hlarge' : s < ‖Y x‖ := hs.trans (hR.trans hlarge)
    filter_upwards [hbase, hY.continuousAt.norm.eventually_const_lt hlarge'] with y hy hy'
    have hm := (hcollar (b y) hy (Y y) hy').1
    change Y y + (b y).1 • (p.motion ((b y).2,Y y) - Y y) - X y = _
    rw [hm, sub_self, smul_zero, add_zero]
  change (interior w.form (F x)).compContinuousLinearMap (fderiv ℝ F x) = _
  rw [hfar (F x) hbase.self_of_nhds hsep (lt_max_of_lt_right hlarge), infinityEdge_eq_longChord hr hu hX hpos hn]
  delta pull
  have hDF := fderiv_comp x hD hF
  rw [← hagree.fderiv_eq, hDF, ← hagree.self_of_nhds]
  rfl

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
