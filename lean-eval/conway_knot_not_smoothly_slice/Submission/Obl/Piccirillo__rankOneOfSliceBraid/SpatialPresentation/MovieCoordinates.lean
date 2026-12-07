-- Adapted from LOT o030, x0078 on x0056 at a97ff59, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/MovieCoordinates.lean.
import Submission.Lib.BandedUnlink
import Submission.Lib.RibbonBoundary

/-! Smooth Morse coordinates and a simultaneous reversal of the boundary clocks.
The quadratic expansion, diagonalization, Morse chart and reflection are from
o046, session x0110, shared in split s023 at Quadratic.lean, Diagonalize.lean,
MorseChart.lean and Orientation.lean. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialPresentation.MovieCoordinates

open Submission.Lib.RibbonSurface Set Function
open scoped ContDiff Topology

abbrev Hessian := Plane →L[ℝ] Plane →L[ℝ] ℝ

/-- The second-order integral remainder along a ray, as a bilinear form.
At the origin it is half the Hessian. -/
noncomputable def quadraticPart (h : Plane → ℝ) (a x : Plane) : Hessian :=
  ∫ t : ℝ in 0..1, (1-t) • fderiv ℝ (fderiv ℝ h) (a + t • x)

theorem quadraticPart_smooth {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) (a : Plane) :
    ContDiff ℝ ∞ (quadraticPart h a) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) :=
    (hs.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  apply ContDiff.parametric_intervalIntegral (f := fun z : Plane × ℝ =>
    (1-z.2) • fderiv ℝ (fderiv ℝ h) (a + z.2 • z.1))
  have smul : IsBoundedSMul ℝ Hessian := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Hessian)
  exact (contDiff_const.sub contDiff_snd).smul (hh.comp (by fun_prop))

theorem quadraticPart_zero (h : Plane → ℝ) (a : Plane) :
    quadraticPart h a 0 = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ h) a := by
  simp only [quadraticPart, smul_zero, add_zero]
  refine (intervalIntegral.integral_smul_const (fun t : ℝ => 1-t) (fderiv ℝ (fderiv ℝ h) a)).trans ?_
  congr 1
  rw [intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x => x) (continuous_const.intervalIntegrable ..) (continuous_id.intervalIntegrable ..)]
  norm_num [integral_id]

set_option maxHeartbeats 800000 in
theorem quadraticPart_eval {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) (a x : Plane) :
    h (a+x) - h a - fderiv ℝ h a x = quadraticPart h a x x x := by
  let line (t : ℝ) := a + t • x
  let grad (t : ℝ) := fderiv ℝ h (line t) x
  let ker (t : ℝ) := (1-t) • fderiv ℝ (fderiv ℝ h) (line t)
  have hd : ContDiff ℝ ∞ (fderiv ℝ h) := hs.fderiv_right (by simp)
  have hH : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) := hd.fderiv_right (by simp)
  have kc : Continuous ker := (continuous_const.sub continuous_id).smul (hH.continuous.comp (by dsimp [line]; fun_prop))
  have line' (t : ℝ) : HasDerivAt line x t := by
    simpa [line] using ((hasDerivAt_id t).smul_const x).const_add a
  have val' (t : ℝ) : HasDerivAt (fun t => h (line t)) (grad t) t :=
    ((hs.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (line' t))
  have grad' (t : ℝ) : HasDerivAt grad (fderiv ℝ (fderiv ℝ h) (line t) x x) t := by
    have der := ((hd.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (line' t))
    exact (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp_hasDerivAt t der
  have der (t : ℝ) : HasDerivAt (fun t => h (line t) + (1-t) * grad t) (ker t x x) t := by
    apply ((val' t).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul (grad' t))).congr_deriv
    let b := fderiv ℝ (fderiv ℝ h) (line t) x x
    change grad t + ((0-1) * grad t + (1-t) * b) = (1-t) * b
    ring
  have eq₁ : (∫ t in (0:ℝ)..1, ker t) x = ∫ t in (0:ℝ)..1, ker t x :=
    ContinuousLinearMap.intervalIntegral_apply (kc.intervalIntegrable ..) x
  have eq₂ : (∫ t in (0:ℝ)..1, ker t x) x = ∫ t in (0:ℝ)..1, ker t x x :=
    ContinuousLinearMap.intervalIntegral_apply (φ := fun t => ker t x)
      ((kc.clm_apply continuous_const).intervalIntegrable ..) x
  have eq₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => der t) (((kc.clm_apply continuous_const).clm_apply continuous_const).intervalIntegrable ..)
  refine Eq.trans ?_ ((congrArg (fun L : Plane →L[ℝ] ℝ => L x) eq₁).trans (eq₂.trans eq₃)).symm
  simp [line,grad]
  ring

open Submission.Lib.RibbonSurface Function Filter
open scoped ContDiff Topology

/-- A triangular map with variable coefficients and nonzero diagonal at zero
has invertible derivative there. -/
private theorem regular_triangular {u v w : Plane → ℝ} (hu : ContDiffAt ℝ ∞ u 0)
    (hv : ContDiffAt ℝ ∞ v 0) (hw : ContDiffAt ℝ ∞ w 0) (h₁ : u 0 ≠ 0) (h₂ : w 0 ≠ 0) :
    Bijective (fderiv ℝ (fun z : Plane => (u z*z.1 + v z*z.2, w z*z.2)) 0) := by
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have first (g : Plane → ℝ) (hg : ContDiffAt ℝ ∞ g 0) :
      HasFDerivAt (fun z : Plane => g z * z.1) (g 0 • fst) 0 := by
    simpa [fst] using (hg.differentiableAt (by decide)).hasFDerivAt.fun_mul
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:Plane)))
  have second (g : Plane → ℝ) (hg : ContDiffAt ℝ ∞ g 0) :
      HasFDerivAt (fun z : Plane => g z * z.2) (g 0 • snd) 0 := by
    simpa [snd] using (hg.differentiableAt (by decide)).hasFDerivAt.fun_mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:Plane)))
  rw [(((first u hu).fun_add (second v hv)).prodMk (second w hw)).fderiv]
  have hi : Injective (((u 0 • fst + v 0 • snd).prod (w 0 • snd)) : Plane →L[ℝ] Plane) := by
    intro x y eq
    have f := congrArg Prod.fst eq
    have s := congrArg Prod.snd eq
    change w 0 * x.2 = w 0 * y.2 at s
    change u 0 * x.1 + v 0 * x.2 = u 0 * y.1 + v 0 * y.2 at f
    have e₂ := mul_left_cancel₀ h₂ s
    rw [e₂] at f
    exact Prod.ext (mul_left_cancel₀ h₁ (add_right_cancel f)) e₂
  exact ⟨hi, LinearMap.surjective_of_injective (f := (ContinuousLinearMap.toLinearMap _)) hi⟩

/-- Smooth completion of the square for a family of binary quadratic forms
near a nonsingular form with negative leading coefficient. -/
theorem diagonalize_near_zero {A B C : Plane → ℝ}
    (ha : ContDiffAt ℝ ∞ A 0) (hb : ContDiffAt ℝ ∞ B 0) (hc : ContDiffAt ℝ ∞ C 0)
    (hneg : A 0 < 0) (hdet : C 0 - (B 0)^2 / A 0 ≠ 0) :
    ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      Bijective (fderiv ℝ φ 0) ∧ ∀ᶠ z in 𝓝 (0 : Plane),
        A z*z.1^2 + 2*B z*z.1*z.2 + C z*z.2^2 = -(φ z).1^2 + s*(φ z).2^2 := by
  let K (z : Plane) := C z - (B z)^2 / A z
  obtain ⟨s, hsign, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * K 0 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · exact ⟨-1, Or.inr rfl, by change 0 < -1 * (C 0 - _); linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa [K] using h⟩
  let m (z : Plane) := B z / A z
  let u (z : Plane) := Real.sqrt (-A z)
  let v (z : Plane) := u z * m z
  let w (z : Plane) := Real.sqrt (s * K z)
  let φ (z : Plane) := (u z*z.1 + v z*z.2, w z*z.2)
  have hm : ContDiffAt ℝ ∞ m 0 := hb.div ha hneg.ne
  have hk : ContDiffAt ℝ ∞ K 0 := hc.sub ((hb.pow 2).div ha hneg.ne)
  have hu : ContDiffAt ℝ ∞ u 0 := ha.neg.sqrt (neg_ne_zero.mpr hneg.ne)
  have hv : ContDiffAt ℝ ∞ v 0 := hu.mul hm
  have hsk : ContDiffAt ℝ ∞ (fun z => s * K z) 0 := contDiffAt_const.mul hk
  have hw : ContDiffAt ℝ ∞ w 0 := hsk.sqrt hpos.ne'
  refine ⟨φ, s, hsign, by simp [φ], ((hu.mul contDiffAt_fst).add (hv.mul contDiffAt_snd)).prodMk
    (hw.mul contDiffAt_snd), regular_triangular hu hv hw
      (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne' (Real.sqrt_pos.mpr hpos).ne', ?_⟩
  filter_upwards [ha.continuousAt.eventually_lt continuousAt_const hneg,
    continuousAt_const.eventually_lt hsk.continuousAt hpos] with z hA hK
  have hsquare : s*s = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have mr : A z * m z = B z := by dsimp [m]; field_simp [ne_of_lt hA]
  have kr : K z = C z - m z * B z := by dsimp [K,m]; ring
  have ur : u z ^ 2 = -A z := Real.sq_sqrt (neg_nonneg.mpr hA.le)
  have wr : w z ^ 2 = s*K z := Real.sq_sqrt hK.le
  change _ = -(u z*z.1 + u z*m z*z.2)^2 + s*(w z*z.2)^2
  linear_combination (z.1 + m z*z.2)^2 * ur - s*z.2^2 * wr -
    s*s*z.2^2 * kr - (C z - m z * B z)*z.2^2 * hsquare -
    (2*z.1*z.2 + m z*z.2^2) * mr

open Submission.Lib.RibbonSurface Function Filter Set
open scoped ContDiff Topology

private theorem split_axes (e : Plane ≃L[ℝ] Plane) (z : Plane) :
    e z = z.1 • e (1,0) + z.2 • e (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

private theorem schur_ne_zero (M : Hessian) (sym : ∀ x y, M x y = M y x)
    (reg : Injective M) (e : Plane ≃L[ℝ] Plane)
    (ha : M (e (1,0)) (e (1,0)) ≠ 0) :
    let v := e (1,0)
    let w := e (0,1)
    M w w - (M v w)^2 / M v v ≠ 0 := by
  let v := e (1,0)
  let w := e (0,1)
  let a := M v v
  let b := M v w
  let c := M w w
  change c - b^2 / a ≠ 0
  intro he
  have det : c * a - b^2 = 0 := by field_simp [show a ≠ 0 from ha] at he; simpa using he
  let u := a • w - b • v
  have huv : M u v = 0 := by
    dsimp only [u]
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul, sym w v]
    exact sub_eq_zero.mpr (mul_comm a b)
  have huw : M u w = 0 := by
    dsimp only [u]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    change a*c - b*b = 0
    linarith only [det]
  have h0 : M u = M 0 := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [split_axes e x]
    simp only [map_zero, zero_apply, map_add, map_smul]
    change x.1 • M u v + x.2 • M u w = x.1 • (0:ℝ) + x.2 • (0:ℝ)
    rw [huv, huw]
  have hn := congrArg (fun z => (e.symm z).2) (reg h0)
  simp [u,w,v] at hn
  exact ha hn

/-- Plane Morse lemma with a specified negative direction. The two possible
local movies are exactly a descending disk birth and a saddle. -/
theorem morse_chart {h : Plane → ℝ} (hs : ContDiff ℝ ∞ h) {a : Plane}
    (hz : fderiv ℝ h a = 0) (hreg : Injective (fderiv ℝ (fderiv ℝ h) a))
    (hn : ∃ v : Plane, fderiv ℝ (fderiv ℝ h) a v v < 0) :
    ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ a = 0 ∧
      ContDiffAt ℝ ∞ φ a ∧ Bijective (fderiv ℝ φ a) ∧
      ∀ᶠ x in 𝓝 a, h x = h a - (φ x).1^2 + s*(φ x).2^2 := by
  obtain ⟨v, hv⟩ := hn
  have vn : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨e, he⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (show ((1,0) : Plane) ≠ 0 by simp) vn
  let w := e (0,1)
  let M (z : Plane) := quadraticPart h a (e z)
  let A (z : Plane) := M z v v
  let B (z : Plane) := (M z v w + M z w v)/2
  let C (z : Plane) := M z w w
  have sm : ContDiff ℝ ∞ M := (quadraticPart_smooth hs a).comp e.contDiff
  have pair (v w : Plane) : ContDiff ℝ ∞ (fun z => M z v w) :=
    (sm.clm_apply contDiff_const).clm_apply contDiff_const
  have sA := (pair v v).contDiffAt (x := 0)
  have sB : ContDiffAt ℝ ∞ B 0 := (((pair v w).add (pair w v)).div_const _).contDiffAt
  have sC := (pair w w).contDiffAt (x := 0)
  have M0 : M 0 = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ h) a := by
    simp only [M, map_zero, quadraticPart_zero]
  have neg : A 0 < 0 := by
    dsimp only [A]
    rw [M0]
    change (1/2:ℝ) * fderiv ℝ (fderiv ℝ h) a v v < 0
    linarith
  have sym (u v : Plane) : M 0 u v = M 0 v u := by
    rw [M0]
    simp only [smul_apply, hs.contDiffAt.isSymmSndFDerivAt (x := a) (by simp) u v]
  have reg : Injective (M 0) := by
    rw [M0]
    exact (smul_right_injective (Plane →L[ℝ] ℝ) (by norm_num : (1/2 : ℝ) ≠ 0)).comp hreg
  have ns : C 0 - (B 0)^2 / A 0 ≠ 0 := by
    have h := schur_ne_zero (M 0) sym reg e (by rw [he]; exact neg.ne)
    change M 0 w w - (M 0 (e (1,0)) w)^2 / M 0 (e (1,0)) (e (1,0)) ≠ 0 at h
    dsimp only [A,B,C]
    rw [sym w v, add_self_div_two]
    simpa only [he] using h
  obtain ⟨ψ, s, sign, ψ0, sψ, dψ, eqψ⟩ := diagonalize_near_zero (A := A) (B := B) (C := C)
    sA sB sC neg ns
  let g (x : Plane) := e.symm (x-a)
  have g0 : g a = 0 := by simp [g]
  have dg : HasFDerivAt g (e.symm : Plane →L[ℝ] Plane) a := by
    simpa [g, comp_def] using! e.symm.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
  have sg : ContDiff ℝ ∞ g := e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have sψ' : ContDiffAt ℝ ∞ ψ (g a) := g0 ▸ sψ
  refine ⟨ψ ∘ g, s, sign, by simp [g0,ψ0], sψ'.comp a sg.contDiffAt, ?_, ?_⟩
  · rw [fderiv_comp _ (sψ'.differentiableAt (by decide)) dg.differentiableAt, g0, dg.fderiv]
    exact dψ.comp e.symm.bijective
  have hg : Tendsto g (𝓝 a) (𝓝 0) := g0 ▸ sg.continuous.continuousAt
  filter_upwards [hg.eventually eqψ] with x hx
  let z := g x
  have ez : e z = x-a := e.apply_symm_apply _
  have split : e z = z.1 • v + z.2 • w := by simpa [he,w] using split_axes e z
  have hval := quadraticPart_eval hs a (e z)
  rw [hz, zero_apply, sub_zero, ez, add_sub_cancel] at hval
  rw [← ez] at hval
  change h x - h a = M z (e z) (e z) at hval
  rw [split] at hval
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul] at hval
  change A z * z.1^2 + 2*B z*z.1*z.2 + C z * z.2^2 = -(ψ z).1^2 + s*(ψ z).2^2 at hx
  change h x = h a - (ψ z).1^2 + s*(ψ z).2^2
  dsimp only [A,B,C] at hx
  linarith only [hval, hx]

open LeanEval.KnotTheory Set Function
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.BraidedSurface
open scoped ContDiff

/-- Reflection in the line of hole centers reverses all the boundary orientations. -/
def reflect : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

private theorem reflect_apply (x : Plane) : reflect x = (x.1, -x.2) := rfl

private theorem reflect_twice (x : Plane) : reflect (reflect x) = x := by
  simp [reflect_apply]

private theorem reflect_hole {d : ℕ} (i : Fin d) (x : Plane) :
    reflect (hole i x) = hole i (reflect x) := by
  simp [reflect_apply, hole, neg_div]

private theorem reflect_disk {x : Plane} : reflect x ∈ disk2 ↔ x ∈ disk2 := by
  change x.1 ^ 2 + (-x.2) ^ 2 ≤ 1 ↔ _
  rw [neg_sq]
  rfl

private theorem reflect_circle {x : Plane} : reflect x ∈ circle1 ↔ x ∈ circle1 := by
  change x.1 ^ 2 + (-x.2) ^ 2 = 1 ↔ _
  rw [neg_sq]
  rfl

private theorem reflect_hole_image {d : ℕ} (i : Fin d) {S : Set Plane}
    (hs : ∀ x, reflect x ∈ S ↔ x ∈ S) {p : Plane} :
    reflect p ∈ hole i '' S ↔ p ∈ hole i '' S := by
  have hm {u : Plane} : u ∈ hole i '' S → reflect u ∈ hole i '' S := by
    rintro ⟨v, hv, rfl⟩
    exact ⟨reflect v, (hs v).mpr hv, (reflect_hole i v).symm⟩
  exact ⟨fun h => reflect_twice p ▸ hm h, hm⟩

theorem reflect_domain {d : ℕ} {x : Plane} : reflect x ∈ domain d ↔ x ∈ domain d := by
  simp only [domain, Set.mem_sdiff, reflect_disk, mem_iUnion]
  congr! 4 with i
  exact reflect_hole_image i (fun _ => by simp only [Set.mem_sdiff, reflect_disk, reflect_circle])

theorem reflect_rim {d : ℕ} {x : Plane} : reflect x ∈ rim d ↔ x ∈ rim d := by
  simp only [rim, mem_union, mem_iUnion, reflect_circle]
  exact or_congr_right (exists_congr fun i => reflect_hole_image i (fun _ => reflect_circle))

private noncomputable def pullCovector : (Plane →L[ℝ] ℝ) ≃L[ℝ] (Plane →L[ℝ] ℝ) :=
  reflect.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private theorem reflected_derivative (h : Plane → ℝ) :
    fderiv ℝ (h ∘ reflect) = pullCovector ∘ fderiv ℝ h ∘ reflect := by
  funext x
  rw [reflect.comp_right_fderiv]
  rfl

theorem ribbonHeight_reflect {d : ℕ} {h : Plane → ℝ} (H : RibbonHeight d h) :
    RibbonHeight d (h ∘ reflect) := by
  obtain ⟨floor, regular, finite, distinct, morse⟩ := H
  have crit (x : Plane) : fderiv ℝ (h ∘ reflect) x = 0 ↔ fderiv ℝ h (reflect x) = 0 := by
    rw [reflected_derivative]
    exact pullCovector.map_eq_zero_iff
  have maps : MapsTo reflect {x ∈ domain d | fderiv ℝ (h ∘ reflect) x = 0}
      {x ∈ domain d | fderiv ℝ h x = 0} :=
    fun x hx => ⟨reflect_domain.mpr hx.1, (crit x).mp hx.2⟩
  refine ⟨fun x hx => ⟨(floor _ (reflect_domain.mpr hx)).1,
      (floor _ (reflect_domain.mpr hx)).2.trans reflect_rim⟩,
    fun x hx => (regular _ (reflect_rim.mpr hx)).comp (crit x).mp,
    finite.of_injOn maps reflect.injective.injOn, distinct.comp reflect.injective.injOn maps, ?_⟩
  intro x hx
  obtain ⟨hinj, v, hv⟩ := morse _ (maps hx)
  rw [reflected_derivative, pullCovector.comp_fderiv, reflect.comp_right_fderiv]
  refine ⟨pullCovector.injective.comp (hinj.comp reflect.injective), reflect.symm v, ?_⟩
  change fderiv ℝ (fderiv ℝ h) (reflect x) (reflect (reflect.symm v)) (reflect (reflect.symm v)) < 0
  simpa using hv

private theorem reflect_clock (t : ℝ) : reflect (unitCircle t) = unitCircle (-t) := by
  simp [reflect_apply, unitCircle]

theorem rims_reflect (d : ℕ) (f : Plane → R3) :
    rims d (f ∘ reflect) false = rims d f true := by
  funext i t
  cases i <;> simp [rims, reflect_clock, reflect_hole]

/-- Choose an oriented parametrization of the input movie and produce the signed
Morse charts needed at its critical values. -/
theorem oriented_movie {d : ℕ} (F : Plane → R3 × ℝ) (hs : ContDiff ℝ ∞ F)
    (hi : InjOn F (domain d)) (hd : ∀ x ∈ domain d, Injective (fderiv ℝ F x))
    (hh : RibbonHeight d (Prod.snd ∘ F)) (rev : Bool) :
    ∃ A : Plane → R3 × ℝ, ContDiff ℝ ∞ A ∧ InjOn A (domain d) ∧
      (∀ x ∈ domain d, Injective (fderiv ℝ A x)) ∧
      Submission.Lib.BandedUnlink.HasMovieCharts d (Prod.snd ∘ A) ∧
      rims d (Prod.fst ∘ F) rev = rims d (Prod.fst ∘ A) false := by
  have charts {h : Plane → ℝ} (smooth : ContDiff ℝ ∞ h) (H : RibbonHeight d h) :
      Submission.Lib.BandedUnlink.HasMovieCharts d h :=
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, fun a ha =>
      morse_chart smooth ha.2 (H.2.2.2.2 a ha).1 (H.2.2.2.2 a ha).2⟩
  cases rev with
  | false => exact ⟨F, hs, hi, hd, charts hs.snd hh, rfl⟩
  | true =>
    refine ⟨F ∘ reflect, hs.comp reflect.contDiff,
      hi.comp reflect.injective.injOn (fun _ hx => reflect_domain.mpr hx), ?_,
      charts (hs.snd.comp reflect.contDiff) (ribbonHeight_reflect hh), (rims_reflect d _).symm⟩
    intro x hx
    rw [reflect.comp_right_fderiv]
    exact (hd _ (reflect_domain.mpr hx)).comp reflect.injective

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialPresentation.MovieCoordinates
