-- Adapted from: here:o064
-- Session x0155, commit a643a49, Submission/Lib/TorusConcordance.lean (merged o064 line).
import Mathlib

/-! Logarithmic and cyclic lifts of torus homeomorphisms, with a uniformly
bounded family of coordinate changes straightening their germs on a fixed disk. -/

noncomputable section
namespace Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift

open Set Function Filter Topology Metric
open scoped NNReal

/-! ### The logarithm-plane lift -/

section

abbrev T := Circle × Circle

def angles : C(ℂ, T) :=
  ⟨fun z => (Circle.exp z.re, Circle.exp z.im), by fun_prop⟩

theorem angles_add (v w : ℂ) : angles (v + w) = angles v * angles w := by
  apply Prod.ext <;> simp [angles, Circle.exp_add]

theorem angles_neg (v : ℂ) : angles (-v) = (angles v)⁻¹ := by
  apply Prod.ext <;> simp [angles]

theorem angles_zero : angles 0 = 1 := by
  apply Prod.ext <;> simp [angles]

/-- A continuous logarithm of the displacement of a torus map. -/
structure Displacement (b : T ≃ₜ T) where
  log : C(T, ℂ)
  action : ∀ p, b p = p * angles (log p)

/-- Lift each coordinate of the change from the identity, starting with logarithm zero. -/
theorem displacement_of_homotopy (b : T ≃ₜ T) (h : (ContinuousMap.id T).Homotopic (b : C(T,T))) :
    Nonempty (Displacement b) := by
  obtain ⟨H⟩ := h
  have coord (a : C(T, Circle)) :
      ∃ g : C(T, ℝ), ∀ p, Circle.exp (g p) = a (b p) / a p := by
    let q : C(unitInterval × T, Circle) := ⟨fun p => a (H p) / a p.2, by fun_prop⟩
    have hq (p : T) : q (0,p) = Circle.exp ((ContinuousMap.const T 0) p) := by simp [q]
    let G := Circle.isCoveringMap_exp.liftHomotopy q (.const T 0) hq
    refine ⟨⟨fun p => G (1,p), G.continuous.comp (continuous_const.prodMk continuous_id)⟩, fun p => ?_⟩
    have hG := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts q (.const T 0) hq) (1,p)
    simpa [G, q] using hG
  obtain ⟨a,ha⟩ := coord ContinuousMap.fst
  obtain ⟨d,hd⟩ := coord ContinuousMap.snd
  refine ⟨⟨⟨fun p => Complex.mk (a p) (d p), Complex.equivRealProdCLM.symm.continuous.comp (a.continuous.prodMk d.continuous)⟩, fun p => ?_⟩⟩
  exact Prod.ext (by change (b p).1 = p.1 * Circle.exp (a p); rw [ha]; simp)
    (by change (b p).2 = p.2 * Circle.exp (d p); rw [hd]; simp)

namespace Displacement
variable {b : T ≃ₜ T} (A : Displacement b)

def inv : Displacement b.symm where
  log := ⟨fun p => -A.log (b.symm p), by fun_prop⟩
  action p := by
    change b.symm p = p * angles (-A.log (b.symm p))
    rw [angles_neg, eq_mul_inv_iff_mul_eq]
    exact (A.action (b.symm p)).symm.trans (b.apply_symm_apply p)

/-- The logarithm-plane lift based at the torus point `p` and fixing zero. -/
def centered (p : T) (v : ℂ) : ℂ := v + A.log (p * angles v) - A.log p

theorem centered_zero (p : T) : A.centered p 0 = 0 := by simp [centered, angles_zero]

theorem continuous_centered : Continuous (fun q : T × ℂ => A.centered q.1 q.2) := by
  unfold centered
  fun_prop

theorem project_centered (p : T) (v : ℂ) :
    b p * angles (A.centered p v) = b (p * angles v) := by
  rw [centered, sub_eq_add_neg, angles_add, angles_add, angles_neg, A.action p, A.action (p * angles v)]
  simp [mul_assoc, mul_left_comm, mul_comm]

theorem inv_centered (p : T) (v : ℂ) :
    A.inv.centered (b p) (A.centered p v) = v := by
  change A.centered p v + -A.log (b.symm (b p * angles (A.centered p v))) - -A.log (b.symm (b p)) = v
  rw [A.project_centered, b.symm_apply_apply, b.symm_apply_apply, centered]
  abel

def centeredHomeo (p : T) : ℂ ≃ₜ ℂ where
  toFun := A.centered p
  invFun := A.inv.centered (b p)
  left_inv := A.inv_centered p
  right_inv v := by
    have h := A.inv.project_centered (b p) v
    rw [b.symm_apply_apply] at h
    rw [centered, h]
    change v + -A.log (b.symm (b p * angles v)) - -A.log (b.symm (b p)) + _ - _ = v
    rw [b.symm_apply_apply]
    abel
  continuous_toFun := by unfold centered; fun_prop
  continuous_invFun := by unfold centered; fun_prop

/-- Compactness bounds the displacement simultaneously for every basepoint and every lift. -/
theorem centered_bound : ∃ M : ℝ, ∀ p v, ‖A.centered p v - v‖ ≤ M := by
  obtain ⟨m, hm⟩ := isCompact_univ.exists_bound_of_continuousOn A.log.continuous.continuousOn
  refine ⟨m + m, fun p v => ?_⟩
  rw [show A.centered p v - v = A.log (p * angles v) - A.log p by unfold centered; abel]
  exact (norm_sub_le _ _).trans (add_le_add (hm _ (mem_univ _)) (hm _ (mem_univ _)))

end Displacement

end

/-! ### The cyclic cover of the torus -/

section

def direction (z : ℂ) : Circle := Circle.exp z.arg

theorem direction_eq {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / ‖z‖ := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw using direction_eq hw

theorem direction_mul {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    direction (v*w) = direction v * direction w := by
  apply Circle.ext
  rw [direction_eq (mul_ne_zero hv hw), Circle.coe_mul, direction_eq hv, direction_eq hw,
    norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem direction_exp (v : ℂ) : direction v.exp = Circle.exp v.im := by
  apply Circle.ext
  rw [direction_eq (Complex.exp_ne_zero _), Complex.norm_exp, Circle.coe_exp, eq_comm,
    eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)), mul_comm,
    Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

def polar (l : Circle) (z : ℂ) : T :=
  (l * Circle.exp (Real.log ‖z‖), direction z)

theorem continuousAt_polar (l : Circle) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun q : Circle × ℂ => polar q.1 q.2) (l,z) := by
  unfold polar
  apply ContinuousAt.prodMk
  · fun_prop (disch := exact norm_ne_zero_iff.mpr hz)
  · have hp : ContinuousAt (Prod.snd : Circle × ℂ → ℂ) (l,z) := continuous_snd.continuousAt
    have hc := (continuousAt_direction hz).comp hp
    exact hc

theorem polar_mul_exp (l : Circle) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    polar l (z * v.exp) = polar l z * angles v := by
  refine Prod.ext ?_ ?_
  · change l * Circle.exp (Real.log ‖z * v.exp‖) = (l * Circle.exp (Real.log ‖z‖)) * Circle.exp v.re
    rw [norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.exp_ne_zero _),
      Real.log_exp, Circle.exp_add, mul_assoc]
  · exact (direction_mul hz (Complex.exp_ne_zero v)).trans (by rw [direction_exp]; rfl)

theorem polar_one (l : Circle) : polar l 1 = (l,1) := by
  simp [polar, direction]

theorem polar_circle (l m : Circle) : polar l (m : ℂ) = (l,m) := by
  simp [polar, direction]

namespace Displacement
variable {b : T ≃ₜ T} (A : Displacement b)

/-- The lift of the torus action with radial logarithm measured from `l`. -/
def cyclic (l : Circle) (z : ℂ) : ℂ := z * (A.log (polar l z)).exp

theorem cyclic_zero (l : Circle) : A.cyclic l 0 = 0 := zero_mul _

theorem project_cyclic (l : Circle) {z : ℂ} (hz : z ≠ 0) :
    polar l (A.cyclic l z) = b (polar l z) :=
  (polar_mul_exp l hz _).trans (A.action _).symm

theorem cyclic_ne_zero (l : Circle) {z : ℂ} (hz : z ≠ 0) : A.cyclic l z ≠ 0 :=
  mul_ne_zero hz (Complex.exp_ne_zero _)

theorem inv_cyclic (l : Circle) (z : ℂ) : A.inv.cyclic l (A.cyclic l z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [cyclic_zero, cyclic_zero]
  change A.cyclic l z * Complex.exp (-A.log (b.symm (polar l (A.cyclic l z)))) = z
  rw [A.project_cyclic l hz, b.symm_apply_apply, cyclic, Complex.exp_neg,
    mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]

theorem continuous_cyclic : Continuous (fun q : Circle × ℂ => A.cyclic q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨l,z⟩
  rcases eq_or_ne z 0 with rfl | hz
  · obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Complex.continuous_exp.comp A.log.continuous).continuousOn
    rw [ContinuousAt, cyclic_zero]
    apply continuous_snd.continuousAt.tendsto.zero_mul_isBoundedUnder_le
    exact ⟨B, eventually_map.mpr (.of_forall fun p => hB _ (mem_univ _))⟩
  · exact continuous_snd.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
      (A.log.continuous.continuousAt.comp (continuousAt_polar l hz)))

theorem continuous_cyclic_fixed (l : Circle) : Continuous (A.cyclic l) := by
  have hc := A.continuous_cyclic.comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : ℂ => (l,z)))
  exact hc

def cyclicHomeo (l : Circle) : ℂ ≃ₜ ℂ where
  toFun := A.cyclic l
  invFun := A.inv.cyclic l
  left_inv := A.inv_cyclic l
  right_inv z := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [cyclic_zero, cyclic_zero]
    change A.inv.cyclic l z * (A.log (polar l (A.inv.cyclic l z))).exp = z
    rw [A.inv.project_cyclic l hz]
    change (z * Complex.exp (-A.log (b.symm (polar l z)))) * (A.log (b.symm (polar l z))).exp = z
    rw [Complex.exp_neg, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
  continuous_toFun := A.continuous_cyclic_fixed l
  continuous_invFun := A.inv.continuous_cyclic_fixed l

/-- A change of scale translates the radial logarithm by a circle element. -/
theorem cyclic_scale (l : Circle) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    A.cyclic l ((r : ℂ) * z) =
      (r : ℂ) * A.cyclic (l * Circle.exp (Real.log r)) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [cyclic_zero]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hdir : direction (r : ℂ) = 1 := by
    apply Circle.ext
    simp [direction_eq hr', Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hr']
  have hpol : polar l ((r : ℂ) * z) = polar (l * Circle.exp (Real.log r)) z := by
    apply Prod.ext
    · simp [polar, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz), Circle.exp_add, mul_assoc]
    · change direction ((r : ℂ)*z) = direction z
      rw [direction_mul hr' hz, hdir, one_mul]
  simp [cyclic, hpol, mul_assoc]

/-- Identity of germs before changing exponential coordinates. This equality is global
in the logarithm-plane coordinate and is uniform in the angular parameter. -/
theorem cyclic_exp (l : Circle) (v : ℂ) :
    A.cyclic l v.exp =
      (A.log (l,1)).exp * (A.centered (l,1) v).exp := by
  have hp : polar l v.exp = (l,1) * angles v := by
    simpa [polar_one] using polar_mul_exp l one_ne_zero v
  rw [cyclic, hp, ← Complex.exp_add, ← Complex.exp_add, centered]
  congr 1
  abel

end Displacement

end

/-! ### A Lipschitz exponential chart -/

section

/-- The coordinate `exp(z) - 1` near zero extends to a Lipschitz plane homeomorphism. -/
theorem lipschitz_exp_chart :
    ∃ (E : ℂ ≃ₜ ℂ) (K : ℝ≥0), LipschitzWith K E ∧
      ⇑E =ᶠ[𝓝 0] (fun z => Complex.exp z - 1) := by
  let f (z : ℂ) := Complex.exp z - 1
  let L := ContinuousLinearEquiv.refl ℝ ℂ
  have hd : HasStrictFDerivAt f (L : ℂ →L[ℝ] ℂ) 0 := by
    convert (Complex.hasStrictFDerivAt_exp_real 0).sub_const 1 using 1
    ext w
    simp [L]
  let B := lipschitzExtensionConstant ℂ
  have hB : 0 < B := lipschitzExtensionConstant_pos _
  let c : ℝ≥0 := (2 * B)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hB)
  obtain ⟨S, hS, h⟩ := hd.approximates_deriv_on_nhds (.inr hc)
  obtain ⟨g, hg, heq⟩ := h.lipschitzOnWith.extend_finite_dimension
  let F (z : ℂ) := z + g z
  have hF : ApproximatesLinearOn F (L : ℂ →L[ℝ] ℂ) univ (B * c) := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [lipschitzOnWith_univ]
    convert hg using 1
    ext1 z
    change z + g z - z = g z
    abel
  have hsmall : B * c < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change B * (2 * B)⁻¹ < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id, inv_one, mul_inv, mul_left_comm, mul_inv_cancel₀ hB.ne', mul_one]
    norm_num
  refine ⟨hF.toHomeomorph F (.inr hsmall), 1 + B*c, LipschitzWith.id.add hg, ?_⟩
  filter_upwards [hS] with z hz
  change z + g z = f z
  rw [← heq hz]
  change z + (f z - z) = f z
  abel

/-- Conjugate a translation by the chart and recenter its result at zero. -/
def translateInChart (E : ℂ ≃ₜ ℂ) (a : ℂ) : ℂ ≃ₜ ℂ :=
  ((E.symm.trans (Homeomorph.addRight a)).trans E).trans (Homeomorph.addRight (-E a))

theorem translateInChart_apply (E : ℂ ≃ₜ ℂ) (a w : ℂ) :
    translateInChart E a w = E (E.symm w + a) - E a := rfl

theorem continuous_translateInChart (E : ℂ ≃ₜ ℂ) :
    Continuous (fun q : ℂ × ℂ => translateInChart E q.1 q.2) := by
  simp only [translateInChart_apply]
  fun_prop

theorem continuous_translateInChart_symm (E : ℂ ≃ₜ ℂ) :
    Continuous (fun q : ℂ × ℂ => (translateInChart E q.1).symm q.2) := by
  change Continuous (fun q : ℂ × ℂ => E (E.symm (q.2 - -E q.1) - q.1))
  fun_prop

theorem translateInChart_bound (E : ℂ ≃ₜ ℂ) {K : ℝ≥0} (hK : LipschitzWith K E) (a w : ℂ) :
    ‖translateInChart E a w - w‖ ≤ (K : ℝ) * ‖a‖ + ‖E a‖ := by
  have h := hK.dist_le_mul (E.symm w + a) (E.symm w)
  simp only [dist_eq_norm, E.apply_symm_apply, add_sub_cancel_left] at h
  rw [translateInChart_apply, show E (E.symm w + a) - E a - w =
    (E (E.symm w + a) - w) - E a by abel]
  exact (norm_sub_le _ _).trans (add_le_add h le_rfl)

end

/-! ### Realizing compact families of multipliers -/

section

variable {P : Type*} [TopologicalSpace P]

/-- A parameterized plane homeomorphism whose displacement has a single bound. -/
structure BoundedFamily (P : Type*) [TopologicalSpace P] where
  map : P → ℂ ≃ₜ ℂ
  continuous_map : Continuous (fun q : P × ℂ => map q.1 q.2)
  continuous_inv : Continuous (fun q : P × ℂ => (map q.1).symm q.2)
  bound : ℝ
  le_bound : ∀ p w, ‖map p w - w‖ ≤ bound

namespace BoundedFamily

def refl : BoundedFamily P where
  map _ := Homeomorph.refl _
  continuous_map := continuous_snd
  continuous_inv := continuous_snd
  bound := 0
  le_bound _ _ := by simp

def trans (F G : BoundedFamily P) : BoundedFamily P where
  map p := (F.map p).trans (G.map p)
  continuous_map := by
    have h := G.continuous_map.comp (continuous_fst.prodMk F.continuous_map)
    exact h
  continuous_inv := by
    have h := F.continuous_inv.comp (continuous_fst.prodMk G.continuous_inv)
    exact h
  bound := G.bound + F.bound
  le_bound p w := (norm_sub_le_norm_sub_add_norm_sub _ (F.map p w) _).trans
    (add_le_add (G.le_bound _ _) (F.le_bound _ _))

/-- Near `P × {0}`, the parameterized germ is multiplication by the indicated exponential. -/
def Multiplies (F : BoundedFamily P) (a : P → ℂ) : Prop :=
  ∀ p, ∀ᶠ q : P × ℂ in 𝓝 (p,0), F.map q.1 q.2 = (a q.1).exp * q.2

theorem refl_multiplies : (refl : BoundedFamily P).Multiplies (fun _ => 0) := by
  intro p
  exact .of_forall (fun q => by simp [refl])

theorem Multiplies.trans {F G : BoundedFamily P} {a b : P → ℂ}
    (hF : F.Multiplies a) (hG : G.Multiplies b) :
    (F.trans G).Multiplies (fun p => a p + b p) := by
  intro p
  have hf : F.map p 0 = 0 := by simpa using (hF p).self_of_nhds
  have ht : Tendsto (fun q : P × ℂ => (q.1, F.map q.1 q.2)) (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa only [hf] using (continuous_fst.prodMk F.continuous_map).tendsto (p,0)
  filter_upwards [hF p, ht.eventually (hG p)] with q h₁ h₂
  change G.map q.1 (F.map q.1 q.2) = _ at h₂ ⊢
  rw [h₂, h₁, Complex.exp_add]
  ring

theorem Multiplies.exists_repeat {F : BoundedFamily P} {a : P → ℂ} (hF : F.Multiplies a)
    (n : ℕ) : ∃ G : BoundedFamily P, G.Multiplies (fun p => n • a p) := by
  induction n with
  | zero => exact ⟨refl, by simpa only [zero_smul] using (refl_multiplies (P := P))⟩
  | succ n ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨G.trans F, by simpa only [succ_nsmul] using hG.trans hF⟩

variable [CompactSpace P]

def chartTranslations (E : ℂ ≃ₜ ℂ) {K : NNReal} (hK : LipschitzWith K E)
    (a : C(P,ℂ)) : BoundedFamily P := by
  let B := isCompact_univ.exists_bound_of_continuousOn a.continuous.continuousOn
  let D := isCompact_univ.exists_bound_of_continuousOn (E.continuous.comp a.continuous).continuousOn
  have par : Continuous (fun q : P × ℂ => (a q.1,q.2)) :=
    (a.continuous.comp continuous_fst).prodMk continuous_snd
  have hf := (continuous_translateInChart E).comp par
  have hi := (continuous_translateInChart_symm E).comp par
  exact ⟨fun p => translateInChart E (a p), hf, hi, K*B.choose + D.choose, fun p w =>
    (translateInChart_bound E hK (a p) w).trans
      (add_le_add (mul_le_mul_of_nonneg_left (B.choose_spec _ (mem_univ _)) K.coe_nonneg)
        (D.choose_spec _ (mem_univ _)))⟩

theorem chartTranslations_multiplies {E : ℂ ≃ₜ ℂ} {K : NNReal} (hK : LipschitzWith K E)
    (a : C(P,ℂ)) {r : ℝ} (hr : 0 < r) (ha : ∀ p, ‖a p‖ < r)
    (hE : ∀ z, ‖z‖ < r → E z = z.exp - 1) : (chartTranslations E hK a).Multiplies a := by
  have h0 : E 0 = 0 := by simpa using hE 0 (by simpa using hr)
  intro p
  have h0' : E.symm 0 = 0 := E.symm_apply_eq.mpr h0.symm
  have hw : Continuous (fun q : P × ℂ => E.symm q.2) := E.symm.continuous.comp continuous_snd
  have hav : Continuous (fun q : P × ℂ => E.symm q.2 + a q.1) := hw.add (a.continuous.comp continuous_fst)
  have hn₁ : ∀ᶠ q : P × ℂ in 𝓝 (p,0), ‖E.symm q.2‖ < r :=
    (isOpen_lt hw.norm continuous_const).mem_nhds (by simpa [h0'] using hr)
  have hn₂ : ∀ᶠ q : P × ℂ in 𝓝 (p,0), ‖E.symm q.2 + a q.1‖ < r :=
    (isOpen_lt hav.norm continuous_const).mem_nhds (by simpa [h0'] using ha p)
  filter_upwards [hn₁,hn₂] with q hq hs
  change E (E.symm q.2 + a q.1) - E (a q.1) = (a q.1).exp * q.2
  have h := hE (E.symm q.2) hq
  rw [E.apply_symm_apply] at h
  rw [hE _ hs, hE _ (ha _), Complex.exp_add]
  linear_combination (a q.1).exp * (-h)

/-- Every continuous family of complex exponentials parametrized by a compact space
is realized near zero by a continuous family with uniformly bounded displacement. -/
theorem exists_multiplier (a : C(P,ℂ)) : ∃ F : BoundedFamily P, F.Multiplies a := by
  obtain ⟨E,K,hK,hE⟩ := lipschitz_exp_chart
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hE
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (B/r))
  have hn₀ : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hscale : B < r * (n:ℝ) := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hn) |>.trans_eq (mul_comm _ _)
  let d : C(P,ℂ) := ⟨fun p => a p / (n:ℂ), by fun_prop⟩
  have hd (p : P) : ‖d p‖ < r := by
    change ‖a p / (n:ℂ)‖ < r
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hn₀]
    exact (hB p (mem_univ _)).trans_lt hscale
  have h := chartTranslations_multiplies hK d hr hd (fun z hz => hball (mem_ball_zero_iff.mpr hz))
  obtain ⟨F,hF⟩ := h.exists_repeat n
  refine ⟨F, ?_⟩
  have heq (p : P) : n • d p = a p := by
    change n • (a p / (n:ℂ)) = a p
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn₀.ne' : (n:ℂ) ≠ 0)]
  simpa only [heq] using hF

end BoundedFamily

end

/-! ### Correction on a parameter-independent disk -/

section

namespace BoundedFamily
variable {P : Type*} [TopologicalSpace P] (F : BoundedFamily P)

theorem inverse_bound (p : P) (w : ℂ) : ‖(F.map p).symm w - w‖ ≤ F.bound := by
  simpa only [Homeomorph.apply_symm_apply, norm_sub_rev] using F.le_bound p ((F.map p).symm w)

def inChart (E : ℂ ≃ₜ ℂ) {K : NNReal} (hK : LipschitzWith K E) : BoundedFamily P where
  map p := (E.symm.trans (F.map p)).trans E
  continuous_map := by
    have hp : Continuous (fun q : P × ℂ => (q.1,E.symm q.2)) :=
      continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)
    have h := E.continuous.comp (F.continuous_map.comp hp)
    exact h
  continuous_inv := by
    have hp : Continuous (fun q : P × ℂ => (q.1,E.symm q.2)) :=
      continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)
    have h := E.continuous.comp (F.continuous_inv.comp hp)
    exact h
  bound := K * F.bound
  le_bound p w := by
    have h := hK.dist_le_mul (F.map p (E.symm w)) (E.symm w)
    simp only [dist_eq_norm, E.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (F.le_bound _ _) K.coe_nonneg)

end BoundedFamily

/-- Uniformize a germ along the zero section over a compact parameter space. -/
theorem uniform_disk_of_germ {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {s : Set (P × ℂ)} (h : ∀ p, s ∈ 𝓝 (p,0)) :
    ∃ d > (0:ℝ), ∀ p z, ‖z‖ ≤ d → (p,z) ∈ s := by
  have hint : (univ : Set P) ×ˢ {0} ⊆ interior s := by
    rintro ⟨p,z⟩ ⟨_, hz⟩
    have hz0 : z = 0 := Set.mem_singleton_iff.mp hz
    subst z
    exact mem_interior_iff_mem_nhds.mpr (h p)
  obtain ⟨U,V,_,hV,hU,h0,hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hint
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0 (mem_singleton 0)))
  exact ⟨r/2, half_pos hr, fun p z hz => interior_subset (hUV
    ⟨hU (mem_univ _), hball (mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hr)))⟩)⟩

namespace Displacement
variable {b : T ≃ₜ T} (A : Displacement b)

def centeredFamily : BoundedFamily Circle where
  map l := A.centeredHomeo (l,1)
  continuous_map := by
    have hj : Continuous (fun q : Circle × ℂ => ((q.1,(1 : Circle)),q.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have hc := A.continuous_centered.comp hj
    exact hc
  continuous_inv := by
    have hj : Continuous (fun q : Circle × ℂ => (b (q.1,1),q.2)) :=
      (b.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd
    have hc := A.inv.continuous_centered.comp hj
    exact hc
  bound := A.centered_bound.choose
  le_bound l w := A.centered_bound.choose_spec (l,1) w

/-- The cyclic lift, translated so that the value at one is the new origin. -/
def recentered (l : Circle) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.addRight 1).trans (A.cyclicHomeo l)).trans (Homeomorph.addRight (-A.cyclic l 1))

theorem recentered_apply (l : Circle) (w : ℂ) :
    A.recentered l w = A.cyclic l (w+1) - A.cyclic l 1 := rfl

theorem cyclic_one (l : Circle) : A.cyclic l 1 = (A.log (l,1)).exp := by
  simp [cyclic, polar_one]

theorem continuous_recentered : Continuous (fun q : Circle × ℂ => A.recentered q.1 q.2) := by
  simp only [recentered_apply]
  have h₁ := A.continuous_cyclic.comp (continuous_fst.prodMk
    (continuous_snd.add continuous_const) : Continuous (fun q : Circle × ℂ => (q.1,q.2+1)))
  have h₂ := A.continuous_cyclic.comp (continuous_fst.prodMk continuous_const :
    Continuous (fun q : Circle × ℂ => (q.1,(1:ℂ))))
  exact h₁.sub h₂

theorem recentered_exp (l : Circle) (v : ℂ) :
    A.recentered l (v.exp - 1) = (A.log (l,1)).exp * ((A.centered (l,1) v).exp - 1) := by
  rw [recentered_apply, sub_add_cancel, A.cyclic_exp, A.cyclic_one]
  ring

/-- There is a continuous, bounded-displacement family of coordinate changes
which straightens the translated cyclic lift on an entire parameter-independent disk. -/
theorem exists_bounded_correction :
    ∃ (C : BoundedFamily Circle) (δ : ℝ), 0 < δ ∧
      ∀ l z, ‖z‖ ≤ δ → A.recentered l ((C.map l).symm z) = z := by
  let a : C(Circle,ℂ) := ⟨fun l => A.log (l,1), A.log.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  obtain ⟨E,K,hK,hE⟩ := lipschitz_exp_chart
  obtain ⟨M,hM⟩ := BoundedFamily.exists_multiplier a
  let B := A.centeredFamily.inChart E hK
  let C := B.trans M
  have e0 : E 0 = 0 := by simpa using hE.self_of_nhds
  have ei0 : E.symm 0 = 0 := E.symm_apply_eq.mpr e0.symm
  have b0 (l : Circle) : B.map l 0 = 0 := by
    change E (A.centered (l,1) (E.symm 0)) = 0
    rw [ei0, A.centered_zero, e0]
  have near (l : Circle) : ∀ᶠ q : Circle × ℂ in 𝓝 (l,0), C.map q.1 q.2 = A.recentered q.1 q.2 := by
    have h₁ : Tendsto (fun q : Circle × ℂ => E.symm q.2) (𝓝 (l,0)) (𝓝 0) := by
      have hc : Continuous (fun q : Circle × ℂ => E.symm q.2) := E.symm.continuous.comp continuous_snd
      simpa only [ei0] using hc.tendsto (l,0)
    have hbase : Continuous (fun q : Circle × ℂ => ((q.1,(1:Circle)), E.symm q.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk (E.symm.continuous.comp continuous_snd)
    have h₂ : Tendsto (fun q : Circle × ℂ => A.centered (q.1,1) (E.symm q.2)) (𝓝 (l,0)) (𝓝 0) := by
      have hc := A.continuous_centered.comp hbase
      change Continuous (fun q : Circle × ℂ => A.centered (q.1,1) (E.symm q.2)) at hc
      simpa only [ei0, A.centered_zero] using hc.tendsto (l,0)
    have h₃ : Tendsto (fun q : Circle × ℂ => (q.1,B.map q.1 q.2)) (𝓝 (l,0)) (𝓝 (l,0)) := by
      simpa only [b0] using (continuous_fst.prodMk B.continuous_map).tendsto (l,0)
    filter_upwards [h₁.eventually hE, h₂.eventually hE, h₃.eventually (hM l)] with q hv hk hm
    change M.map q.1 (B.map q.1 q.2) = _ at hm ⊢
    rw [hm]
    change (A.log (q.1,1)).exp * E (A.centered (q.1,1) (E.symm q.2)) = _
    rw [hk, ← A.recentered_exp, ← hv, E.apply_symm_apply]
  have nearInv (l : Circle) : ∀ᶠ q : Circle × ℂ in 𝓝 (l,0),
      A.recentered q.1 ((C.map q.1).symm q.2) = q.2 := by
    have hc0 : C.map l 0 = 0 := (near l).self_of_nhds.trans (by simp [recentered_apply])
    have hci := (C.map l).symm_apply_eq.mpr hc0.symm
    have hi : Tendsto (fun q : Circle × ℂ => (q.1,(C.map q.1).symm q.2)) (𝓝 (l,0)) (𝓝 (l,0)) := by
      simpa only [hci] using (continuous_fst.prodMk C.continuous_inv).tendsto (l,0)
    filter_upwards [hi.eventually (near l)] with q hq
    exact hq.symm.trans ((C.map q.1).apply_symm_apply q.2)
  obtain ⟨δ,hδ,hfix⟩ := uniform_disk_of_germ
    (s := {q | A.recentered q.1 ((C.map q.1).symm q.2) = q.2}) nearInv
  exact ⟨C,δ,hδ,hfix⟩

end Displacement

end

/-- A torus homeomorphism homotopic to the identity has a lift whose translated
germ can be straightened throughout a fixed disk by a bounded-displacement family. -/
theorem exists_corrected_cyclic_lift (b : T ≃ₜ T) (h : (ContinuousMap.id T).Homotopic (b : C(T,T))) :
    ∃ (A : Displacement b) (C : BoundedFamily Circle) (δ : ℝ), 0 < δ ∧
      ∀ l z, ‖z‖ ≤ δ → A.recentered l ((C.map l).symm z) = z := by
  obtain ⟨A⟩ := displacement_of_homotopy b h
  obtain ⟨C,δ,hδ,hfix⟩ := A.exists_bounded_correction
  exact ⟨A,C,δ,hδ,hfix⟩

end Submission.Obl.Piccirillo__concordanceOfTorusHomotopy.CyclicLift
