-- Adapted from this LOT tree, o058/x0145 at 40459ed, LocalLinear.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalCylinder
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorModulus
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.InteriorAbsorption

/-! # Interior bounds for a subcritical linear perturbation -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Real Function Filter
open scoped Topology

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniform control of a field and its short time increments on a set. -/
structure QuarterOn {Z : Type*} [NormedAddCommGroup Z] (f : ℝ → Z) (S : Set ℝ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  size : ∀ t ∈ S, ‖f t‖ ≤ a
  incr : ∀ t ∈ S, ∀ s ∈ S, |t-s| ≤ 1 → ‖f t-f s‖ ≤ a*|t-s|^(1/4:ℝ)

variable {Z : Type*} [NormedAddCommGroup Z] {S S' : Set ℝ}

theorem QuarterOn.mono {f : ℝ → Z} {a b : ℝ} (hf : QuarterOn f S a) (sub : S' ⊆ S) (h : a ≤ b) :
    QuarterOn f S' b := ⟨hf.nonneg.trans h,fun t ht => (hf.size t (sub ht)).trans h,
  fun t ht s hs hd => (hf.incr t (sub ht) s (sub hs) hd).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem QuarterOn.map {f : ℝ → X} {a : ℝ} (hf : QuarterOn f S a) (L : X →L[ℝ] Y) :
    QuarterOn (fun t => L (f t)) S (‖L‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.nonneg,fun t ht => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hf.size t ht) (norm_nonneg _)),?_⟩
  intro t ht s hs h
  rw [← L.map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.incr t ht s hs h) (norm_nonneg _))

theorem QuarterOn.add {f g : ℝ → Z} {a b : ℝ} (hf : QuarterOn f S a) (hg : QuarterOn g S b) :
    QuarterOn (fun t => f t+g t) S (a+b) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun t ht => (norm_add_le _ _).trans (add_le_add (hf.size t ht) (hg.size t ht)),?_⟩
  intro t ht s hs h
  rw [show f t+g t-(f s+g s) = (f t-f s)+(g t-g s) by abel,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.incr t ht s hs h) (hg.incr t ht s hs h))

theorem QuarterOn.apply {K : ℝ → X →L[ℝ] Y} {f : ℝ → X} {a b : ℝ}
    (hK : QuarterOn K S a) (hf : QuarterOn f S b) : QuarterOn (fun t => K t (f t)) S (2*a*b) := by
  have ha := hK.nonneg
  have hb := hf.nonneg
  refine ⟨by positivity,fun t ht => ?_,?_⟩
  · have e := ((K t).le_opNorm _).trans (mul_le_mul (hK.size t ht) (hf.size t ht) (norm_nonneg _) ha)
    linarith only [e,mul_nonneg ha hb]
  intro t ht s hs h
  rw [show K t (f t)-K s (f s) = (K t-K s) (f t)+K s (f t-f s) by simp [sub_apply,map_sub]]
  have a' := ((K t-K s).le_opNorm _).trans (mul_le_mul (hK.incr t ht s hs h) (hf.size t ht) (norm_nonneg _) (by positivity))
  have b' := ((K s).le_opNorm _).trans (mul_le_mul (hK.size s hs) (hf.incr t ht s hs h) (norm_nonneg _) ha)
  exact (norm_add_le _ _).trans ((add_le_add a' b').trans_eq (by ring))

theorem low_quarter_on (J T : X →L[ℝ] Y) (L : X →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {m : ℝ} (hm : 0 ≤ m) :
    ∃ A ≥ (0:ℝ), ∀ (S : Set ℝ), Convex ℝ S → ∀ (x : ℝ → X) (f : ℝ → Y) {R : ℝ},
      0 ≤ R → (∀ t ∈ S, ‖x t‖ ≤ R) → (∀ t ∈ S, ‖f t‖ ≤ m*R) →
      Solves J T x f → QuarterOn (fun t => L (x t)) S (A*R) := by
  let V := ‖T‖+m
  let P := (8*C*V)^(1/4:ℝ)
  have hV : 0 ≤ V := add_nonneg (norm_nonneg _) hm
  refine ⟨max ‖L‖ P,le_max_of_le_left (norm_nonneg _),?_⟩
  intro S hS x f R hR xr fm flow
  refine ⟨mul_nonneg (le_max_of_le_left (norm_nonneg _)) hR,fun t ht =>
    (L.le_opNorm _).trans (mul_le_mul (le_max_left ..) (xr t ht) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))),?_⟩
  intro t ht s hs _
  have vel (v : ℝ) (hv : v ∈ S) : ‖-(T (x v)+f v)‖ ≤ V*R := by
    rw [norm_neg,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (xr v hv) (norm_nonneg _))) (fm v hv))
  have d : ‖J (x t-x s)‖ ≤ V*R*|t-s| := by
    rw [map_sub]
    simpa only [Real.norm_eq_abs] using hS.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (flow a).hasDerivWithinAt) vel hs ht
  exact (InteriorModulus.field_increment J L hC hV interp hR (abs_nonneg _) (xr t ht) (xr s hs) d).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ P) hR) (by positivity))

private theorem low_at_scale (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {z : X} {R h : ℝ} (hh : 0 < h)
    (val : ‖J z‖ ≤ U) (hz : ‖z‖ ≤ R) :
    ‖L z‖ ≤ ‖L‖*h⁻¹+(C*U)^(1/4:ℝ)*R*h^(1/4:ℝ) := by
  have hr := (norm_nonneg _).trans hz
  rcases le_total R h⁻¹ with le|le
  · exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz.trans le) (norm_nonneg _))).trans
      (le_add_of_nonneg_right (by positivity))
  have eh : 1 ≤ R*h := (inv_le_iff_one_le_mul₀ hh).mp le
  have h4 (a : ℝ) (ha : 0 ≤ a) : (a^(1/4:ℝ))^4 = a := by
    simpa only [Nat.cast_ofNat,one_div] using Real.rpow_inv_natCast_pow ha (by decide : 4 ≠ 0)
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hh.le)))
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,h4 _ (mul_nonneg hC hU),h4 _ hh.le]
  calc
    _ ≤ C*U*R^3 := (interp z).trans (mul_le_mul (mul_le_mul_of_nonneg_left val hC)
      (pow_le_pow_left₀ (norm_nonneg _) hz 3) (by positivity) (by positivity))
    _ ≤ C*U*R^3*(R*h) := le_mul_of_one_le_right (by positivity) eh
    _ = _ := by ring

/-- A weak field bound suffices for an interior graph bound for the linearized
equation. The bound is uniform over the family of paths and coefficients. -/
theorem LocalCylinder.linear_center {J T : X →L[ℝ] Y} (op : LocalCylinder J T) (L : X →L[ℝ] W)
    {C k G U : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) :
    ∃ N : ℝ, ∀ (x : ℝ → X) (K : ℝ → W →L[ℝ] Y) (g : ℝ → Y), Continuous x →
      Continuous K → Continuous g → (∀ t, |t| ≤ 1 → ‖J (x t)‖ ≤ U) →
      QuarterOn K (Icc (-1) 1) k → QuarterOn g (Icc (-1) 1) G →
      Solves J T x (fun t => K t (L (x t))+g t) → ‖x 0‖ ≤ N := by
  let m := k*‖L‖+G
  have hm : 0 ≤ m := by dsimp [m]; positivity
  obtain ⟨A,hA,low⟩ := low_quarter_on J T L hC interp hm
  let H := 2*k*A+G
  let l := (C*U)^(1/4:ℝ)
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let B := 1+2*U+4*k*‖L‖+4*G
  let D := 4*k*l+8*H
  obtain ⟨N,absorb⟩ := InteriorAbsorption.center_bound (A := B) (K := D) (α := 1/4)
    (by dsimp [D]; positivity) (by dsimp [B]; positivity) (by norm_num)
  refine ⟨N,?_⟩
  intro x K g cx cK cg ju qK qg flow
  let f (t : ℝ) := K t (L (x t))+g t
  have cf : Continuous f := (cK.clm_apply (L.continuous.comp cx)).add cg
  let u (s : ℝ) := 1+‖x s‖
  have u1 s : 1 ≤ u s := le_add_of_nonneg_right (norm_nonneg _)
  have est := absorb u (continuous_const.add cx.norm) u1
  suffices u 0 ≤ N by dsimp [u] at this; linarith
  apply est
  intro t h R hh hh1 hR inner
  let S := Icc (t-h) (t+h)
  have inside (s : ℝ) : s ∈ S ↔ |s-t| ≤ h := by
    change (t-h ≤ s ∧ s ≤ t+h) ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have tin : t ∈ S := (inside t).mpr (by simpa using hh.le)
  have sub : S ⊆ Icc (-1) 1 := fun s hs => abs_le.mp (inner s ((inside s).mp hs)).1
  have xr (s : ℝ) (hs : s ∈ S) : ‖x s‖ ≤ R := by
    have e := (inner s ((inside s).mp hs)).2
    dsimp [u] at e
    linarith
  have hr := zero_le_one.trans hR
  have fm (s : ℝ) (hs : s ∈ S) : ‖f s‖ ≤ m*R := by
    have lz := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (xr s hs) (norm_nonneg _))
    have prod := ((K s).le_opNorm _).trans (mul_le_mul (qK.size s (sub hs)) lz (norm_nonneg _) hk)
    have e := (norm_add_le _ _).trans (add_le_add prod (qg.size s (sub hs)))
    dsimp only [f,m]
    nlinarith only [e,mul_le_mul_of_nonneg_left hR hG]
  have qL := low S (convex_Icc ..) x f hr xr fm flow
  have qf : QuarterOn f S (H*R) := (((qK.mono sub le_rfl).apply qL).add (qg.mono sub le_rfl)).mono
    Subset.rfl (by dsimp [H]; nlinarith only [mul_le_mul_of_nonneg_left hR hG])
  have v := low_at_scale J L hC hU interp hh (ju t (abs_le.mpr (sub tin))) (xr t tin)
  have fg := (norm_add_le _ _).trans (add_le_add (((K t).le_opNorm _).trans
    (mul_le_mul (qK.size t (sub tin)) v (norm_nonneg _) hk)) (qg.size t (sub tin)))
  have e := op.estimate x f cf flow hh hU (M := k*(‖L‖*h⁻¹+l*R*h^(1/4:ℝ))+G) (by positivity)
    (mul_nonneg hH hr) (fun s hs => ju s (inner s hs).1) fg (fun s hs =>
      qf.incr t tin s ((inside s).mpr ((abs_sub_comm s t) ▸ hs)) (hs.trans hh1))
  dsimp only [u,B,D]
  have ih := inv_nonneg.mpr hh.le
  nlinarith only [e,mul_nonneg hk (norm_nonneg L),mul_nonneg hG ih,ih,hU]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
