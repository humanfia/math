-- Adapted from o003/x0014, bdcb655, Submission/Obl/Disk__nontrivialFundamentalGroup/CompactPrimitive.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive

/-!
# A relative primitive with compact midpoint support

A closed three-form on a square with zero tangential boundary values has a
primitive relative to the square whenever its last one-dimensional
obstruction on the spatial variables has a scalar primitive. For forms
supported in a ball in the midpoint variables, a straight segment from an
exterior midpoint gives such a primitive with the same support.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive

open Set Filter Topology NormedSpace ContinuousAlternatingMap
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CylinderForms
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.IntervalPrimitive
open scoped ContDiff

noncomputable section

variable {M X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

def outside (M : Type*) [NormedAddCommGroup M] (R : ℝ) : Set M := {m | R < ‖m‖}

omit [NormedSpace ℝ M] in
theorem open_outside (R : ℝ) : IsOpen (outside M R) := isOpen_lt continuous_const continuous_norm

theorem preconnected_outside (hM : 1 < Module.rank ℝ M) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (outside M R) := by
  let f (w : ℝ × M) := w.1 • w.2
  have he : f '' (Ioi R ×ˢ Metric.sphere (0 : M) 1) = outside M R := by
    ext m
    constructor
    · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
      have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
      change R < ‖r • u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hR.trans hr.le), hu', mul_one]
      exact hr
    · intro hm
      change R < ‖m‖ at hm
      have hn : m ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hR hm)
      refine ⟨(‖m‖,normalize m), ⟨hm, ?_⟩, norm_smul_normalize m⟩
      simpa [Metric.mem_sphere] using norm_normalize_eq_one_iff.mpr hn
  rw [← he]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere hM (0:M) 1)).image f
    (continuous_fst.smul continuous_snd).continuousOn

/-- Contract the midpoint to the fixed exterior anchor, keeping the chord. -/
def fromAnchor (m₀ : M) (w : ℝ × M × X) : M × X :=
  (m₀ + w.1 • (w.2.1 - m₀),w.2.2)

theorem smooth_fromAnchor (m₀ : M) : ContDiff ℝ ∞ (fromAnchor (X := X) m₀) := by
  unfold fromAnchor; fun_prop

def scalar (m₀ : M) (a : Form (M × X) 1) : Form (M × X) 0 := primitive (fromAnchor m₀) a

theorem regular_scalar (m₀ : M) {S : Set X} {a : Form (M × X) 1}
    (ha : Regular a (univ ×ˢ S)) : Regular (scalar m₀ a) (univ ×ˢ S) := by
  intro z hz
  apply smooth_primitive (fun _ _ ↦ (smooth_fromAnchor m₀).contDiffAt)
  exact fun _ _ ↦ ha _ ⟨trivial,hz.2⟩

theorem extDeriv_scalar (m₀ : M) {S : Set X} {a : Form (M × X) 1}
    (ha : Regular a (univ ×ˢ S)) (hc : Closed a (univ ×ˢ S))
    (h₀ : ∀ x ∈ S, a (m₀,x) = 0) : EqOn (extDeriv (scalar m₀ a)) a (univ ×ˢ S) := by
  intro z hz
  have h := extDeriv_primitive (H := fromAnchor m₀) (a := a) (x := z)
    (fun _ _ ↦ (smooth_fromAnchor m₀).contDiffAt) (fun _ _ ↦ ha _ ⟨trivial,hz.2⟩)
    (fun _ _ ↦ hc _ ⟨trivial,hz.2⟩)
  have e₁ : (fun y : M × X ↦ fromAnchor m₀ (1,y)) = id := by
    funext y
    simp [fromAnchor, add_comm m₀]
  have e₀ : (fun y : M × X ↦ fromAnchor m₀ (0,y)) = (fun y ↦ (m₀,y.2)) := by
    funext y; simp [fromAnchor]
  rw [e₁,e₀,pull_eq_zero (f := fun y : M × X ↦ (m₀,y.2)) (x := z) (h₀ _ hz.2),sub_zero] at h
  refine h.trans ?_
  unfold pull
  rw [fderiv_id]
  rfl

theorem fderiv_zero_of_extDeriv_zero {b : Form X 0} {x : X} (h : extDeriv b x = 0) :
    fderiv ℝ b x = 0 := by
  ext v w
  have hv := congrArg (fun A : Covectors X 1 ↦ A (fun _ ↦ v)) h
  change alternatizeUncurryFin (fderiv ℝ b x) (fun _ ↦ v) = 0 at hv
  rw [alternatizeUncurryFin_apply, Fin.sum_univ_one] at hv
  simp only [_root_.zero_apply]
  change ((fderiv ℝ b x) v) w = 0
  simpa only [Fin.val_zero, pow_zero, one_zsmul, Subsingleton.elim (Fin.removeNth 0 (fun _ : Fin 1 ↦ v)) w] using hv

theorem scalar_support (hM : 1 < Module.rank ℝ M) {R : ℝ} (hR : 0 ≤ R)
    {m₀ : M} (hm₀ : m₀ ∈ outside M R) {S : Set X} {a : Form (M × X) 1}
    (ha : Regular a (univ ×ˢ S)) (hc : Closed a (univ ×ˢ S)) (hsupp : EqOn a 0 (outside M R ×ˢ S)) :
    EqOn (scalar m₀ a) 0 (outside M R ×ˢ S) := by
  intro z hz
  let g (m : M) := scalar m₀ a (m,z.2)
  have hs (m : M) : ContDiffAt ℝ ∞ (scalar m₀ a) (m,z.2) := regular_scalar m₀ ha _ ⟨trivial,hz.2⟩
  have hg (m : M) : ContDiffAt ℝ ∞ g m :=
    (hs m).comp m (f := fun m ↦ (m,z.2)) (contDiffAt_id.prodMk contDiffAt_const)
  have hd : EqOn (fderiv ℝ g) 0 (outside M R) := by
    intro m hm
    have h1 := extDeriv_scalar m₀ ha hc (fun x hx ↦ hsupp ⟨hm₀,hx⟩) (x := (m,z.2)) ⟨trivial,hz.2⟩
    have h0 := fderiv_zero_of_extDeriv_zero (h1.trans (hsupp ⟨hm,hz.2⟩))
    change fderiv ℝ (scalar m₀ a ∘ fun m ↦ (m,z.2)) m = 0
    rw [fderiv_comp (f := fun v : M ↦ (v,z.2)) (g := scalar m₀ a) m ((hs m).differentiableAt (by simp))
      ((contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ ∞ (fun v : M ↦ (v,z.2)) m).differentiableAt (by simp)),h0]
    rfl
  have he := (open_outside (M := M) R).is_const_of_fderiv_eq_zero (preconnected_outside hM hR)
    (fun m _ ↦ ((hg m).differentiableAt (by simp)).differentiableWithinAt) hd hz.1 hm₀
  refine he.trans ?_
  apply primitive_zero
  intro t _
  simpa [fromAnchor] using (hsupp (x := (m₀,z.2)) ⟨hm₀,hz.2⟩)

/-- Vanishing of the two pairs of tangential traces on the boundary square. -/
structure ZeroFaces (a : Form (ℝ × ℝ × X) k) (S : Set X) : Prop where
  first : ∀ c : ℝ, c = 0 ∨ c = 1 → EqOn (trace c a) 0 (band S)
  second : ∀ c : ℝ, c = 0 ∨ c = 1 → EqOn (pull (cylinder (Prod.mk c)) a) 0 (band S)

def endIntegral (a : Form (ℝ × X) (k+1)) : Form X k := trace 1 (integrate a)

theorem regular_endIntegral {a : Form (ℝ × X) (k+1)} {S : Set X} (ha : Regular a (band S)) :
    Regular (endIntegral a) S :=
  fun x hx ↦ smooth_trace (regular_integrate ha (1,x) ⟨by simp,hx⟩)

theorem closed_endIntegral {a : Form (ℝ × X) (k+1)} {S : Set X} (ha : Regular a (band S))
    (hc : Closed a (band S)) (h₀ : EqOn (trace 0 a) 0 S) (h₁ : EqOn (trace 1 a) 0 S) :
    Closed (endIntegral a) S := by
  intro x hx
  have hz : ((1:ℝ),x) ∈ band S := ⟨by simp,hx⟩
  change extDeriv (trace 1 (integrate a)) x = 0
  rw [extDeriv_trace (regular_integrate ha _ hz)]
  exact (congrArg (fun v : Covectors (ℝ × X) (k+1) ↦ v.compContinuousLinearMap
    (fderiv ℝ (Prod.mk (1:ℝ)) x)) (extDeriv_integrate ha hc h₀ hz)).trans (h₁ hx)

theorem endIntegral_zero {a : Form (ℝ × X) (k+1)} {U : Set X} (ha : EqOn a 0 (band U)) :
    EqOn (endIntegral a) 0 U := by
  intro x hx
  exact pull_eq_zero (integrate_zero (z := (1,x)) (by simp) (fun t ht ↦ ha ⟨ht,hx⟩))

theorem endIntegral_face {a : Form (ℝ × ℝ × X) (k+1)} {S : Set X}
    (ha : Regular a (band (band S))) (hf : ZeroFaces a S) (c : ℝ) (hc : c = 0 ∨ c = 1) :
    EqOn (trace c (endIntegral a)) 0 S := by
  intro x hx
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  have h := integrate_on_face (f := Prod.mk c) (contDiff_const.prodMk contDiff_id)
    (S := S) (T := band S) (fun _ hy ↦ ⟨hcI,hy⟩) ha (hf.second c hc) (x := (1,x)) ⟨by simp,hx⟩
  change pull (Prod.mk c) (trace 1 (integrate a)) x = 0
  rw [trace_face (f := Prod.mk c) (a := integrate a) (contDiff_const.prodMk contDiff_id)]
  exact pull_eq_zero h

/-- A square-relative closed three-form with bounded support in the
midpoint variables has a square-relative primitive with the same bound. -/
theorem exists_relative_primitive (hM : 1 < Module.rank ℝ M)
    {S : Set X} (hS : UniqueDiffOn ℝ S) {R : ℝ} (hR : 0 ≤ R) {m₀ : M} (hm₀ : m₀ ∈ outside M R)
    {a : Form (ℝ × ℝ × M × X) 3} (ha : Regular a (band (band (univ ×ˢ S))))
    (hc : Closed a (band (band (univ ×ˢ S)))) (hf : ZeroFaces a (univ ×ˢ S))
    (hsupp : EqOn a 0 (band (band (outside M R ×ˢ S)))) :
    ∃ B : Form (ℝ × ℝ × M × X) 2,
      Regular B (band (band (univ ×ˢ S))) ∧ EqOn (extDeriv B) a (band (band (univ ×ˢ S))) ∧
      ZeroFaces B (univ ×ˢ S) ∧ EqOn B 0 (band (band (outside M R ×ˢ S))) := by
  let A := univ (α := M) ×ˢ S
  let U := outside M R ×ˢ S
  have hU : UniqueDiffOn ℝ U := (open_outside R).uniqueDiffOn.prod hS
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_univ.prod hS
  have hUA : U ⊆ A := prod_mono_left (subset_univ _)
  let b := endIntegral a
  have hb : Regular b (band A) := regular_endIntegral ha
  have hbc : Closed b (band A) := closed_endIntegral ha hc (hf.first 0 (Or.inl rfl)) (hf.first 1 (Or.inr rfl))
  have hbf (t : ℝ) (ht : t = 0 ∨ t = 1) : EqOn (trace t b) 0 A := endIntegral_face ha hf t ht
  have hbU : EqOn b 0 (band U) := endIntegral_zero hsupp
  let c := endIntegral b
  have hc' : Regular c A := regular_endIntegral hb
  have hcc : Closed c A := closed_endIntegral hb hbc (hbf 0 (Or.inl rfl)) (hbf 1 (Or.inr rfl))
  have hcU : EqOn c 0 U := endIntegral_zero hbU
  let F := scalar m₀ c
  have hF : Regular F A := regular_scalar m₀ hc'
  have hdF : EqOn (extDeriv F) c A := extDeriv_scalar m₀ hc' hcc (fun x hx ↦ hcU ⟨hm₀,hx⟩)
  have hFU : EqOn F 0 U := scalar_support hM hR hm₀ hc' hcc hcU
  let Q := relative b F
  have hQ : Regular Q (band A) := regular_relative hb hF
  have hdQ : EqOn (extDeriv Q) b (band A) := extDeriv_relative hb hF hbc (hbf 0 (Or.inl rfl))
  have hQf (t : ℝ) (ht : t = 0 ∨ t = 1) : EqOn (trace t Q) 0 A := by
    rcases ht with rfl | rfl
    · exact bottom_relative hb hF (hbf 0 (Or.inl rfl))
    · exact top_relative hF hdF
  have hQU : EqOn Q 0 (band U) := relative_zero hU (fun x hx ↦ hF x (hUA hx)) hFU hbU
  refine ⟨relative a Q, regular_relative ha hQ, extDeriv_relative ha hQ hc (hf.first 0 (Or.inl rfl)), ⟨?_, ?_⟩, ?_⟩
  · rintro _ (rfl | rfl)
    · exact bottom_relative ha hQ (hf.first 0 (Or.inl rfl))
    · exact top_relative hQ hdQ
  · intro t ht
    have htI : t ∈ Icc (0:ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact relative_on_face (a := a) (b := Q) (S := A) (T := band A) (f := Prod.mk t) hA (contDiff_const.prodMk contDiff_id) (fun _ hx ↦ ⟨htI,hx⟩)
      ha hQ (hf.second t ht) (hQf t ht)
  · exact relative_zero (uniqueDiff_band hU) (fun x hx ↦ hQ x ⟨hx.1,hUA hx.2⟩) hQU hsupp

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.CompactPrimitive
