import Submission.Obl.Clifford__collarJetBounds.RimWeight.Control

/-! # Rescaling the height row of the symbol -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordCollarForm Submission.Lib.CliffordSamples
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimWeight
open Submission.Lib

variable {L : Law} {p o : Point} {V W u : Profile} {n : ℕ}
  {l t B r d K R : ℝ} {w : Word}

variable {α : Type} {f : Filter α} {z : α → Args} {a : Args} {C : α → ℝ}

theorem all_compact {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    {P : α → Y → Prop} (h : ∀ y ∈ s, ∀ᶠ x in f ×ˢ 𝓝 y, P x.1 x.2) :
    ∀ᶠ x in f, ∀ y ∈ s, P x y := by
  have ht : ∀ᶠ x in f ×ˢ 𝓝ˢ s, P x.1 x.2 := hs.mem_prod_nhdsSet_of_forall h
  exact ht.curry.mono fun _ hx => hx.self_of_nhdsSet

theorem bounded {g : α → ℝ} {c : ℝ} (h : Tendsto g f (𝓝 c)) (hC : Tendsto C f atTop) :
    ∀ᶠ y in f, |g y| ≤ C y := by
  filter_upwards [h.abs.eventually (gt_mem_nhds (lt_add_one |c|)),
    hC.eventually_ge_atTop (|c|+1)] with y hy hy' using (le_of_lt hy).trans hy'

theorem lower {g : α → ℝ} {c : ℝ} (h : Tendsto g f (𝓝 c)) (hc : 0 < c)
    (hC : Tendsto C f atTop) : ∀ᶠ y in f, 1 ≤ C y * g y := by
  filter_upwards [hC.inv_tendsto_atTop.eventually_lt h hc,hC.eventually_gt_atTop 0] with y hy hy'
  rw [← div_le_iff₀' hy',one_div]
  exact le_of_lt hy

def rad (z : Args) := Real.sqrt (factor z)

/-- The congruence by diag(1,…,1,√(4ls)) gives the original principal form. -/
def model (L : Law) (z : Args) : Form :=
  Matrix.of fun i j =>
    match i,j with
    | none, none => L.normal z
    | none, some k | some k, none => rad z * L.mixed k z
    | some i, some j => L.spatial i j z

def symbol (L : Law) (z : Args) : Form := Matrix.of (L.entry z)

theorem model_eq (L : Law) (a : Args) (ha : 0 ≤ factor a) (x : I → ℝ) :
    quad (model L a) (scaled (rad a) x) = quad (symbol L a) x := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  delta symbol Law.entry
  cases i <;> cases j <;> simp only [scaled,model,Matrix.of_apply]
  · rw [show factor a = (rad a)^2 from (Real.sq_sqrt ha).symm]
    ring
  · rw [show factor a = (rad a)^2 from (Real.sq_sqrt ha).symm]
    ring
  · rw [show factor a = (rad a)^2 from (Real.sq_sqrt ha).symm]
    ring

theorem model_pos (h : CliffordRim.Regular L o) (ht : t ∈ Icc (0:ℝ) 1) (v : I → ℝ)
    (hv : v ≠ 0) : 0 < quad (model L (o,0,t,0)) v := by
  let x : X := fun i => v (some i)
  have hform : quad (model L (o,0,t,0)) v =
      L.normal (o,0,t,0) * v none ^ 2 + ∑ i, ∑ j, L.spatial i j (o,0,t,0) * x i * x j := by
    delta quad model rad factor
    simp [x,sq,mul_assoc]
  rw [hform]
  by_cases hx : x = 0
  · have hn : v none ≠ 0 := by
      intro hn
      apply hv
      funext i
      cases i with
      | none => exact hn
      | some i => exact congrFun hx i
    rw [hx]
    simpa using mul_pos (h.normal_pos t ht) (sq_pos_of_ne_zero hn)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (h.normal_pos t ht).le (sq_nonneg _))
    (h.space_pos t ht x hx)

theorem model_cont (h : CliffordRim.Regular L o) (ht : t ∈ Icc (0:ℝ) 1) (i j : I) :
    ContinuousAt (fun a => model L a i j) (o,0,t,0) := by
  obtain ⟨hs,hm,hn,_⟩ := (h.coeff t ht).self_of_nhds
  have hr : Continuous rad := by delta rad factor; fun_prop
  cases i <;> cases j
  · exact hn.continuousAt
  · exact hr.continuousAt.mul (hm _).continuousAt
  · exact hr.continuousAt.mul (hm _).continuousAt
  · exact (hs _ _).1.continuousAt

theorem scale_bound {A : Form} (h : ∀ v ∈ Metric.sphere (0 : I → ℝ) 1, 1 ≤ B * quad A v)
    (v : I → ℝ) : ‖v‖^2 ≤ B * quad A v := by
  by_cases he : v = 0
  · delta quad; simp [he]
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr he
  have hi := h (‖v‖⁻¹ • v) (by simp [norm_smul,hv.ne'])
  apply (le_mul_of_one_le_right (sq_nonneg ‖v‖) hi).trans
  apply le_of_eq
  rw [mul_left_comm]
  delta quad
  simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp

theorem elliptic (h : CliffordRim.Regular L o) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : Tendsto z f (𝓝 (o,0,t,0))) (hC : Tendsto C f atTop) :
    ∀ᶠ y in f, ∀ x, ‖x‖^2 ≤ C y * quad (model L (z y)) x := by
  suffices hh : ∀ᶠ y in f, ∀ v ∈ Metric.sphere (0 : I → ℝ) 1,
      1 ≤ C y * quad (model L (z y)) v from hh.mono fun _ hy => scale_bound hy
  apply all_compact (isCompact_sphere _ _)
  intro v hv
  have hn : v ≠ 0 := by intro he; simp [he] at hv
  refine lower ?_ (model_pos h ht v hn) (hC.comp tendsto_fst)
  delta quad
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have he (k : I) : Tendsto (fun y : α × (I → ℝ) => y.2 k) (f ×ˢ 𝓝 v) (𝓝 (v k)) :=
    ((continuous_apply k).tendsto v).comp tendsto_snd
  exact ((((model_cont h ht i j).tendsto.comp hz).comp tendsto_fst).mul (he i)).mul (he j)

end Submission.Obl.Clifford__collarJetBounds.RimWeight
