import Submission.Lib.CliffordElliptic.Quasi

/-! Interior bounds for the kernel of the linearized equation. -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile
noncomputable section
namespace Submission.Lib.CliffordElliptic

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_family {K : Set E} {n : ℕ} {u : I → E → ℝ} (h : UJ K (n+1) u) :
    UJ K n (fun i => oneJet (u i)) :=
  (h.mono (Nat.le_succ _)).pair (h.diff le_rfl)

theorem UJ.bounded [FiniteDimensional ℝ F] {K : Set E} {n : ℕ} {u : I → E → F}
    (h : UJ K n u) : ∃ S : Set F, IsCompact S ∧ ∀ i, MapsTo (u i) K S := by
  obtain ⟨C,_,hC⟩ := UJ.bound h 0 (by omega)
  exact ⟨closedBall 0 C,isCompact_closedBall ..,fun i x hx => by
    simpa [mem_closedBall] using hC i x hx⟩

namespace Eqn
abbrev LinearData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  State E × Hess E × OneJet E

def correction (q : Eqn E) (d : LinearData E) :=
  -(fderiv ℝ q.A (point d.1) (0,0,0,d.2.2) (d.1.1 • d.2.1) +
    fderiv ℝ q.B (point d.1) (0,0,0,d.2.2))

variable {q : Eqn E} {U : Set E} {r : ℝ} {e t : I → ℝ} {u v : I → E → ℝ}

local instance hessBounded : IsBoundedSMul ℝ (Hess E) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Hess E)

theorem correction_sm (hq : q.Regular U r) {d : LinearData E}
    (he : d.1.1 ∈ Icc 0 r) (hx : d.1.2.1 ∈ U ∧ |d.1.2.2.2.1| ≤ 1) :
    ContDiffAt ℝ ∞ q.correction d := by
  have h := hq.sm (point d.1) hx.1 (point_ok _ he hx.2)
  have hp : ContDiffAt ℝ ∞ (fun y : LinearData E => point y.1) d :=
    (smooth_point d.1).comp d contDiffAt_fst
  have hj : ContDiffAt ℝ ∞ (fun y : LinearData E => ((0,0,0,y.2.2) : State E)) d := by
    fun_prop
  exact ((((deriv_smooth h.1).comp d hp).clm_apply hj).clm_apply
    (contDiffAt_fst.fst.smul contDiffAt_snd.fst) |>.add
    (((deriv_smooth h.2).comp d hp).clm_apply hj)).neg

theorem corrected {x : E} {t e : ℝ} {j k : OneJet E} {B D : Hess E}
    (hq : q.Regular U r) (hx : x ∈ U) (he : e ∈ Icc 0 r) (hj : |j.1| ≤ 1)
    (h : deriv (fun s => q.eval (e^2 + s^2) x t (e • j + s • k)
      (e • B + s • D)) 0 = 0) :
    q.mat (e,x,t,j) D = q.correction ((e,x,t,j),B,k) := by
  let p : State E := (e,x,t,j)
  let γ : ℝ → State E := fun s => (e^2+s^2,x,t,e • j + s • k)
  have h0 : γ 0 = point p := by simp [γ,p,point]
  have hγ : HasDerivAt γ (0,0,0,k) 0 := by
    have hi := hasDerivAt_id' (0 : ℝ)
    simpa only [γ,Pi.pow_apply,one_smul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul] using
      ((hi.pow 2).const_add (e^2)).prodMk ((hasDerivAt_const (0 : ℝ) x).prodMk
        ((hasDerivAt_const (0 : ℝ) t).prodMk ((hi.smul_const k).const_add (e • j))))
  have hB : HasDerivAt (fun s : ℝ => e • B + s • D) D 0 := by
    have hh := ((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add (e • B)
    rw [one_smul ℝ D] at hh
    exact hh
  have hs : ContDiffAt ℝ ∞ q.A (γ 0) ∧ ContDiffAt ℝ ∞ q.B (γ 0) := by
    rw [h0]
    exact hq.sm (point p) hx (point_ok _ he hj)
  have h₁ := (hs.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h₂ := (hs.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h₃ := ((h₁.clm_apply hB).add h₂).deriv.symm.trans h
  have hz : e • B + (0 : ℝ) • D = e • B := by ext a b; simp
  simp only [Function.comp_apply,h0,hz] at h₃
  change q.A (point p) D =
    -(fderiv ℝ q.A (point p) (0,0,0,k) (e • B) + fderiv ℝ q.B (point p) (0,0,0,k))
  linarith only [h₃]

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 450000 in
theorem direction (ho : IsOpen U) (hq : q.Regular U r) (h : Family U u)
    (he : ∀ i, 0 < e i ∧ e i ≤ r) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (heq : ∀ i, ∀ x ∈ U, q.eval (e i ^ 2) x (t i) (e i • oneJet (u i) x)
      (e i • dd (u i) x) = 0)
    (hv : Family U v)
    (hd : ∀ i, ∀ x ∈ U, deriv (fun s => q.eval (e i ^ 2 + s^2) x (t i)
      (e i • oneJet (u i) x + s • oneJet (v i) x)
      (e i • dd (u i) x + s • dd (v i) x)) 0 = 0)
    (n : ℕ) : ∀ K, IsCompact K → K ⊆ U → UJ K n v := by
  apply bootstrap (A := q.principal e t u) ho hv.sm
  intro K hk hs m hm h'
  have hu := solution ho hq h he ht heq (m+2) K hk hs
  have hep (i) : e i ∈ Icc 0 r := ⟨(he i).1.le,(he i).2⟩
  obtain ⟨S,hS,hM,hp⟩ := arg_compact h ht hk hs
  have hj : UJ K m (fun i => args (u i) (t i)) :=
    (UJ.fixed I m hk (fun _ _ => contDiffAt_id)).pair
      ((UJ.param K m isCompact_Icc ht).pair (jet_family (hu.mono (by omega))))
  have hc : IsCompact (Icc 0 r ×ˢ S) := isCompact_Icc.prod hS
  have hstate := (UJ.param K m isCompact_Icc hep).pair hj
  have hmat : UJ (Icc 0 r ×ˢ S) m (fun _ : I => q.mat) :=
    UJ.fixed I m hc (fun p hp' => (mat_sm hq hp'.1 (hp _ hp'.2)).1)
  refine ⟨principal_uniform hq h he ht hk hs,
    J_wt (UJ.comp hstate hmat (fun i _ hx => ⟨hep i,hM i hx⟩)) v,?_⟩
  have hdd : UJ K m (fun i => dd (u i)) :=
    (hu.diff (m := m+1) le_rfl).diff le_rfl
  obtain ⟨T,hT,hT'⟩ := UJ.bounded hdd
  obtain ⟨V,hV,hV'⟩ := UJ.bounded (jet_family (n := 2) (hv.sm K hk hs))
  have hcorr : UJ ((Icc 0 r ×ˢ S) ×ˢ T ×ˢ V) m (fun _ : I => q.correction) :=
    UJ.fixed I m (hc.prod (hT.prod hV)) (fun d h' =>
      correction_sm hq h'.1.1 (hp _ h'.1.2))
  apply (wt_comp hm ((J_wt hstate v).pair ((J_wt hdd v).pair (J_jet hm h')))
    hcorr (fun i _ hx => ⟨⟨hep i,hM i hx⟩,hT' i hx,hV' i hx⟩)).congr
  intro i x hx
  filter_upwards [ho.mem_nhds (hs hx)] with y hy
  exact corrected hq hy (hep i) (h.small i y hy) (hd i y hy)

end Eqn
end Submission.Lib.CliffordElliptic
