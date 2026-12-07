import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreB2
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAC3
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Chart
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B2Man

/-!
# The analytic core without the compatibility hypothesis

`act_glued` is `SysACT` (proved as `Sys.act` in `Sys/CoreB2.lean`) without the hypothesis
`P.Compatible`. Given any `P : QOp A N`, `Glued.glue P` is a new quasilinear operator whose chart
expression in chart `i` is, at `x` in the source of chart `i`,

  `(glue P).loc i u α x = ∑ k, σ_k(x)² · P.loc k u α x`     (`Glued.glue_loc`, `u` smooth),

which does not depend on `i`, so `glue P` is compatible (`Glued.glue_compatible`), and its glued
operator is `P.op` on smooth tuples (`Glued.glue_op`, by `∑ σ_i² = 1`). The coefficients are
obtained by the chain rule through the transition maps (`Glued.chain1`, `Glued.chain2`): with
`z = ch i x`, `J^f_c = ∂_c (tr k i)^f (tr i k z)` (`Jm`) and `K^f_{ce} = ∂_c ∂_e (tr k i)^f (tr i k z)`
(`Km`),

  `a'_i z U f g = ∑ k, σ_k² ∑_{c,e} a_k(tr i k z, U) c e J^f_c J^g_e`,
  `b'_i z U Q α = ∑ k, σ_k² (∑_{c,e} a_k c e ∑_f Q α f K^f_{ce} + b_k(tr i k z, U, Q J) α)`.

The `k`-th terms vanish near the points outside the support of `σ_k`, and are smooth near the
points of the support (which lies in the source of chart `k`), so `a'`, `b'` are smooth
(`Glued.term_smooth`). `a'` is symmetric, and positive definite since some `σ_k(x) ≠ 0` and the
Jacobian of a transition map is invertible (`Glued.Jm_inj`).
-/

open Set Filter Topology
open scoped ContDiff

universe u

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace Glued

set_option linter.unusedSectionVars false

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

/-- The Jacobian entries `J^f_c(z) = ∂_c (tr k i)^f` at `tr i k z`. -/
noncomputable def Jm (i k : A.ι) (z : Rn d) (f c : Fin d) : ℝ :=
  fderiv ℝ (A.tr k i) (A.tr i k z) (eb c) f

/-- The second derivatives `K^f_{ce}(z) = ∂_c ∂_e (tr k i)^f` at `tr i k z`. -/
noncomputable def Km (i k : A.ι) (z : Rn d) (f c e : Fin d) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (A.tr k i) y (eb e)) (A.tr i k z) (eb c) f

/-- The glued principal coefficient in chart `i`. -/
noncomputable def ga (P : QOp A N) (i : A.ι) (z : Rn d) (U : Fin N → ℝ) (f g : Fin d) : ℝ :=
  ∑ k, A.σ k ((A.ch i).symm z) ^ 2 *
    ∑ c, ∑ e, P.a k (A.tr i k z) U c e * Jm A i k z f c * Jm A i k z g e

/-- The glued lower-order term in chart `i`. -/
noncomputable def gb (P : QOp A N) (i : A.ι) (z : Rn d) (U : Fin N → ℝ)
    (Q : Fin N → Fin d → ℝ) (α : Fin N) : ℝ :=
  ∑ k, A.σ k ((A.ch i).symm z) ^ 2 *
    (∑ c, ∑ e, P.a k (A.tr i k z) U c e * ∑ f, Q α f * Km A i k z f c e +
      P.b k (A.tr i k z) U (fun β c => ∑ f, Q β f * Jm A i k z f c) α)

/-! ### Smoothness -/

/-- A term `σ_k² · G`, with `G` smooth on the overlap of charts `i` and `k`, is smooth on the
target of chart `i`. -/
theorem term_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i k : A.ι)
    (G : Rn d × X → ℝ)
    (hG : ContDiffOn ℝ ∞ G (((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : Rn d × X => A.σ k ((A.ch i).symm p.1) ^ 2 * G p)
      ((A.ch i).target ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hx : (A.ch i).symm p.1 ∈ tsupport (A.σ k)
  · have hpd : p ∈ ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) ×ˢ (univ : Set X) :=
      ⟨⟨hp.1, A.σ_supp k hx⟩, mem_univ _⟩
    have ho : IsOpen (((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) ×ˢ (univ : Set X)) :=
      (CA.isOpen_dom A i k).prod isOpen_univ
    have hσ : ContDiffOn ℝ ∞ (fun p : Rn d × X => A.σ k ((A.ch i).symm p.1))
        (((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) ×ˢ univ) :=
      (A.σ_smooth i k).comp contDiffOn_fst (fun q hq => hq.1.1)
    exact ((hσ.pow 2).mul hG).contDiffAt (ho.mem_nhds hpd)
  · have h1 : ∀ᶠ z in 𝓝 p.1, A.σ k ((A.ch i).symm z) = 0 :=
      ((A.ch i).continuousAt_symm hp.1).eventually (notMem_tsupport_iff_eventuallyEq.mp hx)
    have h0 : ∀ᶠ q in 𝓝 p, A.σ k ((A.ch i).symm q.1) = 0 :=
      continuous_fst.continuousAt.eventually h1
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with q hq
    simp [hq]

theorem Jm_smooth (i k : A.ι) (f c : Fin d) :
    ContDiffOn ℝ ∞ (fun z => Jm A i k z f c)
      ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (A.tr k i))
      ((A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source) :=
    (CA.tr_contDiffOn A k i).fderiv_of_isOpen (CA.isOpen_dom A k i) (by simp)
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (A.tr k i) (A.tr i k z) (eb c))
      ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) :=
    (hD.comp (CA.tr_contDiffOn A i k) (CA.tr_mapsTo A i k)).clm_apply contDiffOn_const
  exact (PiLp.proj 2 (fun _ : Fin d => ℝ) f).contDiff.comp_contDiffOn h1

theorem Km_smooth (i k : A.ι) (f c e : Fin d) :
    ContDiffOn ℝ ∞ (fun z => Km A i k z f c e)
      ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (A.tr k i))
      ((A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source) :=
    (CA.tr_contDiffOn A k i).fderiv_of_isOpen (CA.isOpen_dom A k i) (by simp)
  have hDe : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (A.tr k i) y (eb e))
      ((A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source) :=
    hD.clm_apply contDiffOn_const
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => fderiv ℝ (A.tr k i) y (eb e)))
      ((A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source) :=
    hDe.fderiv_of_isOpen (CA.isOpen_dom A k i) (by simp)
  have h1 : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (fun y => fderiv ℝ (A.tr k i) y (eb e)) (A.tr i k z) (eb c))
      ((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) :=
    (hDD.comp (CA.tr_contDiffOn A i k) (CA.tr_mapsTo A i k)).clm_apply contDiffOn_const
  exact (PiLp.proj 2 (fun _ : Fin d => ℝ) f).contDiff.comp_contDiffOn h1

theorem tr_fst_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (i k : A.ι) :
    ContDiffOn ℝ ∞ (fun p : Rn d × X => A.tr i k p.1)
      (((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) ×ˢ univ) :=
  (CA.tr_contDiffOn A i k).comp contDiffOn_fst (fun _ hq => hq.1)

theorem ga_smooth (P : QOp A N) (i : A.ι) (f g : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N → ℝ) => ga A P i p.1 p.2 f g)
      ((A.ch i).target ×ˢ univ) := by
  unfold ga
  refine ContDiffOn.sum fun k _ => term_smooth A i k _ ?_
  refine ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ => ?_
  refine (ContDiffOn.mul ?_ ?_).mul ?_
  · exact (P.a_smooth k c e).comp ((tr_fst_smooth A i k).prodMk contDiffOn_snd)
      (fun q hq => ⟨(CA.tr_mapsTo A i k hq.1).1, mem_univ _⟩)
  · exact (Jm_smooth A i k f c).comp contDiffOn_fst (fun q hq => hq.1)
  · exact (Jm_smooth A i k g e).comp contDiffOn_fst (fun q hq => hq.1)

theorem gb_smooth (P : QOp A N) (i : A.ι) (α : Fin N) :
    ContDiffOn ℝ ∞
      (fun p : Rn d × (Fin N → ℝ) × (Fin N → Fin d → ℝ) => gb A P i p.1 p.2.1 p.2.2 α)
      ((A.ch i).target ×ˢ univ) := by
  unfold gb
  refine ContDiffOn.sum fun k _ => term_smooth A i k _ ?_
  have hQ : ∀ β f, ContDiffOn ℝ ∞
      (fun p : Rn d × (Fin N → ℝ) × (Fin N → Fin d → ℝ) => p.2.2 β f)
      (((A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) ×ˢ univ) := fun β f =>
    ((contDiff_apply_apply ℝ ℝ β f).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  refine ContDiffOn.add (ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ => ?_) ?_
  · refine ContDiffOn.mul ?_ (ContDiffOn.sum fun f _ => ContDiffOn.mul (hQ α f) ?_)
    · exact (P.a_smooth k c e).comp ((tr_fst_smooth A i k).prodMk contDiffOn_snd.fst)
        (fun q hq => ⟨(CA.tr_mapsTo A i k hq.1).1, mem_univ _⟩)
    · exact (Km_smooth A i k f c e).comp contDiffOn_fst (fun q hq => hq.1)
  · refine (P.b_smooth k α).comp
      (f := fun p : Rn d × (Fin N → ℝ) × (Fin N → Fin d → ℝ) =>
        (A.tr i k p.1, p.2.1, fun β c => ∑ f, p.2.2 β f * Jm A i k p.1 f c)) ?_
      (fun q hq => ⟨(CA.tr_mapsTo A i k hq.1).1, mem_univ _⟩)
    refine (tr_fst_smooth A i k).prodMk (contDiffOn_snd.fst.prodMk ?_)
    refine contDiffOn_pi.2 fun β => contDiffOn_pi.2 fun c => ContDiffOn.sum fun f _ => ?_
    exact (hQ β f).mul ((Jm_smooth A i k f c).comp contDiffOn_fst (fun q hq => hq.1))

/-! ### Symmetry -/

theorem ga_symm (P : QOp A N) (i : A.ι) (z : Rn d) (U : Fin N → ℝ) (f g : Fin d) :
    ga A P i z U f g = ga A P i z U g f := by
  unfold ga
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  rw [P.a_symm k _ _ e c]
  ring

/-! ### Finite sums -/

theorem sum_swap4 {ι : Type*} [Fintype ι] (X : ι → ι → ι → ι → ℝ) :
    ∑ c, ∑ e, ∑ f, ∑ g, X c e f g = ∑ f, ∑ g, ∑ c, ∑ e, X c e f g := by
  calc ∑ c, ∑ e, ∑ f, ∑ g, X c e f g
      = ∑ c, ∑ f, ∑ e, ∑ g, X c e f g := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ f, ∑ c, ∑ e, ∑ g, X c e f g := Finset.sum_comm
    _ = ∑ f, ∑ c, ∑ g, ∑ e, X c e f g :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ f, ∑ g, ∑ c, ∑ e, X c e f g := Finset.sum_congr rfl fun f _ => Finset.sum_comm

theorem sum4_chain {ι : Type*} [Fintype ι] (a H J : ι → ι → ℝ) :
    ∑ c, ∑ e, a c e * ∑ f, ∑ g, H f g * J f c * J g e =
      ∑ f, ∑ g, (∑ c, ∑ e, a c e * J f c * J g e) * H f g := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem quad_transform {ι : Type*} [Fintype ι] (a J : ι → ι → ℝ) (ξ : ι → ℝ) :
    ∑ f, ∑ g, (∑ c, ∑ e, a c e * J f c * J g e) * ξ f * ξ g =
      ∑ c, ∑ e, a c e * (∑ f, J f c * ξ f) * (∑ g, J g e * ξ g) := by
  have h : ∀ c e, a c e * (∑ f, J f c * ξ f) * (∑ g, J g e * ξ g) =
      ∑ f, ∑ g, a c e * J f c * J g e * ξ f * ξ g := by
    intro c e
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  simp_rw [h]
  simp only [Finset.sum_mul]
  rw [sum_swap4]

/-! ### Chain rule through the transition maps -/

theorem mem_dom {i k : A.ι} {x : M} (hxi : x ∈ (A.ch i).source) (hxk : x ∈ (A.ch k).source) :
    A.ch i x ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source :=
  ⟨(A.ch i).map_source hxi, by rw [mem_preimage, (A.ch i).left_inv hxi]; exact hxk⟩

theorem chain1 {i k : A.ι} {g : M → ℝ} (hg : A.Smooth g) {x : M} (hxi : x ∈ (A.ch i).source)
    (hxk : x ∈ (A.ch k).source) (c : Fin d) :
    fderiv ℝ (A.hat k g) (A.ch k x) (eb c) =
      ∑ f, fderiv ℝ (A.hat i g) (A.ch i x) (eb f) * Jm A i k (A.ch i x) f c := by
  have hzk := mem_dom A hxk hxi
  have htr : A.tr k i (A.ch k x) = A.ch i x := CA.tr_ch A hxk
  have htr' : A.tr i k (A.ch i x) = A.ch k x := CA.tr_ch A hxi
  have hdi : DifferentiableAt ℝ (A.hat i g) (A.tr k i (A.ch k x)) := by
    rw [htr]
    exact ((hg i).contDiffAt ((A.ch i).open_target.mem_nhds
      ((A.ch i).map_source hxi))).differentiableAt (by simp)
  have hdt : DifferentiableAt ℝ (A.tr k i) (A.ch k x) :=
    ((CA.tr_contDiffOn A k i).contDiffAt
      ((CA.isOpen_dom A k i).mem_nhds hzk)).differentiableAt (by simp)
  rw [(CA.hat_eq_comp_tr A g hzk).fderiv_eq, fderiv_comp _ hdi hdt,
    ContinuousLinearMap.comp_apply, htr,
    CA.c3_clm_apply_eq (fderiv ℝ (A.hat i g) (A.ch i x))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Jm, htr', mul_comm]

theorem bilin_expand (B : Rn d →L[ℝ] Rn d →L[ℝ] ℝ) (v w : Rn d) :
    B v w = ∑ f, ∑ g, B (eb f) (eb g) * v f * w g := by
  conv_lhs => rw [B1.eq_sum_eb v]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul,
    CA.c3_clm_apply_eq (B (eb f)) w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

theorem chain2 {i k : A.ι} {g : M → ℝ} (hg : A.Smooth g) {x : M} (hxi : x ∈ (A.ch i).source)
    (hxk : x ∈ (A.ch k).source) (c e : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ (A.hat k g) y (eb e)) (A.ch k x) (eb c) =
      ∑ f, ∑ f', fderiv ℝ (fun y => fderiv ℝ (A.hat i g) y (eb f')) (A.ch i x) (eb f) *
          Jm A i k (A.ch i x) f c * Jm A i k (A.ch i x) f' e +
        ∑ f, fderiv ℝ (A.hat i g) (A.ch i x) (eb f) * Km A i k (A.ch i x) f c e := by
  have hzk := mem_dom A hxk hxi
  have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hxi
  have htr : A.tr k i (A.ch k x) = A.ch i x := CA.tr_ch A hxk
  have htr' : A.tr i k (A.ch i x) = A.ch k x := CA.tr_ch A hxi
  have hO := CA.isOpen_dom A k i
  have hgi : ContDiffAt ℝ ∞ (A.hat i g) (A.ch i x) :=
    (hg i).contDiffAt ((A.ch i).open_target.mem_nhds hz)
  -- near `ch k x`, `∂_e ĝ_k = (Dĝ_i ∘ tr k i) (∂_e tr k i)`
  have hev : (fun y => fderiv ℝ (A.hat k g) y (eb e)) =ᶠ[𝓝 (A.ch k x)]
      (fun y => fderiv ℝ (A.hat i g) (A.tr k i y) (fderiv ℝ (A.tr k i) y (eb e))) := by
    filter_upwards [hO.mem_nhds hzk] with y hy
    have hy' : A.tr k i y ∈ (A.ch i).target := (CA.tr_mapsTo A k i hy).1
    have hdi : DifferentiableAt ℝ (A.hat i g) (A.tr k i y) :=
      ((hg i).contDiffAt ((A.ch i).open_target.mem_nhds hy')).differentiableAt (by simp)
    have hdt : DifferentiableAt ℝ (A.tr k i) y :=
      ((CA.tr_contDiffOn A k i).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    rw [(CA.hat_eq_comp_tr A g hy).fderiv_eq, fderiv_comp _ hdi hdt,
      ContinuousLinearMap.comp_apply]
  rw [hev.fderiv_eq]
  have htrS : ContDiffAt ℝ ∞ (A.tr k i) (A.ch k x) :=
    (CA.tr_contDiffOn A k i).contDiffAt (hO.mem_nhds hzk)
  have hJ : HasFDerivAt (A.tr k i) (fderiv ℝ (A.tr k i) (A.ch k x)) (A.ch k x) :=
    (htrS.differentiableAt (by simp)).hasFDerivAt
  have hD2 : HasFDerivAt (fderiv ℝ (A.hat i g)) (fderiv ℝ (fderiv ℝ (A.hat i g)) (A.ch i x))
      (A.tr k i (A.ch k x)) := by
    rw [htr]
    exact ((hgi.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hC := hD2.comp (A.ch k x) hJ
  have hV : HasFDerivAt (fun y => fderiv ℝ (A.tr k i) y (eb e))
      (fderiv ℝ (fun y => fderiv ℝ (A.tr k i) y (eb e)) (A.ch k x)) (A.ch k x) := by
    have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (A.tr k i) y (eb e)) (A.ch k x) :=
      (htrS.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  have hF := hC.clm_apply hV
  rw [show (fun y => fderiv ℝ (A.hat i g) (A.tr k i y) (fderiv ℝ (A.tr k i) y (eb e))) =
    (fun y => ((fderiv ℝ (A.hat i g) ∘ A.tr k i) y) (fderiv ℝ (A.tr k i) y (eb e))) from rfl,
    hF.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, htr]
  rw [add_comm]
  congr 1
  · rw [bilin_expand (fderiv ℝ (fderiv ℝ (A.hat i g)) (A.ch i x))]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
    rw [CoreB2.fderiv_fderiv_apply' (hgi.of_le (by simp)), Jm, Jm, htr']
  · rw [CA.c3_clm_apply_eq (fderiv ℝ (A.hat i g) (A.ch i x))]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Km, htr', mul_comm]

/-! ### Positivity -/

/-- The transpose of the Jacobian of a transition map has trivial kernel. -/
theorem Jm_inj {i k : A.ι} {z : Rn d}
    (hz : z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) (ξ : Fin d → ℝ)
    (h : ∀ c, ∑ f, Jm A i k z f c * ξ f = 0) : ξ = 0 := by
  have hw : A.tr i k z ∈ (A.ch k).target ∩ (A.ch k).symm ⁻¹' (A.ch i).source :=
    CA.tr_mapsTo A i k hz
  have hJ : HasFDerivAt (A.tr k i) (fderiv ℝ (A.tr k i) (A.tr i k z)) (A.tr i k z) :=
    (((CA.tr_contDiffOn A k i).contDiffAt ((CA.isOpen_dom A k i).mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt
  have hL : HasFDerivAt (A.tr i k) (fderiv ℝ (A.tr i k) z) z :=
    (((CA.tr_contDiffOn A i k).contDiffAt ((CA.isOpen_dom A i k).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hid : (A.tr k i ∘ A.tr i k) =ᶠ[𝓝 z] id := by
    filter_upwards [(CA.isOpen_dom A i k).mem_nhds hz] with y hy
    exact CA.tr_tr A hy
  have hJL : (fderiv ℝ (A.tr k i) (A.tr i k z)).comp (fderiv ℝ (A.tr i k) z) =
      ContinuousLinearMap.id ℝ (Rn d) :=
    (hJ.comp z hL).unique ((hasFDerivAt_id z).congr_of_eventuallyEq hid)
  set ℓ : Rn d →L[ℝ] ℝ := ∑ f, ξ f • EuclideanSpace.proj f with hℓ
  have hℓa : ∀ v : Rn d, ℓ v = ∑ f, ξ f * v f := by
    intro v
    simp [hℓ, sum_apply, smul_apply]
  have hℓJ : ∀ c, (ℓ.comp (fderiv ℝ (A.tr k i) (A.tr i k z))) (eb c) = 0 := by
    intro c
    rw [ContinuousLinearMap.comp_apply, hℓa, ← h c]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Jm, mul_comm]
  funext f₀
  have h1 := CA.c3_clm_apply_eq (ℓ.comp (fderiv ℝ (A.tr k i) (A.tr i k z)))
    ((fderiv ℝ (A.tr i k) z) (eb f₀))
  simp only [hℓJ, mul_zero, Finset.sum_const_zero] at h1
  rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc, hJL,
    ContinuousLinearMap.comp_id, hℓa] at h1
  simpa [B1.eb_apply] using h1

theorem qform_pos (P : QOp A N) {i k : A.ι} {z : Rn d}
    (hz : z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source) (U : Fin N → ℝ)
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    0 < ∑ c, ∑ e, P.a k (A.tr i k z) U c e * (∑ f, Jm A i k z f c * ξ f) *
      (∑ g, Jm A i k z g e * ξ g) := by
  have hη : (fun c => ∑ f, Jm A i k z f c * ξ f) ≠ 0 := by
    intro h
    exact hξ (Jm_inj A hz ξ (fun c => congrFun h c))
  exact P.a_pos k _ (CA.tr_mapsTo A i k hz).1 U _ hη

theorem sum_pull {ι κ : Type*} [Fintype ι] [Fintype κ] (s : κ → ℝ) (Q : κ → ι → ι → ℝ)
    (H : ι → ι → ℝ) :
    ∑ c, ∑ e, (∑ k, s k * Q k c e) * H c e = ∑ k, s k * ∑ c, ∑ e, Q k c e * H c e := by
  calc ∑ c, ∑ e, (∑ k, s k * Q k c e) * H c e
      = ∑ c, ∑ e, ∑ k, s k * (Q k c e * H c e) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ c, ∑ k, ∑ e, s k * (Q k c e * H c e) := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ k, ∑ c, ∑ e, s k * (Q k c e * H c e) := Finset.sum_comm
    _ = ∑ k, s k * ∑ c, ∑ e, Q k c e * H c e := by simp only [Finset.mul_sum]

theorem ga_pos (P : QOp A N) (i : A.ι) (z : Rn d) (hz : z ∈ (A.ch i).target)
    (U : Fin N → ℝ) (ξ : Fin d → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ f, ∑ g, ga A P i z U f g * ξ f * ξ g := by
  have hrw : ∑ f, ∑ g, ga A P i z U f g * ξ f * ξ g =
      ∑ k, A.σ k ((A.ch i).symm z) ^ 2 *
        ∑ c, ∑ e, P.a k (A.tr i k z) U c e * (∑ f, Jm A i k z f c * ξ f) *
          (∑ g, Jm A i k z g e * ξ g) := by
    rw [show ∑ f, ∑ g, ga A P i z U f g * ξ f * ξ g =
        ∑ f, ∑ g, ga A P i z U f g * (ξ f * ξ g) from
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => mul_assoc _ _ _]
    unfold ga
    rw [sum_pull]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← quad_transform]
    refine congrArg _ (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_)
    ring
  rw [hrw]
  obtain ⟨k₀, hk₀⟩ := B1.exists_sig_ne A ((A.ch i).symm z)
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
  · by_cases hk : A.σ k ((A.ch i).symm z) = 0
    · rw [hk]; simp
    · have hzk : z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k).source :=
        ⟨hz, A.σ_supp k (subset_tsupport _ hk)⟩
      exact mul_nonneg (sq_nonneg _) (qform_pos A P hzk U hξ).le
  · have hzk : z ∈ (A.ch i).target ∩ (A.ch i).symm ⁻¹' (A.ch k₀).source :=
      ⟨hz, A.σ_supp k₀ (subset_tsupport _ hk₀)⟩
    exact mul_pos (pow_pos (lt_of_le_of_ne (A.σ_nonneg _ _) (Ne.symm hk₀)) 2)
      (qform_pos A P hzk U hξ)

/-! ### The glued operator -/

/-- The glued operator: compatible chart expressions, same glued operator on smooth tuples. -/
noncomputable def glue (P : QOp A N) : QOp A N where
  a := ga A P
  b := gb A P
  a_smooth i c e := ga_smooth A P i c e
  b_smooth i α := gb_smooth A P i α
  a_symm i z U c e := ga_symm A P i z U c e
  a_pos i z hz U ξ hξ := ga_pos A P i z hz U ξ hξ

/-! ### Compatibility -/

/-- The chart expression of `P` in chart `k`, read through chart `i` (chain rule). -/
theorem loc_change (P : QOp A N) {u : Fin N → M → ℝ} (hu : ∀ β, A.Smooth (u β)) {i k : A.ι}
    {x : M} (hxi : x ∈ (A.ch i).source) (hxk : x ∈ (A.ch k).source) (α : Fin N) :
    P.loc k u α x =
      ∑ f, ∑ g, (∑ c, ∑ e, P.a k (A.ch k x) (fun β => u β x) c e * Jm A i k (A.ch i x) f c *
          Jm A i k (A.ch i x) g e) *
        fderiv ℝ (fun y => fderiv ℝ (A.hat i (u α)) y (eb g)) (A.ch i x) (eb f) +
      (∑ c, ∑ e, P.a k (A.ch k x) (fun β => u β x) c e *
          ∑ f, fderiv ℝ (A.hat i (u α)) (A.ch i x) (eb f) * Km A i k (A.ch i x) f c e +
        P.b k (A.ch k x) (fun β => u β x)
          (fun β c => ∑ f, fderiv ℝ (A.hat i (u β)) (A.ch i x) (eb f) * Jm A i k (A.ch i x) f c)
          α) := by
  have hb : (fun β c => fderiv ℝ (A.hat k (u β)) (A.ch k x) (eb c)) =
      (fun β c => ∑ f, fderiv ℝ (A.hat i (u β)) (A.ch i x) (eb f) * Jm A i k (A.ch i x) f c) := by
    funext β c
    exact chain1 A (hu β) hxi hxk c
  unfold QOp.loc
  rw [hb, ← add_assoc, ← sum4_chain]
  congr 1
  simp only [chain2 A (hu α) hxi hxk, mul_add, Finset.sum_add_distrib]

/-- The chart expressions of the glued operator: `∑ k, σ_k² · (chart expression of P in k)`. -/
theorem glue_loc (P : QOp A N) {u : Fin N → M → ℝ} (hu : ∀ β, A.Smooth (u β)) {i : A.ι}
    {x : M} (hx : x ∈ (A.ch i).source) (α : Fin N) :
    (glue A P).loc i u α x = ∑ k, A.σ k x ^ 2 * P.loc k u α x := by
  have hsymm : (A.ch i).symm (A.ch i x) = x := (A.ch i).left_inv hx
  have htr : ∀ k, A.tr i k (A.ch i x) = A.ch k x := fun k => CA.tr_ch A hx
  show ∑ c, ∑ e, ga A P i (A.ch i x) (fun β => u β x) c e *
      fderiv ℝ (fun y => fderiv ℝ (A.hat i (u α)) y (eb e)) (A.ch i x) (eb c) +
    gb A P i (A.ch i x) (fun β => u β x)
      (fun β c => fderiv ℝ (A.hat i (u β)) (A.ch i x) (eb c)) α = _
  unfold ga gb
  rw [sum_pull, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsymm, ← mul_add, htr k]
  by_cases hk : A.σ k x = 0
  · rw [hk]; ring
  · rw [loc_change A P hu hx (A.σ_supp k (subset_tsupport _ hk)) α]

theorem glue_compatible (P : QOp A N) : (glue A P).Compatible := by
  intro u hu i i' x hx α
  rw [glue_loc A P hu hx.1 α, glue_loc A P hu hx.2 α]

/-- On smooth tuples, the glued operators of `P` and `glue P` agree. -/
theorem glue_op (P : QOp A N) {u : Fin N → M → ℝ} (hu : ∀ β, A.Smooth (u β)) (α : Fin N)
    (x : M) : (glue A P).op u α x = P.op u α x := by
  show ∑ i, A.σ i x ^ 2 * (glue A P).loc i u α x = P.op u α x
  have key : ∀ i, A.σ i x ^ 2 * (glue A P).loc i u α x = A.σ i x ^ 2 * P.op u α x := by
    intro i
    by_cases hi : A.σ i x = 0
    · rw [hi]; ring
    · rw [glue_loc A P hu (A.σ_supp i (subset_tsupport _ hi)) α]
      rfl
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_mul, A.σ_sum, one_mul]

end Glued

open Glued in
/-- `SysACT` without the compatibility hypothesis: the chart expressions are replaced by the
compatible ones of `Glued.glue P`, which define the same glued operator on smooth tuples. -/
theorem act_glued : ∀ (d N : ℕ), 0 < d → ∀ {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] (A : Atlas d M) (P : QOp A N) (φ : Fin N → M → ℝ), (∀ α, A.Smooth (φ α)) →
    ∃ T > (0 : ℝ), ∃ w : ℝ → Fin N → M → ℝ, (∀ α x, w 0 α x = φ α x) ∧
      (∀ i α, ContDiffOn ℝ ∞ (fun p : ℝ × Rn d => w p.1 α ((A.ch i).symm p.2))
        (Set.Ico 0 T ×ˢ (A.ch i).target)) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ α x,
        HasDerivWithinAt (fun s => w s α x) (P.op (w t) α x) (Set.Ico 0 T) t) := by
  intro d N hd M _ _ _ A P φ hφ
  obtain ⟨T, hT, w, h0, hsm, hder⟩ := act d N hd A (glue A P) (glue_compatible A P) φ hφ
  refine ⟨T, hT, w, h0, hsm, fun t ht α x => ?_⟩
  have hwt : ∀ β, A.Smooth (w t β) := by
    intro β i
    exact (hsm i β).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht, hz⟩)
  rw [← glue_op A P hwt α x]
  exact hder t ht α x

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

