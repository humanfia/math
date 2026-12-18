import Submission.Obl.Clifford__uniformDisplacementCharts.Iteration
import Submission.Obl.Clifford__uniformDisplacementCharts.Axis
import Submission.Obl.Clifford__gaussianProfile.Sheet

/-! # A chart of uniform radius via bounds on normals

Use the displacement iteration with the same zero set and a defining
function whose differential vanishes on it. Control of the normal is
imposed on this set directly, without accumulating derivative changes
along a path.
-/
open Set Filter Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordStationary Submission.Lib.CliffordGraph
open Submission.Lib.CliffordTransport
open Submission.Lib.CliffordDisplacement (cylinder shift Chart)
open Submission.Obl.Clifford__uniformDisplacementCharts
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

variable {K : Set Point} {H : Profile} {e o : Point} {A R d B ε : ℝ}

theorem follow (ha : 0 < A) (hR : 0 < R) (hk : IsCompact K)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y)
    (hz : ∀ x ∈ K, H x = 0) (ht : ∀ x ∈ K, fderiv ℝ H x e ≠ 0)
    (hb : ∀ x ∈ K, ‖solve (fderiv ℝ H x,e)‖ < A)
    (ho : o ∈ K) (ho' : 0 ≤ o.2) (he : ‖e‖ ≤ 1) (he' : e.2 = 0)
    (hnear : ∀ y : Point, 0 ≤ y.2 → ‖y-o‖ ≤ (1+A)*R → H y = 0 → y ∈ K) :
    ∃ U : Profile, ContDiff ℝ ∞ U ∧ U o = 0 ∧ ∀ p ∈ cylinder o R,
      ‖U p‖ ≤ A * R ∧ lifted e U p ∈ K ∧
      fderiv ℝ U p = solve (fderiv ℝ H (lifted e U p),e) ∧
      ∀ᶠ y in 𝓝 p, H (lifted e U y) = 0 := by
  obtain ⟨W,hw,hw0,hwz⟩ := correction hk hs hz ht
  have hw' (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ W x ∧ ‖fderiv ℝ W x‖ < A := by
    have hl : lifted e W x = x := by simp [lifted,hw0 x hx]
    have hd := implicit_d (hw.differentiable (by simp) x)
      (show DifferentiableAt ℝ H (lifted e W x) by
        rw [hl]; exact (hs x hx).self_of_nhds.differentiableAt (by simp))
      (hwz x hx) (by rw [hl]; exact ht x hx)
    rw [hd,hl]
    exact ⟨hw.contDiffAt,hb _ hx⟩
  obtain ⟨r,hr,hh⟩ := increments ha hk hw'
    (P := fun x => ∀ᶠ y in 𝓝 x, H (lifted e W y) = 0)
    (fun x hx => (hwz x hx).eventually_nhds)
  let J : Profile := fun x => H x ^ 2
  have hJ (x) (hx : H x = 0) : fderiv ℝ J x = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    refine Eventually.of_forall fun y => ?_
    change H x ^ 2 ≤ H y ^ 2
    simpa [hx] using sq_nonneg (H y)
  have hwJ : Step K J e A r W := by
    refine ⟨hw,hw0,fun x hx w hl => ?_⟩
    obtain ⟨hu,hv⟩ := hh x hx w hl
    rw [hw0 x hx,sub_zero] at hu
    rw [hJ _ hv.self_of_nhds,hJ _ (hz _ hx),sub_zero,norm_zero]
    exact ⟨hu,mul_nonneg ha.le (norm_nonneg _),hv.mono fun y hy => by simp [J,hy]⟩
  have hstay : Stays K o J A R := fun y hy hdy h _ =>
    hnear y hy hdy (by simpa [J] using h)
  obtain ⟨U,hu,hu0,hu'⟩ := hwJ.run hr hstay ho' ho (by simp [J,hz o ho]) he he' ha hR
  refine ⟨U,hu,hu0,fun p hp => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hu' p hp
  exact ⟨h₁,h₂,implicit_d (hu.differentiable (by simp) _)
    ((hs _ h₂).self_of_nhds.differentiableAt (by simp))
    (h₃.mono fun y hy => by simpa [J] using hy) (ht _ h₂),h₃.mono fun _ hy => by simpa [J] using hy⟩

/-- A bound on orientations measured only at zeros in the closed annulus. -/
def Directed (H : Profile) (o e : Point) (d A ε ρ : ℝ) : Prop :=
  ∀ x ∈ annulus, H x = 0 → ‖x-o‖ ≤ ρ →
    d ≤ |fderiv ℝ H x e| ∧ ‖solve (fderiv ℝ H x,e)‖ < A ∧
      ‖solve (fderiv ℝ H x,e) - solve (fderiv ℝ H o,e)‖ ≤ ε/2

theorem directed_charts {ρ : ℝ} (hd : 0 < d) (ha : 0 < A) (hr : 0 < ρ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ g : Scalar, SmoothOdd g →
      ∀ z ∈ domain g, ∀ (i : Idx) (ε : ℝ),
      Directed (profile g) (chart g z) (axis i,0) d A ε ρ →
      ∃ M U, Chart g z R M i U ∧ SmallChart R A ε (chart g z) U := by
  obtain ⟨b,hb,hb'⟩ := near_unit
  let R := min 1 (min b ρ / (1+A))
  have hR : 0 < R := by unfold R; positivity
  have hr' : R ≤ 1 := min_le_left ..
  have hh : (1+A)*R ≤ min b ρ := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  refine ⟨R,hR,hr',fun g hg z hz i ε h => ?_⟩
  let o := chart g z
  let e : Point := (axis i,0)
  let H := profile g
  let K := region H e d ∩ closedBall o ρ
  have ht : 0 ≤ o.2 := chart_nonneg hz
  have he : ‖e‖ ≤ 1 := by simp [e,Prod.norm_def,axis,Pi.norm_single]
  have hs (x : Point) (hx : x ∈ annulus) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (annulus_ne hx)] with y hy
    exact profile_smooth hy hg.1
  have hk : IsCompact K :=
    (region_compact (fun x hx => (hs x hx).self_of_nhds) e d).inter_right isClosed_closedBall
  have hn (y : Point) (hy : 0 ≤ y.2) (hy' : ‖y-o‖ ≤ (1+A)*R) (hyz : H y = 0) :
      y ∈ K := by
    have hm := hb' o ht (chart_mass hz) y hy (hy'.trans (le_min_iff.mp hh).1)
    have hu := hy'.trans (le_min_iff.mp hh).2
    exact ⟨⟨⟨hm,hyz⟩,(h y hm hyz hu).1⟩,by rwa [mem_closedBall,dist_eq_norm]⟩
  have ho := hn o ht (by rw [sub_self,norm_zero]; positivity) (chart_zero hz)
  have hl (x : Point) (hx : x ∈ K) := (h x hx.1.1.1 hx.1.1.2
    (show ‖x-o‖ ≤ ρ from (dist_eq_norm x o) ▸ mem_closedBall.mp hx.2)).2
  obtain ⟨U,hU,hU0,hu⟩ := follow ha hR hk (fun x hx => hs _ hx.1.1.1)
    (fun _ h => h.1.1.2) (fun _ h => abs_pos.mp (hd.trans_le h.1.2))
    (fun x hx => (hl x hx).1) ho ht he rfl hn
  have hc : IsCompact (cylinder o R) := by
    have heq : cylinder o R = closedBall o.1 R ×ˢ Icc o.2 (o.2+R) := by
      ext p
      simp [cylinder,mem_closedBall,dist_eq_norm]
    rw [heq]
    exact (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨M,hM⟩ := Jets.fixed 3 hc (fun x _ => hU.contDiffAt (x := x))
  have heq (p : Point) : shift i U p = lifted e U p :=
    Prod.ext rfl (show p.2 = p.2 + U p * 0 by simp)
  refine ⟨M,U,⟨⟨ht,hU,hU0,?_,fun p hp => (hM p hp).bd⟩,?_,?_⟩,?_,?_,?_⟩
  · intro p hp
    rw [heq]
    exact annulus_rad (hu p hp).2.1.1.1.1
  · intro p hp
    rw [heq]
    exact (hu p hp).2.1.1.1.2
  · intro p hp
    rw [heq]
    exact abs_pos.mp (hd.trans_le (hu p hp).2.1.1.2)
  · exact fun p hp => (hu p hp).1.trans (mul_le_of_le_one_right ha.le hr')
  · intro p hp
    rw [(hu p hp).2.2.1]
    exact (hl _ (hu p hp).2.1).1.le
  · intro p hp w hw
    rw [(hu p hp).2.2.1,(hu w hw).2.2.1]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (solve (fderiv ℝ H o,e)) _).trans
    rw [norm_sub_rev (solve (fderiv ℝ H o,e))]
    exact (add_le_add (hl _ (hu p hp).2.1).2 (hl _ (hu w hw).2.1).2).trans_eq
      (add_halves _)

end Submission.Obl.Clifford__gaussianProfile.Regularity
