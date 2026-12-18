import Submission.Obl.Clifford__interiorJetBounds.Height

/-! The common chart cover. -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordInterior
  Submission.Obl.Clifford__interiorJetBounds.Frame
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds

namespace Coordinates

variable {H : Profile} {δ b : ℝ} {p : Point}

theorem onto_x (γ : Y → Point) (π : Point → Y) (y : Y)
    (hg : ContDiffAt ℝ ∞ γ y) (hp : ContDiffAt ℝ ∞ π (γ y))
    (hl : ∀ᶠ z in 𝓝 y, π (γ z) = z)
    (hr : ∀ᶠ a in 𝓝 (1:ℝ), π (dilate a (γ y)) = y)
    (hpos : 0 < (γ y).2) :
    Function.Surjective (fun v : X => fderiv ℝ π (γ y) (v,0)) := by
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.comp y (hg.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq hl)
  have hd' : HasFDerivAt π (fderiv ℝ π (γ y)) (dilate 1 (γ y)) := by
    rw [dilate_one]
    exact hd
  have h₂ := (hd'.comp_hasDerivAt (f := fun a => dilate a (γ y)) 1 (dilate_deriv _)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hr)
  intro w
  let u := fderiv ℝ γ y w
  let t := u.2 / (2 * (γ y).2)
  let v := u - t • radial (γ y)
  have hv : v.2 = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (show 2 * (γ y).2 ≠ 0 by positivity)).symm
  refine ⟨v.1,?_⟩
  change fderiv ℝ π (γ y) (v.1,0) = w
  rw [← hv,Prod.mk.eta]
  unfold v
  rw [map_sub,map_smul,h₂,smul_zero,sub_zero]
  exact DFunLike.congr_fun h₁ w

theorem make_chart (c : Patch H p) (s : Strip H δ b) :
    ∃ C : Chart H δ b, ∃ y ∈ C.U, C.q y = p := by
  let γ : Y × ℝ → Point := fun z => s.G (c.q z.1, z.2)
  let π := c.A ∘ s.P
  have hγ (y) (hy : y ∈ c.U) (r : ℝ) (hr : |r| < b) : ContDiffAt ℝ ∞ γ (y,r) :=
    (s.sm _ (c.base_mem y hy) r hr).comp (f := fun z : Y × ℝ => (c.q z.1,z.2)) _
      (((c.sm y hy).comp (y,r) contDiffAt_fst).prodMk contDiffAt_snd)
  have hπ (y) (hy : y ∈ c.U) (r : ℝ) (hr : |r| < b) : ContDiffAt ℝ ∞ π (γ (y,r)) :=
    c.A.contDiff.contDiffAt.comp _ (s.smP _ (c.base_mem y hy) r hr)
  have hid (y) (hy : y ∈ c.U) (r : ℝ) (hr : |r| < b) : π (γ (y,r)) = y := by
    change c.A (s.P (s.G (c.q y,r))) = y
    rw [s.proj _ (c.base_mem y hy) r hr,c.left _ hy]
  refine ⟨⟨c.U,c.q,γ,π,s.R,c.op,c.sm,fun y hy => (c.base_mem y hy).1,c.pos,
    fun y hy => s.zero _ (c.base_mem y hy),hγ,hπ,
    fun y hy => s.smR _ (c.base_mem y hy),fun y hy => s.value _ (c.base_mem y hy),
    fun _ _ _ _ => s.height _ _,hid,fun y hy => s.scale _ (c.base_mem y hy),?_,?_⟩,
    c.A p,c.mem,c.at_center⟩
  · intro y hy r hr
    refine onto_x (fun z => γ (z,r)) π y
      ((hγ y hy r hr).comp (f := fun z => (z,r)) y (contDiffAt_id.prodMk contDiffAt_const)) (hπ y hy r hr)
      ((c.op.eventually_mem hy).mono fun z hz => hid z hz r hr) ?_ ?_
    · filter_upwards [s.ray _ (c.base_mem y hy) r hr] with a ha
      exact (congrArg c.A ha).trans (c.left y hy)
    · change 0 < (s.G _).2
      rw [s.height]
      exact c.pos _ hy
  · intro V hv y hy r hr
    have hp : Tendsto s.P (𝓝 (γ (y,r))) (𝓝 (c.q y)) := by
      have h := (s.smP _ (c.base_mem y hy) r hr).continuousAt.tendsto
      rw [s.proj _ (c.base_mem y hy) r hr] at h
      exact h
    filter_upwards [s.germ _ (c.base_mem y hy) (c.pos y hy) r hr,
      hp.eventually (c.right _ hy)] with z hz he
    change V z = s.R z * V (c.q (c.A (s.P z)))
    rw [he hz.1]
    exact hz.2 V hv

end Coordinates

open Coordinates in
theorem interiorChartCover (H : Profile) (h : Admissible H) (ht : Transverse H) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), ∃ b : ℝ, 0 < b ∧ Covers H δ b := by
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨b,hb,⟨s⟩⟩ := exists_strip h ht (show 0 < δ from hδ)
  refine ⟨b,hb,fun p hp hp0 hz => ?_⟩
  obtain ⟨c⟩ := exists_patch h ht ⟨hp,hz⟩ hp0
  exact make_chart c s

end Submission.Obl.Clifford__interiorJetBounds
