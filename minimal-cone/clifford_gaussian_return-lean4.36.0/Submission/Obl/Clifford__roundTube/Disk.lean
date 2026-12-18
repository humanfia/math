import Submission.Obl.Clifford__roundTube.Transport
import Submission.Lib.CliffordRound

/-! Restriction of the equivariant diffeomorphism to the equator. -/

open CliffordGaussianReturn hiding disk
open Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordLift Submission.Lib.CliffordChart
open Submission.Obl.Clifford__radialParametrizations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__roundTube

open Submission.Lib.CliffordGauge (Point unitSection)
open Submission.Lib.CliffordRound (disk plane exchange base)
open Submission.Lib.CliffordStationary (pair_reflect mirror reflect_apply flip_apply)

/-- Geometry of the disk in the four equatorial coordinates. -/
theorem disk_geometry : IsCompact disk ∧ Convex ℝ disk := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have eq : disk = e.symm ⁻¹' Metric.closedBall 0 1 := by
    ext y
    rw [mem_preimage,Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      one_pow]
    change dot y y ≤ 1 ↔ ‖WithLp.toLp 2 y‖ ^ 2 ≤ 1
    rw [norm_toLp_sq]
  rw [eq]
  exact ⟨e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _),
    (convex_closedBall _ _).linear_preimage e.symm.toLinearEquiv.toLinearMap⟩

theorem disk_unique : UniqueDiffOn ℝ disk := by
  have hi : (0:Y) ∈ interior disk := by
    rw [mem_interior_iff_mem_nhds]
    exact (dotSmooth.continuous.continuousAt.eventually
      (gt_mem_nhds (show dot (0:Y) 0 < 1 by simp [dot_def]))).mono fun _ h => h.le
  exact uniqueDiffOn_convex disk_geometry.2 ⟨0,hi⟩

/-- Use the actual independent plane reflections so that the *output*
vectors have the same two lengths as one another as well. -/
theorem Equivariant.blocks {U : X → X} (he : Equivariant U) {x y : X}
    (hx : x ∈ ball 1) (hb : sameBlocks x y) : sameBlocks (U x) (U y) := by
  obtain ⟨a,b,h₁,e₁,e₂⟩ := pair_reflect _ _ _ _ hb.1
  obtain ⟨c,d,h₂,e₃,e₄⟩ := pair_reflect _ _ _ _ hb.2.1
  let S := mirror a b c d h₁ h₂
  have hm (z : X) : S.L z =
      ![a*z 0 + b*z 1,b*z 0 - a*z 1,c*z 2 + d*z 3,d*z 2 - c*z 3,z 4] :=
    reflect_apply a b c d z
  have e : S.L x = y := by
    rw [hm,e₁,e₂,e₃,e₄,hb.2.2]
    ext i
    fin_cases i <;> rfl
  rw [← e,he S x hx,hm]
  simp [sameBlocks]
  constructor
  · linear_combination -((U x) 0 ^ 2 + (U x) 1 ^ 2) * h₁
  · linear_combination -((U x) 2 ^ 2 + (U x) 3 ^ 2) * h₂

variable {H : Profile} {F G : X → X} {y z : Y}

theorem inc_plane (y : Y) : inc y = plane y := by
  ext i
  fin_cases i <;> rfl

theorem inc_mem (hy : y ∈ disk) : inc y ∈ ball 1 := le_trans (incDot y).le hy

theorem chart_swap (he : Equivariant G) (hy : y ∈ disk) :
    (G ∘ inc) (exchange y) = swap ((G ∘ inc) y) := by
  let S := Submission.Lib.CliffordStationary.flip
  have hS (x : X) : S.L x = swap x := flip_apply x
  have h : inc (exchange y) = S.L (inc y) := by
    rw [hS,inc_plane,inc_plane]
    ext i
    fin_cases i <;> simp [swap,plane,exchange]
  rw [Function.comp_apply,Function.comp_apply,h,he S _ (inc_mem hy),hS]

theorem chart_blocks (hp : Pair 1 F G) (he : Equivariant F) (hy : y ∈ disk) (hz : z ∈ disk) :
    sameBlocks ((G ∘ inc) y) ((G ∘ inc) z) ↔ sameBlocks (plane y) (plane z) := by
  rw [← inc_plane,← inc_plane]
  refine ⟨fun h => ?_,(inverse_equivariant hp he).blocks (inc_mem hy)⟩
  have h' := he.blocks (hp.2.mem (inc_mem hy)) (y := G (inc z)) h
  rwa [hp.2.left (inc_mem hy),hp.2.left (inc_mem hz)] at h'

theorem chart_smooth (hp : Pair 1 F G) (hy : y ∈ disk) :
    ∀ᶠ v in 𝓝 y, ContDiffAt ℝ ∞ (G ∘ inc) v := by
  filter_upwards [incSmooth.continuous.continuousAt.eventually
    (hp.2 _ (inc_mem hy))] with v hv
  exact hv.1.comp v incSmooth.contDiffAt

theorem chart_rank (hp : Pair 1 F G) (hy : y ∈ disk) :
    Function.Injective (fderiv ℝ (G ∘ inc) y) := by
  have hd : ContDiffAt ℝ ∞ (drop ∘ F) ((G ∘ inc) y) :=
    dropSmooth.comp_contDiffAt _ (hp.1.smooth (hp.2.mem (inc_mem hy)))
  have he : (drop ∘ F) ∘ (G ∘ inc) =ᶠ[𝓝 y] id := by
    filter_upwards [incSmooth.continuous.continuousAt.eventually
      (hp.2 _ (inc_mem hy))] with v hv
    simp only [Function.comp_apply,hv.2.2,dropInc,id_eq]
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (hd.differentiableAt (by simp))
    ((chart_smooth hp hy).self_of_nhds.differentiableAt (by simp)),fderiv_id] at e
  exact Function.LeftInverse.injective (g := fderiv ℝ (drop ∘ F) ((G ∘ inc) y))
    (fun v => DFunLike.congr_fun e v)

theorem chart_bij (h : Flat 1 (sec H) F G) :
    BijOn (base (G ∘ inc)) disk {q ∈ unitSection | H q = 0} := by
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have hr := (h.pair.2.rad (inc_mem hv)).trans (incDot v)
    refine ⟨⟨sub_nonneg.mpr hv,?_⟩,?_⟩
    · change dot (G (inc v)) (G (inc v)) + (1-dot v v) = 1
      rw [hr,add_sub_cancel]
    · change H (G (inc v),1-dot v v) = 0
      rw [← hr]
      change sec H (G (inc v)) = 0
      rw [h.eq _ (h.pair.2.mem (inc_mem hv)),h.pair.2.left (inc_mem hv)]
      rw [inc_plane]; rfl
  · intro v hv u hu e
    have he : G (inc v) = G (inc u) := congrArg Prod.fst e
    have eq := congrArg (drop ∘ F) he
    simpa only [Function.comp_apply,h.pair.2.left (inc_mem hv),
      h.pair.2.left (inc_mem hu),dropInc] using eq
  · rintro ⟨x,s⟩ ⟨⟨hs,hr⟩,hx⟩
    change dot x x + s = 1 at hr
    change 0 ≤ s at hs
    have hm : x ∈ ball 1 := show dot x x ≤ 1 by linarith
    have hz : sec H x = 0 := by rw [sec,show 1-dot x x = s by linarith]; exact hx
    have he := incDrop ((h.eq _ hm).mp hz)
    have hd : dot (drop (F x)) (drop (F x)) = dot x x := by
      rw [← incDot,he,h.pair.1.rad hm]
    refine ⟨drop (F x),le_trans hd.le hm,?_⟩
    simp only [base,Function.comp_apply,he,h.pair.1.left hm,hd,Prod.mk.injEq,true_and]
    linarith

end Submission.Obl.Clifford__roundTube
