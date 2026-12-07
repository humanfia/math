import Submission.Obl.hs304_finite_cw_no_edges_loops.AttachmentHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

noncomputable section

open Set Metric
open scoped ContinuousMap

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X]

/-- A continuous chart and a continuous left inverse give the homeomorphism onto its image. -/
def chartHomeomorph (Φ : E → X) (ψ : X → E) (s : Set E)
    (hΦ : ContinuousOn Φ s) (hψ : ContinuousOn ψ (Φ '' s))
    (hleft : LeftInvOn ψ Φ s) : s ≃ₜ Φ '' s := by
  have hmem (z : Φ '' s) : ψ z ∈ s := by
    obtain ⟨x, hx, heq⟩ := z.2
    rw [← heq, hleft hx]
    exact hx
  refine
    { toFun x := ⟨Φ x, x, x.2, rfl⟩
      invFun z := ⟨ψ z, hmem z⟩
      left_inv x := Subtype.ext (hleft x.2)
      right_inv := ?_
      continuous_toFun := hΦ.domRestrict.subtype_mk _
      continuous_invFun := hψ.domRestrict.subtype_mk _ }
  intro z
  apply Subtype.ext
  obtain ⟨x, hx, heq⟩ := z.2
  change Φ (ψ (z : X)) = (z : X)
  rw [← heq, hleft hx]

/-- Every nonempty open spherical shell is path connected in dimension at least two. -/
theorem isPathConnected_shell (hdim : 1 < Module.rank ℝ E) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) :
    IsPathConnected {x : E | r < ‖x‖ ∧ ‖x‖ < 1} := by
  have hI : IsPathConnected (Ioo r (1 : ℝ)) :=
    (convex_Ioo r 1).isPathConnected ⟨(r + 1) / 2, by constructor <;> linarith⟩
  have hS := isPathConnected_sphere hdim (0 : E) (r := 1) zero_le_one
  have hP := (hI.prod hS).image'
    ((continuous_fst.smul continuous_snd).continuousOn :
      ContinuousOn (fun p : ℝ × E => p.1 • p.2) (Ioo r 1 ×ˢ sphere (0 : E) 1))
  have hEq : (fun p : ℝ × E => p.1 • p.2) '' (Ioo r 1 ×ˢ sphere (0 : E) 1) =
      {x : E | r < ‖x‖ ∧ ‖x‖ < 1} := by
    ext x
    constructor
    · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
      have ha0 : 0 < a := hr.trans ha.1
      simpa only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha0,
        mem_sphere_zero_iff_norm.mp hu, mul_one, mem_Ioo] using ha
    · intro hx
      have hx0 : 0 < ‖x‖ := hr.trans hx.1
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
      · exact smul_inv_smul₀ hx0.ne' x
  change IsPathConnected ((fun p : ℝ × E => p.1 • p.2) ''
    (Ioo r 1 ×ˢ sphere (0 : E) 1)) at hP
  rwa [hEq] at hP

variable [ProperSpace E] [T2Space X]

/-- The standard two-set cover associated with attaching a disk of dimension at least two. -/
theorem attachment_cover (Φ : E → X) (ψ : X → E) (A : Set X)
    (hdim : 1 < Module.rank ℝ E)
    (hΦ : ContinuousOn Φ (closedBall 0 1))
    (hψ : ContinuousOn ψ (Φ '' ball 0 1)) (hleft : LeftInvOn ψ Φ (ball 0 1))
    (hA : IsClosed A) (hinj : InjOn Φ (ball 0 1))
    (hboundary : Φ '' sphere 0 1 ⊆ A) (hdisj : Disjoint (Φ '' ball 0 1) A)
    (hcover : A ∪ Φ '' closedBall 0 1 = univ) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Nonempty (U ≃ₕ A) ∧ ContractibleSpace V ∧ PathConnectedSpace (U ∩ V : Set X) := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  let U : Set X := (Φ '' closedBall 0 r)ᶜ
  let V : Set X := Φ '' ball 0 1
  have hsmall : closedBall (0 : E) r ⊆ ball 0 1 :=
    fun x hx => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hr1)
  have hV : V = Aᶜ := by
    apply subset_antisymm
    · exact fun _ hx ha => hdisj.notMem_of_mem_left hx ha
    · intro z hz
      have hc : z ∈ A ∪ Φ '' closedBall 0 1 := by rw [hcover]; trivial
      obtain ⟨x, hx, rfl⟩ := hc.resolve_left hz
      by_cases hxb : x ∈ ball 0 1
      · exact ⟨x, hxb, rfl⟩
      · have hxs : x ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr
          (le_antisymm (mem_closedBall_zero_iff.mp hx) (not_lt.mp (by
            simpa only [mem_ball_zero_iff] using hxb)))
        exact False.elim (hz (hboundary ⟨x, hxs, rfl⟩))
  have hUopen : IsOpen U :=
    ((isCompact_closedBall (0 : E) r).image_of_continuousOn
      (hΦ.mono (hsmall.trans ball_subset_closedBall))).isClosed.isOpen_compl
  have hUV : U ∪ V = univ := by
    ext z
    constructor
    · intro _; trivial
    · intro _
      by_cases hz : z ∈ Φ '' closedBall 0 r
      · exact Or.inr (image_mono hsmall hz)
      · exact Or.inl hz
  have hUequiv := attachment_outer_homotopyEquiv Φ A r hr hr1 hΦ hA hinj
    hboundary hdisj hcover
  have hVcontract : ContractibleSpace V := by
    haveI := (convex_ball (0 : E) 1).contractibleSpace
      ⟨0, by simp only [mem_ball, dist_self, zero_lt_one]⟩
    let e := chartHomeomorph Φ ψ (ball 0 1) (hΦ.mono ball_subset_closedBall) hψ hleft
    exact ⟨⟨e.symm.toHomotopyEquiv.trans (ContractibleSpace.hequiv_unit _).some⟩⟩
  have hInt : U ∩ V = Φ '' {x : E | r < ‖x‖ ∧ ‖x‖ < 1} := by
    ext z
    constructor
    · rintro ⟨hzU, x, hx, rfl⟩
      refine ⟨x, ⟨?_, mem_ball_zero_iff.mp hx⟩, rfl⟩
      exact lt_of_not_ge (fun h => hzU ⟨x, mem_closedBall_zero_iff.mpr h, rfl⟩)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ⟨x, mem_ball_zero_iff.mpr hx.2, rfl⟩⟩
      rintro ⟨y, hy, heq⟩
      have hxy : y = x := hinj (hsmall hy) (mem_ball_zero_iff.mpr hx.2) heq
      subst y
      exact (not_le_of_gt hx.1) (mem_closedBall_zero_iff.mp hy)
  have hIntpc : IsPathConnected (U ∩ V) := by
    rw [hInt]
    exact (isPathConnected_shell hdim r hr hr1).image'
      (hΦ.mono (fun _ hx => mem_closedBall_zero_iff.mpr hx.2.le))
  exact ⟨U, V, hUopen, hV ▸ hA.isOpen_compl, hUV, hUequiv, hVcontract,
    isPathConnected_iff_pathConnectedSpace.mp hIntpc⟩

end

end Submission.Obl.hs304_finite_cw_no_edges_loops
