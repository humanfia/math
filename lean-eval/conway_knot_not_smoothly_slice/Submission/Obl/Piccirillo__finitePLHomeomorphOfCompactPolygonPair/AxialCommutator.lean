import Submission.Lib.ChartMotion.Radial
import ChallengeDeps

open Set Filter Topology Metric LeanEval.KnotTheory
open Submission.Lib.ChartMotion
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A compact radial compression about a point of a linear subspace transports
any point of that subspace to the origin and preserves the subspace. -/
theorem move_to_origin (V : Submodule ℝ E) (v : E) (hv : v ∈ V) :
    ∃ (T : E ≃ₜ E) (K : Set E), IsCompact K ∧ EqOn T id Kᶜ ∧ T v = 0 ∧
      MapsTo T V V ∧ MapsTo T.symm V V := by
  let r := ‖v‖+1
  have rp : 0 < r := by dsimp [r]; positivity
  let C := (Homeomorph.addLeft v).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero rp.ne'))
  have cval (x : E) : C x = r⁻¹ • (v+x) := rfl
  have csval (x : E) : C.symm x = -v+r • x := by
    change -v+(r⁻¹)⁻¹ • x = _
    rw [inv_inv]
  obtain ⟨p,pe⟩ := coreShift_isOrderIso
  have p0 : p 0 = 0 := by rw [pe,coreShift_small le_rfl (by norm_num)]; norm_num
  let H := radialHomeomorph (E := E) p p0
  let T := (C.trans H).trans C.symm
  have small : ‖C v‖ ≤ 7 := by
    rw [cval,← two_smul ℝ v,norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr rp).le]
    rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),inv_mul_eq_div,div_le_iff₀ rp]
    dsimp [r]
    linarith [norm_nonneg v]
  have half : H (C v) = (2:ℝ)⁻¹ • C v := by
    by_cases hz : C v = 0
    · change (p ‖C v‖/‖C v‖) • C v = _
      simp [hz]
    · change (p ‖C v‖/‖C v‖) • C v = _
      rw [pe,coreShift_small (norm_nonneg _) small]
      congr 1
      field_simp [norm_ne_zero_iff.mpr hz]
  refine ⟨T,C ⁻¹' closedBall 0 8,C.isCompact_preimage.mpr (isCompact_closedBall ..),?_,?_,?_,?_⟩
  · intro x hx
    have bound : 8 ≤ ‖C x‖ := le_of_lt (lt_of_not_ge fun le => hx (mem_closedBall_zero_iff.mpr le))
    change C.symm (H (C x)) = x
    rw [show H (C x) = C x from radialHomeomorph_of_fixed p p0 ((pe _).trans (coreShift_large bound)),C.symm_apply_apply]
  · change C.symm (H (C v)) = 0
    apply C.symm_apply_eq.mpr
    rw [half,cval,cval,add_zero,← two_smul ℝ v,← smul_assoc,smul_eq_mul,smul_smul]
    congr 1
    ring
  · intro x hx
    change C.symm (H (C x)) ∈ V
    rw [csval]
    exact V.add_mem (V.neg_mem hv) (V.smul_mem _ (V.smul_mem _ (V.smul_mem _ (V.add_mem hv hx))))
  · intro x hx
    change C.symm (H.symm (C x)) ∈ V
    rw [csval]
    exact V.add_mem (V.neg_mem hv) (V.smul_mem _ (V.smul_mem _ (V.smul_mem _ (V.add_mem hv hx))))

/-- If a homeomorphism fixes a whole subspace and has an identity germ at
one point of it, a compactly supported commutator realizes its germ at the
origin while still fixing that subspace pointwise. -/
theorem compact_realization (V : Submodule ℝ E) (j : E ≃ₜ E) (fixed : EqOn j id V)
    {v : E} (hv : v ∈ V) (near : ⇑j =ᶠ[𝓝 v] id) :
    ∃ (G : E ≃ₜ E) (D : Set E), IsCompact D ∧ EqOn G id Dᶜ ∧ EqOn G id V ∧
      ⇑G =ᶠ[𝓝 0] j := by
  obtain ⟨T,K,cK,off,tv,_,invV⟩ := move_to_origin V v hv
  let G := ((T.symm.trans j.symm).trans T).trans j
  have inverse_off {x : E} (hx : x ∉ K) : T.symm x = x := T.symm_apply_eq.mpr (off hx).symm
  have inverse_fix {x : E} (hx : x ∈ V) : j.symm x = x := j.symm_apply_eq.mpr (fixed hx).symm
  refine ⟨G,K ∪ j '' K,cK.union (cK.image j.continuous),?_,?_,?_⟩
  · intro x hx
    have nk : j.symm x ∉ K := fun h => hx (Or.inr ⟨_,h,j.apply_symm_apply x⟩)
    change j (T (j.symm (T.symm x))) = x
    rw [inverse_off (fun h => hx (Or.inl h)),off nk,id_eq,j.apply_symm_apply]
  · intro x hx
    change j (T (j.symm (T.symm x))) = x
    rw [inverse_fix (invV hx),T.apply_symm_apply,fixed hx,id_eq]
  · have tr : Tendsto T.symm (𝓝 0) (𝓝 v) := by
      simpa only [T.symm_apply_eq.mpr tv.symm] using T.symm.continuous.tendsto (0:E)
    have ji : ⇑j.symm =ᶠ[𝓝 v] id := near.mono fun x hx => j.symm_apply_eq.mpr hx.symm
    filter_upwards [ji.comp_tendsto tr] with x hx
    change j (T (j.symm (T.symm x))) = j x
    rw [show j.symm (T.symm x) = T.symm x from hx,T.apply_symm_apply]

omit [ProperSpace E] in
/-- Dilation confines the compact realization to any ball if the marked germ
is homogeneous about its center. -/
theorem shrink_realization (V : Submodule ℝ E) (M : E ≃ₜ E)
    (hom : ∀ t : ℝ, 0 ≤ t → ∀ x, M (t • x) = t • M x)
    (G : E ≃ₜ E) {K : Set E} (cK : IsCompact K) (off : EqOn G id Kᶜ)
    (fixed : EqOn G id V) (near : ⇑G =ᶠ[𝓝 0] M) {r : ℝ} (hr : 0 < r) :
    ∃ (P : E ≃ₜ E) (D : Set E), IsCompact D ∧ D ⊆ ball 0 r ∧ EqOn P id Dᶜ ∧
      EqOn P id V ∧ ⇑P =ᶠ[𝓝 0] M := by
  obtain ⟨B,bp,bd⟩ := cK.isBounded.exists_pos_norm_le
  let t := r/(B+1)
  have tp : 0 < t := div_pos hr (by positivity)
  let A : E ≃ₜ E := Homeomorph.smulOfNeZero t tp.ne'
  let P := (A.symm.trans G).trans A
  refine ⟨P,A '' K,cK.image A.continuous,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball_zero_iff]
    change ‖t • x‖ < r
    rw [norm_smul,Real.norm_of_nonneg tp.le]
    have h := mul_lt_mul_of_pos_left (lt_add_one B) tp
    have eq : t*(B+1) = r := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (bd x hx) tp.le).trans_lt (h.trans_eq eq)
  · intro x hx
    have nx : A.symm x ∉ K := fun hk => hx ⟨_,hk,A.apply_symm_apply x⟩
    change A (G (A.symm x)) = x
    rw [off nx,id_eq,A.apply_symm_apply]
  · intro x hx
    change A (G (A.symm x)) = x
    exact (congrArg A (fixed (x := A.symm x) (V.smul_mem t⁻¹ hx))).trans (A.apply_symm_apply x)
  · have tend : Tendsto A.symm (𝓝 0) (𝓝 0) := by
      simpa only [show A.symm (0:E) = 0 from smul_zero t⁻¹] using A.symm.continuous.tendsto 0
    filter_upwards [near.comp_tendsto tend] with x hx
    change t • G (t⁻¹ • x) = M x
    rw [show G (t⁻¹ • x) = M (t⁻¹ • x) from hx,hom _ (inv_pos.mpr tp).le,smul_inv_smul₀ tp.ne']

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
