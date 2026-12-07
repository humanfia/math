-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SlabSupport.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceCompactification
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- Compactify a marked change that is stationary on the lower half-space
and fixes the sufficiently high points of the central line. -/
theorem compactify_slab_trace (e : V × ℝ ≃ₜ R3) {m : V} {v : R3} (hv : ‖v‖ = 1)
    (axis : ∀ t : ℝ, e (m,t) = t • v) (W : V × ℝ ≃ₜ V × ℝ)
    (low : ∀ z, z.2 ≤ 0 → W z = z) {H : ℝ} (high : ∀ t : ℝ, H ≤ t → W (m,t) = (m,t)) :
    ∃ (q : V × ℝ ≃ₜ V × ℝ) (K : Set (V × ℝ)), IsCompact K ∧ EqOn q id Kᶜ ∧
      ∀ t : ℝ, q (m,t) = W (m,t) := by
  have con : Continuous (fun t : ℝ => e (W (m,t))) :=
    e.continuous.comp (W.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨B,bnd⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) H)).exists_bound_of_continuousOn con.continuousOn
  let R := max (max B H) 0+1
  have rpos : 0 < R := by dsimp [R]; positivity
  have bR : B < R := (le_max_left B H).trans_lt (by dsimp [R]; linarith [le_max_left (max B H) 0])
  have hR : H < R := (le_max_right B H).trans_lt (by dsimp [R]; linarith [le_max_left (max B H) 0])
  let E := e.trans ((Homeomorph.smulOfNeZero R rpos.ne' : R3 ≃ₜ R3).symm)
  have valE (x : V × ℝ) : E x = R⁻¹ • e x := rfl
  have poleE (t : ℝ) : E (m,R*t) = t • v := by
    rw [valE,axis,smul_smul,← mul_assoc,inv_mul_cancel₀ rpos.ne',one_mul]
  have invE (t : ℝ) : E.symm (t • v) = (m,R*t) := E.symm_apply_eq.mpr (poleE t).symm
  let M := ℝ ∙ v
  let G := E.symm.trans (W.trans E)
  have gv (t : ℝ) : G (t • v) = E (W (m,R*t)) := by
    change E (W (E.symm (t • v))) = _
    rw [invE]
  have atPole : E.symm (-v) = (m,-R) := by simpa using invE (-1)
  have pole : ⇑G =ᶠ[𝓝 (-v)] id := by
    have op : IsOpen {x : R3 | (E.symm x).2 < 0} :=
      isOpen_lt (continuous_snd.comp E.symm.continuous) continuous_const
    filter_upwards [op.mem_nhds (x := -v) (by change (E.symm (-v)).2 < 0; rw [atPole]; exact neg_lt_zero.mpr rpos)]
      with x hx
    change E (W (E.symm x)) = x
    rw [low _ (le_of_lt hx),E.apply_symm_apply]
  have fixed (x : R3) (hx : x ∈ M) (norm : 1 ≤ ‖x‖) : G x = x := by
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [norm_smul,hv,mul_one,Real.norm_eq_abs] at norm
    rw [gv]
    rcases le_abs.mp norm with neg | pos
    · rw [high _ ((hR.le).trans (by nlinarith [mul_nonneg rpos.le (sub_nonneg.mpr neg)])),poleE]
    · rw [low _ (mul_nonpos_of_nonneg_of_nonpos rpos.le (by linarith)),poleE]
  have inside : MapsTo G ((M : Set R3) ∩ ball 0 1) (ball 0 1) := by
    intro x hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx.1
    rw [gv]
    by_cases ht : R*t ∈ Icc (0:ℝ) H
    · rw [mem_ball_zero_iff,valE,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rpos.le),← div_eq_inv_mul]
      exact (div_lt_one rpos).mpr ((bnd _ ht).trans_lt bR)
    · have fix : W (m,R*t) = (m,R*t) := by
        by_cases h : 0 ≤ R*t
        · exact high _ (le_of_not_ge (fun hi => ht ⟨h,hi⟩))
        · exact low _ (le_of_not_ge h)
      rw [fix,poleE]
      exact hx.2
  obtain ⟨q,K,cK,off,act⟩ := compactify_exterior_trace M hv (Submodule.mem_span_singleton_self _) G pole fixed inside
  let u := E.trans (q.trans E.symm)
  refine ⟨u,E ⁻¹' K,E.isCompact_preimage.mpr cK,fun x hx => ?_,fun t => ?_⟩
  · change E.symm (q (E x)) = x
    rw [off hx,id_eq,E.symm_apply_apply]
  · have line : E (m,t) ∈ M := by rw [valE,axis,smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    change E.symm (q (E (m,t))) = W (m,t)
    rw [act line]
    change E.symm (E (W (E.symm (E (m,t))))) = _
    rw [E.symm_apply_apply,E.symm_apply_apply]

/-- Compress compact support below a prescribed height, keeping a lower
marked trace fixed. Only the other points of the line have to be stationary. -/
theorem squeeze_slab_trace {m : V} {q : V × ℝ ≃ₜ V × ℝ} {K : Set (V × ℝ)}
    (cK : IsCompact K) (off : EqOn q id Kᶜ) {b h : ℝ} (bh : b < h)
    (fixed : ∀ t : ℝ, b < t → q (m,t) = (m,t))
    (below : ∀ t : ℝ, t ≤ b → (q (m,t)).2 ≤ b) :
    ∃ (u : V × ℝ ≃ₜ V × ℝ) (L : Set (V × ℝ)), IsCompact L ∧
      L ⊆ Prod.snd ⁻¹' Iio h ∧ EqOn u id Lᶜ ∧ ∀ t : ℝ, u (m,t) = q (m,t) := by
  obtain ⟨P⟩ := NormalProjection.exists_of_complete (nonempty_Iic : (Iic b).Nonempty)
    isClosed_Iic.isComplete (convex_Iic _)
  obtain ⟨B,cap⟩ := cK.exists_bound_of_continuousOn
    ((P.normal_lipschitz.continuous.comp continuous_snd).continuousOn)
  let s := (h-b)/(max B 0+1)
  have hs : 0 < s := div_pos (sub_pos.mpr bh) (by positivity)
  let d := (Homeomorph.refl V).prodCongr (P.homeo s hs)
  have keep (z : V × ℝ) (hz : z.2 ≤ b) : d z = z := Prod.ext rfl (P.scale_fixes hz s)
  have small (z : V × ℝ) (hz : z ∈ K) : (d z).2 < h := by
    have bound := le_trans (le_abs_self (z.2-P.proj z.2)) (cap z hz)
    have pos : s*(max B 0+1) = h-b := div_mul_cancel₀ _ (by positivity)
    change P.proj z.2 + s*(z.2-P.proj z.2) < h
    have lt : z.2-P.proj z.2 < max B 0+1 := by linarith [le_max_left B 0]
    linarith [mul_lt_mul_of_pos_left lt hs,show P.proj z.2 ≤ b from P.mem z.2]
  let u := d.symm.trans (q.trans d)
  refine ⟨u,d '' K,cK.image d.continuous,image_subset_iff.mpr small,fun x hx => ?_,fun t => ?_⟩
  · have out : d.symm x ∉ K := fun hk => hx ⟨_,hk,d.apply_symm_apply _⟩
    change d (q (d.symm x)) = x
    rw [off out,id_eq,d.apply_symm_apply]
  · change d (q (d.symm (m,t))) = q (m,t)
    by_cases ht : t ≤ b
    · rw [d.symm_apply_eq.mpr (keep (m,t) ht).symm,keep _ (below t ht)]
    · have pre : b < (d.symm (m,t)).2 := by
        apply lt_of_not_ge
        intro he
        apply ht
        rwa [← keep _ he,d.apply_symm_apply] at he
      have atPre : q (d.symm (m,t)) = d.symm (m,t) := fixed _ pre
      rw [atPre,d.apply_symm_apply,fixed _ (lt_of_not_ge ht)]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
