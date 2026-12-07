-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/HalfspaceTrace.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SlabSupport
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SeparatedTrace

open Set Filter Function LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- Realize the first portion of a separated unknotted long line by an
ambient change whose compact support lies strictly on its side of the plane. -/
theorem supported_separation (e : (V × ℝ) ≃ₜ R3) {m : V} {v : R3}
    (hv : ‖v‖ = 1) (axis : ∀ t : ℝ, e (m,t) = t • v) (shrink : HasTransverseShrinks m)
    (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x)
    (g₀ : ⇑u =ᶠ[𝓝 (m,0)] id) (gM : ⇑u =ᶠ[𝓝 (m,1/2)] id) (g₁ : ⇑u =ᶠ[𝓝 (m,1)] id)
    (lower : ∀ t ∈ Ioo (0:ℝ) (1/2), (u (m,t)).2 ∈ Ioo (0:ℝ) (1/2))
    (upper : ∀ t ∈ Ioo (1/2:ℝ) 1, (u (m,t)).2 ∈ Ioo (1/2:ℝ) 1) :
    ∃ (W : V × ℝ ≃ₜ V × ℝ) (K : Set (V × ℝ)), IsCompact K ∧
      K ⊆ Prod.snd ⁻¹' Iio (1/2:ℝ) ∧ EqOn W id Kᶜ ∧ ∀ t ≤ (1/2:ℝ), W (m,t) = u (m,t) := by
  obtain ⟨F,lo,mid,hi⟩ := separate_at_plane e m shrink u off g₀ gM g₁ lower upper
  obtain ⟨q,A,cA,ofA,act⟩ := compactify_slab_trace e hv axis F lo hi
  obtain ⟨a,b,ha,ab,hb,ends,core⟩ := trim_clocks m u u (by norm_num : (0:ℝ) < 1/2)
    g₀ gM g₀ gM lower lower
  have action (t : ℝ) (ht : t ≤ 1/2) : q (m,t) = u (m,t) := by
    rw [act]
    by_cases h : 0 ≤ t
    · exact mid t ⟨h,ht⟩
    · rw [lo _ (le_of_not_ge h),off _ (fun h' => h h'.1.le)]
  have fixed (t : ℝ) (ht : b < t) : q (m,t) = (m,t) := by
    rcases le_total (1/2:ℝ) t with h | h
    · rw [act,hi _ h]
    · rw [action _ h]
      exact (ends t ⟨le_of_lt ((ha.trans ab).trans ht),h⟩ (fun h' => h'.2.asymm ht)).1.self_of_nhds
  have below (t : ℝ) (ht : t ≤ b) : (q (m,t)).2 ≤ b := by
    rw [action t (ht.trans hb.le)]
    by_cases h : 0 ≤ t
    · by_cases small : t ∈ Ioo a b
      · exact (core _ small).1.2.le
      · rw [show u (m,t) = (m,t) from (ends _ ⟨h,ht.trans hb.le⟩ small).1.self_of_nhds]
        exact ht
    · rw [off _ (fun h' => h h'.1.le)]
      exact ht
  obtain ⟨w,K,ck,inK,ofK,line⟩ := squeeze_slab_trace cA ofA hb fixed below
  exact ⟨w,K,ck,inK,ofK,fun t ht => (line t).trans (action t ht)⟩

/-- An ambient unknot in the full product meeting the plane of height zero
in one standard marked germ splits into unknotted half-space traces. -/
theorem separate_compact_trace (e : (V × ℝ) ≃ₜ R3) {m : V} {v : R3}
    (hv : ‖v‖ = 1) (axis : ∀ t : ℝ, e (m,t) = t • v) (shrink : HasTransverseShrinks m)
    (u : V × ℝ ≃ₜ V × ℝ) {A : Set (V × ℝ)} (cA : IsCompact A) (off : EqOn u id Aᶜ)
    (g₀ : ⇑u =ᶠ[𝓝 (m,0)] id)
    (lower : ∀ t : ℝ, t < 0 → (u (m,t)).2 < 0) (upper : ∀ t : ℝ, 0 < t → 0 < (u (m,t)).2) :
    ∃ (W : V × ℝ ≃ₜ V × ℝ) (K : Set (V × ℝ)), IsCompact K ∧
      K ⊆ Prod.snd ⁻¹' Iio (0:ℝ) ∧ EqOn W id Kᶜ ∧ ∀ t ≤ (0:ℝ), W (m,t) = u (m,t) := by
  obtain ⟨B,bnd⟩ := cA.exists_bound_of_continuousOn (continuous_snd.continuousOn : ContinuousOn (Prod.snd : V × ℝ → ℝ) A)
  let R := max 0 B+1
  have hR : 0 < R := by dsimp [R]; positivity
  have br : B < R := by dsimp [R]; linarith [le_max_right 0 B]
  let k := 2*R
  have hk : 0 < k := mul_pos two_pos hR
  let φ := (Homeomorph.addLeft (-1/2:ℝ)).trans (Homeomorph.smulOfNeZero k hk.ne' : ℝ ≃ₜ ℝ)
  let d := (Homeomorph.refl V).prodCongr φ
  let U := (d.trans u).trans d.symm
  have val (z : V × ℝ) : d z = (z.1,k*(-1/2+z.2)) := rfl
  have z₀ : d (m,0) = (m,-R) := by rw [val]; dsimp [k]; ring_nf
  have zM : d (m,1/2) = (m,0) := by rw [val]; norm_num
  have z₁ : d (m,1) = (m,R) := by rw [val]; dsimp [k]; ring_nf
  have interiorA (z : V × ℝ) (hz : z ∈ A) : -R < z.2 ∧ z.2 < R :=
    abs_lt.mp ((bnd z hz).trans_lt br)
  have reinsert (z : V × ℝ) (hz : d z ∉ A) : U z = z := by
    change d.symm (u (d z)) = z
    rw [off hz,id_eq,d.symm_apply_apply]
  have ord (x y : ℝ) : φ x < φ y ↔ x < y := by
    change k*(-1/2+x) < k*(-1/2+y) ↔ _
    simp only [mul_lt_mul_iff_right₀ hk,add_lt_add_iff_left]
  have undo (z : V × ℝ) : φ (U z).2 = (u (d z)).2 :=
    congrArg (fun x : V × ℝ => x.2) (d.apply_symm_apply (u (d z)))
  have bounds (z : V × ℝ) (hz : z.2 ∈ Ioo (0:ℝ) 1) : (U z).2 ∈ Ioo (0:ℝ) 1 := by
    by_cases mem : d z ∈ A
    · have mem' : u (d z) ∈ A := by
        by_contra h
        have eq : u (d z) = d z := u.injective (off h)
        exact h (eq.symm ▸ mem)
      have inside := interiorA _ mem'
      constructor
      · apply (ord _ _).mp
        rw [undo,show φ 0 = -R from congrArg (fun q : V × ℝ => q.2) z₀]
        exact inside.1
      · apply (ord _ _).mp
        rw [undo,show φ 1 = R from congrArg (fun q : V × ℝ => q.2) z₁]
        exact inside.2
    · rwa [reinsert _ mem]
  have openA : IsOpen (d ⁻¹' Aᶜ) := by
    let : T2Space (V × ℝ) := e.symm.t2Space
    exact cA.isClosed.isOpen_compl.preimage d.continuous
  have fixed {z : V × ℝ} (hz : d z ∉ A) : ⇑U =ᶠ[𝓝 z] id := by
    filter_upwards [openA.mem_nhds hz] with w hw
    exact reinsert w hw
  have seam : ⇑U =ᶠ[𝓝 (m,1/2)] id := by
    filter_upwards [d.continuous.continuousAt (x := (m,1/2)) (zM.symm ▸ g₀)] with z hz
    change d.symm (u (d z)) = z
    rw [hz,id_eq,d.symm_apply_apply]
  have non (z : V × ℝ) (hz : z.2 ∉ Ioo (0:ℝ) 1) : U z = z := by
    apply reinsert
    intro mem
    have h := interiorA _ mem
    change -R < k*(-1/2+z.2) ∧ k*(-1/2+z.2) < R at h
    apply hz
    change 0 < z.2 ∧ z.2 < 1
    rw [← ord 0 z.2,← ord z.2 1,show φ 0 = -R from congrArg (fun q : V × ℝ => q.2) z₀,
      show φ 1 = R from congrArg (fun q : V × ℝ => q.2) z₁]
    exact h
  have li (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) : (U (m,t)).2 ∈ Ioo (0:ℝ) (1/2) := by
    refine ⟨(bounds _ ⟨ht.1,by linarith [ht.2]⟩).1,(ord _ _).mp ?_⟩
    rw [undo,show φ (1/2) = 0 from congrArg (fun q : V × ℝ => q.2) zM]
    exact lower (k*(-1/2+t)) (mul_neg_of_pos_of_neg hk (by linarith [ht.2]))
  have ri (t : ℝ) (ht : t ∈ Ioo (1/2:ℝ) 1) : (U (m,t)).2 ∈ Ioo (1/2:ℝ) 1 := by
    refine ⟨(ord _ _).mp ?_,(bounds _ ⟨by linarith [ht.1],ht.2⟩).2⟩
    rw [undo,show φ (1/2) = 0 from congrArg (fun q : V × ℝ => q.2) zM]
    exact upper (k*(-1/2+t)) (mul_pos hk (by linarith [ht.1]))
  obtain ⟨w,K,cK,into,wfix,act⟩ := supported_separation e hv axis shrink U non
    (fixed (by rw [z₀]; exact fun h => (interiorA _ h).1.false)) seam
    (fixed (by rw [z₁]; exact fun h => (interiorA _ h).2.false)) li ri
  refine ⟨(d.symm.trans w).trans d,d '' K,cK.image d.continuous,?_,fun z hz => ?_,fun t ht => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    change k*(-1/2+z.2) < 0
    exact mul_neg_of_pos_of_neg hk (by linarith [show z.2 < 1/2 from into hz])
  · change d (w (d.symm z)) = z
    rw [wfix (show d.symm z ∉ K from fun h => hz ⟨_,h,d.apply_symm_apply z⟩),id_eq,d.apply_symm_apply]
  · have small : φ.symm t ≤ 1/2 := le_of_not_gt (fun big => ht.not_gt (by
      have hh := (ord _ _).mpr big
      rwa [φ.apply_symm_apply,show φ (1/2) = 0 from congrArg (fun q : V × ℝ => q.2) zM] at hh))
    change d (w (m,φ.symm t)) = u (m,t)
    rw [act _ small]
    change d (d.symm (u (m,φ (φ.symm t)))) = u (m,t)
    rw [d.apply_symm_apply,φ.apply_symm_apply]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
