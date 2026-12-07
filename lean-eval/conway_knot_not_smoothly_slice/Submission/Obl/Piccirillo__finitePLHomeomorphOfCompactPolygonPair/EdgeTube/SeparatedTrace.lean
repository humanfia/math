-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeparatedTrace.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceThickening

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack

variable {V : Type*} [TopologicalSpace V]

/-- Choose common inner cut heights for two proper traces with stationary
pole germs. On the discarded collars both charts remain stationary. -/
theorem trim_clocks (m : V) (u v : V × ℝ ≃ₜ V × ℝ) {L : ℝ} (hL : 0 < L)
    (u₀ : ⇑u =ᶠ[𝓝 (m,0)] id) (uL : ⇑u =ᶠ[𝓝 (m,L)] id)
    (v₀ : ⇑v =ᶠ[𝓝 (m,0)] id) (vL : ⇑v =ᶠ[𝓝 (m,L)] id)
    (inU : ∀ t ∈ Ioo 0 L, (u (m,t)).2 ∈ Ioo 0 L)
    (inV : ∀ t ∈ Ioo 0 L, (v (m,t)).2 ∈ Ioo 0 L) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < L ∧
      (∀ t ∈ Icc 0 L, t ∉ Ioo a b → ⇑u =ᶠ[𝓝 (m,t)] id ∧ ⇑v =ᶠ[𝓝 (m,t)] id) ∧
      ∀ t ∈ Ioo a b, (u (m,t)).2 ∈ Ioo a b ∧ (v (m,t)).2 ∈ Ioo a b := by
  let Z (g : V × ℝ ≃ₜ V × ℝ) := (fun t : ℝ => (m,t)) ⁻¹' interior {z | g z = z}
  have zmem (g : V × ℝ ≃ₜ V × ℝ) (t : ℝ) : t ∈ Z g ↔ ⇑g =ᶠ[𝓝 (m,t)] id :=
    mem_interior_iff_mem_nhds
  have zo (g : V × ℝ ≃ₜ V × ℝ) : IsOpen (Z g) :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  let B := Icc 0 L \ (Z u ∩ Z v)
  have cB : IsCompact B := isCompact_Icc.diff ((zo u).inter (zo v))
  have bnd : B ⊆ Ioo 0 L := by
    intro t ht
    exact ⟨ht.1.1.lt_of_ne (fun eq => ht.2 (eq ▸ ⟨(zmem _ _).mpr u₀,(zmem _ _).mpr v₀⟩)),
      ht.1.2.lt_of_ne (fun eq => ht.2 (eq.symm ▸ ⟨(zmem _ _).mpr uL,(zmem _ _).mpr vL⟩))⟩
  let H (g : V × ℝ ≃ₜ V × ℝ) (t : ℝ) := (g (m,t)).2
  have con (g : V × ℝ ≃ₜ V × ℝ) : Continuous (H g) :=
    continuous_snd.comp (g.continuous.comp (continuous_const.prodMk continuous_id))
  let T := insert (L/2) ((B ∪ H u '' B) ∪ H v '' B)
  have cT : IsCompact T := ((cB.union (cB.image (con u))).union (cB.image (con v))).insert _
  have between : T ⊆ Ioo 0 L := by
    rintro _ (rfl | ((ht | ⟨t,ht,rfl⟩) | ⟨t,ht,rfl⟩))
    · exact ⟨by linarith,by linarith⟩
    · exact bnd ht
    · exact inU _ (bnd ht)
    · exact inV _ (bnd ht)
  obtain ⟨l,ml,minim⟩ := cT.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨r,mr,maxim⟩ := cT.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  let a := l/2
  let b := (r+L)/2
  have al : a < l := by dsimp [a]; linarith [(between ml).1]
  have rb : r < b := by dsimp [b]; linarith [(between mr).2]
  have ha : 0 < a := half_pos (between ml).1
  have hb : b < L := by dsimp [b]; linarith [(between mr).2]
  have inner (t : ℝ) (ht : t ∈ T) : t ∈ Ioo a b := ⟨al.trans_le (minim ht),(maxim ht).trans_lt rb⟩
  refine ⟨a,b,ha,al.trans_le (le_trans (minim mr) rb.le),hb,fun t ht outside => ?_,fun t ht => ?_⟩
  · have stationary : t ∈ Z u ∩ Z v := by
      by_contra h
      exact outside (inner t (mem_insert_of_mem _ (Or.inl (Or.inl ⟨ht,h⟩))))
    exact ⟨(zmem _ _).mp stationary.1,(zmem _ _).mp stationary.2⟩
  · by_cases h : t ∈ Z u ∩ Z v
    · rw [show u (m,t) = (m,t) from ((zmem _ _).mp h.1).self_of_nhds,
        show v (m,t) = (m,t) from ((zmem _ _).mp h.2).self_of_nhds]
      exact ⟨ht,ht⟩
    · have bad : t ∈ B := ⟨⟨(ha.trans ht.1).le,(ht.2.trans hb).le⟩,h⟩
      exact ⟨inner _ (mem_insert_of_mem _ (Or.inl (Or.inr ⟨t,bad,rfl⟩))),
        inner _ (mem_insert_of_mem _ (Or.inr ⟨t,bad,rfl⟩))⟩

/-- A global unknotted trace crosses the middle plane once, from lower to
upper. The portion in the lower half then has an ambient presentation which
fixes the entire exterior line and the lower exterior half-space. -/
theorem separate_at_plane (e : (V × ℝ) ≃ₜ R3) (m : V) (shrink : HasTransverseShrinks m)
    (u : V × ℝ ≃ₜ V × ℝ) (off : ∀ x, x.2 ∉ Ioo (0:ℝ) 1 → u x = x)
    (g₀ : ⇑u =ᶠ[𝓝 (m,0)] id) (gM : ⇑u =ᶠ[𝓝 (m,1/2)] id) (g₁ : ⇑u =ᶠ[𝓝 (m,1)] id)
    (lower : ∀ t ∈ Ioo (0:ℝ) (1/2), (u (m,t)).2 ∈ Ioo (0:ℝ) (1/2))
    (upper : ∀ t ∈ Ioo (1/2:ℝ) 1, (u (m,t)).2 ∈ Ioo (1/2:ℝ) 1) :
    ∃ W : V × ℝ ≃ₜ V × ℝ, (∀ x, x.2 ≤ 0 → W x = x) ∧
      (∀ t ∈ Icc (0:ℝ) (1/2), W (m,t) = u (m,t)) ∧
      ∀ t : ℝ, 1/2 ≤ t → W (m,t) = (m,t) := by
  let v := ((shift (1/2)).trans u).trans (shift (-1/2))
  have vg (t : ℝ) (hg : ⇑u =ᶠ[𝓝 (m,1/2+t)] id) : ⇑v =ᶠ[𝓝 (m,t)] id := by
    have tend : Tendsto (shift (1/2)) (𝓝 (m,t)) (𝓝 (m,1/2+t)) := (shift (1/2)).continuous.continuousAt
    filter_upwards [tend.eventually hg] with z hz
    change shift (-1/2) (u (shift (1/2) z)) = z
    rw [hz,id_eq,shift_shift]
    norm_num [shift_apply]
  have vlow (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) : (v (m,t)).2 ∈ Ioo (0:ℝ) (1/2) := by
    have h := upper (1/2+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change (0:ℝ) < -1/2+(u (m,1/2+t)).2 ∧ -1/2+(u (m,1/2+t)).2 < 1/2
    constructor <;> linarith [h.1,h.2]
  obtain ⟨a,b,ha,ab,hb,ends,mid⟩ := trim_clocks m u v (by norm_num : (0:ℝ) < 1/2) g₀ gM
    (vg _ (by simpa using gM)) (vg _ (by norm_num; exact g₁)) lower vlow
  have atA := ends a ⟨ha.le,(ab.trans hb).le⟩ (fun h => h.1.false)
  have atB := ends b ⟨(ha.trans ab).le,hb.le⟩ (fun h => h.2.false)
  obtain ⟨f,⟨D⟩,fu⟩ := thicken_block m shrink u atA.1 atB.1 (fun t h => (mid t h).1)
  obtain ⟨g,_,gv⟩ := thicken_block m shrink v atA.2 atB.2 (fun t h => (mid t h).2)
  have extend (F : BlockChart m a b) (j : V × ℝ ≃ₜ V × ℝ)
      (inner : ∀ t ∈ Icc a b, F.map (m,t) = j (m,t))
      (edge : ∀ t ∈ Icc (0:ℝ) (1/2), t ∉ Ioo a b → ⇑j =ᶠ[𝓝 (m,t)] id)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : F.map (m,t) = j (m,t) := by
    by_cases h : t ∈ Ioo a b
    · exact inner _ (Ioo_subset_Icc_self h)
    · rw [F.off _ h,F.mark,show j (m,t) = (m,t) from (edge t ht h).self_of_nhds]
  apply extract_first_of_thickenings e ha hb f g D u off
  · exact fun t ht => (extend f u fu (fun t ht h => (ends t ht h).1) t ht).symm
  · intro t ht
    rw [extend g v gv (fun t ht h => (ends t ht h).2) t ht]
    change _ = shift (1/2) (shift (-1/2) (u (m,1/2+t)))
    rw [shift_shift]
    norm_num [shift_apply]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceStack
