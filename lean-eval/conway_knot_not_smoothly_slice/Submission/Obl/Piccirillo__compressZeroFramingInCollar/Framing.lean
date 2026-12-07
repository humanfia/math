import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube

namespace Submission.Obl.Piccirillo__compressZeroFramingInCollar

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MeridianModels
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff Topology

noncomputable section

/-- At height minus one half the compression acts on the whole attaching solid
torus. Its restriction to this level is a continuous injection of three-space. -/
private theorem spatial_slice {t : Tube} {k : ℝ} (C : Compression t k) :
    ∃ D : R3 → R3, Continuous D ∧ Injective D ∧
      ∀ u ∈ circle1, ∀ v, radius v < 1 → D (t (u,v)) = narrow k t (u,v) := by
  let D (x : R3) := (C.map (x,-1/2)).1
  have level (x : R3) : C.map (x,-1/2) = (D x,-1/2) := Prod.ext rfl (C.height _)
  refine ⟨D, continuous_fst.comp (C.map.continuous.comp (continuous_id.prodMk continuous_const)),
    ?_, ?_⟩
  · intro x y e
    have eq : C.map (x,-1/2) = C.map (y,-1/2) := by rw [level,level,e]
    exact congrArg Prod.fst (C.map.injective eq)
  · intro u hu v hv
    let w := (3/2 : ℝ) • u
    have hw : radius w = 3/2 := by
      simp [w, radius_smul, mem_circle.mp hu, abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    have hd : (radius w)⁻¹ • w = u := by
      rw [hw]
      exact inv_smul_smul₀ (by norm_num : (3:ℝ)/2 ≠ 0) u
    have att (s : Tube) : attach s (w,v) = (s (u,v),-1/2) := by
      change (s ((radius w)⁻¹ • w,v),1-radius w) = _
      rw [hd,hw]
      norm_num
    have hov : (w,v) ∈ overlap := ⟨⟨hw ▸ (by norm_num : (3:ℝ)/2 < 2),hv⟩,
      hw ▸ (by norm_num : (1:ℝ) < 3/2)⟩
    have eq := C.collar (w,v) hov
    rw [att,att] at eq
    exact congrArg Prod.fst eq

/-- Translate the old difference filling by the old parallel, apply the
injective spatial map to both points, and take their difference again. -/
private theorem narrow_filling {K : Knot} {t : Tube} (ht : IsZeroFraming K t)
    {k : ℝ} (C : Compression t k) :
    ∃ g : Params → R3, ContinuousOn g (disk2 ×ˢ circle1) ∧
      (∀ p ∈ disk2 ×ˢ circle1, g p ≠ 0) ∧ ∀ u ∈ circle1, ∀ v ∈ circle1,
        g (u,v) = narrow k t (u,0) - narrow k t (v,(1/2,0)) := by
  obtain ⟨D,dc,di,d⟩ := spatial_slice C
  obtain ⟨g,gc,gn,gb⟩ := ht.2.2.2.2
  let w : Plane := (1/2,0)
  have hw : radius w < 1 := by norm_num [w,radius,Real.sqrt_div']
  let b (p : Params) := t (p.2,w)
  have bc : ContinuousOn b (disk2 ×ˢ circle1) :=
    (tube_continuousOn ht).comp (continuous_snd.prodMk continuous_const).continuousOn
      (fun p hp => ⟨hp.2,hw.trans (by norm_num : (1:ℝ) < 2)⟩)
  refine ⟨fun p => D (g p + b p) - D (b p), (dc.comp_continuousOn (gc.add bc)).sub
    (dc.comp_continuousOn bc), ?_, ?_⟩
  · intro p hp e
    have eq : g p + b p = b p := di (sub_eq_zero.mp e)
    exact gn p hp (add_eq_right.mp eq)
  · intro u hu v hv
    change D (g (u,v) + t (v,w)) - D (t (v,w)) = _
    rw [gb u hu v hv, sub_add_cancel, d u hu 0 (radius_zero ▸ zero_lt_one), d v hv w hw]

theorem narrow_framing {K : Knot} {t : Tube} (ht : IsZeroFraming K t)
    {k : ℝ} (hk : k ∈ Ioc 0 1) (C : Compression t k) : IsZeroFraming K (narrow k t) := by
  let S (p : Params) : Params := (p.1,k • p.2)
  let R (p : Params) : Params := (p.1,k⁻¹ • p.2)
  have left : LeftInverse R S := fun p => Prod.ext rfl (inv_smul_smul₀ hk.1.ne' p.2)
  have rS (p : Params) : RegularAt S p := regularAt_of_leftInverse (g := R)
    (by dsimp [S]; fun_prop) (by dsimp [R]; fun_prop) (Eventually.of_forall left)
  have sm : MapsTo S collar collar := by
    intro p hp
    refine ⟨hp.1,hp.2.1,?_⟩
    change radius (k • p.2) < 2
    rw [radius_smul, abs_of_pos hk.1]
    exact (mul_le_of_le_one_left (radius_nonneg _) hk.2).trans_lt hp.2.2
  have att : attach (narrow k t) = attach t ∘ S := rfl
  have reg (p : Params) (hp : p ∈ collar) : RegularAt (attach (narrow k t)) p := by
    have old : RegularAt (attach t) (S p) :=
      ⟨ht.1.contDiffAt (collar_open.mem_nhds (sm hp)), ht.2.2.1 _ (sm hp)⟩
    exact old.comp (rS p)
  refine ⟨fun p hp => (reg p hp).smooth.contDiffWithinAt,
    att ▸ ht.2.1.comp left.injective.injOn sm, fun p hp => (reg p hp).inj, ?_, narrow_filling ht C⟩
  simpa only [narrow, smul_zero] using ht.2.2.2.1

end
end Submission.Obl.Piccirillo__compressZeroFramingInCollar
