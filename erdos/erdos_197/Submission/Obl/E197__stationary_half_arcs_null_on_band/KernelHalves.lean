import Submission.Lib.StationaryArcKernels
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.ResidueSampling

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Function Filter Set MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry Submission.Lib.StationaryArcKernels
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open scoped Topology

/-- The ordinary kernel is divisible by two, using its dense real flow. -/
theorem exists_ordinaryKernel_half {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (z : ordinaryKernel m) : ∃ y : ordinaryKernel m, y+y = z := by
  let : CompactSpace (ordinaryKernel m) := isCompact_iff_compactSpace.mp (isClosed_ordinaryKernel hm).isCompact
  obtain ⟨u,_,hdense⟩ := exists_dense_flow hm
  refine hdense.induction_on (p := fun x ↦ ∃ y : ordinaryKernel m, y+y=x) z ?_ ?_
  · exact (isCompact_range (show Continuous (fun y : ordinaryKernel m ↦ y+y) from
      continuous_id.add continuous_id)).isClosed
  · intro t
    exact ⟨u (t/2), by rw [← map_add]; congr 1; ring⟩

/-- Splitting the two possible angles of a half preserves its ordinary coordinates. -/
private theorem split_half_angle {m : Model} {γ : Coeff}
    (u : ℝ →+ Phase) (hu : ∀ t, u t ∈ ordinaryKernel m)
    (hangle : ∀ t : ℝ, characterValue γ (u t) = (t : Torus))
    (z : angleKernel m γ) {y : Phase} (hyG : y ∈ m.group) (hy : y+y = z) :
    ∃ v : angleKernel m γ, ordinaryProjection m v = ordinaryProjection m y ∧
      ((z : Phase) = (v : Phase)+v ∨ (z : Phase) = (v : Phase)+v+u 1) := by
  have hd : (2 : ℕ) • evalChar γ y = 0 := by
    rw [two_nsmul, ← map_add, hy]
    exact z.property.2
  obtain ⟨n,hn,hval⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp hd
  interval_cases n
  · have hz' : evalChar γ y = 0 := by simpa using hval.symm
    exact ⟨⟨y,hyG,hz'⟩,rfl,Or.inl hy.symm⟩
  · have hang : evalChar γ y = evalChar γ (u (1/2)) := by
      change _ = characterValue γ (u (1/2))
      rw [hangle]
      simpa using hval.symm
    have hyu := m.group.sub_mem hyG (hu (1/2)).1
    refine ⟨⟨y-u (1/2),hyu,
      (show evalChar γ (y-u (1/2)) = 0 by rw [map_sub, hang, sub_self])⟩,(show ordinaryProjection m (y-u (1/2)) = _ by rw [map_sub, (hu (1/2)).2, sub_zero]),Or.inr ?_⟩
    have hu1 : u 1 = u (1/2)+u (1/2) := by rw [← map_add]; norm_num
    change (z : Phase) = (y-u (1/2))+(y-u (1/2))+u 1
    rw [← hy,hu1]
    abel

/-- Halving an angle-zero site in the ordinary kernel gives angle zero or a half-turn.
The latter half becomes an angle-zero site after subtracting the lifted half-turn. -/
theorem exists_angleKernel_half_or_turn {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (u : ℝ →+ Phase) (hu : ∀ t, u t ∈ ordinaryKernel m)
    (hangle : ∀ t : ℝ, characterValue γ (u t) = (t : Torus))
    (z : angleKernel m γ) (hz : project m.ordinaryCoordinate (z : Phase) = 0) :
    ∃ v : angleKernel m γ, project m.ordinaryCoordinate (v : Phase) = 0 ∧
      ((z : Phase) = (v : Phase)+v ∨ (z : Phase) = (v : Phase)+v+u 1) := by
  obtain ⟨y,hy'⟩ := exists_ordinaryKernel_half hm ⟨z, z.property.1,hz⟩
  have hy : (y : Phase)+y = z := congrArg Subtype.val hy'
  obtain ⟨v,hv,hcase⟩ := split_half_angle u hu hangle z y.property.1 hy
  exact ⟨v,hv.trans y.property.2,hcase⟩

/-- Every full model phase is twice a full model phase, possibly translated by the shift. -/
theorem full_group_even_or_odd {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (z : Phase) (hz : z ∈ m.group) :
    ∃ y ∈ m.group, z = y+y ∨ z = y+y+m.shift := by
  let π := ordinaryProjection m
  let S := (shiftGroup m).map π
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  have he : ∀ᵐ q ∂m.haar, π q ∈ S := ordinary_in_shift_image hm
  have ht : MeasurePreserving (fun q : Phase ↦ z+q) m.haar m.haar :=
    ⟨measurable_const_add _,hm.2.2.2.2.2.2.1 z hz⟩
  obtain ⟨q,hq,hzq⟩ := (he.and (ht.quasiMeasurePreserving.ae he)).exists
  obtain ⟨h,hh,hhz⟩ : π z ∈ S := by
    simpa only [map_add, add_sub_cancel_right] using S.sub_mem hzq hq
  have hzh : z-h ∈ ordinaryKernel m :=
    ⟨m.group.sub_mem hz (shiftGroup_le hm hh), by change π (z-h) = 0; rw [map_sub, hhz, sub_self]⟩
  obtain ⟨b,hb⟩ := exists_ordinaryKernel_half hm ⟨z-h,hzh⟩
  have hdouble : (b : Phase)+b = z-h := congrArg Subtype.val hb
  let B := (fun p : Phase ↦ p+p) '' (m.group : Set Phase)
  have hc : IsClosed B := (hm.2.2.1.isCompact.image (continuous_id.add continuous_id)).isClosed
  have cover : h ∈ B ∪ (fun p : Phase ↦ p-m.shift) ⁻¹' B := by
    apply closure_minimal (s := range (fun n : ℤ ↦ n • m.shift)) _ (hc.union
      (hc.preimage (continuous_id.sub continuous_const))) hh
    rintro _ ⟨n,rfl⟩
    rcases Int.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact Or.inl ⟨k • m.shift,m.group.zsmul_mem hm.2.2.2.1 k,(add_zsmul ..).symm⟩
    · right
      exact ⟨k • m.shift,m.group.zsmul_mem hm.2.2.2.1 k,by simp [add_zsmul, mul_zsmul, two_zsmul]⟩
  have lift_half (a : Phase) (ha : a ∈ m.group) : (b : Phase)+a ∈ m.group :=
    m.group.add_mem b.property.1 ha
  rcases cover with ⟨a,ha,heq⟩ | ⟨a,ha,heq⟩
  · refine ⟨(b : Phase)+a,lift_half a ha,Or.inl ?_⟩
    change a+a = h at heq
    calc
      z = (b+b : ordinaryKernel m).val+h := by change z = ((b:Phase)+b)+h; rw [hdouble]; abel
      _ = _ := by change (b:Phase)+b+h = _; rw [← heq]; abel
  · refine ⟨(b : Phase)+a,lift_half a ha,Or.inr ?_⟩
    change a+a = h-m.shift at heq
    have heq' : h = a+a+m.shift := by rw [heq]; abel
    calc
      z = (b+b : ordinaryKernel m).val+h := by change z = ((b:Phase)+b)+h; rw [hdouble]; abel
      _ = _ := by change (b:Phase)+b+h = _; rw [heq']; abel

/-- A measurable homomorphism with countably many image cosets sends Haar probability
to an absolutely continuous measure. Haar-typical translations avoid each given null
set on almost all image points. One such translation belongs to the image itself. -/
theorem nonsingular_of_countable_cosets {G ι : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] [Countable ι] (μ : Measure G)
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] (f : G →+ G) (hf : Measurable f)
    (a : ι → G) (hc : ∀ x, ∃ i, x-a i ∈ f.range) : QuasiMeasurePreserving f μ μ := by
  have hpos : ∃ᵐ x ∂μ, x ∈ f.range := by
    by_contra hn
    have hn' := not_frequently.mp hn
    have ht (i : ι) : ∀ᵐ x ∂μ, x-a i ∉ f.range :=
      (measurePreserving_sub_right μ (a i)).quasiMeasurePreserving.ae hn'
    obtain ⟨x,hx⟩ := (ae_all_iff.mpr ht).exists
    obtain ⟨i,hi⟩ := hc x
    exact hx i hi
  refine ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun E hE hzero ↦ ?_⟩
  rw [Measure.map_apply hf hE]
  have hno := measure_eq_zero_iff_ae_notMem.mp hzero
  have he : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, f y+x ∉ E := .of_forall fun y ↦
    (measurePreserving_add_left μ (f y)).quasiMeasurePreserving.ae hno
  have he' := (Measure.ae_ae_comm (p := fun y x ↦ f y+x ∉ E)
    (((hf.comp measurable_fst).add measurable_snd) hE).compl).mp he
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := (hpos.and_eventually he').exists
  apply measure_eq_zero_iff_ae_notMem.mpr
  simpa only [map_sub, sub_add_cancel, mem_preimage] using
    (measurePreserving_sub_right μ v).quasiMeasurePreserving.ae hv

/-- Doubling in the angular kernel has at most four image cosets. The parity of the
ambient shift and the two possible half-turns provide representatives. -/
theorem nonsingular_angleKernel_double {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (u : ℝ →+ Phase) (hu : ∀ t, u t ∈ ordinaryKernel m)
    (hangle : ∀ t : ℝ, characterValue γ (u t) = (t : Torus))
    (μ : Measure (angleKernel m γ)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    QuasiMeasurePreserving (fun x ↦ x+x) μ μ := by
  let : SecondCountableTopology Torus := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Torus))
  let : SecondCountableTopology (angleKernel m γ) := TopologicalSpace.Subtype.secondCountableTopology _
  let K := angleKernel m γ
  let f : K →+ K := AddMonoidHom.id K + AddMonoidHom.id K
  let t : ℝ := ((AddCircle.equivIco (1 : ℝ) 0 (evalChar γ m.shift)) : Ico (0 : ℝ) (0+1))
  have hr : (t : Torus) = evalChar γ m.shift := AddCircle.coe_equivIco
  let a : K := ⟨m.shift-u t, m.group.sub_mem hm.2.2.2.1 (hu t).1,
    (show evalChar γ (m.shift-u t) = 0 by
      rw [map_sub, show evalChar γ (u t) = (t : Torus) from hangle t, hr, sub_self])⟩
  let turn : K := ⟨u 1,(hu 1).1,(hangle 1).trans (AddCircle.coe_period (p := (1 : ℝ)))⟩
  let representatives (b : Bool × Bool) : K := (if b.1 then a else 0)+(if b.2 then turn else 0)
  apply nonsingular_of_countable_cosets μ f (measurable_id.add measurable_id) representatives
  intro z
  have ambient : ∃ b : Bool, ∃ y ∈ m.group,
      y+y = ((z - (if b then a else 0) : K) : Phase) := by
    obtain ⟨y,hy,h | h⟩ := full_group_even_or_odd hm z z.property.1
    · exact ⟨false,y,hy,by simpa using h.symm⟩
    · refine ⟨true,y+u (t/2),m.group.add_mem hy (hu (t/2)).1,?_⟩
      change y+u (t/2)+(y+u (t/2)) = (z : Phase)-(m.shift-u t)
      have ht : u (t/2)+u (t/2)=u t := by rw [← map_add]; congr 1; ring
      rw [h,show y+u (t/2)+(y+u (t/2)) = (y+y)+(u (t/2)+u (t/2)) by abel,ht]
      abel
  obtain ⟨b,y,hy,he⟩ := ambient
  obtain ⟨v,_,h | h⟩ := split_half_angle u hu hangle (z - (if b then a else 0)) hy he
  · refine ⟨(b,false),v,?_⟩
    change v+v = z-((if b then a else 0)+0)
    rw [add_zero]
    exact Subtype.ext h.symm
  · refine ⟨(b,true),v,?_⟩
    change v+v = z-((if b then a else 0)+turn)
    have eq : z-(if b then a else 0) = v+v+turn := Subtype.ext h
    rw [← sub_sub, eq, add_sub_cancel_right]

end Submission.Obl.E197__stationary_half_arcs_null_on_band
