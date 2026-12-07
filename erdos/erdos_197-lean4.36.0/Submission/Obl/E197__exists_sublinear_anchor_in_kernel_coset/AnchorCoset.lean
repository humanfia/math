import Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset.AnchorSamples
import Submission.Lib.PhaseFactorKernel
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Doubling

namespace Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset

open Set Filter Function MeasureTheory
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open Submission.Lib.StationaryArcKernels Submission.Lib.PhaseFactorKernel
open scoped Topology

/-- Near the origin a fixed positive circle multiple stretches distances by its
integer factor, with no wrapping. -/
private theorem norm_small_multiple (n : ℕ) (x : Torus) (h : (n:ℝ)*‖x‖ ≤ 1/2) :
    ‖n • x‖ = (n:ℝ)*‖x‖ := by
  let t : ℝ := ((AddCircle.equivIco (1:ℝ) (-(1/2)) x) : Ico (-(1/2):ℝ) (-(1/2)+1))
  have he : (t : Torus) = x := AddCircle.coe_equivIco
  have hb : |t| ≤ 1/2 := by
    have ht : t ∈ Ico (-(1/2):ℝ) (-(1/2)+1) := (AddCircle.equivIco _ _ x).property
    exact abs_le.mpr ⟨ht.1,by linarith [ht.2]⟩
  have en : ‖x‖ = |t| := he ▸ (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa using hb)
  have hrepr : (((n:ℝ)*t:ℝ):Torus) = n • x := by rw [← nsmul_eq_mul, AddCircle.coe_nsmul, he]
  rw [← hrepr, en, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
    simpa only [abs_one, abs_mul, Nat.abs_cast, ← en] using h)]
  rw [abs_mul, Nat.abs_cast]

/-- A vanishing drift whose fixed multiple is negligible on the model scale
remains negligible after multiplication by any sublinear sequence of entries. -/
private theorem nsmul_drift_tendsto {N : ℕ → ℝ} (hN : ∀ j, 0 < N j)
    (a : ℕ → ℕ) (ha : Tendsto (fun j ↦ (a j : ℝ)/N j) atTop (𝓝 0))
    {v : ℕ → Torus} (hv : Tendsto v atTop (𝓝 0)) {n : ℕ} (hn : 0 < n)
    (hrel : Tendsto (fun j ↦ N j*‖n • v j‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ a j • v j) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hv' : Tendsto (fun j ↦ (n:ℝ)*‖v j‖) atTop (𝓝 0) := by simpa using hv.norm.const_mul (n:ℝ)
  have htop : Tendsto (fun j ↦ ((a j:ℝ)/N j)*(N j*‖n • v j‖)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.mul hrel
  apply squeeze_zero' (.of_forall fun j ↦ norm_nonneg _) _ htop
  filter_upwards [hv'.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with j hj
  rw [← mul_assoc, div_mul_cancel₀ _ (hN j).ne', norm_small_multiple n _ hj.le]
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn)) (Nat.cast_nonneg _))

/-- A finite-order character of the angular kernel satisfies an integer relation
with the angular character on the full model group. -/
theorem relation_of_finite_order_on_angleKernel {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (γ η : Coeff) {n : ℕ} (hn : ∀ p ∈ angleKernel m γ, n • evalChar η p = 0) :
    ∃ k : ℤ, ∀ p ∈ m.group, evalChar (n • η-k • γ) p = 0 := by
  let π : Phase →+ Phase := AddMonoidHom.pi fun _ : ℕ ↦ evalChar γ
  obtain ⟨b,hb⟩ := character_through_image hm.2.2.1 π (continuous_pi fun _ ↦ continuous_evalChar γ)
    (n • η) (fun z hz hπ ↦ by
      change evalChar (n • η) z = 0
      simpa only [map_nsmul,AddMonoidHom.nsmul_apply] using hn z ⟨hz,congrFun hπ 0⟩)
  let k := b.sum fun _ a ↦ a
  refine ⟨k,fun p hp ↦ ?_⟩
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero, map_zsmul, AddMonoidHom.zsmul_apply]
  calc
    evalChar (n • η) p = characterValue b (π p) := hb p hp
    _ = k • evalChar γ p := Finset.sum_smul.symm

theorem drifting_anchor_in_coset {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (C : KernelChart m γ) (hshift : characterValue γ m.shift = 0)
    {h α : Phase} {τ : ℝ} (D : DriftingAnchor m γ h τ α) :
    ∃ v : angleKernel m γ, v ∈ connectedComponent 0 ∧ α = C.lift τ+h+(v : Phase) := by
  let K := angleKernel m γ
  have hK : IsClosed (K : Set Phase) :=
    hm.2.2.1.inter (isClosed_singleton.preimage (continuous_evalChar γ))
  obtain ⟨u,_,hu⟩ := Submission.Lib.PhaseFlows.exists_dense_component_flow K hK
  let L := u.range.topologicalClosure
  have hL : (L : Set Phase) = connectedComponentIn (K : Set Phase) 0 := hu
  let z := α-C.lift τ-h
  suffices hz : z ∈ L by
    have hv : z ∈ connectedComponentIn (K : Set Phase) 0 := hL ▸ hz
    rw [connectedComponentIn_eq_image K.zero_mem] at hv
    obtain ⟨v,hv,heq⟩ := hv
    refine ⟨v,hv,?_⟩
    change (v : Phase) = α-C.lift τ-h at heq
    rw [heq]
    abel
  apply Submission.Lib.PhaseFlows.mem_of_annihilator L (AddSubgroup.isClosed_topologicalClosure _)
  intro η hη
  obtain ⟨n,hn,hord⟩ := torsion_of_trivial_on_connected K hK η (fun p hp ↦ hη p (show p ∈ (L : Set Phase) by rw [hL]; exact hp))
  obtain ⟨k,hrel⟩ := relation_of_finite_order_on_angleKernel hm γ η hord
  let rel := n • η-k • γ
  change ∀ p ∈ m.group, evalChar rel p = 0 at hrel
  let f (j : ℕ) := m.frequency (D.sample j)
  let w (j : ℕ) := f j-m.shift-C.lift (D.angle j)
  have hf : Tendsto f atTop (𝓝 m.shift) := hm.2.2.2.2.2.2.2.1.comp D.sample_tendsto
  have hlift : Tendsto (fun j ↦ C.lift (D.angle j)) atTop (𝓝 0) := by
    simpa only [comp_def,map_zero] using (C.continuous_lift.tendsto 0).comp D.angle_tendsto
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [sub_self,sub_zero] using (hf.sub_const m.shift).sub hlift
  have heta : Tendsto (fun j ↦ evalChar η (w j)) atTop (𝓝 0) := by
    simpa only [comp_def,map_zero] using ((continuous_evalChar η).tendsto 0).comp hw
  have hχw (j : ℕ) : evalChar γ (w j) = 0 := by
    change evalChar γ (f j-m.shift-C.lift (D.angle j)) = 0
    simp only [map_sub,show evalChar γ m.shift = 0 from hshift,
      show evalChar γ (f j) = (D.angle j : Torus) from D.angle_eq j,
      show evalChar γ (C.lift (D.angle j)) = _ from C.angle_lift _, sub_zero, sub_self]
  have eq (j : ℕ) : n • evalChar η (w j) = evalChar rel (f j) := calc
    _ = evalChar rel (w j) := by simp [rel, hχw]
    _ = _ := by
      change evalChar rel (f j-m.shift-C.lift (D.angle j)) = _
      simp only [map_sub,hrel _ hm.2.2.2.1,hrel _ (C.lift_mem _).1,sub_zero]
  have hrate := ((hm.2.2.2.2.2.2.2.2.2.1 rel).1 hrel).comp D.sample_tendsto
  have hrate' : Tendsto (fun j ↦ m.scale (D.sample j)*‖n • evalChar η (w j)‖) atTop (𝓝 0) := by
    simp only [eq]
    exact hrate
  have hsmall := nsmul_drift_tendsto (fun j ↦ hm.1 (D.sample j)) D.value D.sublinear heta hn hrate'
  have htors : n • evalChar η m.shift = 0 := hord m.shift ⟨hm.2.2.2.1,hshift⟩
  have hcon : ∀ᶠ j in atTop, (D.value j) • evalChar η m.shift =
      (D.reference j) • evalChar η m.shift := by
    filter_upwards [D.congruences n hn] with j hj
    obtain ⟨b,hb⟩ := hj
    have ht : ((D.value j : ℤ)-D.reference j) • evalChar η m.shift = 0 := by
      rw [hb,mul_comm,mul_zsmul,natCast_zsmul,htors,smul_zero]
    simpa only [sub_zsmul,← sub_eq_add_neg,natCast_zsmul,sub_eq_zero] using ht
  have href : Tendsto (fun j ↦ D.value j • evalChar η m.shift) atTop (𝓝 (evalChar η h)) :=
    (((continuous_evalChar η).tendsto h).comp D.reference_tendsto).congr' <|
      hcon.mono fun j hj ↦ (map_zsmul _ _ _).trans hj.symm
  have happ := ((continuous_evalChar η).tendsto α).comp D.phase_tendsto
  have hl := ((continuous_evalChar η).comp C.continuous_lift).continuousAt.tendsto.comp D.angle_scaled
  have hlim : Tendsto (fun j ↦ D.value j • evalChar η (w j)) atTop (𝓝 (evalChar η z)) := by
    have hd := (happ.sub href).sub hl
    have horder : evalChar η α - evalChar η h - evalChar η (C.lift τ) = evalChar η z := by
      dsimp only [z]
      rw [map_sub,map_sub]
      abel
    rw [← horder]
    refine hd.congr fun j ↦ ?_
    change evalChar η (D.value j • f j)-D.value j • evalChar η m.shift-
      evalChar η (C.lift ((D.value j:ℝ)*D.angle j)) = D.value j • evalChar η (f j-m.shift-C.lift (D.angle j))
    rw [← nsmul_eq_mul,map_nsmul,map_nsmul,map_nsmul,map_sub,map_sub,nsmul_sub,nsmul_sub]
  exact tendsto_nhds_unique hlim hsmall

/-- A colour entry attains every prescribed fixed shift modulo the connected angular
kernel, at some strictly positive angle below the given bound. -/
theorem exists_attainable_kernel_component {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (he : AvoidingPartition e) {d : ℝ} (hd : 0 < d) (hprop : Submission.Lib.WideBandCells.LowerProportions e 1 3 d)
    {γ : Coeff} (C : KernelChart m γ) (hshift : characterValue γ m.shift = 0) (hs : PositiveSamples m γ)
    (c : Bool) (h : angleKernel m γ) (hfix : (h : Phase) ∈ shiftOrbit m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ ρ : ℝ) (v : angleKernel m γ), τ ∈ Ioo 0 ε ∧ v ∈ connectedComponent 0 ∧
      Submission.Lib.SublinearAnchors.Attainable e m c (C.lift τ + (h : Phase) + (v : Phase)) ρ := by
  have varies : ∃ p ∈ m.group, characterValue γ p ≠ 0 := by
    refine ⟨C.lift (1/2),(C.lift_mem _).1,?_⟩
    rw [C.angle_lift]
    exact Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.halfPhase_ne_zero
  obtain ⟨τ,ρ,α,hτ,ha,⟨D⟩⟩ := exists_drifting_anchor hm he hd hprop varies hshift hs c hfix hε
  obtain ⟨v,hv,hα⟩ := drifting_anchor_in_coset hm C hshift D
  exact ⟨τ,ρ,v,hτ,hv,hα ▸ ha⟩

end Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset
