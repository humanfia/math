import Submission.Lib.LayerHalfArcs
import Submission.Lib.PhaseFactorKernel
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.ResidueSampling
import Submission.Obl.E197__exists_flow_detecting_residue_arcs

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.ResidueArcs
open Submission.Lib.PhaseFibreGeometry Submission.Lib.PhaseFactorKernel
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology

private theorem shift_mem (m : Model) : m.shift ∈ shiftGroup m :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _)

private theorem shift_eq_of_torsion {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {v : Torus} (hv : IsOfFinAddOrder v) :
    ∃ η : Coeff, evalChar η (ordinaryProjection m m.shift) = v := by
  obtain ⟨n,hn,hv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hv
  obtain ⟨d,hd,heq⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hv
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ho := hm.2.2.2.2.2.2.2.2.1
  have hf := hm.2.2.2.2.2.2.2.1
  have hδ : m.shift (m.ordinaryCoordinate q) = ((1/((q : ℝ)+1) : ℝ) : Torus) :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hf _) <|
      tendsto_const_nhds.congr (fun j ↦ (ho j q).symm)
  refine ⟨Finsupp.single q (d : ℤ), ?_⟩
  rw [evalChar_single]
  change (d : ℤ) • m.shift (m.ordinaryCoordinate q) = v
  rw [hδ, ← AddCircle.coe_zsmul, ← heq]
  congr 1
  simp [zsmul_eq_mul,div_eq_mul_inv]

/-- A fixed character of finite order at the shift can be made zero on the
entire fixed-anchor group by subtracting a character on ordinary residues. -/
theorem normalize_torsion_shift {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    (γ : Coeff) (ht : IsOfFinAddOrder (characterValue γ m.shift)) :
    ∃ η : Coeff, ∀ h ∈ shiftGroup m,
      evalChar (γ - η.mapDomain m.ordinaryCoordinate) h = 0 := by
  obtain ⟨η,hη⟩ := shift_eq_of_torsion hm ht
  let χ := evalChar (γ - η.mapDomain m.ordinaryCoordinate)
  have hz : χ m.shift = 0 := by
    change (evalChar (γ-η.mapDomain m.ordinaryCoordinate)) m.shift = 0
    rw [map_sub, AddMonoidHom.sub_apply]
    exact sub_eq_zero.mpr ((character_pullback m.ordinaryCoordinate η m.shift).trans hη).symm
  refine ⟨η, fun h hh ↦ ?_⟩
  exact (AddSubgroup.topologicalClosure_minimal _ (AddSubgroup.zmultiples_le.mpr
    (show m.shift ∈ χ.ker from hz))
    (show IsClosed (χ.ker : Set Phase) from isClosed_singleton.preimage (continuous_evalChar _))) hh

/-- With an infinite-order shift angle, even anchors of ordinary residue zero
realize every angle. -/
theorem shift_surjective_on_zero_residue {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    (γ : Coeff) (ht : ¬ IsOfFinAddOrder (evalChar γ m.shift)) (τ : Torus) :
    ∃ h ∈ shiftGroup m, ordinaryProjection m h = 0 ∧ evalChar γ h = τ := by
  let H := shiftGroup m
  let L := H ⊓ (ordinaryProjection m).ker
  let B := L.map (evalChar γ)
  have hH : IsClosed (H : Set Phase) := AddSubgroup.isClosed_topologicalClosure _
  have hL : IsClosed (L : Set Phase) := hH.inter
    (isClosed_singleton.preimage (continuous_ordinaryProjection m))
  have hB : IsClosed (B : Set Torus) := (hL.isCompact.image (continuous_evalChar γ)).isClosed
  suffices τ ∈ B by
    obtain ⟨p,⟨hp,hp₀⟩,hpτ⟩ := this
    exact ⟨p,hp,hp₀,hpτ⟩
  apply hB.closure_subset
  apply (AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr ?_ : Dense (B : Set Torus)) τ
  intro a ha hb
  let n := addOrderOf a
  have hkill : ∀ p ∈ L, n • evalChar γ p = 0 := by
    intro p hp
    obtain ⟨k,hk⟩ := (show evalChar γ p ∈ AddSubgroup.zmultiples a from
      hb ▸ (show evalChar γ p ∈ B from ⟨p,hp,rfl⟩))
    rw [← hk, smul_comm, show n • a = 0 from addOrderOf_nsmul_eq_zero a, smul_zero]
  obtain ⟨η,hη⟩ := character_through_image hH (ordinaryProjection m)
    (continuous_ordinaryProjection m) (n • γ) (fun p hp hp₀ ↦ by
      change evalChar (n • γ) p = 0
      simpa only [map_nsmul, AddMonoidHom.nsmul_apply] using hkill p ⟨hp,hp₀⟩)
  have htord (i : ℕ) : IsOfFinAddOrder ((ordinaryProjection m m.shift) i) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨i+1,Nat.succ_pos _,ordinary_torsion hm _ _ hm.2.2.2.1⟩
  have hηord : IsOfFinAddOrder (evalChar η (ordinaryProjection m m.shift)) := by
    clear hη
    induction η using Finsupp.induction_linear with
    | zero => simp
    | add i j hi hj => simpa only [map_add, AddMonoidHom.add_apply] using hi.add hj
    | single i z => rw [evalChar_single]; exact (htord i).zsmul
  have heq : n • evalChar γ m.shift = evalChar η (ordinaryProjection m m.shift) := by
    simpa only [map_nsmul, AddMonoidHom.nsmul_apply] using
      (show evalChar (n • γ) m.shift = evalChar η (ordinaryProjection m m.shift) from
        hη m.shift (shift_mem m))
  exact ht ((heq ▸ hηord : IsOfFinAddOrder (n • evalChar γ m.shift)).of_nsmul ha)

theorem nontrivial_sub_ordinary {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {γ : Coeff} (hg : NontrivialOnConnected m γ) (η : Coeff) :
    NontrivialOnConnected m (γ - η.mapDomain m.ordinaryCoordinate) := by
  obtain ⟨p,hp,hg⟩ := hg
  refine ⟨p,hp,?_⟩
  have ho : project m.ordinaryCoordinate (p : Phase) = 0 :=
    (mem_ordinaryKernel_of_mem_component hm hp).2
  change evalChar (γ - η.mapDomain m.ordinaryCoordinate) (p : Phase) ≠ 0
  rw [map_sub, AddMonoidHom.sub_apply]
  have hη : evalChar (η.mapDomain m.ordinaryCoordinate) (p : Phase) = 0 := by
    change characterValue _ _ = 0
    rw [character_pullback, ho]
    exact (evalChar η).map_zero
  rw [hη,sub_zero]
  exact hg

theorem fibre_projects_to_residue {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ p ∂fibreLaw m s, project m.ordinaryCoordinate p = s := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  have hπ := (continuous_ordinaryProjection m).measurable
  have hs : MeasurableSet {z : Phase × Phase | ordinaryProjection m z.2 = z.1} :=
    measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
  apply (Measure.ae_compProd_iff (κ := fibre m) hs).mp
  rw [Submission.Obl.E197__exists_flow_detecting_residue_arcs.ordinary_fibre_disintegration hm]
  exact (ae_map_iff (hπ.prodMk measurable_id).aemeasurable hs).mpr (.of_forall fun _ ↦ rfl)

/-- Changing a character by any ordinary character only translates the cut on a fibre. -/
theorem arcAt_sub_ordinary {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ (x : ℝ) (γ η : Coeff) (θ : Torus),
      ArcAt m s x γ θ ↔ ArcAt m s x (γ-η.mapDomain m.ordinaryCoordinate)
        (θ-characterValue η s) := by
  filter_upwards [fibre_projects_to_residue hm] with s hs x γ η θ
  apply eventually_congr
  filter_upwards [hs] with p hp
  have h : characterValue (γ-η.mapDomain m.ordinaryCoordinate) p - (θ-characterValue η s) =
      characterValue γ p - θ := by
    change evalChar (γ-η.mapDomain m.ordinaryCoordinate) p - _ = _
    rw [map_sub, AddMonoidHom.sub_apply]
    change characterValue γ p - characterValue (η.mapDomain m.ordinaryCoordinate) p - _ = _
    rw [character_pullback, hp]
    abel
  simp only [h]

end Submission.Obl.E197__stationary_half_arcs_null_on_band
