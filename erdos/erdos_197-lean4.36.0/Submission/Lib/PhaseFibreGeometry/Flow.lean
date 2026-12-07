-- Adapted from: here:o017
import Submission.Lib.PhaseFibreGeometry.Characters

namespace Submission.Lib.PhaseFibreGeometry
open Submission.Lib.RankedDilation
open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section

def ordinaryProjection (m : Model) : Phase →+ Phase :=
  AddMonoidHom.mk' (project m.ordinaryCoordinate) (fun _ _ ↦ rfl)

def ordinaryKernel (m : Model) : AddSubgroup Phase :=
  m.group ⊓ (ordinaryProjection m).ker

theorem continuous_ordinaryProjection (m : Model) : Continuous (ordinaryProjection m) :=
  continuous_pi fun i ↦ continuous_apply (m.ordinaryCoordinate i)

theorem isClosed_ordinaryKernel {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    IsClosed (ordinaryKernel m : Set Phase) :=
  hm.2.2.1.inter (isClosed_singleton.preimage (continuous_ordinaryProjection m))

/-- The rate dichotomy detects exactly the finite-order characters by their value
at the shift. Adapted from the workspace's PhaseLimits.lean. -/
private theorem norm_nsmul_of_small {n : ℕ} {p : Torus} (hp : (n : ℝ) * ‖p‖ ≤ 1/2) :
    ‖n • p‖ = (n : ℝ) * ‖p‖ := by
  let r := AddCircle.equivIco (1 : ℝ) (-(1/2)) p
  have hr : ((r : ℝ) : Torus) = p := AddCircle.coe_equivIco
  have hn : ‖p‖ = |(r : ℝ)| := by
    rw [← hr]
    apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
    have hlo := r.property.1
    have hhi := r.property.2
    rw [abs_one, abs_le]
    exact ⟨hlo, by linarith⟩
  have hsmall : |(n : ℝ) * (r : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← hn, abs_one]
  calc
    ‖n • p‖ = |(n : ℝ) * (r : ℝ)| := by
      rw [← hr, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hsmall
    _ = _ := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), hn]

private theorem torsion_zero_of_shift_zero {e : Bool → ℕ → ℕ} {m : Model}
    (hm : m.Realizes e) (a : Coeff) {n : ℕ} (hn : 0 < n)
    (hrel : ∀ z ∈ m.group, n • evalChar a z = 0) (hs : evalChar a m.shift = 0) :
    ∀ z ∈ m.group, evalChar a z = 0 := by
  obtain ⟨-, -, -, -, -, -, -, hf, -, rates, -⟩ := hm
  have hv : Tendsto (fun j ↦ evalChar a (m.frequency j)) atTop (𝓝 0) :=
    hs ▸ (continuous_evalChar a).continuousAt.tendsto.comp hf
  have hsmall := (show Tendsto (fun j ↦ (n : ℝ) * ‖evalChar a (m.frequency j)‖) atTop (𝓝 0) by
    simpa only [norm_zero, mul_zero] using hv.norm.const_mul (n : ℝ)).eventually_lt_const
      (show (0 : ℝ) < 1/2 by norm_num)
  have hr := (rates (n • a)).1 (fun z hz ↦ by
    change evalChar (n • a) z = 0
    rw [map_nsmul, AddMonoidHom.nsmul_apply]; exact hrel z hz)
  have hrate : Tendsto (fun j ↦ (n : ℝ) * (m.scale j * ‖evalChar a (m.frequency j)‖))
      atTop (𝓝 0) := hr.congr' <| by
    filter_upwards [hsmall] with j hj
    change m.scale j * ‖evalChar (n • a) (m.frequency j)‖ = _
    rw [map_nsmul, AddMonoidHom.nsmul_apply, norm_nsmul_of_small hj.le, mul_left_comm]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hzero : Tendsto (fun j ↦ m.scale j * ‖evalChar a (m.frequency j)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hn', one_mul] using hrate.const_mul (n : ℝ)⁻¹
  intro z hz
  by_contra hne
  exact not_tendsto_atTop_of_tendsto_nhds hzero ((rates a).2 ⟨z,hz,hne⟩)

theorem ordinary_torsion {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (k : ℕ) (p : Phase) (hp : p ∈ m.group) : (k+1) • p (m.ordinaryCoordinate k) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, ho, rates, -⟩ := hm
  let a := Finsupp.single (m.ordinaryCoordinate k) ((k+1 : ℕ) : ℤ)
  have hev (q : Phase) : characterValue a q = (k+1) • q (m.ordinaryCoordinate k) := by
    change evalChar (Finsupp.single _ _) q = _
    simpa only [natCast_zsmul] using evalChar_single (m.ordinaryCoordinate k) ((k+1 : ℕ) : ℤ) q
  by_contra h
  have htop := (rates a).2 ⟨p, hp, fun he ↦ h ((hev p).symm.trans he)⟩
  have hzero (j : ℕ) : characterValue a (m.frequency j) = 0 := by
    rw [hev, ho, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_add_one]
    convert AddCircle.coe_period (p := (1 : ℝ)) using 2
    field_simp
  exact not_tendsto_const_atTop (0 : ℝ) atTop (by simpa only [hzero, norm_zero, mul_zero] using htop)

theorem torsion_vanishes_on_ordinaryKernel {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (a : Coeff) {n : ℕ} (hn : 0 < n) (hrel : ∀ p ∈ m.group, n • evalChar a p = 0)
    (p : ordinaryKernel m) : evalChar a (p : Phase) = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨v, -, hv⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp (hrel _ hm.2.2.2.1)
    let i := m.ordinaryCoordinate k
    let b := Finsupp.single i (v : ℤ)
    have hb (q : Phase) : evalChar b q = v • q i := by
      simpa only [natCast_zsmul] using evalChar_single i (v : ℤ) q
    have hs : m.shift i = ((1 / ((k : ℝ) + 1) : ℝ) : Torus) :=
      tendsto_nhds_unique (tendsto_pi_nhds.mp hm.2.2.2.2.2.2.2.1 i)
        (tendsto_const_nhds.congr fun j ↦ (hm.2.2.2.2.2.2.2.2.1 j k).symm)
    have he : evalChar b m.shift = evalChar a m.shift := by
      rw [hb, hs, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← hv, Nat.cast_succ, mul_one, div_eq_mul_inv,
        one_mul, div_eq_mul_inv]
    have hz := torsion_zero_of_shift_zero hm (a-b) hn (fun q hq ↦ by
      rw [map_sub, AddMonoidHom.sub_apply, nsmul_sub, hrel q hq, hb, smul_comm,
        ordinary_torsion hm k q hq, nsmul_zero, sub_zero]) (by simp only [map_sub,
          AddMonoidHom.sub_apply, he, sub_self]) (p : Phase) p.property.1
    have hpi : (p : Phase) i = 0 := congrFun (AddMonoidHom.mem_ker.mp p.property.2) k
    simpa only [map_sub, AddMonoidHom.sub_apply, hb, hpi, nsmul_zero, sub_zero] using hz

private def relations (G : AddSubgroup Phase) : AddSubgroup Coeff where
  carrier := {a | ∀ p ∈ G, evalChar a p = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb p hp; simp only [map_add, AddMonoidHom.add_apply, ha p hp, hb p hp, add_zero]
  neg_mem' := by intro a ha p hp; simp only [map_neg, AddMonoidHom.neg_apply, ha p hp, neg_zero]

/-- Embed the countable rationalized character group into the reals. Its kernel
on the integral coefficients consists exactly of the characters torsion on G. -/
private theorem exists_speed (G : AddSubgroup Phase) :
    ∃ v : Coeff →+ ℝ, ∀ a, v a = 0 ↔ ∃ n : ℕ, 0 < n ∧ ∀ p ∈ G, n • evalChar a p = 0 := by
  let D := Coeff ⧸ relations G
  let q : Coeff →+ D := QuotientAddGroup.mk' _
  let V := DivisibleHull D
  let j := DivisibleHull.coeAddMonoidHom D
  let : Countable V := Function.Surjective.countable (f := fun p : D × ℕ+ ↦ DivisibleHull.mk p.1 p.2)
    (fun x ↦ DivisibleHull.ind (fun m n ↦ ⟨(m,n), rfl⟩) x)
  obtain ⟨l, hl⟩ := Module.Free.exists_linearMap_injective_of_rank_lt
    (show Module.rank ℚ V < Module.rank ℚ ℝ from by
      rw [Real.rank_rat_real]
      exact (rank_le_card ℚ V).trans_lt (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum))
  refine ⟨l.toAddMonoidHom.comp (j.comp q), fun a ↦ ?_⟩
  change l (j (q a)) = 0 ↔ _
  rw [← l.map_zero, hl.eq_iff]
  change DivisibleHull.mk (q a) 1 = 0 ↔ _
  rw [← DivisibleHull.mk_zero (1 : ℕ+), DivisibleHull.mk_eq_mk]
  simp only [PNat.val_ofNat, one_smul, nsmul_zero, ← map_nsmul]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n.val, n.property, fun p hp ↦ ?_⟩
    have h : evalChar (n.val • a) p = 0 := (show n.val • a ∈ relations G from (QuotientAddGroup.eq_zero_iff _).mp hn) p hp
    simpa only [map_nsmul, AddMonoidHom.nsmul_apply] using h
  · rintro ⟨n, hn, h⟩
    refine ⟨⟨n, hn⟩, ?_⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    intro p hp
    change evalChar (n • a) p = 0
    simpa only [map_nsmul, AddMonoidHom.nsmul_apply] using h p hp

private def path (v : Coeff →+ ℝ) : ℝ →+ Phase :=
  Submission.Lib.PhaseFlows.slopeFlow (fun i ↦ v (Finsupp.single i 1))

private theorem evalChar_path (v : Coeff →+ ℝ) (a : Coeff) (t : ℝ) :
    evalChar a (path v t) = ((t * v a : ℝ) : Torus) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, AddMonoidHom.add_apply, map_add, mul_add, AddCircle.coe_add, ha, hb]
  | single i n =>
    rw [evalChar_single]
    change n • ((t * v (Finsupp.single i 1) : ℝ) : Torus) = _
    have h : Finsupp.single i n = n • Finsupp.single i (1 : ℤ) := (Finsupp.smul_single_one _ _).symm
    rw [h, map_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    congr 1; ring

/-- A continuous real line is dense in the kernel of ordinary residue
projection, including when the kernel is trivial. -/
theorem exists_dense_flow {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    ∃ u : ℝ →+ ordinaryKernel m, Continuous u ∧ DenseRange u := by
  obtain ⟨v, hv⟩ := exists_speed m.group
  have hpath : Continuous (path v) :=
    Submission.Lib.PhaseFlows.continuous_slopeFlow _
  have hker (t : ℝ) : path v t ∈ ordinaryKernel m := by
    constructor
    · refine Submission.Lib.PhaseFlows.mem_of_annihilator _ hm.2.2.1 _ fun a ha ↦ ?_
      have hz := (hv a).2 ⟨1, one_pos, fun p hp ↦ (one_smul ℕ _).trans (ha p hp)⟩
      change evalChar a (path v t) = 0
      rw [evalChar_path, hz, mul_zero, AddCircle.coe_zero]
    · ext i
      let a := Finsupp.single (m.ordinaryCoordinate i) (1 : ℤ)
      have hz := (hv a).2 ⟨i+1, Nat.succ_pos _, fun p hp ↦ by
        rw [evalChar_single, one_zsmul]; exact ordinary_torsion hm i p hp⟩
      change ((t * v a : ℝ) : Torus) = 0
      rw [hz, mul_zero, AddCircle.coe_zero]
  let u := (path v).codRestrict _ hker
  refine ⟨u, hpath.subtype_mk _, fun p ↦ ?_⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (p : Phase) ∈ closure (Subtype.val '' range u)
  rw [← range_comp]
  change (p : Phase) ∈ ((path v).range.topologicalClosure : Set Phase)
  apply Submission.Lib.PhaseFlows.mem_of_annihilator _ (AddSubgroup.isClosed_topologicalClosure _)
  intro a ha
  have hzero : v a = 0 := by
    by_contra hn
    have h := ha (path v ((1/2) / v a)) (AddSubgroup.le_topologicalClosure _
      ⟨_, rfl⟩)
    change evalChar a (path v _) = 0 at h
    rw [evalChar_path, div_mul_cancel₀ _ hn, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k,hk⟩ := h
    rw [zsmul_eq_mul, mul_one] at hk
    have hbad : (0 : ℝ) < k ∧ (k : ℝ) < 1 := by constructor <;> linarith
    have : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast hbad
    omega
  obtain ⟨n,hn,hrel⟩ := (hv a).1 hzero
  exact torsion_vanishes_on_ordinaryKernel hm a hn hrel p

/-- Points in the ordinary kernel are in the identity component of the full group. -/
theorem mem_component_of_mem_ordinaryKernel {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (z : ordinaryKernel m) : (⟨z, z.property.1⟩ : m.group) ∈ connectedComponent 0 := by
  obtain ⟨u, hu, hd⟩ := exists_dense_flow hm
  let : PreconnectedSpace (ordinaryKernel m) := hd.preconnectedSpace hu
  let ι (p : ordinaryKernel m) : m.group := ⟨p, p.property.1⟩
  have h : Continuous ι := continuous_subtype_val.subtype_mk _
  exact (isPreconnected_range h).subset_connectedComponent (⟨0, rfl⟩ : (0 : m.group) ∈ range ι)
    (mem_range_self z)

/-- Every connected component of a residue fibre translates from the ordinary kernel. -/
theorem mem_ordinaryKernel_of_mem_component {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {z : m.group} (hz : z ∈ connectedComponent 0) : (z : Phase) ∈ ordinaryKernel m := by
  refine ⟨z.property, funext (fun i ↦ ?_)⟩
  let f (p : m.group) := (p : Phase) (m.ordinaryCoordinate i)
  have hf : Continuous f := (continuous_apply _).comp continuous_subtype_val
  let S := range (fun n : ℕ ↦ (((n : ℝ) / (i+1 : ℕ) * 1 : ℝ) : Torus))
  have hsub : f '' connectedComponent 0 ⊆ S := by
    rintro _ ⟨p, _, rfl⟩
    obtain ⟨n,-,hn⟩ := (AddCircle.nsmul_eq_zero_iff (Nat.succ_pos i)).mp
      (ordinary_torsion hm i p p.property)
    exact ⟨n,hn⟩
  exact (countable_range _).isTotallyDisconnected _ hsub
    (isPreconnected_connectedComponent.image f hf.continuousOn)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ (mem_connectedComponent (x := (0 : m.group))))

end
end Submission.Lib.PhaseFibreGeometry
