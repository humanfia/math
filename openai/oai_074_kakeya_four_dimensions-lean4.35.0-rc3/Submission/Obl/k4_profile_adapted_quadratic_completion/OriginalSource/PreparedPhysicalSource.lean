/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/PreparedPhysicalSource.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/PreparedPhysicalSource.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FlatOriginalSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OriginalSupportGeometry

/-! Genuine physical sources with unchanged full prior and open block. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Actual
variable {d : ProblemData} {Sdim η : ℝ} (hd : d.Valid Sdim η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- Flatten and remove only the two null block endpoints. The ordinary
product source has mass at least `K^-4/2` of the FULL original packet
reference; all prepared caps still descend through the displayed scalar. -/
theorem PreparedDensitySource.exists_open_physical_source
    (q : PreparedDensitySource d k p a H m α Sdim τ R U)
    (hH : ∀ w, MeasurableSet (H w)) (hm : 0 < m)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hb : q.packetLaw b.2 b.1 univ ≠ 0) {K : ℝ}
    (hK : 2 ≤ K) (hmK : 64*(m:ℝ) ≤ K) (hκK : p.κ ≤ K) (hαK : d.N k^α ≤ K) :
    let β := (K^4)⁻¹
    let prior := (d.ν k (p.world b.1)).restrict (p.assigned b.1)
    ∃ S ⊆ (a.counted b.2 ∩ H (p.world b.1)) ∩ p.counted b.1,
      MeasurableSet S ∧
      (∀ z ∈ S, (p.bin b.1:ℝ)/(2:ℝ)^p.T (p.lev b.1) < z.2 ∧
        z.2 < ((p.bin b.1:ℝ)+1)/(2:ℝ)^p.T (p.lev b.1)) ∧
      ((K^5)⁻¹)*(((2:ℝ)^p.T (p.lev b.1))⁻¹*
        (d.ν k (p.world b.1)).real (p.assigned b.1)) ≤ (prior.prod volume).real S ∧
      ENNReal.ofReal (β/2) •
        (ENNReal.ofReal (d.ω k (p.world b.1)) • (prior.prod volume).restrict S) ≤
          q.packetLaw b.2 b.1 := by
  classical
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  letI : ∀ w, IsProbabilityMeasure (d.ν k w) := fun w => ((hdata k).2.2.2.1 w).1
  have hK0 : 0 < K := by linarith
  let β := (K^4)⁻¹
  let prior := (d.ν k (p.world b.1)).restrict (p.assigned b.1)
  let π : Measure Incidence := prior.prod volume
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hw : p.world (a.original b.2) = p.world b.1 :=
    (Finset.mem_filter.mp b.2.2).2.2.1
  obtain ⟨G,hGsub,hG,hdom,hfloor⟩ := q.exists_flat_physical_packet hd hp ha hH hm b hb
    (by linarith : 1 ≤ K) hmK hκK hαK
  have hGunit : G ⊆ univ ×ˢ Icc (0:ℝ) 1 := by
    intro z hz
    have ht := (hp.counted_support b.1 z (hGsub hz).2).2.2.1
    exact ⟨mem_univ _,Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.block_unit
      (hp.label_bin b.1) ht⟩
  have hπGfin : π G ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := prior univ) (measure_ne_top prior univ)
    calc
      _ ≤ π (univ ×ˢ Icc (0:ℝ) 1) := measure_mono hGunit
      _ = _ := by simp [π,Measure.prod_prod,Real.volume_Icc]
  have hω : 0 < d.ω k (p.world b.1) := by
    by_contra! hω
    have hh := (q.packetLaw_world_domination ha b) univ
    simp [ENNReal.ofReal_eq_zero.mpr hω] at hh
    exact hb (by rw [hh]; simp)
  have hRreal : (β/2)*(((2:ℝ)^p.T (p.lev b.1))⁻¹*
      (d.ν k (p.world b.1)).real (p.assigned b.1)) ≤ π.real G := by
    have hfloor' := hfloor
    simp only [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      Measure.prod_smul_left,originalReference_eq] at hfloor'
    change ENNReal.ofReal (β^2/4)*
      (ENNReal.ofReal (d.ω k (p.world b.1))*ENNReal.ofReal (((2:ℝ)^p.T (p.lev b.1))⁻¹)*
        (d.ν k (p.world b.1)) (p.assigned b.1)) ≤
      ENNReal.ofReal (β/2)*(ENNReal.ofReal (d.ω k (p.world b.1))*π G) at hfloor'
    have hreal := ENNReal.toReal_mono (by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hπGfin) hfloor'
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ β^2/4),
      ENNReal.toReal_ofReal (hω.le),ENNReal.toReal_ofReal (by positivity : 0 ≤ β/2),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2:ℝ)^p.T (p.lev b.1))⁻¹)] at hreal
    apply le_of_mul_le_mul_left (a := (β/2)*d.ω k (p.world b.1)) ?_ (by positivity)
    convert hreal using 1 <;> dsimp only [π,prior,Measure.real] <;> ring
  let t₀ := (p.bin b.1:ℝ)/(2:ℝ)^p.T (p.lev b.1)
  let t₁ := ((p.bin b.1:ℝ)+1)/(2:ℝ)^p.T (p.lev b.1)
  let Boundary : Set Incidence := univ ×ˢ ({t₀,t₁} : Set ℝ)
  have hBoundary : MeasurableSet Boundary := MeasurableSet.univ.prod (by measurability)
  have hnull : π Boundary = 0 := by
    have ht : volume ({t₀,t₁}:Set ℝ)=0 := (Set.toFinite _).measure_zero volume
    simp [Boundary,π,Measure.prod_prod,ht]
  let S := G \ Boundary
  have hSG : S ⊆ G := sdiff_subset
  have hSm : MeasurableSet S := hG.diff hBoundary
  have hsame : π S = π G := measure_sdiff_null hnull
  refine ⟨S,?_,hSm,?_,?_,?_⟩
  · intro z hz
    have hh := hGsub (hSG hz)
    rw [hw] at hh
    exact hh
  · intro z hz
    have ht := (hp.counted_support b.1 z (hGsub (hSG hz)).2).2.2.1
    have hnt : z.2 ≠ t₀ ∧ z.2 ≠ t₁ := by
      have h := hz.2
      simpa only [Boundary,mem_prod,mem_univ,true_and,mem_insert_iff,mem_singleton_iff,
        not_or] using h
    exact ⟨lt_of_le_of_ne ht.1 hnt.1.symm,lt_of_le_of_ne ht.2 hnt.2⟩
  · have hcut : (K^5)⁻¹ ≤ β/2 := by
      apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < K^5)).mpr
      change 1 ≤ (K^4)⁻¹/2*K^5
      rw [show (K^4)⁻¹/2*K^5=K/2 by field_simp]
      linarith
    change (K^5)⁻¹*_ ≤ π.real S
    simp only [Measure.real,hsame]
    exact (mul_le_mul_of_nonneg_right hcut (by positivity)).trans hRreal
  · apply le_trans ?_ hdom
    rw [Measure.prod_smul_left,Measure.restrict_smul]
    intro A
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ((Measure.restrict_mono_set _ hSG) A))

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
