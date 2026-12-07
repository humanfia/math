/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/PreparedNativeEntry.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/PreparedNativeEntry.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeSheetRows
import Submission.Obl.k4_finite_projected_horizontal_candidates.ReferenceBudget

/-! Actual full-reference source preparation in a single safe core and sign. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization
open scoped ENNReal

noncomputable section

def nativeEntrySet {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (H : Fin W → Set Incidence) (b : Fin p.C) (v : Fin a.n)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : ℝ) (c : Base) (r σ : ℝ) :
    Set Incidence :=
  ((a.counted v ∩ H (p.world (a.original v))) ∩ p.counted b) ∩
    nativeCoreSignSet p b hQ hκ B c r σ

/-- The actual safe-core cover and the two measurable root signs select
an entry BEFORE intercept grouping. Long-row deletion preserves an
explicit floor against the unchanged FULL original packet reference. -/
theorem exists_prepared_native_entry_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
      {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
      {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
      {H : Fin (d.W k) → Set Incidence}
      (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
      {τ : ℝ} {R U : Finset ℝ}
      (q : PreparedDensitySource d k p a H m α S τ R U)
      (hH : ∀ w, MeasurableSet (H w))
      (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)),
      q.packetLaw b.2 b.1 univ ≠ 0 →
      |curvature (p.test b.1) 3| ≤
        d.B k (p.world b.1)^2/(8*p.κ^3*delta (d.N k) (p.r (p.lev b.1))) →
      ∀ A r : ℝ, 0 ≤ A → 0 < r → r ≤ 1/32 →
      (∀ n, |(unitNativeDiscriminant p b.1 (d.B k (p.world b.1))).coeff n| ≤ A) →
      18*C*A*r < 1/(2*p.κ^2) →
      ∀ θ : ENNReal, θ ≠ ⊤ →
      θ * originalReference p (d.ω k) (d.ν k) b.1 +
        θ * originalReference p (d.ω k) (d.ν k) b.1 ≤
          ENNReal.ofReal (1/(2*(4/r+5)^3)) * q.packetLaw b.2 b.1 univ →
      ∃ j ∈ nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r,
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∃ source : NativeLongRowSource p (d.ω k) (d.ν k) b.1
            ((q.packetLaw b.2 b.1).restrict (nativeEntrySet p a H b.1 b.2
              (hp.chart b.1).1 (zero_lt_one.trans_le hp.one_le_slack)
              (d.B k (p.world b.1)) (gridCenter r j) r σ))
            (nativeEntrySet p a H b.1 b.2 (hp.chart b.1).1
              (zero_lt_one.trans_le hp.one_le_slack) (d.B k (p.world b.1))
              (gridCenter r j) r σ) θ,
            θ * originalReference p (d.ω k) (d.ν k) b.1 ≤ source.law univ := by
  obtain ⟨C,hC,hcore⟩ := exists_actual_native_core_constant
  refine ⟨C,hC,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σp s hp a Ξ Mf Df α e H ha τ R U q hH b hb
    hsmall A r hA hr hr32 hcoeff hrad θ hθ hbudget
  classical
  let Q := unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)
  let J := nativeSafeCoreMenu Q r
  let I := ↥J × Bool
  let Z : ℝ := 2*(4/r+5)^3
  let K : I → Set Incidence := fun i => nativeEntrySet p a H b.1 b.2 (hp.chart b.1).1
    (zero_lt_one.trans_le hp.one_le_slack) (d.B k (p.world b.1))
      (gridCenter r i.1) r (if i.2 then 1 else -1)
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hcard : (Fintype.card I : ℝ) ≤ Z := by
    have hh := mul_le_mul_of_nonneg_right (nativeSafeCoreMenu_card Q hr) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [I,Fintype.card_prod,Fintype.card_coe, Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat,J,Z,mul_comm] using hh
  have hK (i : I) : MeasurableSet (K i) :=
    (((ha.counted_measurable _).inter (hH _)).inter (hp.counted_measurable _)).inter
      (measurableSet_nativeCoreSignSet _ _ _ _ _ _ _ _)
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hν : IsProbabilityMeasure (d.ν k (p.world b.1)) := ((hdata k).2.2.2.1 _).1
  have hB : 0 < d.B k (p.world b.1) := ((hdata k).2.2.2.1 _).2.1
  have hcover : ∀ᵐ z ∂q.packetLaw b.2 b.1, ∃ i : I,z ∈ K i := by
    filter_upwards [q.packetLaw_actual_support hp ha hH b] with z hz
    let x := unitBasePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) z
    have hj : gridLabel r x ∈ J :=
      hcore hp b.1 hB hsmall A r hA hr hr32 hcoeff hrad z hz.2
    let j : ↥J := ⟨gridLabel r x,hj⟩
    have hnear : ‖x-gridCenter r j‖ ≤ r := norm_sub_gridCenter_le hr x
    rcases nativeRootSign_mem (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2) with hs | hs
    · exact ⟨(j,true),hz,hnear,hs⟩
    · exact ⟨(j,false),hz,hnear,hs⟩
  have hweights : ∑ _i : I, ENNReal.ofReal (1/Z) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_one.mpr
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [mul_one_div]
    exact (div_le_one hZ).mpr hcard
  obtain ⟨i,hi⟩ := Submission.Obl.k4_finite_projected_horizontal_candidates.exists_reference_heavy
    (q.packetLaw b.2 b.1) K (fun _ => ENNReal.ofReal (1/Z))
    (q.packetLaw b.2 b.1 univ) hb le_rfl hcover hweights
  let ρ := (q.packetLaw b.2 b.1).restrict (K i)
  have hρ : ρ ≤ ENNReal.ofReal (d.ω k (p.world b.1)) •
      (d.ν k (p.world b.1)).prod volume :=
    (Measure.restrict_le_self).trans (q.packetLaw_world_domination ha b)
  have hKb : K i ⊆ p.counted b.1 := fun _ hz => hz.1.2
  obtain ⟨source⟩ := exists_native_long_row_source hp b.1 hν ρ hρ (K i) (hK i) hKb
    (ae_restrict_mem (hK i)) θ
  have hfloor : θ*originalReference p (d.ω k) (d.ν k) b.1 +
      θ*originalReference p (d.ω k) (d.ν k) b.1 ≤ ρ univ := by
    rw [Measure.restrict_apply_univ]
    exact hbudget.trans (by simpa only [mul_comm,Z] using hi)
  have htop : θ*originalReference p (d.ω k) (d.ν k) b.1 ≠ ⊤ :=
    ENNReal.mul_ne_top hθ (originalReference_ne_top (p := p)
      (fun w => ((hdata k).2.2.2.1 w).1) b.1)
  refine ⟨i.1,i.1.property,(if i.2 then 1 else -1),?_,source,?_⟩
  · split_ifs <;> simp
  · exact ENNReal.le_of_add_le_add_right htop (hfloor.trans source.loss)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
