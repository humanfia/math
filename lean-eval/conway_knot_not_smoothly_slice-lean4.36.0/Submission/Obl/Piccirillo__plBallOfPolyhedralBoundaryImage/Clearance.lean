-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/Clearance.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LevelDisks
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Submission.Lib.PolyhedralRegions

/-! Finite piecewise affine clearance from a union of polyhedral cells. -/

open Set LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped NNReal

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem affine_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →ᵃ[ℝ] Y) : ∃ k : ℝ≥0, LipschitzWith k L := by
  let A := LinearMap.toContinuousLinearMap L.linear
  refine ⟨‖A‖₊, lipschitzWith_iff_norm_sub_le.mpr (fun x y => ?_)⟩
  have he : A (x-y) = L x - L y := L.linear_apply_vsub x y
  rw [← he]
  exact A.le_opNorm _

private def HasGauge (S : Set R3) : Prop :=
  ∃ (f : R3 → ℝ) (k : ℝ≥0), LipschitzWith k f ∧ Formulas f ∧
    (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ x ∈ S

private theorem gauge_inter {S T : Set R3} (hS : HasGauge S) (hT : HasGauge T) :
    HasGauge (S ∩ T) := by
  obtain ⟨f,k,hf,hF,hp,hz⟩ := hS
  obtain ⟨g,m,hg,hG,hq,hw⟩ := hT
  refine ⟨_,_,hf.max hg,hF.max hG,fun x => (hp x).trans (le_max_left ..),fun x => ?_⟩
  change max (f x) (g x) = 0 ↔ x ∈ S ∧ x ∈ T
  rw [← hz,← hw]
  constructor
  · intro he
    exact ⟨((le_max_left ..).trans he.le).antisymm (hp x),
      ((le_max_right ..).trans he.le).antisymm (hq x)⟩
  · rintro ⟨ha,hb⟩
    simp [ha,hb]

private theorem gauge_union {S T : Set R3} (hS : HasGauge S) (hT : HasGauge T) :
    HasGauge (S ∪ T) := by
  obtain ⟨f,k,hf,hF,hp,hz⟩ := hS
  obtain ⟨g,m,hg,hG,hq,hw⟩ := hT
  refine ⟨_,_,hf.min hg,hF.min hG,fun x => le_min (hp x) (hq x),fun x => ?_⟩
  change min (f x) (g x) = 0 ↔ x ∈ S ∨ x ∈ T
  rw [← hz,← hw]
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h]
    exact ⟨Or.inl, fun hh => hh.elim id (fun he => (h.trans he.le).antisymm (hp _))⟩
  · rw [min_eq_right h]
    exact ⟨Or.inr, fun hh => hh.elim (fun he => (h.trans he.le).antisymm (hq _)) id⟩

private theorem gauge_halfspaces (F : Finset (R3 →ᵃ[ℝ] ℝ)) :
    HasGauge {x | ∀ φ ∈ F, 0 ≤ φ x} := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_, _, LipschitzWith.const 0, Formulas.const 0, by simp, by simp⟩
  | @insert φ F hφ ih =>
    have hh : HasGauge {x | 0 ≤ φ x} := by
      obtain ⟨k,hk⟩ := affine_lipschitz (-φ)
      refine ⟨_,_,(LipschitzWith.const 0).max hk,(Formulas.const 0).max (Formulas.affine (-φ)),
        fun x => le_max_left .., fun x => ?_⟩
      change max 0 (-(φ x)) = 0 ↔ 0 ≤ φ x
      rw [max_eq_left_iff, neg_nonpos]
    have he : {x | ∀ ψ ∈ insert φ F, 0 ≤ ψ x} = {x | 0 ≤ φ x} ∩ {x | ∀ ψ ∈ F, 0 ≤ ψ x} := by
      ext x
      simp
    exact he ▸ gauge_inter hh ih

private theorem gauge_cells (A : Arrangement) (F : Finset R3) :
    HasGauge (⋃ b ∈ F, Dc A b) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_,_,LipschitzWith.const 1,Formulas.const 1,by simp,by simp⟩
  | @insert b F hb ih =>
    rw [Finset.set_biUnion_insert]
    apply gauge_union _ ih
    let F' := A.forms.filter (fun φ => 0 ≤ φ b)
    have he : Dc A b = {x | ∀ φ ∈ F', 0 ≤ φ x} := by
      ext x
      simp [F',Dc]
    rw [he]
    exact gauge_halfspaces _

/-- A nonnegative Lipschitz finite-affine function cuts out any finite polyhedral
union, including unions of unbounded cells and lower dimensional faces. -/
theorem polyhedral_zero_set {S : Set R3} (hS : HasCutPlanes S) :
    ∃ (f : R3 → ℝ) (k : ℝ≥0), LipschitzWith k f ∧ Formulas f ∧
      (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ x ∈ S := by
  classical
  obtain ⟨F,hF⟩ := hS
  let A := ofForms F
  have hcells := hF A (fun _ => mem_ofForms)
  let bset := ((finite_B (T := A)).inter_of_left S).toFinset
  have hmem (b : R3) : b ∈ bset ↔ b ∈ B A ∧ b ∈ S := Set.Finite.mem_toFinset _
  have he : S = ⋃ b ∈ bset, Dc A b := by
    apply Subset.antisymm _ (iUnion₂_subset fun b hb => hcells b ((hmem b).mp hb).2)
    intro x hx
    have hr := rep_mem_Cc (T := A) x
    have hb := hcells x hx (Cc_subset_Dc x hr)
    apply mem_iUnion₂.mpr ⟨rep A x,(hmem _).mpr ⟨rep_mem_B x,hb⟩,?_⟩
    rw [Dc_eq_of_mem_Cc hr]
    exact self_mem_Dc x
  rw [he]
  exact gauge_cells A bset

/-- A plane can be thickened by a finite-affine roof, of any prescribed maximum height.
At points of the plane outside the obstacle, the entire closed vertical interval stays
outside it. Over points of the obstacle this interval collapses to its center. -/
theorem vertical_clearance {S : Set R3} (hS : HasCutPlanes S) (q : Frame) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : SlicePlane → ℝ, Continuous h ∧ Formulas h ∧ (∀ z, h z ∈ Icc 0 ε) ∧
      (∀ z, h z = 0 ↔ level q c z ∈ S) ∧
      ∀ z t, |t| ≤ h z → (q.symm (z,c+t) ∈ S ↔ level q c z ∈ S) := by
  obtain ⟨f,k,hk,hf,hpos,hzero⟩ := polyhedral_zero_set hS
  obtain ⟨a,ha⟩ := affine_lipschitz q.symm.toAffineMap
  let K := (k*a : ℝ≥0)
  have hLip : LipschitzWith K (f ∘ q.symm) := hk.comp ha
  let d (z : SlicePlane) := f (level q c z)
  let M := (K : ℝ) + 1
  have hm : 0 < M := by dsimp [M]; positivity
  let h (z : SlicePlane) := min ε (M⁻¹ * d z)
  have hd (z : SlicePlane) : 0 ≤ d z := hpos _
  have hle (z : SlicePlane) : 0 ≤ h z := le_min hε.le (mul_nonneg (inv_nonneg.mpr hm.le) (hd z))
  have he (z : SlicePlane) : h z = 0 ↔ level q c z ∈ S := by
    rw [← hzero]
    change min ε (M⁻¹ * d z) = 0 ↔ d z = 0
    constructor
    · contrapose!
      intro hn
      exact (lt_min hε (mul_pos (inv_pos.mpr hm) (lt_of_le_of_ne (hd z) (Ne.symm hn)))).ne'
    · intro hz
      simp [hz, min_eq_right hε.le]
  have hdcont : Continuous d := hk.continuous.comp (level q c).continuous_of_finiteDimensional
  have hdf : Formulas d := hf.comp (Formulas.affine (level q c))
  refine ⟨h, continuous_const.inf (continuous_const.mul hdcont),
    (Formulas.const ε).min (hdf.smul M⁻¹), fun z => ⟨hle z,min_le_left ..⟩,he,?_⟩
  intro z t ht
  have hit (hz : level q c z ∈ S) : t = 0 := abs_nonpos_iff.mp (ht.trans ((he z).mpr hz).le)
  refine ⟨fun hs => ?_, fun hs => by rw [hit hs,add_zero]; exact hs⟩
  by_contra hz
  have hp : 0 < h z := lt_of_le_of_ne (hle z) (Ne.symm (fun e => hz ((he z).mp e)))
  have hb := hLip.dist_le_mul (z,c) (z,c+t)
  change dist (d z) (f (q.symm (z,c+t))) ≤ (K : ℝ) * dist (z,c) (z,c+t) at hb
  rw [(hzero _).mpr hs,Real.dist_eq,sub_zero,abs_of_nonneg (hd z),Prod.dist_eq] at hb
  simp only [dist_self,Real.dist_eq,sub_add_cancel_left,abs_neg,max_eq_right (abs_nonneg t)] at hb
  have hmh : h z * M ≤ d z := (le_div_iff₀ hm).mp (by
    simpa only [div_eq_inv_mul] using (min_le_right ε (M⁻¹*d z)))
  have hh := hb.trans (mul_le_mul_of_nonneg_left ht K.coe_nonneg)
  dsimp [M] at hmh
  nlinarith

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
