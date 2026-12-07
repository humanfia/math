-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MeridianOrientation.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.CircleCancellation
import Mathlib

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter
open scoped Topology ComplexConjugate
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.CircleDegree (power power_unique)

private theorem normalize_meridian {X : Type*} [TopologicalSpace X] (f : X → ℂ)
    (cf : Continuous f) (nz : ∀ x, f x ≠ 0) :
    ∃ F : C(X,Circle), ∀ x, (F x : ℂ) = ‖f x‖⁻¹ • f x := by
  let F (x : X) : Circle := ⟨‖f x‖⁻¹ • f x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz _))])⟩
  exact ⟨⟨F,(cf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x)) |>.smul cf).subtype_mk _⟩,fun _ => rfl⟩

/-- A meridian cylinder of a fixed vertical interval detects the orientation of
its two pole neighborhoods. Conjugating its normal coordinate at just one pole
would give a homotopy between circle inversion and the identity. -/
theorem incompatible_meridian_germs (k : (ℂ × ℝ) ≃ₜ (ℂ × ℝ))
    (fix : ∀ t ∈ Icc (0:ℝ) 1, k (0,t) = (0,t))
    (first : ⇑k =ᶠ[𝓝 ((0,0):ℂ × ℝ)] fun x => (conj x.1,x.2))
    (last : ⇑k =ᶠ[𝓝 ((0,1):ℂ × ℝ)] id) : False := by
  obtain ⟨R₀,h₀,H₀⟩ := Metric.mem_nhds_iff.mp first
  obtain ⟨R₁,h₁,H₁⟩ := Metric.mem_nhds_iff.mp last
  obtain ⟨d,hd,small⟩ := exists_between (lt_min (lt_min h₀ h₁) (by norm_num : (0:ℝ)<1/2))
  have sd := lt_min_iff.mp small
  have l (t : unitInterval) : AffineMap.lineMap d (1-d) (t:ℝ) ∈ Ioo (0:ℝ) 1 := by
    apply (convex_Ioo (𝕜 := ℝ) (0:ℝ) 1).segment_subset (x := d) (y := 1-d) ⟨hd,by linarith [sd.2]⟩
      ⟨by linarith [sd.2],by linarith⟩
    exact lineMap_mem_segment ℝ _ _ t.2
  let height (t : unitInterval) : ℝ := AffineMap.lineMap d (1-d) (t:ℝ)
  have ch : Continuous height := (AffineMap.lineMap (k := ℝ) d (1-d)).continuous_of_finiteDimensional.comp continuous_subtype_val
  let y (p : unitInterval × ℂ) := (p.2,height p.1)
  have cy : Continuous y := continuous_snd.prodMk (ch.comp continuous_fst)
  have O : IsOpen ((fun p => (k (y p)).2) ⁻¹' Ioo (0:ℝ) 1) :=
    isOpen_Ioo.preimage (continuous_snd.comp (k.continuous.comp cy))
  obtain ⟨T,U,_,oU,tu,zu,inside⟩ := generalized_tube_lemma (isCompact_univ (X := unitInterval))
    (isCompact_singleton (x := (0:ℂ))) O (by
      rintro ⟨t,z⟩ ⟨_,hz⟩
      obtain rfl : z = 0 := hz
      change (k (0,height t)).2 ∈ Ioo (0:ℝ) 1
      rw [fix _ ⟨(l t).1.le,(l t).2.le⟩]
      exact l t)
  obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhds_iff.mp (oU.mem_nhds (zu (mem_singleton 0)))
  obtain ⟨ρ,hρ,rho⟩ := exists_between (lt_min hd hδ)
  have r0 := (lt_min_iff.mp rho).1
  have rδ := (lt_min_iff.mp rho).2
  let z (c : Circle) : ℂ := ρ • (c:ℂ)
  have normz (c : Circle) : ‖z c‖ = ρ := by simp [z,Real.norm_of_nonneg hρ.le]
  have cv : Continuous (fun c : Circle => (c:ℂ)) := continuous_subtype_val
  have cz : Continuous z := (continuous_const (y := ρ)).smul cv
  let f (p : unitInterval × Circle) := (k (z p.2,height p.1)).1
  have cf : Continuous f := continuous_fst.comp (k.continuous.comp ((cz.comp continuous_snd).prodMk (ch.comp continuous_fst)))
  have nz (p : unitInterval × Circle) : f p ≠ 0 := by
    intro e
    have zu' : z p.2 ∈ U := Hδ (by simpa only [mem_ball,dist_zero_right,normz] using rδ)
    have bounds : (k (z p.2,height p.1)).2 ∈ Ioo (0:ℝ) 1 :=
      inside (show (p.1,z p.2) ∈ T ×ˢ U from ⟨tu trivial,zu'⟩)
    have eq := fix _ ⟨bounds.1.le,bounds.2.le⟩
    have he : k (z p.2,height p.1) = k (0,(k (z p.2,height p.1)).2) :=
      (show k (z p.2,height p.1) = (0,(k (z p.2,height p.1)).2) from Prod.ext e rfl).trans eq.symm
    have bad : z p.2 = 0 := congrArg Prod.fst (k.injective he)
    exact (norm_ne_zero_iff.mp ((normz _).trans_ne hρ.ne')) bad
  obtain ⟨F,act⟩ := normalize_meridian f cf nz
  have z0 (c : Circle) : k (z c,d) = (conj (z c),d) := by
    apply H₀
    simpa only [mem_ball,Prod.dist_eq,dist_zero_right,normz,Real.norm_eq_abs,abs_of_pos hd,max_lt_iff] using
      And.intro (r0.trans (lt_min_iff.mp sd.1).1) (lt_min_iff.mp sd.1).1
  have z1 (c : Circle) : k (z c,1-d) = (z c,1-d) := by
    apply H₁
    have ed : dist (1-d) (1:ℝ) = d := by rw [Real.dist_eq]; simp [abs_of_pos hd]
    simpa only [mem_ball,Prod.dist_eq,dist_zero_right,normz,ed,max_lt_iff] using
      And.intro (r0.trans (lt_min_iff.mp sd.1).2) (lt_min_iff.mp sd.1).2
  have J : (power (-1)).Homotopy (power 1) := {
    toContinuousMap := F
    map_zero_left := by
      intro c
      apply Circle.coe_injective
      have e : f (0,c) = conj (z c) := by
        change (k (z c,AffineMap.lineMap d (1-d) (0:ℝ))).1 = _
        rw [AffineMap.lineMap_apply_zero,z0]
      apply (act (0,c)).trans
      rw [e,Complex.norm_conj,normz]
      change ρ⁻¹ • Complex.conjCLE (ρ • (c:ℂ)) = (↑(c^(-1:ℤ)) : ℂ)
      rw [map_smul,← mul_smul,inv_mul_cancel₀ hρ.ne',one_smul,zpow_neg_one,Circle.coe_inv_eq_conj]
      rfl
    map_one_left := by
      intro c
      apply Circle.coe_injective
      have e : f (1,c) = z c := by
        change (k (z c,AffineMap.lineMap d (1-d) (1:ℝ))).1 = _
        rw [AffineMap.lineMap_apply_one,z1]
      apply (act (1,c)).trans
      rw [e,normz]
      change ρ⁻¹ • (ρ • (c:ℂ)) = (↑(c^(1:ℤ)) : ℂ)
      rw [← mul_smul,inv_mul_cancel₀ hρ.ne',one_smul,zpow_one] }
  have impossible := power_unique ⟨J⟩
  norm_num at impossible

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
