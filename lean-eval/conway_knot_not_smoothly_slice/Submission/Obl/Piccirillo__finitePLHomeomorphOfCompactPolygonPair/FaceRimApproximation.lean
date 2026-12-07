import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeLevelShift
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RegularLevelApproximation

open Set Function Filter Metric LeanEval.KnotTheory Topology
open scoped ContDiff Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Simultaneous finite affine defining equations near a compact face and
its transverse rim. The first equation holds throughout the face germ;
both hold in the rim germ. The change is a single small ambient map. -/
theorem approximate_face_rim_coordinates {p : R3 → ℂ} (sp : ContDiff ℝ ∞ p)
    {K B W : Set R3} (ck : IsCompact K) (cb : IsCompact B) (nb : B.Nonempty)
    (bk : B ⊆ K) (ow : IsOpen W) (kw : K ⊆ W)
    (normal : ∀ x ∈ K, Surjective (fderiv ℝ (Complex.re ∘ p) x))
    (transverse : ∀ x ∈ B, Surjective (fderiv ℝ p x)) {ε : ℝ≥0} (he : 0 < ε) :
    ∃ (H : R3 ≃ₜ R3) (q : R3 → ℂ) (U N C : Set R3),
      IsOpen U ∧ K ⊆ U ∧ H ⁻¹' K ⊆ U ∧ IsOpen N ∧ B ⊆ N ∧ H ⁻¹' B ⊆ N ∧
      IsCompact C ∧ C ⊆ W ∧ EqOn H id Cᶜ ∧ (∀ x, dist (H x) x ≤ ε) ∧
      LipschitzWith ε (fun x => H x-x) ∧ Continuous q ∧ AffineFormulasOn q univ ∧
      EqOn (Complex.re ∘ p ∘ H) (Complex.re ∘ q) U ∧ EqOn (p ∘ H) q N := by
  obtain ⟨P,sP,p₀,⟨C,cC,cw,off⟩,first,both⟩ := compact_face_rim_shift sp ck cb ow kw (bk.trans kw)
    normal transverse
  let Z := {z : ℂ × R3 | (p (P z)).re = (p z.2).re+z.1.re}
  let Y := {z : ℂ × R3 | p (P z) = p z.2+z.1}
  obtain ⟨r,hr,A,oA,kA,va⟩ := uniform_shift_region (Z := Z) ck first
  obtain ⟨s,hs,D,oD,bD,vd⟩ := uniform_shift_region (Z := Y) cb both
  obtain ⟨w,hw,room⟩ := cb.exists_cthickening_subset_open oD bD
  let η : ℝ≥0 := min ε ⟨w,hw.le⟩
  obtain ⟨x₀,h₀⟩ := nb
  obtain ⟨H,q,U,oU,uA,kU,inv,fixH,distH,lip,cq,fq,err,eq⟩ := instantiate_coordinate_shift
    (fderiv ℝ p x₀) (transverse _ h₀) sp sP p₀ ck oA kA cC off (lt_min he hw : 0 < η) (lt_min hr hs)
  have closeness (x : R3) : dist x (H x) ≤ w :=
    (dist_comm x (H x) ▸ distH x).trans (show (η:ℝ) ≤ w from min_le_right ..)
  refine ⟨H,q,U,U ∩ D,C,oU,kU,inv,oU.inter oD,subset_inter (bk.trans kU) bD,
    fun x hx => ⟨inv (bk hx),room (mem_cthickening_of_dist_le x (H x) w B hx (closeness _))⟩,
    cC,cw,fixH,fun x => (distH x).trans (show η ≤ ε from min_le_left ..),lip.weaken (min_le_left ..),
    cq,fq,fun x hx => ?_,fun x hx => ?_⟩
  · have valid := va (a := (q x-p x,x))
      ⟨mem_ball_zero_iff.mpr ((err x hx).trans_le (min_le_left ..)),uA hx⟩
    change (p (H x)).re = (q x).re
    rw [eq]
    exact valid.trans (by simp [Complex.sub_re])
  · have valid := vd (a := (q x-p x,x))
      ⟨mem_ball_zero_iff.mpr ((err x hx.1).trans_le (min_le_right ..)),hx.2⟩
    change p (H x) = _
    rw [eq]
    exact valid.trans (by change p x+(q x-p x) = q x; abel)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
