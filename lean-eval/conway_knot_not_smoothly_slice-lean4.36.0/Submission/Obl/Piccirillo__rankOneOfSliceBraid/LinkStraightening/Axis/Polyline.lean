-- Adapted from this LOT tree, o154/x0408 at 6be9a3b, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Polyline.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.Secants
import Submission.Lib.PolygonRounding.Polygon

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.PolygonRounding (edgePath edgePath_int continuous_edgePath)

abbrev TraceFormulasOn (f : ℝ → R3) (D : Set ℝ) : Prop :=
  ∃ F : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ D, ∃ L ∈ F, f t = L t

theorem TraceFormulasOn.comp {f : ℝ → R3} {D : Set ℝ} (hf : TraceFormulasOn f D)
    {u : ℝ → ℝ} (hu : Formulas u) (hm : ∀ t, u t ∈ D) : Formulas (f ∘ u) := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hu
  refine ⟨Finset.image₂ AffineMap.comp F G,fun t => ?_⟩
  obtain ⟨A,hA,eA⟩ := hF (u t) (hm t)
  obtain ⟨B,hB,eB⟩ := hG t
  exact ⟨_,Finset.mem_image₂.mpr ⟨A,hA,B,hB,rfl⟩,eA.trans (congrArg A eB)⟩

/-- Linear interpolation at equally spaced times approximates a continuous
curve on the middle interval and takes the exact values at its ends. -/
private theorem approximate_middle {f : ℝ → R3} (cf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → R3, Continuous g ∧ TraceFormulasOn g (Icc 0 3) ∧ g 0 = f 0 ∧ g 3 = f 3 ∧
      ∀ t ∈ Icc (0:ℝ) 3, dist (g t) (f t) < η := by
  classical
  obtain ⟨δ,hδ,hcont⟩ := Metric.mem_uniformity_dist.mp <|
    (isCompact_Icc (a := (0:ℝ)) (b := 3)).uniformContinuousAt_of_continuousAt f
      (fun _ _ => cf.continuousAt) (Metric.dist_mem_uniformity hη)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (1/δ))
  have hn' : (0:ℝ) < n := lt_trans zero_lt_one ((le_max_left ..).trans_lt hn)
  have step : (1:ℝ)/n < δ := (div_lt_iff₀ hn').mpr (by
    have hh := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hn)
    linarith [mul_comm (n:ℝ) δ])
  let v (i : ℤ) := f ((i:ℝ)/n)
  let g (t : ℝ) := edgePath v ((n:ℝ)*t)
  have center (t : ℝ) : g t = AffineMap.lineMap (v ⌊(n:ℝ)*t⌋) (v (⌊(n:ℝ)*t⌋+1))
      ((n:ℝ)*t - (⌊(n:ℝ)*t⌋:ℝ)) := by
    rw [AffineMap.lineMap_apply_module',add_comm]; rfl
  let form (i : ℤ) := (AffineMap.lineMap (v i) (v (i+1))).comp
    ((n:ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (i:ℝ))
  refine ⟨g, (continuous_edgePath _).comp (continuous_const.mul continuous_id),
    ⟨(Finset.Icc (0:ℤ) (3*n)).image form,fun t ht => ?_⟩, ?_, ?_, ?_⟩
  · have lo := Int.floor_nonneg.mpr (mul_nonneg hn'.le ht.1)
    have hi : ⌊(n:ℝ)*t⌋ ≤ 3*(n:ℤ) := by
      have bound : (⌊(n:ℝ)*t⌋:ℝ) ≤ ((3*(n:ℤ):ℤ):ℝ) := by
        push_cast
        exact (Int.floor_le _).trans ((mul_le_mul_of_nonneg_left ht.2 hn'.le).trans_eq (mul_comm _ _))
      exact_mod_cast bound
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨lo,hi⟩),center t⟩
  · simp [g,v,edgePath]
  · have ht : (n:ℝ)*3 = ((3*(n:ℤ):ℤ):ℝ) := by push_cast; ring
    change edgePath v ((n:ℝ)*3) = f 3
    rw [ht,edgePath_int]
    simp [v,hn'.ne']
  · intro t ht
    let i : ℤ := ⌊(n:ℝ)*t⌋
    have lo : (i:ℝ) ≤ (n:ℝ)*t := Int.floor_le _
    have hi : (n:ℝ)*t < (i:ℝ)+1 := Int.lt_floor_add_one _
    have near (z : ℝ) (hz : |z-(n:ℝ)*t| ≤ 1) : dist t (z/n) < δ := by
      rw [Real.dist_eq, show t - z/n = -(z-(n:ℝ)*t)/n by field_simp; ring,abs_div,abs_neg,abs_of_pos hn']
      exact (div_le_div_of_nonneg_right hz hn'.le).trans_lt step
    have h₀ := hcont (near (i:ℝ) (abs_le.mpr ⟨by linarith,by linarith⟩)) ht
    have h₁ := hcont (near ((i:ℝ)+1) (abs_le.mpr ⟨by linarith,by linarith⟩)) ht
    have v₀ : v i ∈ ball (f t) η := by simpa [v,dist_comm] using h₀
    have v₁ : v (i+1) ∈ ball (f t) η := by simpa [v,dist_comm] using h₁
    rw [center]
    exact (convex_ball (f t) η).segment_subset v₀ v₁
      (lineMap_mem_segment ℝ _ _ ⟨by linarith,by linarith⟩)

def timeTails : Set ℝ := Iic 0 ∪ Ici 3

/-- Keep the two already polygonal tails, while approximating the intervening arc. -/
theorem approximate_with_fixed_tails {f : ℝ → R3} (cf : Continuous f) (pf : TraceFormulasOn f timeTails)
    {η : ℝ} (hη : 0 < η) :
    ∃ q : ℝ → R3, Continuous q ∧ Formulas q ∧ EqOn q f timeTails ∧
      ∀ t, dist (q t) (f t) < η := by
  obtain ⟨g,cg,pg,e₀,e₃,near⟩ := approximate_middle cf hη
  let l (t : ℝ) := min t 0
  let r (t : ℝ) := max t 3
  let c (t : ℝ) := max 0 (min t 3)
  have cin (t : ℝ) : c t ∈ Icc (0:ℝ) 3 := ⟨le_max_left ..,max_le (by norm_num) (min_le_right ..)⟩
  let q (t : ℝ) := f (l t) - f 0 + (g (c t) - f 3) + f (r t)
  have pₗ := pf.comp (Formulas.id.min (Formulas.const 0)) (fun t => Or.inl (min_le_right t 0))
  have pᵣ := pf.comp (Formulas.id.max (Formulas.const 3)) (fun t => Or.inr (le_max_right t 3))
  have pc := pg.comp ((Formulas.const (0:ℝ)).max (Formulas.id.min (Formulas.const 3))) cin
  have eq (t : ℝ) (ht : t ∈ timeTails) : q t = f t := by
    rcases ht with h | h
    · have h₀ : t ≤ 0 := h
      have h₃ : t ≤ 3 := by linarith
      simp only [q,l,r,c,min_eq_left h₀,min_eq_left h₃,max_eq_right h₃,max_eq_left h₀,e₀]
      abel
    · have h₃ : 3 ≤ t := h
      have h₀ : 0 ≤ t := by linarith
      simp [q,l,r,c,min_eq_right h₀,min_eq_right h₃,max_eq_left h₃,e₃]
  refine ⟨q, by dsimp [q,l,r,c]; fun_prop,
    ((pₗ.sub (Formulas.const (f 0))).add (pc.sub (Formulas.const (f 3)))).add pᵣ,
    fun t ht => eq t ht, fun t => ?_⟩
  by_cases ht : t ∈ timeTails
  · simpa [eq t ht] using hη
  · have h₀ : 0 ≤ t := le_of_not_ge (fun h => ht (Or.inl h))
    have h₃ : t ≤ 3 := le_of_not_ge (fun h => ht (Or.inr h))
    simpa [q,l,r,c,min_eq_right h₀,min_eq_left h₃,max_eq_right h₀,max_eq_right h₃] using near t ⟨h₀,h₃⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
