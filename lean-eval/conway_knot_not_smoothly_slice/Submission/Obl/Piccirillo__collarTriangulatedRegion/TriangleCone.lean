import Submission.Obl.Piccirillo__collarTriangulatedRegion.Cone
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk
import LeanPool.ClassificationOfSurfaces.Moise.ConeExtension

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise (IsTriangle)
noncomputable section

private def slope (b : AffineBasis (Fin 3) ℝ ModelPlane) (c : ModelPlane) (i : Fin 3) :
    ModelPlane →ₗ[ℝ] ℝ := (-(b.coord i c)⁻¹) • (b.coord i).linear

private def roof (b : AffineBasis (Fin 3) ℝ ModelPlane) (c u : ModelPlane) :=
  max (slope b c 0 u) (max (slope b c 1 u) (slope b c 2 u))

private theorem roof_cont (b : AffineBasis (Fin 3) ℝ ModelPlane) (c : ModelPlane) :
    Continuous (roof b c) :=
  (slope b c 0).continuous_of_finiteDimensional.max
    ((slope b c 1).continuous_of_finiteDimensional.max (slope b c 2).continuous_of_finiteDimensional)

private theorem roof_formulas (b : AffineBasis (Fin 3) ℝ ModelPlane) (c : ModelPlane) :
    Formulas (roof b c) :=
  (Formulas.affine (slope b c 0).toAffineMap).max
    ((Formulas.affine (slope b c 1).toAffineMap).max (Formulas.affine (slope b c 2).toAffineMap))

/-- The first barycentric coordinate to reach zero determines the face hit by a ray. -/
private theorem roof_hits {b : AffineBasis (Fin 3) ℝ ModelPlane} {c : ModelPlane}
    (hc : ∀ i, 0 < b.coord i c) {u : ModelPlane} (hu : u ≠ 0) :
    0 < roof b c u ∧ (roof b c u)⁻¹ • u + c ∈ frontier (convexHull ℝ (range b)) := by
  let g := roof b c u
  have hle (i : Fin 3) : slope b c i u ≤ g := by
    fin_cases i
    · exact le_max_left ..
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have heq : ∃ i, g = slope b c i u := by
    rcases max_choice (slope b c 0 u) (max (slope b c 1 u) (slope b c 2 u)) with h | h
    · exact ⟨0,h⟩
    · rcases max_choice (slope b c 1 u) (slope b c 2 u) with h' | h'
      · exact ⟨1,h.trans h'⟩
      · exact ⟨2,h.trans h'⟩
  have hs (i) : slope b c i u = -(b.coord i).linear u / b.coord i c := by
    simp [slope,div_eq_mul_inv,mul_comm]
  have trans (v : ModelPlane) (i) : b.coord i (v + c) = (b.coord i).linear v + b.coord i c :=
    (b.coord i).map_vadd c v
  have hneg : ∃ i, (b.coord i).linear u < 0 := by
    by_contra! hn
    have hsum := b.sum_coord_apply_eq_one (u + c)
    simp_rw [trans] at hsum
    rw [Finset.sum_add_distrib,b.sum_coord_apply_eq_one] at hsum
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hn i)).mp
      (show ∑ i, (b.coord i).linear u = 0 by linarith)
    have he : u + c = c := b.ext_elem fun i => by rw [trans,hz i (Finset.mem_univ _),zero_add]
    exact hu (add_eq_right.mp he)
  obtain ⟨i,hi⟩ := hneg
  have hg : 0 < g := (show 0 < slope b c i u by rw [hs]; exact div_pos (neg_pos.mpr hi) (hc i)).trans_le (hle i)
  refine ⟨hg,?_,?_⟩
  · apply subset_closure
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    rw [trans, map_smul, smul_eq_mul, ← div_eq_inv_mul]
    have h1 := (div_le_iff₀ (hc j)).mp ((hs j) ▸ hle j)
    have h2 : -(b.coord j c) ≤ (b.coord j).linear u / g :=
      (le_div_iff₀ hg).mpr (by linarith [mul_comm g (b.coord j c)])
    linarith
  · rw [b.interior_convexHull]
    intro hin
    obtain ⟨j,hj⟩ := heq
    have hpos := hin j
    rw [trans,map_smul,smul_eq_mul, ← div_eq_inv_mul] at hpos
    have h := (eq_div_iff (hc j).ne').mp (hj.trans (hs j))
    have h' : (b.coord j).linear u / g = -b.coord j c := (div_eq_iff hg.ne').mpr (by linarith [mul_comm g (b.coord j c)])
    linarith

private def liftHeight (g : ModelPlane → ℝ) (hg : Continuous g) :
    ModelPlane × ℝ ≃ₜ ModelPlane × ℝ where
  toFun p := (p.1,p.2 + g p.1)
  invFun p := (p.1,p.2 - g p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

private theorem liftHeight_charts (g : ModelPlane → ℝ) (hg : Continuous g) (hpl : Formulas g) :
    AffineCharts (liftHeight g hg) :=
  ⟨Formulas.id.fst.pair (Formulas.id.snd.add (hpl.comp Formulas.id.fst)),
    Formulas.id.fst.pair (Formulas.id.snd.sub (hpl.comp Formulas.id.fst))⟩

private def shiftAxis (c : ModelPlane) : ModelPlane × ℝ ≃ₜ ModelPlane × ℝ where
  toFun p := (p.1 + p.2 • c,p.2)
  invFun p := (p.1 - p.2 • c,p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem shiftAxis_charts (c : ModelPlane) : AffineCharts (shiftAxis c) := by
  have h : Formulas (fun p : ModelPlane × ℝ => p.2 • c) :=
    Formulas.affine ((LinearMap.snd ℝ ModelPlane ℝ).smulRight c).toAffineMap
  exact ⟨(Formulas.id.fst.add h).pair Formulas.id.snd, (Formulas.id.fst.sub h).pair Formulas.id.snd⟩

/-- Unfold a coordinate plane onto the positive cone on a triangle's boundary. -/
theorem plane_to_triangle_cone {C : Set ModelPlane} (hC : IsTriangle C) :
    ∃ e : ModelPlane × ℝ ≃ₜ ModelPlane × ℝ, AffineCharts e ∧ e 0 = 0 ∧
      ∀ u : ModelPlane, u ≠ 0 → 0 < (e (u,0)).2 ∧
        (e (u,0)).2⁻¹ • (e (u,0)).1 ∈ frontier C := by
  obtain ⟨p,hp,rfl⟩ := hC
  let b : AffineBasis (Fin 3) ℝ ModelPlane := ⟨p,hp,
    (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)⟩
  let c := Finset.univ.centroid ℝ b
  have hc : ∀ i, 0 < b.coord i c := by
    have hc := b.centroid_mem_interior_convexHull
    rwa [b.interior_convexHull] at hc
  let g := roof b c
  let e := (liftHeight g (roof_cont b c)).trans (shiftAxis c)
  refine ⟨e,(liftHeight_charts _ _ (roof_formulas b c)).trans (shiftAxis_charts c),?_,?_⟩
  · change ((0 : ModelPlane) + (0 + roof b c 0) • c, 0 + roof b c 0) = 0
    simp [roof]
  · intro u hu
    obtain ⟨hg,hr⟩ := roof_hits hc hu
    change 0 < 0 + g u ∧ (0 + g u)⁻¹ • (u + (0 + g u) • c) ∈ frontier _
    simp only [zero_add,smul_add,smul_smul,inv_mul_cancel₀ (show g u ≠ 0 from hg.ne'),one_smul]
    exact ⟨hg,hr⟩

end
end Submission.Obl.Piccirillo__collarTriangulatedRegion
