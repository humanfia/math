-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/SimplexCollar.lean.
import Submission.Lib.PolyhedralPairs
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set Function LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

private def cumulative (b : AffineBasis (Fin 4) ℝ R3) : Fin 5 → (R3 →ᵃ[ℝ] ℝ) :=
  ![0, b.coord 0, b.coord 0 + b.coord 1, b.coord 0 + b.coord 1 + b.coord 2,
    AffineMap.const ℝ R3 1]

private theorem cumulative_gap (b : AffineBasis (Fin 4) ℝ R3) (i : Fin 4) (x : R3) :
    cumulative b i.succ x - cumulative b i.castSucc x = b.coord i x := by
  have hs := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_four] at hs
  fin_cases i <;> simp [cumulative]
  linarith

private def warp (t u : ℝ) := min u ((2 : ℝ)⁻¹ * (u + 1) - 4 * t)

private theorem warp_strictMono (t : ℝ) : StrictMono (warp t) := by
  intro u v huv
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left ..) huv
  · exact lt_of_le_of_lt (min_le_right ..) (by linarith)

private theorem warp_endpoints {t : ℝ} (ht : t ∈ Icc 0 (1/8 : ℝ)) :
    warp t 0 = 0 ∧ warp t 1 = 1 - 4 * t := by
  obtain ⟨h₀,h₁⟩ := ht
  constructor
  · exact min_eq_left (by linarith)
  · unfold warp
    rw [min_eq_right (by linarith)]
    ring

private def collarWeight (b : AffineBasis (Fin 4) ℝ R3) (z : R3 × ℝ) (i : Fin 4) : ℝ :=
  z.2 + warp z.2 (cumulative b i.succ z.1) - warp z.2 (cumulative b i.castSucc z.1)

/-- Move a boundary point into the tetrahedron until its least barycentric coordinate is
`t`. Warping the cumulative barycentric coordinates gives finite affine formulas jointly
in the boundary point and the depth. -/
def wallCollar (b : AffineBasis (Fin 4) ℝ R3) (z : R3 × ℝ) : R3 :=
  ∑ i, collarWeight b z i • b i

private theorem coord_wallCollar (b : AffineBasis (Fin 4) ℝ R3) (x : R3)
    {t : ℝ} (ht : t ∈ Icc 0 (1/8 : ℝ)) (i : Fin 4) :
    b.coord i (wallCollar b (x,t)) = collarWeight b (x,t) i := by
  have hs : ∑ j, collarWeight b (x,t) j = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [collarWeight,cumulative]
    rw [show (0 : R3 →ᵃ[ℝ] ℝ) x = 0 from rfl]
    rw [(warp_endpoints ht).1,(warp_endpoints ht).2]
    ring
  rw [wallCollar,← Finset.univ.affineCombination_eq_linear_combination b _ hs]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hs

theorem continuous_wallCollar (b : AffineBasis (Fin 4) ℝ R3) : Continuous (wallCollar b) := by
  have hc (i : Fin 5) : Continuous fun z : R3 × ℝ => cumulative b i z.1 :=
    (cumulative b i).continuous_of_finiteDimensional.comp continuous_fst
  have hw (i : Fin 5) : Continuous fun z : R3 × ℝ => warp z.2 (cumulative b i z.1) :=
    (hc i).inf ((continuous_const.mul ((hc i).add continuous_const)).sub
      (continuous_const.mul continuous_snd))
  apply continuous_finsetSum
  intro i _
  exact ((continuous_snd.add (hw i.succ)).sub (hw i.castSucc)).smul continuous_const

theorem formulas_wallCollar (b : AffineBasis (Fin 4) ℝ R3) : Formulas (wallCollar b) := by
  have ht : Formulas (fun z : R3 × ℝ => z.2) := Formulas.id.snd
  have hc (i : Fin 5) : Formulas (fun z : R3 × ℝ => cumulative b i z.1) :=
    (Formulas.affine (cumulative b i)).comp Formulas.id.fst
  have hw (i : Fin 5) : Formulas (fun z : R3 × ℝ => warp z.2 (cumulative b i z.1)) :=
    (hc i).min ((((hc i).add (Formulas.const 1)).smul (2 : ℝ)⁻¹).sub (ht.smul 4))
  have hf (i : Fin 4) : Formulas (fun z => collarWeight b z i • b i) :=
    (Formulas.affine (LinearMap.toSpanSingleton ℝ R3 (b i)).toAffineMap).comp
      ((ht.add (hw i.succ)).sub (hw i.castSucc))
  change Formulas (fun z => ∑ i, collarWeight b z i • b i)
  simp only [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private theorem solid_coords (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b) :
    ∀ i, 0 ≤ b.coord i x := (congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).mp hx

private theorem cumulative_le_one (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b)
    (i : Fin 5) : cumulative b i x ≤ 1 := by
  have hs := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_four] at hs
  have h := solid_coords b hx
  fin_cases i <;> simp [cumulative] <;> linarith [h 0,h 1,h 2,h 3]

theorem wallCollar_zero (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b) :
    wallCollar b (x,0) = x := by
  apply b.ext_elem
  intro i
  have hw (j : Fin 5) : warp 0 (cumulative b j x) = cumulative b j x :=
    min_eq_left (by linarith [cumulative_le_one b hx j])
  rw [coord_wallCollar b x (by constructor <;> norm_num) i]
  simpa only [collarWeight,hw,zero_add] using cumulative_gap b i x

private theorem wallCollar_coord_ge (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b)
    {t : ℝ} (ht : t ∈ Icc 0 (1/8 : ℝ)) (i : Fin 4) :
    t ≤ b.coord i (wallCollar b (x,t)) := by
  rw [coord_wallCollar b x ht i]
  have h := (warp_strictMono t).monotone
    (show cumulative b i.castSucc x ≤ cumulative b i.succ x by
      linarith [cumulative_gap b i x,solid_coords b hx i])
  dsimp [collarWeight]
  linarith

private theorem frontier_subset_solid (b : AffineBasis (Fin 4) ℝ R3) :
    frontier (solid b) ⊆ solid b := ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset

private theorem depth_attained (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ frontier (solid b))
    {t : ℝ} (ht : t ∈ Icc 0 (1/8 : ℝ)) : ∃ i, b.coord i (wallCollar b (x,t)) = t := by
  have hn : ¬ ∀ i, 0 < b.coord i x := fun h =>
    hx.2 ((congrArg (x ∈ ·) b.interior_convexHull).mpr h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hz := le_antisymm (not_lt.mp hi) (solid_coords b (frontier_subset_solid b hx) i)
  have he : cumulative b i.succ x = cumulative b i.castSucc x := by linarith [cumulative_gap b i x]
  refine ⟨i,?_⟩
  rw [coord_wallCollar b x ht i]
  simp [collarWeight,he]

theorem wallCollar_interior (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b)
    {t : ℝ} (ht : t ∈ Ioc 0 (1/8 : ℝ)) : wallCollar b (x,t) ∈ interior (solid b) := by
  apply (congrArg (wallCollar b (x,t) ∈ ·) b.interior_convexHull).mpr
  exact fun i => ht.1.trans_le (wallCollar_coord_ge b hx ⟨ht.1.le,ht.2⟩ i)

theorem wallCollar_mem (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b)
    {t : ℝ} (ht : t ∈ Icc 0 (1/8 : ℝ)) : wallCollar b (x,t) ∈ solid b :=
  (congrArg (wallCollar b (x,t) ∈ ·) b.convexHull_eq_nonneg_coord).mpr
    (fun i => ht.1.trans (wallCollar_coord_ge b hx ht i))

theorem injOn_wallCollar (b : AffineBasis (Fin 4) ℝ R3) :
    InjOn (wallCollar b) (frontier (solid b) ×ˢ Icc 0 (1/8 : ℝ)) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩ h
  obtain ⟨i,hi⟩ := depth_attained b hx ht
  obtain ⟨j,hj⟩ := depth_attained b hy hs
  have he : t = s := le_antisymm
    ((wallCollar_coord_ge b (frontier_subset_solid b hx) ht j).trans_eq ((congrArg (b.coord j) h).trans hj))
    ((wallCollar_coord_ge b (frontier_subset_solid b hy) hs i).trans_eq ((congrArg (b.coord i) h.symm).trans hi))
  subst s
  have hw (i : Fin 4) : collarWeight b (x,t) i = collarWeight b (y,t) i :=
    (coord_wallCollar b x ht i).symm.trans ((congrArg (b.coord i) h).trans (coord_wallCollar b y ht i))
  have hu (i : Fin 5) : warp t (cumulative b i x) = warp t (cumulative b i y) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have eq := hw i
      dsimp only [collarWeight] at eq
      linarith
  have hc (i : Fin 5) := (warp_strictMono t).injective (hu i)
  exact Prod.ext (b.ext_elem fun i => by rw [← cumulative_gap b i x,← cumulative_gap b i y,hc _,hc _]) rfl

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
