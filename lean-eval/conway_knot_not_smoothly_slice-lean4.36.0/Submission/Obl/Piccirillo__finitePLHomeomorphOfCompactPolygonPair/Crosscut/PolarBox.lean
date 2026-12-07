import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CylinderFrame
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.LocalPush

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology
open MeridianBall (Plane triangle sectionMap)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

noncomputable section

def thinBox (δ : ℝ) : Set R3 :=
  {x | 0 < x 0 ∧ x 0 < 3 * (δ/32) ∧ |x 2| < 2 * (δ/32) ∧ |x 1| < 1-δ/2}

theorem thinBox_open (δ : ℝ) : IsOpen (thinBox δ) := by
  have a (i : Fin 3) : Continuous (fun x : R3 => x i) := (EuclideanSpace.proj i).continuous
  change IsOpen ({x : R3 | 0 < x 0} ∩ ({x : R3 | x 0 < 3*(δ/32)} ∩
    ({x : R3 | |x 2| < 2*(δ/32)} ∩ {x : R3 | |x 1| < 1-δ/2})))
  exact (isOpen_lt continuous_const (a 0)).inter ((isOpen_lt (a 0) continuous_const).inter
    ((isOpen_lt (a 2).abs continuous_const).inter (isOpen_lt (a 1).abs continuous_const)))

theorem norm_le_coordinates (x : R3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2)),mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2))]

theorem thinBox_ball {δ : ℝ} : thinBox δ ⊆ ball 0 1 := by
  intro x ⟨xp,xs,zs,ys⟩
  rw [mem_ball_zero_iff]
  have norm := norm_le_coordinates x
  rw [abs_of_pos xp] at norm
  linarith

theorem box_polar_distance {δ t : ℝ} {x : R3} (hx : x ∈ thinBox δ) (hy : |x 1 - t| < 3*δ) :
    x ∈ ball (point 0 t 0) (4*δ) := by
  obtain ⟨xp,xs,zs,_⟩ := hx
  rw [mem_ball,dist_eq_norm]
  have n := norm_le_coordinates (x-point 0 t 0)
  change _ ≤ |x 0-0| + |x 1-t| + |x 2-0| at n
  rw [sub_zero,sub_zero,abs_of_pos xp] at n
  linarith

theorem section_cylinder_box {δ : ℝ} (dpos : 0 < δ) (small : δ ≤ 1/8)
    (p : AffineBasis (Fin 3) ℝ Plane) (z : Plane) (hz : z ∈ triangle p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    t • point 0 ((1-δ)-(-1+δ)) 0 +ᵥ sectionMap (cylinderBasis (show 0 < δ/32 by positivity) (-1+δ)) p z
      ∈ thinBox δ := by
  have nn : ∀ i, 0 ≤ p.coord i z := (congrArg (z ∈ ·) p.convexHull_eq_nonneg_coord).mp hz
  have sum := p.sum_coord_apply_eq_one z
  rw [Fin.sum_univ_three] at sum
  have bound (i : Fin 3) : p.coord i z ≤ 1 := by
    fin_cases i
    · exact (show p.coord 0 z ≤ 1 by linarith [nn 1,nn 2])
    · exact (show p.coord 1 z ≤ 1 by linarith [nn 0,nn 2])
    · exact (show p.coord 2 z ≤ 1 by linarith [nn 0,nn 1])
  have gap : 0 ≤ (1-δ)-(-1+δ) := by linarith
  have yl := mul_nonneg ht.1 gap
  have yr := mul_le_mul_of_nonneg_right ht.2 gap
  have zl := mul_le_mul_of_nonneg_left (show -1 ≤ p.coord 1 z - p.coord 0 z by linarith [nn 1,bound 0]) (show 0 ≤ δ/32 by positivity)
  have zr := mul_le_mul_of_nonneg_left (show p.coord 1 z - p.coord 0 z ≤ 1 by linarith [nn 0,bound 1]) (show 0 ≤ δ/32 by positivity)
  have xl := mul_nonneg (show 0 ≤ δ/32 by positivity) (nn 2)
  have xr := mul_le_mul_of_nonneg_left (bound 2) (show 0 ≤ δ/32 by positivity)
  rw [frame_section]
  change 0 < t*0 + (δ/32 + δ/32 * p.coord 2 z) ∧
    t*0 + (δ/32 + δ/32 * p.coord 2 z) < _ ∧ |t*0 + δ/32 * (p.coord 1 z - p.coord 0 z)| < _ ∧
    |t*((1-δ)-(-1+δ))+(-1+δ)| < _
  simp only [mul_zero,zero_add,abs_lt]
  exact ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Four finite families control the chart and its inverse throughout two
fixed polar balls. This leaves room for the connector changes in both caps. -/
structure PolarCollars (h : R3 ≃ₜ R3) (δ : ℝ) where
  positive : 0 < δ
  small : δ ≤ 1/8
  south : Finset (R3 →ᵃ[ℝ] R3)
  north : Finset (R3 →ᵃ[ℝ] R3)
  invSouth : Finset (R3 →ᵃ[ℝ] R3)
  invNorth : Finset (R3 →ᵃ[ℝ] R3)
  south_maps : ∀ x ∈ ball (point 0 (-1) 0) (4*δ), ∃ L ∈ south, h x = L x
  north_maps : ∀ x ∈ ball (point 0 1 0) (4*δ), ∃ L ∈ north, h x = L x
  south_inverse : ∀ x ∈ ball (point 0 (-1) 0) (4*δ), ∃ L ∈ invSouth, x = L (h x)
  north_inverse : ∀ x ∈ ball (point 0 1 0) (4*δ), ∃ L ∈ invNorth, x = L (h x)

theorem polar_collars (h : R3 ≃ₜ R3) (south : HasAffineFormulasAt h (point 0 (-1) 0))
    (north : HasAffineFormulasAt h (point 0 1 0)) : ∃ δ, Nonempty (PolarCollars h δ) := by
  have atPole (x : R3) (hx : HasAffineFormulasAt h x) :
      ∃ (F G : Finset (R3 →ᵃ[ℝ] R3)) (r : ℝ), 0 < r ∧
        ∀ z ∈ ball x r, (∃ L ∈ F, h z = L z) ∧ ∃ L ∈ G, z = L (h z) := by
    obtain ⟨G,ig⟩ := MeridianBall.inverse_affine_germ h hx
    obtain ⟨F,hf⟩ := hx
    have ev := hf.and (h.continuous.continuousAt.tendsto.eventually ig)
    obtain ⟨r,rpos,sub⟩ := Metric.mem_nhds_iff.mp ev
    exact ⟨F,G,r,rpos,fun z hz => by simpa only [Set.mem_ofPred_eq,h.symm_apply_apply] using sub hz⟩
  obtain ⟨F,G,r,pr,hr⟩ := atPole _ south
  obtain ⟨F',G',s,ps,hs⟩ := atPole _ north
  let δ := min (1/8) (min (r/4) (s/4))
  have dp : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have sr : 4*δ ≤ r := by linarith [show δ ≤ r/4 from (min_le_right ..).trans (min_le_left ..)]
  have ss : 4*δ ≤ s := by linarith [show δ ≤ s/4 from (min_le_right ..).trans (min_le_right ..)]
  refine ⟨δ,⟨⟨dp,min_le_left ..,F,F',G,G',?_,?_,?_,?_⟩⟩⟩
  exacts [fun x hx => (hr x (ball_subset_ball sr hx)).1,fun x hx => (hs x (ball_subset_ball ss hx)).1,
    fun x hx => (hr x (ball_subset_ball sr hx)).2,fun x hx => (hs x (ball_subset_ball ss hx)).2]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
