import Submission.Port.RealIrreducible
import Submission.Obl.jordan_biholomorph_uniform_continuity.ArcCover
import Submission.Obl.jordan_biholomorph_uniform_continuity.PieceEnergy
import Submission.Obl.jordan_biholomorph_uniform_continuity.ClusterTopology

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set Filter Topology Metric

/-- Points of a circle close to `circleMap x r θ` lie on a short arc around it. -/
lemma mem_circleMap_image_Icc_of_dist_lt {x w : ℂ} {r θ α : ℝ} (hr : 0 < r)
    (hw : w ∈ sphere x r) (hdist : dist w (circleMap x r θ) < r * (2 / Real.pi * α)) :
    w ∈ circleMap x r '' Icc (θ - α) (θ + α) := by
  have hnorm : ‖(w - x) / r‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm,
      mem_sphere.mp hw, div_self hr.ne']
  let u : Circle := ⟨(w - x) / r, mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hu : dist (Circle.exp θ) u < 2 / Real.pi * α := by
    have h1 : dist (Circle.exp θ) u = dist w (circleMap x r θ) / r := by
      rw [show dist (Circle.exp θ) u = dist (Circle.exp θ : ℂ) (u : ℂ) from rfl, Circle.coe_exp,
        dist_comm, dist_eq_norm, dist_eq_norm]
      change ‖(w - x) / r - Complex.exp (θ * Complex.I)‖ = _
      rw [circleMap]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [show (w - x) / r - Complex.exp (θ * Complex.I) =
          (w - (x + r * Complex.exp (θ * Complex.I))) / r by field_simp; ring,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [h1, div_lt_iff₀ hr]
    linarith [hdist]
  obtain ⟨φ, hφ, hφu⟩ := mem_circleExp_image_Icc_of_dist_lt hu
  refine ⟨φ, hφ, ?_⟩
  have h2 : Complex.exp (φ * Complex.I) = (w - x) / r := by
    have := congrArg (fun v : Circle => (v : ℂ)) hφu
    simpa [Circle.coe_exp, u] using this
  rw [circleMap, h2]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

/-- `circleMap` is `r`-Lipschitz in the angle. -/
lemma dist_circleMap_le {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    dist (circleMap x r a) (circleMap x r b) ≤ r * |a - b| := by
  have h := Submission.Seed.TauCeti.lipschitzWith_one_circleExp.dist_le_mul a b
  have h2 : ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ =
      dist (Circle.exp a) (Circle.exp b) := by
    rw [show dist (Circle.exp a) (Circle.exp b) = dist (Circle.exp a : ℂ) (Circle.exp b : ℂ)
      from rfl, dist_eq_norm, Circle.coe_exp, Circle.coe_exp]
  rw [dist_eq_norm, circleMap, circleMap, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, h2]
  gcongr
  simpa [Real.dist_eq] using h

/-- A component of the part of a circle inside an open set contains every nearby point of
the circle. -/
lemma exists_sphere_inter_ball_subset_component {U : Set ℂ} (hU : IsOpen U) {x z : ℂ}
    {r : ℝ} (hr : 0 < r) (hz : z ∈ sphere x r ∩ U) :
    ∃ ε > 0, sphere x r ∩ ball z ε ⊆ connectedComponentIn (sphere x r ∩ U) z := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hU z hz.2
  obtain ⟨θ, -, hθ⟩ := exists_angle_mem_Ioc hr hz.1 0
  subst hθ
  set α := ε₀ / (2 * r) with hαdef
  have hα : 0 < α := by positivity
  have hπ := Real.pi_pos
  refine ⟨r * (2 / Real.pi * α), by positivity, ?_⟩
  rintro w ⟨hwS, hwb⟩
  have hw := mem_circleMap_image_Icc_of_dist_lt hr hwS (mem_ball.mp hwb)
  have harc : circleMap x r '' Icc (θ - α) (θ + α) ⊆ sphere x r ∩ U := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨circleMap_mem_sphere x hr.le φ, hball ?_⟩
    rw [mem_ball]
    calc dist (circleMap x r φ) (circleMap x r θ) ≤ r * |φ - θ| := dist_circleMap_le hr.le φ θ
      _ ≤ r * α := by
        gcongr
        rw [abs_le]
        constructor <;> linarith [hφ.1, hφ.2]
      _ = ε₀ / 2 := by rw [hαdef]; field_simp
      _ < ε₀ := by linarith
  exact (isPreconnected_Icc.image _ (continuous_circleMap x r).continuousOn).subset_connectedComponentIn
    ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩ harc hw

/-- A component of the part inside `U` of a circle not contained in `U` accumulates at a point
of the circle outside `U`. -/
lemma exists_mem_closure_component_notMem {U : Set ℂ} (hU : IsOpen U) {x z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ sphere x r ∩ U) (hnot : ¬ sphere x r ⊆ U) :
    ∃ u ∈ closure (connectedComponentIn (sphere x r ∩ U) z), u ∉ U := by
  set P := connectedComponentIn (sphere x r ∩ U) z with hPdef
  by_contra hcon
  push Not at hcon
  have hPS : P ⊆ sphere x r ∩ U := connectedComponentIn_subset _ _
  have hzP : z ∈ P := mem_connectedComponentIn hz
  have hclS : closure P ⊆ sphere x r :=
    closure_minimal (hPS.trans inter_subset_left) isClosed_sphere
  have hcl : closure P ⊆ P :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hzP) (fun u hu => ⟨hclS hu, hcon u hu⟩)
  have hPclosed : IsClosed P := closure_subset_iff_isClosed.mp hcl
  have hopen : ∀ w ∈ P, ∃ ε > 0, sphere x r ∩ ball w ε ⊆ P := by
    intro w hw
    obtain ⟨ε, hε, hsub⟩ := exists_sphere_inter_ball_subset_component hU hr (hPS hw)
    refine ⟨ε, hε, ?_⟩
    rwa [← connectedComponentIn_eq hw] at hsub
  set O : Set ℂ := ⋃ w ∈ P, ⋃ ε ∈ {ε : ℝ | 0 < ε ∧ sphere x r ∩ ball w ε ⊆ P}, ball w ε
    with hOdef
  have hO : IsOpen O := isOpen_biUnion fun w _ => isOpen_biUnion fun ε _ => isOpen_ball
  have hOS : sphere x r ∩ O ⊆ P := by
    rintro v ⟨hvS, hvO⟩
    simp only [O, mem_iUnion, mem_ofPred_eq] at hvO
    obtain ⟨w, hw, ε, ⟨hε, hsub⟩, hv⟩ := hvO
    exact hsub ⟨hvS, hv⟩
  have hPO : P ⊆ O := by
    intro w hw
    obtain ⟨ε, hε, hsub⟩ := hopen w hw
    simp only [O, mem_iUnion, mem_ofPred_eq]
    exact ⟨w, hw, ε, ⟨hε, hsub⟩, mem_ball_self hε⟩
  have hconn : IsPreconnected (sphere x r) :=
    (isConnected_sphere (by simp [Complex.rank_real_complex]) x hr.le).isPreconnected
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn O Pᶜ hO hPclosed.isOpen_compl
    (fun v hv => by
      by_cases hvP : v ∈ P
      · exact Or.inl (hPO hvP)
      · exact Or.inr hvP)
    (by
      apply eq_empty_of_subset_empty
      rintro v ⟨hvS, hvO, hvP⟩
      exact hvP (hOS ⟨hvS, hvO⟩)) with h | h
  · exact hnot fun v hv => (hPS (hOS ⟨hv, h hv⟩)).2
  · exact h (hPS hzP).1 hzP

/-- Every point of the closure of a subset of `U` lying outside `U` produces a boundary cluster
value of the homeomorphism in the image closure. -/
lemma exists_anchor {U V : Set ℂ} (hU : IsOpen U) (hVb : Bornology.IsBounded V)
    (e : OpenPartialHomeomorph ℂ ℂ) (hUs : U ⊆ e.source)
    (hUV : (fun w : ℂ => e w) '' U = V) {P : Set ℂ} (hPU : P ⊆ U) {u : ℂ}
    (hu : u ∈ closure P) (huU : u ∉ U) :
    ∃ ℓ ∈ frontier V, ℓ ∈ closure ((fun w : ℂ => e w) '' P) := by
  have hufr : u ∈ frontier U := ⟨closure_mono hPU hu, by rwa [hU.interior_eq]⟩
  have hne : (𝓝[P] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  have hb : Bornology.IsBounded ((fun w : ℂ => e w) '' P) :=
    hVb.subset (hUV ▸ image_mono hPU)
  obtain ⟨ℓ, hℓ, hcl⟩ := hb.isCompact_closure.exists_mapClusterPt
    (show map (fun w : ℂ => e w) (𝓝[P] u) ≤ 𝓟 (closure ((fun w : ℂ => e w) '' P)) from by
      rw [le_principal_iff]
      exact mem_of_superset (Filter.image_mem_map self_mem_nhdsWithin) subset_closure)
  refine ⟨ℓ, boundaryCluster_subset_frontier hU e hUs hUV hufr ?_, hℓ⟩
  exact ClusterPt.mono hcl (map_mono (nhdsWithin_mono _ hPU))

end Submission.Obl.jordan_biholomorph_uniform_continuity
