import Submission.Obl.Piccirillo__traceOfKirbyReductions.Clocks

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Metric Function MeasureTheory LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep
open Submission.Lib.ProjectedCurveSmoothing Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open scoped Topology Convolution

noncomputable section

/-- A centered even mollifier leaves an affine arc pointwise fixed whenever
the entire averaging interval is within that arc. -/
theorem mollify_eq_on_affine_arc (φ : ContDiffBump (0 : ℝ)) (f : ℝ → R3) (s : ℝ)
    (v w : R3) (h : ∀ u ∈ ball s φ.rOut, f u = v + u • w) :
    mollify φ f s = f s := by
  let k := φ.normed volume
  have moment : ∫ y : ℝ, k y*y = 0 := by
    have eq := integral_neg_eq_self (fun y : ℝ => k y*y) volume
    simp only [k,φ.normed_neg,mul_neg,integral_neg] at eq
    dsimp [k]
    linarith
  have ik : Integrable (fun y : ℝ => k y*(s-y)) := by
    exact ((φ.contDiff_normed (n := ⊤)).continuous.mul (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right)
  have scalar : ∫ y : ℝ, k y*(s-y) = s := by
    have iky : Integrable (fun y : ℝ => k y*y) :=
      ((φ.contDiff_normed (n := ⊤)).continuous.mul continuous_id).integrable_of_hasCompactSupport
        φ.hasCompactSupport_normed.mul_right
    simp_rw [mul_sub]
    rw [integral_sub (φ.integrable_normed.mul_const s) iky,integral_mul_const,moment]
    simp [φ.integral_normed]
  rw [h s (mem_ball_self φ.rOut_pos)]
  change (∫ y : ℝ, k y • f (s-y)) = _
  have eq (y : ℝ) : k y • f (s-y) = k y • v + (k y*(s-y)) • w := by
    by_cases hy : k y = 0
    · simp [hy]
    have inside : y ∈ ball (0 : ℝ) φ.rOut := by rw [← φ.support_normed_eq (μ := volume)]; exact hy
    rw [h _ (by simpa using inside),smul_add,smul_smul]
  simp_rw [eq]
  rw [integral_add (φ.integrable_normed.smul_const v) (ik.smul_const w),
    φ.integral_normed_smul volume v,integral_smul_const,scalar]

/-- Near a point all of whose preimages are affine, small mollifications retain
the exact image on a common spatial neighborhood. The radius controls both
the neighborhood in space and the support of the parameter mollifier. -/
theorem mollify_range_germ {f : ℝ → R3} (hc : Continuous f) (hp : Periodic f period) (c : R3)
    (aff : ∀ s, f s = c → ∃ v w : R3, ∀ᶠ u in 𝓝 s, f u = v + u • w) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε →
      ∀ x ∈ ball c ε, x ∈ range (mollify φ f) ↔ x ∈ range f := by
  let P (a s : ℝ) := dist (f s) c < a → ∃ v w : R3, ∀ u ∈ ball s a, f u = v + u • w
  have near : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ s ∈ periodInterval, P a s := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    by_cases he : f s = c
    · obtain ⟨v,w,eq⟩ := aff s he
      obtain ⟨r,hr,cover⟩ := Metric.mem_nhds_iff.mp eq
      have cc : Continuous (fun z : ℝ × ℝ => z.1 + dist z.2 s) := by fun_prop
      filter_upwards [cc.continuousAt.eventually_lt continuousAt_const
        (show 0 + dist s s < r by simpa using hr)] with z hz
      refine fun _ => ⟨v,w,fun u hu => cover (mem_ball.mpr ((dist_triangle u z.2 s).trans_lt ?_))⟩
      linarith [mem_ball.mp hu]
    · have cc : Continuous (fun z : ℝ × ℝ => dist (f z.2) c) := (hc.comp continuous_snd).dist continuous_const
      filter_upwards [continuous_fst.continuousAt.eventually_lt cc.continuousAt
        (show (0 : ℝ) < dist (f s) c from dist_pos.mpr he)] with z hz
      exact fun h => False.elim (not_lt_of_ge hz.le h)
  obtain ⟨R,hR,cover⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨d,hd,close⟩ := mollifier_closeness_radius (T := Unit) (q := fun _ => f)
    (hc.comp continuous_snd) (half_pos hR)
  let ε := min (R/2) d
  have leR : ε ≤ R/2 := min_le_left .. 
  refine ⟨ε,lt_min (half_pos hR) hd,?_⟩
  intro φ hφ x hx
  have small := hφ.trans (show ε ≤ d from min_le_right ..)
  have same (s : ℝ) (hs : s ∈ periodInterval) (h : dist (f s) c < R) : mollify φ f s = f s := by
    obtain ⟨v,w,arc⟩ := cover s hs h
    exact mollify_eq_on_affine_arc φ f s v w fun u hu => arc u
      ((ball_subset_ball (hφ.trans (leR.trans (half_le_self hR.le)))) hu)
  have ppos : 0 < period := mul_pos two_pos Real.pi_pos
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨u,hu,eq⟩ := (mollify_periodic φ hp).exists_mem_Ico₀ ppos s
    rw [eq] at hx ⊢
    refine ⟨u,(same u (Ico_subset_Icc_self hu) ?_).symm⟩
    have hclose := close φ small () u (Ico_subset_Icc_self hu)
    exact (dist_triangle (f u) (mollify φ f u) c).trans_lt (by
      rw [dist_comm (f u)]; linarith [mem_ball.mp hx])
  · rintro ⟨s,rfl⟩
    obtain ⟨u,hu,eq⟩ := hp.exists_mem_Ico₀ ppos s
    rw [eq] at hx ⊢
    exact ⟨u,same u (Ico_subset_Icc_self hu)
      ((mem_ball.mp hx).trans_le (leR.trans (half_le_self hR.le)))⟩

theorem polygon_mollify_germ (P : PLKnot) (hs : P.IsSimple) (c : R3) (off : c ∉ P.vertices) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε →
      ∀ x ∈ ball c ε, x ∈ range (mollify φ (parameter P)) ↔ x ∈ P.image := by
  rw [← range_polygon_parameter]
  have reg := regularParameter_of_simple P hs
  apply mollify_range_germ reg.cont reg.per
  intro s he
  let k : ℝ := (P.vertices.length : ℝ)/period
  have par (x : ℝ) : parameter P x = plCurve P.vertices (k*x) := by
    unfold parameter
    congr 1
    dsimp [k,period]; ring
  let i := ⌊k*s⌋
  have left : (i : ℝ) < k*s := by
    refine (Int.floor_le _).lt_of_ne ?_
    intro e
    have eq := (par s).trans (pl_edge P i (k*s) ⟨e.le,by linarith⟩)
    rw [he,← e,sub_self,zero_smul,add_zero] at eq
    apply off
    rw [eq]
    have hn : 0 < (P.vertices.length : ℤ) := by have := P.three_le; omega
    have hi : (i % (P.vertices.length : ℤ)).toNat < P.vertices.length := by
      have := Int.emod_nonneg i hn.ne'
      have := Int.emod_lt_of_pos i hn
      omega
    simp only [vertex,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem ..
  have right : k*s < (i : ℝ)+1 := Int.lt_floor_add_one _
  have inside : ∀ᶠ u in 𝓝 s, k*u ∈ Ioo (i : ℝ) (i+1) :=
    (continuous_const.mul continuous_id).continuousAt (Ioo_mem_nhds left right)
  refine ⟨vertex P i - (i:ℝ) • edgeVelocity P i,k • edgeVelocity P i,?_⟩
  filter_upwards [inside] with x hx
  rw [par,pl_edge P i (k*x) ⟨hx.1.le,hx.2.le⟩]
  module

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
