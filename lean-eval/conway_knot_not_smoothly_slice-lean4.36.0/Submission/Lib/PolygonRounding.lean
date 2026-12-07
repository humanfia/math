-- Adapted from: here:o005
import Submission.Lib.PolygonRounding.EdgeSpeed
import Submission.Lib.PolygonMotion

namespace Submission.Lib.PolygonRounding

open LeanEval.KnotTheory Set Filter Function
open scoped Topology ContDiff

noncomputable section

private theorem motion_vertex (P : PLKnot) (k : ℤ) : Lib.PolygonMotion.vertex P k = vertex P k := by
  have hn := P.three_le
  have hn' : (0 : ℤ) < P.vertices.length := by exact_mod_cast (by omega : 0 < P.vertices.length)
  have hk : (k % (P.vertices.length : ℤ)).toNat < P.vertices.length := by
    have := Int.emod_lt_of_pos k hn'
    omega
  delta vertex Lib.PolygonMotion.vertex
  simp [List.getD_eq_getElem?_getD, hk]

/-- Equal-length directed velocities with positive projection admit a common unit height. -/
private theorem equal_length_height (a b : R3) (ha : ‖a‖ = ‖b‖)
    (M : R3 →L[ℝ] ℝ) (hM : 0 < M a + M b) : ∃ L : R3 →L[ℝ] ℝ, L a = 1 ∧ L b = 1 := by
  have hn : a+b ≠ 0 := by
    intro h
    rw [← map_add, h, map_zero] at hM
    exact lt_irrefl _ hM
  let G := innerSL ℝ (a+b)
  have h : G a = G b := by
    change inner ℝ (a+b) a = inner ℝ (a+b) b
    simp only [inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm b a]
    ring
  have hp : 0 < G (a+b) := by
    change 0 < inner ℝ (a+b) (a+b)
    rw [real_inner_self_eq_norm_sq]
    positivity
  rw [map_add,h] at hp
  have hp' : 0 < G b := by linarith
  exact ⟨(G b)⁻¹ • G, by simp [h,hp'.ne'], by simp [hp'.ne']⟩

/-- Every simple PL polygon in three-space has a regular smooth knot representative.
The edge clock has constant spatial speed near every vertex, including collinear subdivisions. -/
theorem representative_of_simple (P : PLKnot) (hs : P.IsSimple) : ∃ K : Knot, P.HasSmoothRepresentative K := by
  classical
  let n := P.vertices.length
  have hn : 0 < n := by have := P.three_le; dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  let v := vertex P
  let w := fun k : ℤ => v (k+1) - v k
  have hw (k : ℤ) : ∃ L : R3 →L[ℝ] ℝ, 0 < L (w (k-1)) ∧ 0 < L (w k) := by
    obtain ⟨L,m,hm,h₁,h₂⟩ := Lib.PolygonMotion.positive_corner P hs k
    delta Lib.PolygonMotion.edgeVelocity at h₁ h₂
    simp only [motion_vertex] at h₁ h₂
    exact ⟨L, hm.trans h₁, hm.trans h₂⟩
  have hwpos (k : ℤ) : 0 < ‖w k‖ := by
    obtain ⟨L,_,hL⟩ := hw k
    apply norm_pos_iff.mpr
    intro hz
    simp [hz] at hL
  let i0 : Fin n := ⟨0,hn⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => ‖w i.val‖)
    ⟨i0,Finset.mem_univ _⟩
  let δ := ‖w j.val‖
  have hδ := hwpos (j.val : ℤ)
  have hwper : Periodic w (n : ℤ) := by
    intro k
    simp only [w, add_right_comm k (n : ℤ) 1, v, n, vertex_period P _]
  have hmin (k : ℤ) : δ ≤ ‖w k‖ := by
    let a := k % (n : ℤ)
    have ha0 : 0 ≤ a := Int.emod_nonneg _ hnZ.ne'
    have ha1 : a < n := Int.emod_lt_of_pos _ hnZ
    let i : Fin n := ⟨a.toNat, by omega⟩
    have hc : (i.val : ℤ) = a := Int.toNat_of_nonneg ha0
    have he : w a = w k := by
      simp only [a, w, v, vertex, n, Int.emod_add_emod, Int.emod_emod]
    simpa only [hc, he, δ] using hj i (Finset.mem_univ _)
  let speed (k : ℤ) := δ / ‖w k‖
  have hspeed (k : ℤ) : speed k ∈ Ioc 0 1 :=
    ⟨div_pos hδ (hwpos k), (div_le_one (hwpos k)).mpr (hmin k)⟩
  have hspeedPer : Periodic speed (n : ℤ) := fun k => by simp only [speed, hwper k]
  let vel := fun k : ℤ => speed k • w k
  have hnorm (k : ℤ) : ‖vel k‖ = δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hspeed k).1, div_mul_cancel₀ _ (hwpos k).ne']
  have hL (k : ℤ) : ∃ L : R3 →L[ℝ] ℝ, L (vel (k-1)) = 1 ∧ L (vel k) = 1 := by
    obtain ⟨M,h₁,h₂⟩ := hw k
    apply equal_length_height _ _ ((hnorm _).trans (hnorm _).symm) M
    simp only [vel, map_smul, smul_eq_mul]
    exact add_pos (mul_pos (hspeed _).1 h₁) (mul_pos (hspeed _).1 h₂)
  let p := edgePath v ∘ edgeTime speed
  have hp : Periodic p (n : ℝ) := by
    intro t
    simp only [p, comp_apply, edgeTime_period hspeedPer, edgePath_period (vertex_period P) (edgeTime speed t), n,v]
  have hip : InjOn p (Ico 0 (n : ℝ)) := by
    intro a ha b hb hsame
    apply edgeTime_injective speed hspeed
    have ha' := (edgeTime_mem speed hspeed n a).mpr ha
    have hb' := (edgeTime_mem speed hspeed n b).mpr hb
    apply hs _ _ ha' hb'
    rwa [← edgePath_eq_plCurve P ha', ← edgePath_eq_plCurve P hb']
  have hpi (k : ℤ) : p k = v k := by simp [p, edgeTime_int, edgePath_int]
  let S := Finset.univ.image (fun i : Fin n => v i.val)
  have hS (i : Fin n) : v i.val ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hc (i : ℤ) : p =ᶠ[𝓝 (i : ℝ)] fun u => corner (v i) (vel (i-1)) (vel i) (u-i) := by
    simpa only [p,vel,w,sub_add_cancel] using speedPath_corner v speed hspeed i
  have hcorners : ∀ c ∈ S, hasCornerAt p (Icc 0 (n : ℝ)) c := by
    intro c hcS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcS
    let k : ℤ := i.val
    obtain ⟨L,h₁,h₂⟩ := hL k
    refine ⟨_,_,L,h₁,h₂, fun t ht he => ?_⟩
    have hk : (k : ℝ) ∈ Ico 0 (n : ℝ) := ⟨by dsimp [k]; positivity,
      by dsimp [k]; exact_mod_cast i.isLt⟩
    rcases ht.2.lt_or_eq with hn' | rfl
    · have heq := hip ⟨ht.1,hn'⟩ hk (he.trans (hpi k).symm)
      exact heq ▸ hc k
    · have hzero : p 0 = p n := (by simpa using hp 0 : p n = p 0).symm
      have heq := hip ⟨le_rfl,hnR⟩ hk (hzero.trans (he.trans (hpi k).symm))
      have k0 : k = 0 := by exact_mod_cast heq.symm
      change p =ᶠ[𝓝 (n : ℝ)] (fun u => corner (v k) (vel (k-1)) (vel k) (u-n))
      rw [k0]
      have hlim : Tendsto (fun u : ℝ => u - n) (𝓝 (n : ℝ)) (𝓝 0) := by
        have hh : Tendsto (fun u : ℝ => u - n) (𝓝 (n : ℝ)) (𝓝 ((n : ℝ)-n)) :=
          tendsto_id.sub tendsto_const_nhds
        simpa using hh
      have hz := (show p =ᶠ[𝓝 0] (fun u => corner (v 0) (vel (0-1)) (vel 0) u) by simpa using hc 0).comp_tendsto hlim
      filter_upwards [hz] with u hu
      exact (hp.sub_eq u).symm.trans hu
  have hreg : ∀ t ∈ Icc 0 (n : ℝ), p t ∉ S → regularAt p t := by
    intro t ht hnot
    apply speedPath_regular speed hspeed _ (norm_pos_iff.mp (hwpos ⌊t⌋))
    apply (Int.floor_le t).lt_of_ne
    intro he
    apply hnot
    rw [← he, hpi]
    by_cases h : t = (n : ℝ)
    · rw [h, Int.floor_natCast]
      simpa [v, n, vertex] using hS i0
    · have hk : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht.1
      have hn' : ⌊t⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2.lt_of_ne h)
      let i : Fin n := ⟨⌊t⌋.toNat, by omega⟩
      exact (Int.toNat_of_nonneg hk : (i.val : ℤ) = _) ▸ hS i
  obtain ⟨H,hH⟩ := round_finitely_many isCompact_Icc S p (continuous_speedPath _ _ hspeed) hcorners hreg
  apply representative_of_periodic_rounding P p hnR hp hip _ H hH
  dsimp only [p]
  rw [Set.image_comp, edgeTime_image speed hspeed]
  exact Set.image_congr fun _ ht => edgePath_eq_plCurve P ht

end
end Submission.Lib.PolygonRounding
