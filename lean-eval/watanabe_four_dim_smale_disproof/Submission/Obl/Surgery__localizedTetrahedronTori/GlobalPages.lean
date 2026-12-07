import Submission.Obl.Surgery__localizedTetrahedronTori.ProperPlacement
import Submission.Obl.Surgery__localizedTetrahedronTori.DrilledPages

/-! Every four-page placement extends to an actual global ambient
diffeomorphism. A common positive scale can put all compact filling
supports in a collared disk while retaining these global coordinates. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace GlobalPages

open Submission.Lib.TetrahedronIntegral PageCompression PageRadial PageHeights PageLimits DrilledPages Set Metric
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

private theorem monotone_target (ε : ℝ) (hε : 0 < ε) (f : E → E) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ x y, 0 ≤ ⟪f x-f y,x-y⟫) : (monotonePlacement ε hε f hf hm).chart.target = univ := by
  apply SmoothPlacement.target_of_strongMonotone _ hε
  intro x y
  simp only [monotonePlacement_apply]
  rw [show ε • x+f x-(ε • y+f y) = ε • (x-y)+(f x-f y) by rw [smul_sub]; abel,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (hm x y)

private theorem drift_target {ι : Type*} [Fintype ι] (p : ι → E →L[ℝ] E) (c : ι → E)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (v : E) (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hm : Monotone d)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) : (withDrift p c w hw v d hd hm hε hk).chart.target = univ := by
  unfold withDrift
  apply monotone_target

theorem trans_target (A B : SmoothPlacement E E) (ha : A.chart.target = univ) (hb : B.chart.target = univ) :
    (A.trans B).chart.target = univ := by
  change (A.chart.trans B.chart).target = _
  simp only [OpenPartialHomeomorph.trans_target,ha,hb,preimage_univ,inter_univ]

private theorem linear_target {ι : Type*} [Fintype ι] (b : ι → Bool) (c : ι → E) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hm : Monotone d) {a : ℝ} (ha : 0 < a) :
    (linearPage b c w hw d hd hm ha).chart.target = univ := by
  rw [linearPage]
  apply trans_target _ _ rfl (drift_target ..)

theorem place_target (i : Fin 4) (n : ℕ) : (place i n).chart.target = univ := by
  rw [place,chart]
  apply trans_target _ _ rfl
  apply trans_target _ _ (linear_target ..) rfl

def diffeo (i : Fin 4) (n : ℕ) : E ≃ₘ[ℝ] E := (place i n).ofFullTarget (place_target i n)

theorem diffeo_apply (i : Fin 4) (n : ℕ) (x : E) : diffeo i n x = (place i n).chart x := rfl

def scaled (d : ℝ) (hd : 0 < d) (i : Fin 4) (n : ℕ) : E ≃ₘ[ℝ] E :=
  (diffeo i n).trans ((SmoothPlacement.scale d hd.ne' : SmoothPlacement E E).ofFullTarget rfl)

theorem scaled_apply (d : ℝ) (hd : 0 < d) (i : Fin 4) (n : ℕ) (x : E) :
    scaled d hd i n x = d • (place i n).chart x := rfl

theorem common_scale (n : ℕ) (K : Fin 4 → Set E) (hK : ∀ i, IsCompact (K i)) :
    ∃ (d : ℝ) (hd : 0 < d), ∀ i x, x ∈ K i → ‖scaled d hd i n x‖ < 1/2 := by
  let S := ⋃ i : Fin 4, (place i n).chart '' K i
  have hs : IsCompact S := isCompact_iUnion fun i : Fin 4 ↦ (hK i).image (place i n).smooth.continuous
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
  let d := (2*(|B|+1))⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,hd,fun i x hx ↦ ?_⟩
  have h := hB _ (mem_iUnion_of_mem i ⟨x,hx,rfl⟩)
  rw [scaled_apply,norm_smul,Real.norm_of_nonneg hd.le]
  change (2*(|B|+1))⁻¹*‖(place i n).chart x‖ < 1/2
  rw [← div_eq_inv_mul,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [le_abs_self B]

theorem scaled_disjoint {i j : Fin 4} {n : ℕ} {K L : Set E}
    (hh : Disjoint ((place i n).chart '' K) ((place j n).chart '' L))
    {d : ℝ} (hd : 0 < d) :
    Disjoint ((scaled d hd i n) '' K) ((scaled d hd j n) '' L) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  simp only [scaled_apply,smul_right_inj hd.ne'] at he
  exact Set.disjoint_left.mp hh ⟨x,hx,rfl⟩ ⟨y,hy,he⟩

end
end GlobalPages
end Submission.Obl.Surgery__localizedTetrahedronTori
