import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set Filter Function Topology
open Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

noncomputable section

abbrev Q := (Plane × ℝ) × ℝ

/-- Common coordinates on the seam. The planar vector is the product of
the handle radius and the spatial radius in their common angular direction.
The last coordinate is the spatial radius. -/
def floorArg (p : Q) := (p.1.1.1 ^ 2 + p.1.1.2 ^ 2) / p.2 ^ 2 - 1
def capArg (p : Q) := 16 * (1 - (16 * (p.2 - 1)) ^ 2 - p.1.2 ^ 2)

/-- A positive level rounds the corner of the outgoing end. The two
summands detect the open base and the open handle, respectively. -/
def level (p : Q) := expNegInvGlue (floorArg p) + expNegInvGlue (capArg p)
def levels (p : Q) : Q := (p.1, level p)
def raw : Set Q := {p | 1 < p.2 ∧ 0 < level p}

theorem level_smooth {p : Q} (hp : 0 < p.2) : ContDiffAt ℝ ∞ level p := by
  unfold level floorArg capArg
  fun_prop (disch := positivity)

theorem flat_strict {a b : ℝ} (hb : 0 < b) (h : a < b) : expNegInvGlue a < expNegInvGlue b := by
  rcases le_or_gt a 0 with ha | ha
  · rw [expNegInvGlue.zero_of_nonpos ha]
    exact expNegInvGlue.pos_of_pos hb
  simp [expNegInvGlue,ha.not_ge,hb.not_ge,inv_lt_inv₀ hb ha,h]

theorem flat_inj {a b : ℝ} (hb : 0 < b) (he : expNegInvGlue a = expNegInvGlue b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact ((flat_strict hb h).ne he).elim
  · exact h
  · exact ((flat_strict (hb.trans h) h).ne he.symm).elim

private theorem flat_deriv (a : ℝ) : HasDerivAt expNegInvGlue (a⁻¹ ^ 2 * expNegInvGlue a) a := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 a

private theorem decreasing {u : Plane × ℝ} {k l : ℝ} (hk : 1 < k) (h : k < l)
    (hl : 0 < level (u,l)) : level (u,l) < level (u,k) := by
  have k0 : 0 < k := by linarith
  have sq : k ^ 2 < l ^ 2 := by nlinarith
  have n0 : 0 ≤ u.1.1 ^ 2 + u.1.2 ^ 2 := by positivity
  have A : floorArg (u,l) ≤ floorArg (u,k) := by
    dsimp [floorArg]
    gcongr
  have B : capArg (u,l) < capArg (u,k) := by
    dsimp [capArg]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h), mul_pos (sub_pos.mpr h) (sub_pos.mpr hk)]
  by_cases b : 0 < capArg (u,k)
  · exact add_lt_add_of_le_of_lt (expNegInvGlue.monotone A) (flat_strict b B)
  have z := expNegInvGlue.zero_of_nonpos (le_of_not_gt b)
  have z' := expNegInvGlue.zero_of_nonpos (B.le.trans (le_of_not_gt b))
  simp only [level,z,z',add_zero] at hl ⊢
  have a : 0 < floorArg (u,l) := lt_of_not_ge fun h => hl.ne' (expNegInvGlue.zero_of_nonpos h)
  have n : 0 < u.1.1^2 + u.1.2^2 := by
    by_contra! hn
    norm_num [floorArg, le_antisymm hn n0] at a
  apply flat_strict (a.trans_le A)
  dsimp [floorArg]
  gcongr

theorem raw_open : IsOpen raw := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hk,hl⟩ := hp
  have a : ∀ᶠ q : Q in 𝓝 p, 1 < q.2 := continuous_snd.continuousAt (lt_mem_nhds hk)
  have b : ∀ᶠ q in 𝓝 p, 0 < level q :=
    (level_smooth (zero_lt_one.trans hk)).continuousAt (lt_mem_nhds hl)
  exact a.and b

theorem levels_inj : InjOn levels raw := by
  rintro ⟨u,k⟩ ⟨hk,hf⟩ ⟨v,l⟩ ⟨hl,hg⟩ he
  obtain ⟨rfl,eq⟩ := Prod.mk.inj he
  rcases lt_trichotomy k l with h | h | h
  · exact ((decreasing hk h hg).ne eq.symm).elim
  · rw [h]
  · exact ((decreasing hl h hf).ne eq).elim

private theorem deriv_level {u : Plane × ℝ} {k : ℝ} (hp : (u,k) ∈ raw) :
    deriv (fun t => level (u,t)) k < 0 := by
  obtain ⟨hk,hl⟩ := hp
  have k0 : 0 < k := by dsimp at hk; linarith
  let n := u.1.1 ^ 2 + u.1.2 ^ 2
  have n0 : 0 ≤ n := by dsimp [n]; positivity
  have hA : HasDerivAt (fun t => floorArg (u,t)) (-(2*n/k^3)) k := by
    convert (((hasDerivAt_const k n).div ((hasDerivAt_id k).pow 2) (by change k^2 ≠ 0; positivity)).sub_const 1) using 1
    · rfl
    · norm_num [id, Pi.pow_apply]
      field_simp
  have hB : HasDerivAt (fun t => capArg (u,t)) (-(8192*(k-1))) k := by
    convert (((((hasDerivAt_id k).sub_const 1).const_mul 16 |>.pow 2).const_sub 1
      |>.sub_const (u.2^2)).const_mul 16) using 1
    · rfl
    · norm_num [id]; ring
  rw [show deriv (fun t => level (u,t)) k = _ from
    (((flat_deriv _).comp k hA).add ((flat_deriv _).comp k hB)).deriv]
  have term {a : ℝ} : 0 ≤ a⁻¹^2 * expNegInvGlue a :=
    mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  have negterm {a : ℝ} (ha : 0 < a) : 0 < a⁻¹^2 * expNegInvGlue a :=
    mul_pos (by positivity) (expNegInvGlue.pos_of_pos ha)
  have ha0 : -(2*n/k^3) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hb : -(8192*(k-1)) < 0 := by dsimp at hk; linarith
  by_cases h : 0 < capArg (u,k)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos term ha0)
      (mul_neg_of_pos_of_neg (negterm h) hb)
  have ht : 0 < floorArg (u,k) := by
    by_contra! q
    simp [level,expNegInvGlue.zero_of_nonpos q,expNegInvGlue.zero_of_nonpos (le_of_not_gt h)] at hl
  have hn : 0 < n := by
    by_contra! hn
    change 0 < n / k^2 - 1 at ht
    norm_num [le_antisymm hn n0] at ht
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (negterm ht) (neg_lt_zero.mpr (by positivity)))
    (mul_nonpos_of_nonneg_of_nonpos term hb.le)

theorem triangular_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E × ℝ → ℝ} {p : E × ℝ} (hs : ContDiffAt ℝ ∞ K p)
    (hd : deriv (fun s => K (p.1,s)) p.2 ≠ 0) :
    RegularAt (fun z : E × ℝ => (z.1,K z)) p := by
  have hK := (hs.differentiableAt (by simp)).hasFDerivAt
  have d := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hval : deriv (fun s => K (p.1,s)) p.2 = fderiv ℝ K p (0,1) := (hK.comp_hasDerivAt p.2 d).deriv
  refine ⟨contDiffAt_fst.prodMk hs, ?_⟩
  rw [(hasFDerivAt_fst.prodMk hK).fderiv]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ h
  change (x,fderiv ℝ K p (x,y)) = (0,0) at h
  obtain ⟨rfl,eq⟩ := Prod.mk.inj h
  rw [show ((0:E),y) = y • ((0,1) : E × ℝ) by simp, map_smul, smul_eq_mul] at eq
  rw [hval] at hd
  simp [(mul_eq_zero.mp eq).resolve_right hd]

theorem levels_regular {p : Q} (hp : p ∈ raw) : RegularAt levels p :=
  triangular_last (level_smooth (zero_lt_one.trans hp.1)) (deriv_level hp).ne

def depth (d : ℝ) := expNegInvGlue ((1+d)^2-1)

theorem depth_pos {d : ℝ} (hd : 0 < d) : 0 < depth d :=
  expNegInvGlue.pos_of_pos (by nlinarith [sq_nonneg d])

theorem exists_level (w : Plane) {y d : ℝ} (hy : |y| < 1/4) (hd : d ∈ Ioo 0 2) :
    ((w,y), depth d) ∈ levels '' raw := by
  let R := max 2 (radius w + 1)
  have hR : 1 ≤ R := le_trans (by norm_num) (le_max_left 2 _)
  have big : radius w < R := lt_of_lt_of_le (by linarith) (le_max_right 2 _)
  have cy : y^2 < 1/16 := by
    obtain ⟨a,b⟩ := abs_lt.mp hy
    nlinarith [mul_pos (show 0 < 1/4+y by linarith) (show 0 < 1/4-y by linarith)]
  have low : depth d < level ((w,y),1) := by
    apply lt_of_lt_of_le _ (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
    apply flat_strict <;> dsimp [capArg] <;> nlinarith [hd.1,hd.2,mul_pos (sub_pos.mpr hd.2) (show 0 < 4+d by linarith [hd.1])]
  have high : level ((w,y),R) = 0 := by
    have r0 := radius_nonneg w
    have r2 : 2 ≤ R := le_max_left .. 
    unfold level
    convert add_zero (0:ℝ) using 2
    · apply expNegInvGlue.zero_of_nonpos
      change (w.1^2+w.2^2)/R^2 - 1 ≤ 0
      rw [← radius_sq]
      apply sub_nonpos.mpr
      apply (div_le_one₀ (by positivity)).mpr
      nlinarith
    · apply expNegInvGlue.zero_of_nonpos
      dsimp [capArg]
      nlinarith [sq_nonneg y, sq_nonneg (R-2)]
  have hc : ContinuousOn (fun k => level ((w,y),k)) (Icc 1 R) := by
    intro k hk
    apply ((level_smooth (p := ((w,y),k)) (by dsimp; linarith [hk.1])).comp k
      (f := fun k : ℝ => ((w,y),k)) (by fun_prop)).continuousAt.continuousWithinAt
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc' hR hc
    (show depth d ∈ Icc (level ((w,y),R)) (level ((w,y),1)) from ⟨high ▸ (depth_pos hd.1).le,low.le⟩)
  change level ((w,y),k) = depth d at eq
  have k1 : 1 < k := lt_of_le_of_ne hk.1 fun e => low.ne (by simpa [← e] using eq.symm)
  exact ⟨((w,y),k),⟨k1,(depth_pos hd.1).trans_eq eq.symm⟩,Prod.ext rfl eq⟩

end
end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants
