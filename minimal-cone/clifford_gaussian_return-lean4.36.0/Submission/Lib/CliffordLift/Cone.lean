import Submission.Lib.CliffordLift.Disk

/-! # The full cone over a signed profile, with its radius preserving parametrization -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordLift
open Submission.Lib.CliffordProfile

variable {H : Profile} {J : Param} {k : ℕ}

abbrev Source (k : ℕ) := E (Fin (k+4))

def splitIndex (k : ℕ) : Fin 4 ⊕ Fin k ≃ Fin (k+4) :=
  Fintype.equivOfCardEq (by simp [add_comm])

def base (k : ℕ) : Source k →L[ℝ] Y :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (splitIndex k (.inl i))

def extra (k : ℕ) : Source k →L[ℝ] E (Fin k) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (splitIndex k (.inr i))

theorem source_ext {d d' : Source k}
    (hb : base k d = base k d') (he : extra k d = extra k d') : d = d' := by
  funext i
  obtain ⟨i,rfl⟩ := (splitIndex k).surjective i
  cases i with
  | inl j => exact congrFun hb j
  | inr j => exact congrFun he j

theorem source_exists (v : Y) (z : E (Fin k)) :
    ∃ d : Source k, base k d = v ∧ extra k d = z := by
  refine ⟨fun i => Sum.elim v z ((splitIndex k).symm i), ?_, ?_⟩
  · funext i
    change Sum.elim v z ((splitIndex k).symm (splitIndex k (.inl i))) = v i
    rw [Equiv.symm_apply_apply]
    rfl
  · funext i
    change Sum.elim v z ((splitIndex k).symm (splitIndex k (.inr i))) = z i
    rw [Equiv.symm_apply_apply]
    rfl

theorem source_dot (d : Source k) :
    dot d d = dot (base k d) (base k d) + dot (extra k d) (extra k d) := by
  rw [dot_def, ← (splitIndex k).sum_comp (fun i => d i * d i)]
  exact Fintype.sum_sum_type _

theorem target_ext {u u' : W k} (hx : partX u = partX u') (hz : partZ u = partZ u') :
    u = u' := by
  funext i
  cases i with
  | inl j => exact congrFun hx j
  | inr j => exact congrFun hz j

def height (z : E (Fin k)) : ℝ := scale k * dot z z

theorem height_nonneg (hk : 2 ≤ k) (z : E (Fin k)) : 0 ≤ height z :=
  mul_nonneg (scale_pos hk).le (dot_nonneg z)

theorem height_zero (hk : 2 ≤ k) {z : E (Fin k)} (h : height z = 0) : z = 0 :=
  (dot_eq_zero z).mp ((mul_eq_zero.mp h).resolve_left (scale_pos hk).ne')

theorem height_smooth (k : ℕ) : ContDiff ℝ ∞ (height (k := k)) := by
  delta height dot
  fun_prop

def sourceOrbit (d : Source k) := (base k d, height (extra k d))

theorem sourceOrbit_ne (hk : 2 ≤ k) {d : Source k} (hd : d ≠ 0) : sourceOrbit d ≠ 0 := by
  intro he
  apply hd
  apply source_ext
  · rw [map_zero]
    exact congrArg Prod.fst he
  · rw [map_zero]
    exact height_zero hk (congrArg Prod.snd he)

theorem orbit_ne (hk : 2 ≤ k) {u : W k} (hu : u ≠ 0) : orbit (scale k) u ≠ 0 :=
  fun he => hu (target_ext (congrArg Prod.fst he) (height_zero hk (congrArg Prod.snd he)))

def immersion (k : ℕ) (J : Param) (d : Source k) : W k :=
  Sum.elim (J (sourceOrbit d)) (extra k d)

theorem immersion_x (d : Source k) : partX (immersion k J d) = J (base k d,height (extra k d)) :=
  rfl

theorem immersion_z (d : Source k) : partZ (immersion k J d) = extra k d := rfl

theorem immersion_smooth (hk : 2 ≤ k) (j : Parametrizes H J) {d : Source k} (hd : d ≠ 0) :
    ContDiffAt ℝ ∞ (immersion k J) d := by
  have hc : ContDiff ℝ ∞ (sourceOrbit (k := k)) :=
    (base k).contDiff.prodMk ((height_smooth k).comp (extra k).contDiff)
  have hJ := (away j.smooth (sourceOrbit_ne hk hd)).comp d hc.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | inl i => exact contDiffAt_pi.mp hJ i
  | inr i => exact contDiffAt_pi.mp (extra k).contDiff.contDiffAt i

theorem immersion_inj (hk : 2 ≤ k) (j : Parametrizes H J) :
    Function.Injective (immersion k J) := by
  intro d d' he
  have hz : extra k d = extra k d' := congrArg partZ he
  have hx := congrArg partX he
  rw [immersion_x, immersion_x, hz] at hx
  exact source_ext (j.inj _ (height_nonneg hk _) hx) hz

theorem immersion_radius (hk : 2 ≤ k) (j : Parametrizes H J) (d : Source k) :
    dot (immersion k J d) (immersion k J d) = dot d d := by
  rw [dot_sum, immersion_x, immersion_z, j.radius _ _ (height_nonneg hk _), source_dot d]


/-- The derivative is block triangular. Its second block is the identity and the first
diagonal block comes from the slice with fixed s. Thus the argument also works at s = 0. -/
theorem immersion_rank (hk : 2 ≤ k) (j : Parametrizes H J) {d : Source k} (hd : d ≠ 0) :
    Function.Injective (fderiv ℝ (immersion k J) d) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hf := (immersion_smooth hk j hd).differentiableAt (by simp)
  have hz : extra k w = 0 := by
    have he : (pz k) ∘ immersion k J = extra k := rfl
    have h := congrArg (fun F => fderiv ℝ F d w) he
    rw [fderiv_comp d (pz k).differentiableAt hf, (extra k).fderiv,
      ContinuousLinearMap.comp_apply, hw, map_zero] at h
    exact h.symm
  have hj := (away j.smooth (sourceOrbit_ne hk hd)).differentiableAt (by simp)
  have hs := (height_smooth k).differentiable (by simp) (extra k d)
  have hb := (base k).hasFDerivAt (x := d) |>.prodMk
    (hs.hasFDerivAt.comp d (extra k).hasFDerivAt)
  have hx : fderiv ℝ J (sourceOrbit d) (base k w,0) = 0 := by
    have he : (px k) ∘ immersion k J =
        J ∘ sourceOrbit := rfl
    have h := congrArg (fun F => fderiv ℝ F d w) he
    rw [fderiv_comp d (px k).differentiableAt hf, ContinuousLinearMap.comp_apply, hw,
      map_zero, (hj.hasFDerivAt.comp d hb).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, hz, map_zero] at h
    exact h.symm
  apply source_ext
  · rw [map_zero]
    apply j.rank (base k d) _ (height_nonneg hk (extra k d)) (sourceOrbit_ne hk hd)
    rw [map_zero]
    have hv := (hasFDerivAt_id (𝕜 := ℝ) (base k d)).prodMk
      (hasFDerivAt_const (height (extra k d)) (base k d))
    change fderiv ℝ (J ∘ fun y => (id y,height (extra k d))) (base k d) (base k w) = 0
    rw [(hj.hasFDerivAt.comp (f := fun y => (id y,height (extra k d))) (base k d) hv).fderiv]
    exact hx
  · rw [map_zero]
    exact hz

theorem immersion_image (hk : 2 ≤ k) (j : Parametrizes H J) :
    range (immersion k J) = {u | coneFn k H u = 0} := by
  ext u
  change (∃ d, immersion k J d = u) ↔ partX u ∈ {x | H (x,height (partZ u)) = 0}
  rw [← j.image _ (height_nonneg hk _)]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨base k d,rfl⟩
  · rintro ⟨v,hv⟩
    obtain ⟨d,hb,hz⟩ := source_exists v (partZ u)
    refine ⟨d,target_ext ?_ hz⟩
    rw [immersion_x, hb, hz]
    exact hv

theorem orbit_chart (hk : 2 ≤ k) (x : X) :
    orbit (scale k) (chart k x) = (x,1) := by
  let i : Fin k := ⟨0, by omega⟩
  have hq : (0 : ℝ) < k - 1 := sub_pos.mpr (by exact_mod_cast show 1 < k by omega)
  have hz : dot (partZ (chart k x)) (partZ (chart k x)) = k - 1 := by
    rw [dot_def, Finset.sum_eq_single i]
    · exact Real.mul_self_sqrt hq.le
    · intro j _ hj
      have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      change (if j.val = 0 then Real.sqrt ((k : ℝ) - 1) else 0) * _ = 0
      rw [ite_eq_right h, zero_mul]
    · simp
  refine Prod.ext rfl ?_
  change scale k * dot (partZ (chart k x)) (partZ (chart k x)) = 1
  rw [hz, scale_mul hk]

theorem cone_chart (hk : 2 ≤ k) (H : Profile) (x : X) :
    coneFn k H (chart k x) = slice H x := congrArg H (orbit_chart hk x)


theorem cone_homogeneous (hk : 2 ≤ k) (h : Admissible H)
    (u : W k) (a : ℝ) (ha : 0 < a) : coneFn k H (a • u) = a * coneFn k H u := by
  have he : orbit (scale k) (a • u) = (a • partX u, a^2 * height (partZ u)) := by
    refine Prod.ext rfl ?_
    change scale k * dot (a • partZ u) (a • partZ u) =
      a^2 * (scale k * dot (partZ u) (partZ u))
    rw [dot_left, dot_right]
    ring
  exact (congrArg H he).trans (h.homog _ _ (height_nonneg hk _) a ha)

theorem cone_regular (hk : 2 ≤ k) (h : Admissible H) (sol : Solves (scale k) H)
    (u : W k) (hu : u ≠ 0) (hz : coneFn k H u = 0) :
    0 < dot (grad (coneFn k H) u) (grad (coneFn k H) u) ∧ curvature (coneFn k H) u = 0 := by
  have hn := orbit_ne hk hu
  have hd := away h.smooth hn
  have hs : 0 ≤ (orbit (scale k) u).2 := height_nonneg hk _
  have hpos := h.regular _ hs hn hz
  refine ⟨?_, (cone_curvature hk hd).trans (sol _ hs hn hz)⟩
  change 0 < dot (grad (H ∘ orbit (scale k)) u) (grad (H ∘ orbit (scale k)) u)
  rw [normalSq_eq (hd.differentiableAt (by simp))]
  exact add_pos_of_pos_of_nonneg hpos
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (scale_pos hk).le) hs) (sq_nonneg _))

/-- An admissible solution for parameter 1/(k−1) gives all of the cone conditions. -/
theorem cone_of_profile (hk : 2 ≤ k) (h : Admissible H) (j : Parametrizes H J)
    (sol : Solves (scale k) H) : cone k (coneFn k H) := by
  refine ⟨?_, cone_homogeneous hk h, ?_, ?_, cone_regular hk h sol, ?_,
    immersion k J, fun d hd => (immersion_smooth hk j hd).contDiffWithinAt,
    immersion_inj hk j, immersion_radius hk j, fun _ hd => immersion_rank hk j hd,
    immersion_image hk j⟩
  · intro u hu
    exact ((away h.smooth (orbit_ne hk hu)).comp u
      (orbit_smooth k (scale k)).contDiffAt).contDiffWithinAt
  · intro u v hb hz
    change H (partX u,scale k * dot (partZ u) (partZ u)) =
      H (partX v,scale k * dot (partZ v) (partZ v))
    rw [hz]
    exact h.blocks _ _ _ (height_nonneg hk (partZ v)) hb
  · intro u
    exact h.odd _ _ (height_nonneg hk (partZ u))
  · obtain ⟨x,hx,hne⟩ := h.nonflat
    exact ⟨chart k x, fun e => hne (congrFun e (.inl 4)), (cone_chart hk H x).trans hx, hne⟩

end Submission.Lib.CliffordLift

