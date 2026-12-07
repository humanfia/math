import Submission.Obl.Piccirillo__planarRamificationCount.Index

namespace Submission.Obl.Piccirillo__planarRamificationCount

open Complex Metric Set Filter Function
open scoped Topology ComplexConjugate

noncomputable section

abbrev RealEnd := ℂ →L[ℝ] ℂ

/-- Real determinant in the ordered basis 1, i. -/
def jac (A : RealEnd) : ℝ := (A 1).re * (A I).im - (A I).re * (A 1).im

def adj (A : RealEnd) : RealEnd := ((A 1).re + (A I).im) • ContinuousLinearMap.id ℝ ℂ - A

def times (b : ℂ) : RealEnd := b • ContinuousLinearMap.id ℝ ℂ

theorem times_apply (b z : ℂ) : times b z = b*z := rfl

theorem expand_end (A : RealEnd) (z : ℂ) : A z = z.re • A 1 + z.im • A I := by
  rw [← A.map_smul, ← A.map_smul, ← A.map_add]
  congr 1
  apply Complex.ext <;> simp

private theorem ext_end {A B : RealEnd} (h₁ : A 1 = B 1) (h₂ : A I = B I) : A = B := by
  ext z : 1
  rw [expand_end A, expand_end B, h₁, h₂]

theorem jac_comp (A B : RealEnd) : jac (A.comp B) = jac A * jac B := by
  simp only [jac, ContinuousLinearMap.comp_apply]
  rw [expand_end A (B 1), expand_end A (B I)]
  simp; ring

theorem jac_id : jac (ContinuousLinearMap.id ℝ ℂ) = 1 := by simp [jac]

theorem jac_ne_of_bijective {A : RealEnd} (h : Bijective A) : jac A ≠ 0 := by
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  have eq : A.comp e.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ ℂ := by
    ext z : 1
    exact e.apply_symm_apply z
  have h₁ := congrArg jac eq
  rw [jac_comp, jac_id] at h₁
  exact fun h₀ => by simp [h₀] at h₁

theorem adj_apply (A : RealEnd) (z : ℂ) : adj A z = ((A 1).re + (A I).im) • z - A z := rfl

theorem jac_adj (A : RealEnd) : jac (adj A) = jac A := by
  simp [jac, adj_apply]; ring

theorem apply_adj (A : RealEnd) (z : ℂ) : A (adj A z) = jac A • z := by
  rw [adj_apply, A.map_sub, A.map_smul, expand_end A (A z), expand_end A z]
  apply Complex.ext <;> simp [jac] <;> ring

theorem adj_comp (A B : RealEnd) : adj (A.comp B) = (adj B).comp (adj A) := by
  apply ext_end <;>
    simp only [adj_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul] <;>
    rw [expand_end A (B 1), expand_end A (B I)] <;>
    first | rw [expand_end B (A 1)] | rw [expand_end B (A I)]
  all_goals apply Complex.ext <;> simp <;> ring

theorem adj_left (A : RealEnd) (z : ℂ) : adj A (A z) = jac A • z := by
  rw [adj_apply, expand_end A (A z), expand_end A z]
  apply Complex.ext <;> simp [jac] <;> ring

theorem jac_times (b : ℂ) : jac (times b) = normSq b := by
  simp [jac, times_apply, normSq_apply]

theorem adj_times (b : ℂ) (z : ℂ) : adj (times b) z = conj b * z := by
  apply Complex.ext <;> simp [adj_apply, times_apply, mul_re, mul_im] <;> ring

theorem jac_conj : jac conjCLE.toContinuousLinearMap = -1 := by simp [jac]

theorem continuous_jac : Continuous jac := by unfold jac; fun_prop
theorem continuous_adj : Continuous adj := by unfold adj; fun_prop
theorem continuous_times : Continuous times := by unfold times; fun_prop

/-- Carathéodory factorization at a differentiability point. The error can be
represented by complex multiplication, which tends to the zero operator. -/
theorem linear_factor {f : ℂ → ℂ} {a : ℂ} {A : RealEnd} (h : HasFDerivAt f A a) :
    ∃ S : ℂ → RealEnd, ContinuousAt S a ∧ S a = A ∧ ∀ z, f z - f a = S z (z-a) := by
  let e := fun z => (f z - f a - A (z-a))/(z-a)
  have ea : e a = 0 := by simp [e]
  have ec : Tendsto e (𝓝 a) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [e, norm_div, div_eq_inv_mul, norm_mul, norm_inv] using hasFDerivAt_iff_tendsto.mp h
  have ec' : ContinuousAt e a := by rwa [ContinuousAt, ea]
  refine ⟨fun z => A + times (e z), continuousAt_const.add (continuous_times.continuousAt.comp ec'),
    by ext z : 1; simp [ea, times_apply], fun z => ?_⟩
  change f z - f a = A (z-a) + e z * (z-a)
  rcases eq_or_ne z a with rfl | hz
  · simp
  · dsimp only [e]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]
    abel

private def linPart (A : RealEnd) : ℂ := (A 1 - I * A I) / 2
private def antiPart (A : RealEnd) : ℂ := (A 1 + I * A I) / 2

private theorem decompose (A : RealEnd) (z : ℂ) :
    A z = linPart A * z + antiPart A * conj z := by
  rw [expand_end A z]
  apply Complex.ext <;> simp [linPart, antiPart, mul_re, mul_im, div_ofNat_re, div_ofNat_im] <;> ring

private theorem jac_parts (A : RealEnd) : jac A = ‖linPart A‖^2 - ‖antiPart A‖^2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [normSq_apply, jac, linPart, antiPart]; ring

/-- A positive linearization contributes +1 on all sufficiently small circles. -/
theorem positive_small_index {F : ℂ → ℂ} (hF : Continuous F) {a : ℂ} {S : ℂ → RealEnd}
    (hs : ContinuousAt S a) (he : ∀ᶠ z in 𝓝 a, F z = S z (z-a)) (hj : 0 < jac (S a)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, SameIndex (sphere a r) F (fun z => z-a) := by
  let b := linPart (S a)
  have hab : ‖antiPart (S a)‖ < ‖b‖ := by
    rw [jac_parts] at hj
    dsimp [b]; nlinarith [norm_nonneg (linPart (S a)), norm_nonneg (antiPart (S a))]
  have hb : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hab)
  have hlin : ContinuousAt (fun z => linPart (S z)) a :=
    (show Continuous linPart by unfold linPart; fun_prop).continuousAt.comp hs
  have hanti : ContinuousAt (fun z => antiPart (S z)) a :=
    (show Continuous antiPart by unfold antiPart; fun_prop).continuousAt.comp hs
  have lt : ∀ᶠ z in 𝓝 a, ‖linPart (S z) - b‖ + ‖antiPart (S z)‖ < ‖b‖ :=
    ((hlin.sub continuousAt_const).norm.add hanti.norm).eventually_lt continuousAt_const (by simpa [b])
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhds_iff.mp (he.and lt)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr hrδ
  change 0 < r at hr
  have hn (z : ℂ) (hz : z ∈ sphere a r) : z-a ≠ 0 := by
    apply sub_ne_zero.mpr; rintro rfl
    simp [hr.ne] at hz
  apply SameIndex.of_ball isClosed_sphere hF.continuousOn (continuousOn_id.sub continuousOn_const) hn hb
  intro z hz
  obtain ⟨eq, bound⟩ := hgood (show z ∈ ball a δ from (mem_sphere.mp hz).trans_lt hrδ)
  have hrew : F z/(z-a)-b = (linPart (S z) - b) + antiPart (S z) * (conj (z-a)/(z-a)) := by
    rw [eq, decompose]
    field_simp [hn z hz]
    ring
  change ‖F z/(z-a)-b‖ < ‖b‖
  rw [hrew]
  apply (norm_add_le ..).trans_lt
  simpa only [norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hn z hz)), mul_one] using bound

/-- A negative linearization contributes -1 on all sufficiently small circles. -/
theorem negative_small_index {F : ℂ → ℂ} (hF : Continuous F) {a : ℂ} {S : ℂ → RealEnd}
    (hs : ContinuousAt S a) (he : ∀ᶠ z in 𝓝 a, F z = S z (z-a)) (hj : jac (S a) < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, SameIndex (sphere a r) F (fun z => (z-a)⁻¹) := by
  let T := fun z => conjCLE.toContinuousLinearMap.comp (S z)
  have ht : ContinuousAt T a := continuousAt_const.clm_comp hs
  have je : 0 < jac (T a) := by simp [T, jac_comp, jac_conj, hj]
  have e : ∀ᶠ z in 𝓝 a, conj (F z) = T z (z-a) := he.mono fun z h => congrArg conj h
  filter_upwards [positive_small_index (continuous_conj.comp hF) ht e je, self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  obtain ⟨u,hu,matchU⟩ := h
  let v : C(ℂ, ℂ) := ⟨fun z => conj (u z) * (r : ℂ)^2, (continuous_conj.comp u.continuous).mul continuous_const⟩
  refine ⟨v,fun z => mul_ne_zero (by simpa using hu z) (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')),
    fun z hz => ?_⟩
  have e := congrArg conj (matchU z hz)
  have hnorm : ‖z-a‖ = r := by simpa only [mem_sphere, Complex.dist_eq] using hz
  have hn : z-a ≠ 0 := norm_pos_iff.mp (hnorm.trans_gt hr)
  change conj (conj (F z)) = conj (u z * (z-a)) at e
  simp only [map_mul, Complex.conj_conj] at e
  change F z = (conj (u z) * (r : ℂ)^2) * (z-a)⁻¹
  rw [e]
  have en : (z-a)*conj (z-a) = (r : ℂ)^2 := by
    rw [mul_conj, ← Complex.sq_norm, hnorm, ofReal_pow]
  rw [← en]
  field_simp

end
end Submission.Obl.Piccirillo__planarRamificationCount
