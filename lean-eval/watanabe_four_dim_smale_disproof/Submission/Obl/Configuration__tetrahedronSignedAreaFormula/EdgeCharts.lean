import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.Charts
import Submission.Lib.TetrahedronDegree
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular
import Mathlib.Analysis.Quaternion

/-!
# Bounded coordinates for the six edge directions

Choose a signed component D of a pair difference which is positive and at
least a third of the length. The rescaled difference stays in a compact
annulus. Near a finite collision keep D as a coordinate. For long chords
keep its reciprocal to express the bounded endpoint displacement in the
exterior prescription.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Set NormedSpace
open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronDegree
open scoped ContDiff

noncomputable section

variable {n : ℕ} {s : Set (Eucl n)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem cover_bound {f : Eucl n → F} (h : FractionCover s f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ‖f x‖ ≤ M := by
  classical
  obtain ⟨A,iA,u,_,hu,hp⟩ := h
  have hf (a : A) : ∃ C : ℝ, ∀ x ∈ s ∩ u a, ‖f x‖ ≤ C := by
    obtain ⟨I,iI,c,K,h,hK,_,hm,hc,he⟩ := hp a
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn h K from fun y hy ↦ (hc y hy).continuousAt.continuousWithinAt)
    exact ⟨C,fun x hx ↦ (he hx) ▸ hC _ (hm hx)⟩
  choose C hC using hf
  refine ⟨∑ a, |C a|,Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _),?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := hu x hx
  exact (hC a x ⟨hx,ha⟩).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg (C _)) (Finset.mem_univ a)))

private theorem linear_bound [FiniteDimensional ℝ F] (L : Eucl n →L[ℝ] F) {M : ℝ}
    (h : ∀ x ∈ s, ‖L x‖ ≤ M) : FractionCover s (⇑L) :=
  FractionCover.linear L (isCompact_closedBall (0 : F) M)
    (fun x hx ↦ by simpa [Metric.mem_closedBall] using h x hx)

private theorem cover_positive_norm {f : Eucl n → E} {M : ℝ} (hM : 0 < M)
    (hl : ∀ x ∈ s, M ≤ ‖f x‖) (hf : FractionCover s f) {g : E → F}
    (hg : ∀ y ≠ 0, ContDiffAt ℝ 1 g y) : FractionCover s (g ∘ f) :=
  hf.comp (isClosed_le continuous_const continuous_norm) hl fun y hy ↦ hg y
    (norm_pos_iff.mp (lt_of_lt_of_le hM hy))

private theorem smooth_normalization {x : E} (h : x ≠ 0) : ContDiffAt ℝ 1 NormedSpace.normalize x :=
  (Configuration__existsClutchingPropagator.smooth_normalize h).of_le (by simp)

private theorem smooth_power (d : ℕ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (poweredDirection d) x := by
  let e := Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv
  change ContDiffAt ℝ 1 (fun z ↦ e ((e.symm (NormedSpace.normalize z)) ^ d)) x
  exact e.contDiff.contDiffAt.comp x ((e.symm.contDiff.contDiffAt.comp x
    (smooth_normalization hx)).pow d)

private theorem power_pos_smul (d : ℕ) {r : ℝ} (hr : 0 < r) (x : E) :
    poweredDirection d (r • x) = poweredDirection d x := by
  simp only [poweredDirection, normalize_smul_of_pos hr]

private theorem compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

private def displacement (p : SmoothLoop) (q : Base) (a : E) : E :=
  q.1 • (p.motion (q.2,a) - a)

private theorem cover_displacement {p : SmoothLoop} (q : Eucl n →L[ℝ] Base)
    (a : Eucl n →L[ℝ] E) (hq : MapsTo q s square) :
    FractionCover s (fun z ↦ displacement p (q z) (a z)) := by
  let u : Bool → Set (Eucl n) := fun i ↦ if i then {z | ‖a z‖ < 2} else {z | 1 < ‖a z‖}
  apply FractionCover.of_cover u
  · rintro (_|_)
    · exact isOpen_lt continuous_const a.continuous.norm
    · exact isOpen_lt a.continuous.norm continuous_const
  · intro x _
    by_cases hx : ‖a x‖ < 2
    · exact ⟨true,hx⟩
    · exact ⟨false,by change 1 < ‖a x‖; linarith⟩
  · rintro (_|_)
    · obtain ⟨r,hr,hp⟩ := p.collar
      apply (FractionCover.const (s := s ∩ u false) (0 : E)).congr
      intro x hx
      simp [displacement, (hp _ (hq hx.1) _ (hr.trans hx.2)).1]
    · have ha := linear_bound (s := s ∩ u true) a (M := 2) (fun _ hx ↦ le_of_lt hx.2)
      have hq' := FractionCover.linear (s := s ∩ u true) q compact_square (hq.mono inter_subset_left Subset.rfl)
      apply (hq'.prod ha).comp_smooth (g := fun v : Base × E ↦ displacement p v.1 v.2)
      exact (contDiff_fst.comp contDiff_fst).smul
        ((p.smooth_motion.of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).prodMk
          contDiff_snd) |>.sub contDiff_snd)

private def signedComponent (i : Bool × Fin 4) : E →L[ℝ] ℝ :=
  if i.1 then EuclideanSpace.proj i.2 else -(EuclideanSpace.proj i.2)

private theorem component_le (i : Bool × Fin 4) (v : E) : signedComponent i v ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le (p := 2) v i.2
  rw [Real.norm_eq_abs] at h
  rcases i with ⟨(_|_),j⟩
  · exact (neg_le_abs _).trans h
  · exact (le_abs_self _).trans h

private theorem exists_component {v : E} (hv : v ≠ 0) :
    ∃ i, ‖v‖ < 3 * signedComponent i v := by
  have h : ∃ i, ‖v‖ < 3 * |v i| := by
    by_contra! hh
    have hsq (i : Fin 4) : (v i) ^ 2 ≤ (‖v‖/3)^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      linarith [hh i]
    have he := EuclideanSpace.norm_sq_eq v
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at he
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3, sq_pos_of_pos (norm_pos_iff.mpr hv)]
  obtain ⟨i,hi⟩ := h
  by_cases h₀ : 0 ≤ v i
  · exact ⟨(true,i),by simpa [abs_of_nonneg h₀, signedComponent] using hi⟩
  · exact ⟨(false,i),by simpa [abs_of_neg (lt_of_not_ge h₀), signedComponent] using hi⟩

private def slope (d : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ) (z : Eucl n) := (D z)⁻¹ • d z

private theorem slope_bounds (d : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ) {z : Eucl n}
    (h : ‖d z‖ < 3 * D z) (h' : D z ≤ ‖d z‖) :
    0 < D z ∧ 1 ≤ ‖slope d D z‖ ∧ ‖slope d D z‖ ≤ 3 := by
  have hp : 0 < D z := by linarith [norm_nonneg (d z)]
  simp only [slope, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, ← div_eq_inv_mul]
  exact ⟨hp,(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr h.le⟩

private theorem cover_slope (d : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ)
    (hh : ∀ z ∈ s, 0 < D z ∧ ‖slope d D z‖ ≤ 3) : FractionCover s (slope d D) := by
  have h := FractionCover.affineRatio (s := s) d 0 D 0 (by simpa using fun z hz ↦ (hh z hz).1.ne')
    (isCompact_closedBall (0:E) 3) (by
      intro z hz
      simpa [slope, Metric.mem_closedBall] using (hh z hz).2)
  change FractionCover s (fun z ↦ (D z)⁻¹ • d z)
  simpa using h

private theorem smul_slope (d : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ) {x : Eucl n}
    (h : 0 < D x) : D x • slope d D x = d x := by
  simp [slope, smul_smul, h.ne']

private theorem cover_near {p : SmoothLoop} (g : DirectionMap p)
    (q : Eucl n →L[ℝ] Base) (a d : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ)
    (hq : MapsTo q s square) {R T : ℝ} (ha : ∀ x ∈ s, ‖a x‖ ≤ R) (hD : ∀ x ∈ s, ‖D x‖ ≤ T)
    (hs : FractionCover s (slope d D)) (hp : ∀ x ∈ s, 0 < D x)
    (hl : ∀ x ∈ s, 1 ≤ ‖slope d D x‖) :
    FractionCover s (fun z ↦ g.toFun (q z,a z,‖d z‖,NormedSpace.normalize (d z))) := by
  have hnorm := cover_positive_norm one_pos hl hs (g := fun y ↦ ‖y‖) (fun _ hy ↦ contDiffAt_norm ℝ hy)
  have hu := cover_positive_norm one_pos hl hs (g := NormedSpace.normalize) (fun _ ↦ smooth_normalization)
  have hr : FractionCover s (fun z ↦ ‖d z‖) := by
    apply ((linear_bound D hD).smul hnorm).congr
    intro z hz
    change ‖d z‖ = D z * ‖slope d D z‖
    rw [← smul_slope d D (hp z hz), norm_smul, Real.norm_eq_abs, abs_of_pos (hp z hz)]
  have hu' : FractionCover s (fun z ↦ NormedSpace.normalize (d z)) := by
    apply hu.congr
    intro z hz
    change NormedSpace.normalize (d z) = NormedSpace.normalize (slope d D z)
    rw [← smul_slope d D (hp z hz), normalize_smul_of_pos (hp z hz)]
  have hall := (FractionCover.linear q compact_square hq).prod ((linear_bound a ha).prod (hr.prod hu'))
  let K : Set PolarChart := square ×ˢ (univ ×ˢ (Ici 0 ×ˢ Metric.sphere (0:E) 1))
  apply hall.comp (g := g.toFun) (t := K)
  · exact (isClosed_Icc.prod isClosed_Icc).prod (isClosed_univ.prod (isClosed_Ici.prod Metric.isClosed_sphere))
  · intro z hz
    have hne : d z ≠ 0 := by
      rw [← smul_slope d D (hp z hz)]
      exact smul_ne_zero (hp z hz).ne' (norm_pos_iff.mp (one_pos.trans_le (hl z hz)))
    exact ⟨hq hz,trivial,norm_nonneg _,by simpa [Metric.mem_sphere] using norm_normalize_eq_one_iff.mpr hne⟩
  · intro y hy
    exact (g.smooth y hy.1 hy.2.2.1 (by simpa [Metric.mem_sphere] using hy.2.2.2)).of_le (by simp)

private theorem cover_long (k : ℕ) (d : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ)
    {δ : Eucl n → E} (hδ : FractionCover s δ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ s, ‖δ x‖ ≤ M) (hd : ∀ x ∈ s, 2*M + 1 < D x)
    (hu : FractionCover s (slope d D)) (hl : ∀ x ∈ s, 1 ≤ ‖slope d D x‖) :
    FractionCover s (fun z ↦ poweredDirection k (d z + δ z)) := by
  have hp (z) (hz : z ∈ s) : 1 < D z := by linarith [hd z hz]
  have hi : FractionCover s (fun z ↦ (D z)⁻¹) := by
    have h := FractionCover.affineRatio (s := s) (0 : Eucl n →L[ℝ] ℝ) 1 D 0
      (fun z hz ↦ by simpa using (one_pos.trans (hp z hz)).ne')
      (isCompact_Icc (α := ℝ) (a := 0) (b := 1)) (by
        intro z hz
        simp only [zero_apply, zero_add, add_zero, smul_eq_mul, mul_one, mem_Icc]
        exact ⟨inv_nonneg.mpr (one_pos.trans (hp z hz)).le, inv_le_one_of_one_le₀ (hp z hz).le⟩)
    simpa using h
  let w (z : Eucl n) := slope d D z + (D z)⁻¹ • δ z
  have hw : FractionCover s w := hu.add (hi.smul hδ)
  have hlow (z) (hz : z ∈ s) : 1/2 ≤ ‖w z‖ := by
    have hp' := one_pos.trans (hp z hz)
    have hv : ‖(D z)⁻¹ • δ z‖ ≤ 1/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp', ← div_eq_inv_mul, div_le_iff₀ hp']
      linarith [hd z hz, hb z hz]
    have ht := norm_sub_le (w z) ((D z)⁻¹ • δ z)
    simp only [w, add_sub_cancel_right] at ht
    linarith [hl z hz]
  apply (cover_positive_norm (by norm_num : (0:ℝ) < 1/2) hlow hw (g := poweredDirection k)
    (fun _ ↦ smooth_power k)).congr
  intro z hz
  have hp' := one_pos.trans (hp z hz)
  have he : D z • w z = d z + δ z := by
    simp [w, smul_add, smul_slope d D hp', smul_smul, hp'.ne']
  change poweredDirection k (d z + δ z) = poweredDirection k (w z)
  rw [← he, power_pos_smul k hp']

private theorem cover_sector {p : SmoothLoop} (g : DirectionMap p)
    (q : Eucl n →L[ℝ] Base) (a b : Eucl n →L[ℝ] E) (D : Eucl n →L[ℝ] ℝ)
    (hq : MapsTo q s square) (hne : ∀ z ∈ s, a z ≠ b z)
    (hbig : ∀ z ∈ s, ‖(b-a) z‖ < 3 * D z) (hle : ∀ z, D z ≤ ‖(b-a) z‖) :
    FractionCover s (fun z ↦ onPair g.toFun (q z,a z,b z)) := by
  let d := b - a
  let δ (z : Eucl n) := displacement p (q z) (b z) - displacement p (q z) (a z)
  have hδ : FractionCover s δ :=
    (cover_displacement (p := p) q b hq).sub (cover_displacement q a hq)
  obtain ⟨M,hM,hbound⟩ := cover_bound hδ
  obtain ⟨R,hR,hex⟩ := g.exterior
  let big (z : Eucl n) := max ‖a z‖ ‖b z‖
  let L := max R (1+3*(2*M+1)) + 1
  have hL : R < L := by dsimp [L]; linarith [le_max_left R (1+3*(2*M+1))]
  have hL' : 1+3*(2*M+1) < L := by dsimp [L]; linarith [le_max_right R (1+3*(2*M+1))]
  have hc : Continuous big := a.continuous.norm.max b.continuous.norm
  have hs (z) (hz : z ∈ s) := slope_bounds d D (hbig z hz) (hle z)
  have hu := cover_slope (s := s) d D (fun z hz ↦ ⟨(hs z hz).1,(hs z hz).2.2⟩)
  have hext (z) (hz : z ∈ s) (h : R < big z) :
      onPair g.toFun (q z,a z,b z) = poweredDirection g.degree (d z + δ z) := by
    refine (hex (q z,a z,b z) (hq hz) (hne z hz) h).trans (congrArg (poweredDirection g.degree) ?_)
    change b z + displacement p (q z) (b z) - (a z + displacement p (q z) (a z)) =
      (b z - a z) + (displacement p (q z) (b z) - displacement p (q z) (a z))
    abel
  let u : Fin 3 → Set (Eucl n) := ![{z | big z < L},
    {z | R < big z ∧ 1 < ‖a z‖ ∧ 1 < ‖b z‖}, {z | R < big z ∧ 2*M+1 < D z}]
  apply FractionCover.of_cover u
  · intro i
    fin_cases i
    · exact isOpen_lt hc continuous_const
    · change IsOpen ({z | R < big z} ∩ ({z | 1 < ‖a z‖} ∩ {z | 1 < ‖b z‖}))
      exact (isOpen_lt continuous_const hc).inter
        ((isOpen_lt continuous_const a.continuous.norm).inter (isOpen_lt continuous_const b.continuous.norm))
    · exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const D.continuous)
  · intro z hz
    by_cases h : big z < L
    · exact ⟨0,h⟩
    have hfar := hL.trans_le (le_of_not_gt h)
    by_cases h' : 1 < ‖a z‖ ∧ 1 < ‖b z‖
    · exact ⟨1,hfar,h'⟩
    refine ⟨2,hfar,?_⟩
    have hdist : big z ≤ 1 + ‖(b-a) z‖ := by
      have hba := norm_sub_norm_le (b z) (a z)
      have hab := norm_sub_norm_le (a z) (b z)
      rw [norm_sub_rev] at hab
      change max ‖a z‖ ‖b z‖ ≤ 1 + ‖b z - a z‖
      have hnon := norm_nonneg (b z - a z)
      push Not at h'
      by_cases ha : 1 < ‖a z‖
      · have hb := h' ha
        exact max_le (by linarith) (by linarith)
      · exact max_le (by linarith) (by linarith)
    have hh := hbig z hz
    linarith
  · intro i
    fin_cases i
    · have hmax (z) (hz : z ∈ s ∩ u 0) : max ‖a z‖ ‖b z‖ < L := hz.2
      have ha (z) (hz : z ∈ s ∩ u 0) : ‖a z‖ ≤ L := (le_max_left _ _).trans (hmax z hz).le
      have hb (z) (hz : z ∈ s ∩ u 0) : ‖b z‖ ≤ L := (le_max_right _ _).trans (hmax z hz).le
      have hD (z) (hz : z ∈ s ∩ u 0) : ‖D z‖ ≤ 2*L := by
        rw [Real.norm_eq_abs, abs_of_pos (hs z hz.1).1]
        have hd : D z ≤ ‖b z - a z‖ := hle z
        linarith [norm_sub_le (b z) (a z), ha z hz, hb z hz]
      exact cover_near g q a d D (hq.mono inter_subset_left Subset.rfl) ha hD
        (hu.mono inter_subset_left) (fun z hz ↦ (hs z hz.1).1) (fun z hz ↦ (hs z hz.1).2.1)
    · have hpow := cover_positive_norm one_pos (fun z hz ↦ (hs z hz).2.1) hu
        (g := poweredDirection g.degree) (fun _ ↦ smooth_power g.degree)
      apply (hpow.mono (show s ∩ u 1 ⊆ s from inter_subset_left)).congr
      intro z hz
      rcases (show R < big z ∧ 1 < ‖a z‖ ∧ 1 < ‖b z‖ from hz.2) with ⟨hfar,ha,hb⟩
      obtain ⟨r,hr,hp⟩ := p.collar
      have hδ₀ : δ z = 0 := by
        simp [δ,displacement,(hp _ (hq hz.1) _ (hr.trans ha)).1,(hp _ (hq hz.1) _ (hr.trans hb)).1]
      change onPair g.toFun (q z,a z,b z) = poweredDirection g.degree (slope d D z)
      rw [hext z hz.1 hfar,hδ₀,add_zero,← smul_slope d D (hs z hz.1).1,
        power_pos_smul _ (hs z hz.1).1]
    · apply (cover_long g.degree d D (hδ.mono (show s ∩ u 2 ⊆ s from inter_subset_left))
        hM (fun z hz ↦ hbound z hz.1) (fun _ hz ↦ hz.2.2) (hu.mono inter_subset_left)
        (fun z hz ↦ (hs z hz.1).2.1)).congr
      exact fun z hz ↦ hext z hz.1 hz.2.1

/-- The direction of an edge between any two linear coordinate projections
has a finite cover by bounded fractional coordinates. -/
theorem cover_pair {p : SmoothLoop} (g : DirectionMap p) (q : Eucl n →L[ℝ] Base)
    (a b : Eucl n →L[ℝ] E) (hq : MapsTo q s square) (hne : ∀ z ∈ s, a z ≠ b z) :
    FractionCover s (fun z ↦ onPair g.toFun (q z,a z,b z)) := by
  let d := b - a
  let D (i : Bool × Fin 4) := (signedComponent i).comp d
  let u (i : Bool × Fin 4) := {z | ‖d z‖ < 3 * D i z}
  apply FractionCover.of_cover u (fun i ↦ isOpen_lt d.continuous.norm (continuous_const.mul (D i).continuous))
  · intro z hz
    exact exists_component (sub_ne_zero.mpr (hne z hz).symm)
  · intro i
    exact cover_sector g q a b (D i) (hq.mono inter_subset_left Subset.rfl)
      (fun z hz ↦ hne z hz.1) (fun _ hz ↦ hz.2) (fun z ↦ component_le i (d z))

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula
