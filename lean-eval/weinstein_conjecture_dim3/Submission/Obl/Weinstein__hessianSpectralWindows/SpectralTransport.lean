-- Adapted from this LOT tree, o008/x0023 at cdadef8, SpectralTransport.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Stability of spectral gaps and band ranks under bounded changes of coefficients -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral

open Set Module
open scoped RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : V →ₗ[ℝ] V} (b : Resolution A)

theorem Resolution.gap_margin {e : ℝ} (he : Gap A e) :
    ∃ η > (0 : ℝ), ∀ i, η ≤ |b.value i-e| := by
  classical
  let s := (b.finite (|e|+1)).toFinset
  let d := insert 1 (s.image (fun i => |b.value i-e|))
  have one : 1 ∈ d := Finset.mem_insert_self ..
  let η := d.min' ⟨1,one⟩
  have hη : η ∈ d := d.min'_mem _
  have pos (i : b.Index) : 0 < |b.value i-e| := by
    apply abs_pos.mpr
    intro eqn
    have hz := he (b.vector i) (by rw [b.eigen,sub_eq_zero.mp eqn])
    have h := b.norm_vector i
    simp [hz] at h
  have ηpos : 0 < η := by
    rcases Finset.mem_insert.mp hη with h | h
    · rw [h]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact hi ▸ pos i
  refine ⟨η,ηpos,?_⟩
  intro i
  by_cases hi : |b.value i| ≤ |e|+1
  · exact d.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((b.finite _).mem_toFinset.mpr hi)))
  · exact (d.min'_le _ one).trans (by linarith only [abs_sub_abs_le_abs_sub (b.value i) e,lt_of_not_ge hi])

include b in
/-- Parseval converts a gap in the list of eigenvalues to a uniform lower bound
on the whole smooth domain. -/
theorem Resolution.gap_lower (hA : A.IsSymmetric) {e : ℝ} (he : Gap A e) :
    ∃ η > (0 : ℝ), ∀ v : V, η*‖v‖ ≤ ‖A v-e•v‖ := by
  obtain ⟨η,hη,h⟩ := b.gap_margin he
  refine ⟨η,hη,fun v => b.band_lower hA (J := ∅) ?_ hη.le (fun i _ => h i)⟩
  simp [band]

include b in
/-- An operator perturbation and a change of spectral parameter preserve a gap
when both are smaller than a fixed margin. -/
theorem Resolution.gap_stable (hA : A.IsSymmetric) {e : ℝ} (he : Gap A e) :
    ∃ δ > (0 : ℝ), ∀ (A' : V →ₗ[ℝ] V) (e' : ℝ),
      (∀ v, ‖A' v-A v‖ ≤ δ*‖v‖) → |e'-e| ≤ δ → Gap A' e' := by
  obtain ⟨η,hη,h⟩ := b.gap_lower hA he
  refine ⟨η/3,by positivity,?_⟩
  intro A' e' hd he' v hv
  by_contra hn
  have h₀ := norm_pos_iff.mpr hn
  have tri := norm_add_le (A v-A' v) ((e'-e)•v)
  rw [sub_smul, hv, sub_add_sub_cancel] at tri
  have sc : ‖e' • v-e • v‖ ≤ η/3*‖v‖ := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he' (norm_nonneg v)
  rw [← hv, norm_sub_rev (A v) (A' v)] at tri
  rw [← hv] at sc
  nlinarith only [h v, tri,hd v,sc,mul_pos hη h₀]

private theorem interval_radius {x a z : ℝ} (hx : x ∈ Ico a z) :
    |x-(a+z)/2| ≤ (z-a)/2 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

private theorem outside_radius {x a z : ℝ} (hx : x ∉ Ico a z) :
    (z-a)/2 ≤ |x-(a+z)/2| := by
  by_cases low : x < a
  · linarith only [low,neg_le_abs (x-(a+z)/2)]
  · have high : z ≤ x := le_of_not_gt (fun h => hx ⟨le_of_not_gt low,h⟩)
    linarith only [high,le_abs_self (x-(a+z)/2)]

/-- If the spectral endpoints are gaps, the original band lies uniformly inside
the interval, and its complement lies uniformly outside it. -/
theorem Resolution.band_margin {a z : ℝ} (haz : a < z) (ha : Gap A a) (hz : Gap A z) :
    ∃ η > (0 : ℝ), η ≤ (z-a)/2 ∧
      (∀ i, b.value i ∈ Ico a z → |b.value i-(a+z)/2| ≤ (z-a)/2-η) ∧
      ∀ i, b.value i ∉ Ico a z → (z-a)/2+η ≤ |b.value i-(a+z)/2| := by
  obtain ⟨α,hα,al⟩ := b.gap_margin ha
  obtain ⟨β,hβ,bl⟩ := b.gap_margin hz
  let η := min ((z-a)/2) (min α β)
  have hη : 0 < η := lt_min (by linarith) (lt_min hα hβ)
  have l : η ≤ α := (min_le_right ..).trans (min_le_left ..)
  have r : η ≤ β := (min_le_right ..).trans (min_le_right ..)
  refine ⟨η,hη,min_le_left ..,?_,?_⟩
  · intro i hi
    have a' := l.trans (al i)
    have b' := r.trans (bl i)
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)] at a'
    rw [abs_of_nonpos (sub_nonpos.mpr hi.2.le)] at b'
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i hi
    by_cases low : b.value i < a
    · have bd := l.trans (al i)
      rw [abs_of_nonpos (sub_nonpos.mpr low.le)] at bd
      linarith only [bd,neg_le_abs (b.value i-(a+z)/2)]
    · have high : z ≤ b.value i := le_of_not_gt (fun h => hi ⟨le_of_not_gt low,h⟩)
      have bd := r.trans (bl i)
      rw [abs_of_nonneg (sub_nonneg.mpr high)] at bd
      linarith only [bd,le_abs_self (b.value i-(a+z)/2)]

private theorem compare_rank {A B : V →ₗ[ℝ] V} {P Q : Submodule ℝ V} [FiniteDimensional ℝ Q]
    {c upper lower δ : ℝ} (hsep : upper + δ < lower)
    (hA : ∀ v ∈ P, ‖A v-c•v‖ ≤ upper*‖v‖) (hB : ∀ v ∈ Qᗮ, lower*‖v‖ ≤ ‖B v-c•v‖)
    (diff : ∀ v, ‖B v-A v‖ ≤ δ*‖v‖) : finrank ℝ P ≤ finrank ℝ Q := by
  let f := Q.orthogonalProjectionOnto.toLinearMap.comp P.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  have orth : (v : V) ∈ Qᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
  apply Subtype.ext
  change (v : V) = 0
  by_contra hn
  have tri := norm_add_le (B v-A v) (A v-c•(v : V))
  rw [sub_add_sub_cancel] at tri
  linarith only [hA v v.property,hB v orth,diff v,tri,
    mul_lt_mul_of_pos_right hsep (norm_pos_iff.mpr hn)]

include b in
/-- The spectral band rank is locally constant under bounded perturbations at
every pair of gap endpoints. The perturbed operator can have a different eigenbasis. -/
theorem Resolution.rank_stable (hA : A.IsSymmetric) {a z : ℝ}
    (haz : a < z) (ha : Gap A a) (hz : Gap A z) :
    ∃ δ > (0 : ℝ), ∀ (A' : V →ₗ[ℝ] V), A'.IsSymmetric → Resolution A' →
      (∀ v, ‖A' v-A v‖ ≤ δ*‖v‖) → finrank ℝ (band A (Ico a z)) = finrank ℝ (band A' (Ico a z)) := by
  obtain ⟨η,hη,hsmall,inside,outside⟩ := b.band_margin haz ha hz
  refine ⟨η/2,by positivity,?_⟩
  intro A' hA' b' hd
  have bdd : ∀ e ∈ Ico a z, |e| ≤ |a|+|z| := by
    intro e he
    exact abs_le.mpr ⟨by linarith only [he.1,neg_abs_le a,abs_nonneg z],
      by linarith only [he.2,le_abs_self z,abs_nonneg a]⟩
  let := b.finite_band hA bdd
  let := b'.finite_band hA' bdd
  have hwidth : 0 ≤ (z-a)/2 := by linarith
  apply le_antisymm
  · apply compare_rank (c := (a+z)/2) (upper := (z-a)/2-η) (lower := (z-a)/2) (by linarith)
      (fun _ hv => b.band_upper hA hv (sub_nonneg.mpr hsmall) inside)
      (fun _ hv => b'.band_lower hA' hv hwidth (fun _ hi => outside_radius hi)) hd
  · apply compare_rank (c := (a+z)/2) (upper := (z-a)/2) (lower := (z-a)/2+η)
      (δ := η/2) (by linarith) (fun _ hv => b'.band_upper hA' hv hwidth (fun _ hi => interval_radius hi))
      (fun _ hv => b.band_lower hA hv (by linarith) outside)
      (fun v => (norm_sub_rev _ _).le.trans (hd v))

end Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
