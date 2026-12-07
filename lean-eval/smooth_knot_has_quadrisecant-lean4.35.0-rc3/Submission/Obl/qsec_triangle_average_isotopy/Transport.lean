import Submission.Obl.qsec_triangle_average_isotopy.Frames
import Submission.Obl.qsec_triangle_average_isotopy.Smoothed

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant (period_pos)
open MeasureTheory

namespace Submission.Obl.qsec_triangle_average_isotopy

lemma triangle_affine_coordinates (p₀ p₁ p₂ : Space)
    (hn : ¬ Collinear ℝ ({p₀,p₁,p₂} : Set Space)) :
    ∃ (c : Space) (L : (ℝ × ℝ) →L[ℝ] Space), Function.Injective L ∧
      c + L (-1,0) = p₀ ∧ c + L (0,1) = p₁ ∧ c + L (1,0) = p₂ := by
  let c : Space := (1 / 2 : ℝ) • (p₀ + p₂)
  let u : Space := (1 / 2 : ℝ) • (p₂ - p₀)
  let v : Space := p₁ - c
  have hu : u ≠ 0 := by
    intro he
    have hp : p₂ = p₀ := by
      apply sub_eq_zero.mp
      exact (smul_eq_zero.mp he).resolve_left (by norm_num)
    apply hn
    convert collinear_pair ℝ p₀ p₁ using 1
    ext p
    simp [hp]
    tauto
  have hv : v ∉ Submodule.span ℝ {u} := by
    rintro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    apply hn
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨c,u,?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> subst p
    · refine ⟨-1,?_⟩
      change p₀ = (-1 : ℝ) • u + c
      dsimp [u,c]
      module
    · refine ⟨a,?_⟩
      change p₁ = a • u + c
      rw [ha]
      dsimp [v]
      abel
    · refine ⟨1,?_⟩
      change p₂ = (1 : ℝ) • u + c
      dsimp [u,c]
      module
  have hli : LinearIndependent ℝ ![u,v] :=
    LinearIndependent.pair_symm_iff.mpr ((pair_iff v u).mpr ⟨hu,hv⟩)
  refine ⟨c, columns u v, columns_injective hli, ?_, ?_, ?_⟩
  all_goals rw [columns_apply]; dsimp [c,u,v]; module

noncomputable def triangleBase (p₀ p₁ p₂ : Space) (δ q : ℝ) : Space :=
  if q ≤ δ then p₀ + (q / δ) • (p₁ - p₀)
  else if q ≤ 2 * δ then p₁ + ((q - δ) / δ) • (p₂ - p₁)
  else p₂ + ((q - 2 * δ) / (period - 2 * δ)) • (p₀ - p₂)

lemma affine_segment (L : (ℝ × ℝ) →L[ℝ] Space) (c : Space) (a b : ℝ × ℝ) (z : ℝ) :
    c + L (a + z • (b-a)) = (c + L a) + z • ((c + L b) - (c + L a)) := by
  rw [map_add, map_smul, map_sub]
  module

lemma triangleBase_affine {p₀ p₁ p₂ c : Space} {L : (ℝ × ℝ) →L[ℝ] Space}
    (h0 : c + L (-1,0) = p₀) (h1 : c + L (0,1) = p₁) (h2 : c + L (1,0) = p₂)
    {δ q : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (hq : q ∈ Set.Icc 0 period) :
    triangleBase p₀ p₁ p₂ δ q = c + L (polygon δ (q - δ)) := by
  have hδπ' : δ < Real.pi := by linarith
  by_cases hqδ : q ≤ δ
  · have hp : polygon δ (q - δ) = (-1,0) + (q / δ) • ((0,1) - (-1,0)) := by
      rw [polygon_central hδ hδπ' ⟨by linarith [hq.1],by linarith⟩,
        abs_of_nonpos (by linarith : q - δ ≤ 0)]
      apply Prod.ext <;> dsimp <;> field_simp <;> ring
    rw [triangleBase, ite_eq_left hqδ, hp, affine_segment, h0, h1]
  · by_cases hq2δ : q ≤ 2 * δ
    · have hp : polygon δ (q - δ) = (0,1) + ((q-δ) / δ) • ((1,0) - (0,1)) := by
        rw [polygon_central hδ hδπ' ⟨by linarith,by linarith⟩,
          abs_of_nonneg (by linarith : 0 ≤ q - δ)]
        apply Prod.ext <;> dsimp <;> ring
      rw [triangleBase, ite_eq_right hqδ, ite_eq_left hq2δ, hp, affine_segment, h1, h2]
    · have hp : polygon δ (q - δ) = (1,0) + ((q-2*δ) / (period-2*δ)) •
          ((-1,0) - (1,0)) := by
        rw [polygon_bottom hδ hδπ' ⟨by linarith,by linarith [hq.2]⟩]
        apply Prod.ext <;> dsimp
        · have hD : period - 2 * δ = 2 * (Real.pi - δ) := by unfold period; ring
          rw [hD]
          field_simp [(sub_pos.mpr hδπ').ne']
          ring
        · ring
      rw [triangleBase, ite_eq_right hqδ, ite_eq_right hq2δ, hp, affine_segment, h2, h0]

lemma triangle_periodize_affine {p₀ p₁ p₂ c : Space} {L : (ℝ × ℝ) →L[ℝ] Space}
    (h0 : c + L (-1,0) = p₀) (h1 : c + L (0,1) = p₁) (h2 : c + L (1,0) = p₂)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (t : ℝ) :
    periodize (triangleBase p₀ p₁ p₂ δ) t = c + L (polygon δ (t - δ)) := by
  have hwrap : wrap t ∈ Set.Icc 0 period := by
    have h := toIcoMod_mem_Ico period_pos 0 t
    exact ⟨h.1, by simpa [wrap] using h.2.le⟩
  rw [periodize, triangleBase_affine h0 h1 h2 hδ hδπ hwrap]
  congr 2
  have hp : Function.Periodic (fun t => polygon δ (t - δ)) period := by
    intro t
    change polygon δ (t + period - δ) = polygon δ (t - δ)
    rw [show t + period - δ = (t - δ) + period by ring, polygon_periodic]
  change polygon δ (t - toIcoDiv period_pos 0 t • period - δ) = _
  exact hp.sub_zsmul_eq (toIcoDiv period_pos 0 t)

lemma average_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : Continuous f) (ε t : ℝ) :
    average ε (fun u => L (f u)) t = L (average ε f t) := by
  rw [average, L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _), average, map_smul]

lemma average_affine_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (c : F) {f : ℝ → E} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) :
    average ε (fun u => c + L (f u)) t = c + L (average ε f t) := by
  have hLf : Continuous (fun u => L (f u)) := L.continuous.comp hf
  rw [average, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hLf.intervalIntegrable _ _), smul_add,
    intervalIntegral.integral_const, smul_smul,
    L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _), ← map_smul]
  change ((2 * ε)⁻¹ * ((t + ε) - (t - ε))) • c + L (average ε f t) = _
  rw [show (2 * ε)⁻¹ * ((t + ε) - (t - ε)) = 1 by field_simp; ring, one_smul]

lemma average_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (ε t a : ℝ) : average ε (fun u => f (u - a)) t = average ε f (t-a) := by
  dsimp [average]
  congr 1
  rw [intervalIntegral.integral_comp_sub_right]
  congr 1 <;> ring

lemma average_polygon_pair {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (ε t : ℝ) :
    average ε (polygon δ) t = (avgX δ ε t,avgY δ ε t) := by
  apply Prod.ext
  · exact (average_linear (ContinuousLinearMap.fst ℝ ℝ ℝ) (polygon_continuous hδ hδπ) ε t).symm
  · exact (average_linear (ContinuousLinearMap.snd ℝ ℝ ℝ) (polygon_continuous hδ hδπ) ε t).symm

lemma Isotopic.regular_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : Isotopic f g) : Regular f := by
  obtain ⟨H,hc,hd,hdc,hr,h0,h1⟩ := h
  have he : (fun t => H t 0) = f := funext h0
  rw [← he]
  exact hr 0 ⟨le_rfl,zero_le_one⟩

lemma affine_sincos_isotopic (L : (ℝ × ℝ) →L[ℝ] Space)
    (hL : Function.Injective L) (c : Space) :
    Isotopic (fun t => c + L (Real.sin t,Real.cos t)) standardCircle := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hS : Function.Injective S := by
    intro a b hab
    exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)
  exact affine_ellipse_isotopic (L.comp S) (hL.comp hS) c

lemma triangle_average_isotopic {p₀ p₁ p₂ : Space}
    (hn : ¬ Collinear ℝ ({p₀,p₁,p₂} : Set Space)) {δ ε : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (hε : 0 < ε) (hεδ : ε < δ / 2) :
    Isotopic (average ε (periodize (triangleBase p₀ p₁ p₂ δ))) standardCircle := by
  obtain ⟨c,L,hL,h0,h1,h2⟩ := triangle_affine_coordinates p₀ p₁ p₂ hn
  have hc := (smoothed_triangle_isotopic hδ hδπ hε hεδ).affine L hL c
  have hg := hc.trans (affine_sincos_isotopic L hL c)
  have hshift := (isotopic_shift hg.regular_left (-δ)).trans hg
  have he : average ε (periodize (triangleBase p₀ p₁ p₂ δ)) =
      fun t => c + L (avgX δ ε (t + -δ),avgY δ ε (t + -δ)) := by
    funext t
    rw [show periodize (triangleBase p₀ p₁ p₂ δ) =
      (fun t => c + L (polygon δ (t - δ))) from
        funext (triangle_periodize_affine h0 h1 h2 hδ hδπ)]
    have hpc : Continuous (fun t : ℝ => polygon δ (t - δ)) :=
      (polygon_continuous hδ (by linarith)).comp (by fun_prop)
    rw [average_affine_map L c hpc hε, average_shift,
      average_polygon_pair hδ (by linarith)]
    rfl
  rw [he]
  exact hshift

end Submission.Obl.qsec_triangle_average_isotopy
