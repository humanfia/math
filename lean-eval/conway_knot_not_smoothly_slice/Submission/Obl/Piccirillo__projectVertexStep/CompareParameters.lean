import Submission.Obl.Piccirillo__projectVertexStep.PolygonParameter

open Function Filter Set Metric
open LeanEval.KnotTheory
open Submission.Lib.KnotMotion
open scoped Topology unitInterval

namespace Submission.Obl.Piccirillo__projectVertexStep

private noncomputable abbrev circlePeriod := 2 * Real.pi

private def HasLower (f : ℝ → R3) : Prop :=
  ∀ s, ∃ (L : R3 →L[ℝ] ℝ) (r m : ℝ), 0 < r ∧ 0 < m ∧ ∀ u ∈ ball s r, ∀ v ∈ ball s r,
    u ≤ v → m*(v-u) ≤ L (f v-f u)

private theorem lower_of_regular {f : ℝ → R3} (h : RegularParameter f) : HasLower f := by
  intro s
  obtain ⟨L,r,m,_,hr,hm,_,hb⟩ := h.bounds s
  exact ⟨L,r,m,hr,hm,fun u hu v hv huv => (hb u hu v hv huv).1⟩

private theorem lower_reverse {f : ℝ → R3} (h : HasLower f) : HasLower (fun s => f (-s)) := by
  intro s
  obtain ⟨L,r,m,hr,hm,hb⟩ := h (-s)
  refine ⟨-L,r,m,hr,hm,?_⟩
  intro u hu v hv huv
  have hmem {a : ℝ} (ha : a ∈ ball s r) : -a ∈ ball (-s) r := by simpa only [mem_ball,dist_neg_neg] using ha
  have hs := hb _ (hmem hv) _ (hmem hu) (neg_le_neg huv)
  simp only [map_sub,neg_apply] at hs ⊢
  linarith

private theorem lower_lift {f : ℝ → R3} (hf : RegularParameter f) {g : ℝ → ℝ} (hg : Continuous g)
    (hm : StrictMono g) (hfg : HasLower (f ∘ g)) (s : ℝ) :
    ∃ (r b : ℝ), 0 < r ∧ 0 < b ∧ ∀ u ∈ ball s r, ∀ v ∈ ball s r,
      u ≤ v → b*(v-u) ≤ g v - g u := by
  obtain ⟨L,r₁,m,hr₁,hpos,hlo⟩ := hfg s
  obtain ⟨_,r₂,_,C,hr₂,_,hC,hup⟩ := hf.bounds (g s)
  have hball := hg.continuousAt (ball_mem_nhds (g s) hr₂)
  obtain ⟨r₃,hr₃,hgball⟩ := Metric.mem_nhds_iff.mp hball
  let D := ‖L‖*C+1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg L) hC) zero_lt_one
  refine ⟨min r₁ r₃,m/D,lt_min hr₁ hr₃,div_pos hpos hD,?_⟩
  intro u hu v hv huv
  have hguv := hm.monotone huv
  let diff := f (g v) - f (g u)
  have hl : m*(v-u) ≤ L diff := hlo _ (ball_subset_ball (min_le_left ..) hu) _
    (ball_subset_ball (min_le_left ..) hv) huv
  have hn : ‖diff‖ ≤ C*(g v-g u) := (hup _ (hgball (ball_subset_ball (min_le_right ..) hu)) _
    (hgball (ball_subset_ball (min_le_right ..) hv)) hguv).2
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  calc
    _ ≤ L diff := hl
    _ ≤ ‖L diff‖ := le_abs_self _
    _ ≤ ‖L‖*‖diff‖ := L.le_opNorm _
    _ ≤ ‖L‖*(C*(g v-g u)) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ (g v-g u)*D := by dsimp [D]; nlinarith only [sub_nonneg.mpr hguv]

private theorem projectedMotion_of_lift {P Q : PLKnot} (hP : RegularParameter (parameter P))
    {g : ℝ → ℝ} (hc : Continuous g) (hm : StrictMono g)
    (hperiod : ∀ s, g (s+circlePeriod) = g s + circlePeriod)
    (hend : parameter P ∘ g = parameter Q ∨ parameter P ∘ g = fun s => parameter Q (-s))
    (hreg : HasLower (parameter P ∘ g)) : ProjectedMotion P Q := by
  let A (t : unitInterval) (s : ℝ) := (1-(t:ℝ))*s + (t:ℝ)*g s
  have hcont : Continuous (uncurry A) := by change Continuous (fun p : unitInterval × ℝ => _); unfold A; fun_prop
  have hp : 0 < circlePeriod := by dsimp [circlePeriod]; positivity
  have hper (t : unitInterval) (s : ℝ) : A t (s+circlePeriod) = A t s + circlePeriod := by
    dsimp [A]; rw [hperiod]; ring
  have hmono (t : unitInterval) : StrictMono (A t) := by
    intro u v huv
    have hgpos := hm huv
    by_cases h : (t:ℝ) = 0
    · simpa [A,h] using huv
    · have htr := lt_of_le_of_ne t.2.1 (Ne.symm h)
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left huv.le (sub_nonneg.mpr t.2.2))
        (mul_lt_mul_of_pos_left hgpos htr)
  let H (t : unitInterval) := parameter P ∘ A t
  refine ⟨H, by funext s; simp [H,A], ?_,hP.cont.comp hcont,?_,?_⟩
  · have hEq : H 1 = parameter P ∘ g := by funext s; simp [H,A]
    rwa [hEq]
  · intro t
    constructor
    · intro s
      change parameter P (A t (s+circlePeriod)) = _
      rw [hper,hP.per _]
      rfl
    · intro u hu v hv he
      have hmem {w : ℝ} (hw : w ∈ Ico 0 circlePeriod) : A t w ∈ Ico (A t 0) (A t 0 + circlePeriod) := by
        refine ⟨(hmono t).monotone hw.1,?_⟩
        simpa only [← hper,zero_add] using (hmono t) hw.2
      have h := Submission.Lib.PolygonMotion.injOn_shift hp hP.per hP.inj (A t 0)
      exact (hmono t).injective (h (hmem hu) (hmem hv) he)
  · intro t s
    obtain ⟨L,r,m,hr,hm₀,hlo⟩ := lower_of_regular hP (A t s)
    obtain ⟨r₀,b,hr₀,hb,hbnd⟩ := lower_lift hP hc hm hreg s
    have ht := hcont.continuousAt (x := (t,s)) (ball_mem_nhds _ hr)
    obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp ht
    obtain ⟨r₁,hr₁,hrV⟩ := Metric.mem_nhds_iff.mp hV
    let c := min 1 b
    refine ⟨L,min r₀ r₁,m*c,lt_min hr₀ hr₁,mul_pos hm₀ (lt_min zero_lt_one hb),?_⟩
    filter_upwards [hU] with z hz
    intro u hu v hv huv
    have hvu : 0 ≤ v-u := sub_nonneg.mpr huv
    have h₁ : c*(v-u) ≤ v-u := (mul_le_mul_of_nonneg_right (min_le_left 1 b) hvu).trans_eq (one_mul _)
    have h₂ : c*(v-u) ≤ g v-g u := (mul_le_mul_of_nonneg_right (min_le_right 1 b) hvu).trans
      (hbnd u (ball_subset_ball (min_le_left ..) hu) v (ball_subset_ball (min_le_left ..) hv) huv)
    have hA : c*(v-u) ≤ A z v - A z u := by
      calc
        _ = (1-(z:ℝ))*(c*(v-u)) + (z:ℝ)*(c*(v-u)) := by ring
        _ ≤ (1-(z:ℝ))*(v-u)+(z:ℝ)*(g v-g u) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr z.2.2)) (mul_le_mul_of_nonneg_left h₂ z.2.1)
        _ = _ := by dsimp [A]; ring
    have hmem {w : ℝ} (hw : w ∈ ball s (min r₀ r₁)) : A z w ∈ ball (A t s) r :=
      hsub (show (z,w) ∈ U ×ˢ V from ⟨hz,hrV (ball_subset_ball (min_le_right ..) hw)⟩)
    calc
      _ = m*(c*(v-u)) := by ring
      _ ≤ m*(A z v - A z u) := mul_le_mul_of_nonneg_left hA hm₀.le
      _ ≤ _ := hlo _ (hmem hu) _ (hmem hv) ((hmono z).monotone huv)

theorem projectedMotion_of_same_image {P Q : PLKnot} (hP : P.IsSimple) (hQ : Q.IsSimple)
    (he : P.image = Q.image) : ProjectedMotion P Q := by
  obtain ⟨g,hc,hm,hp,hend⟩ := reparameterize_polygons hP hQ he
  have hb := lower_of_regular (regularParameter_of_simple Q hQ)
  rcases hend with h | h
  · have hfg : parameter P ∘ g = parameter Q := funext h
    exact projectedMotion_of_lift (regularParameter_of_simple P hP) hc hm hp (Or.inl hfg) (hfg ▸ hb)
  · have hfg : parameter P ∘ g = fun s => parameter Q (-s) := funext h
    exact projectedMotion_of_lift (regularParameter_of_simple P hP) hc hm hp (Or.inr hfg) (hfg ▸ lower_reverse hb)

theorem projectedMotion_of_vertexStep (P Q : PLKnot) (h : VertexStep P Q) : ProjectedMotion P Q := by
  obtain ⟨hp,hq,he | ⟨V,hV₀,hV₁,hV,hc⟩⟩ := h
  · exact projectedMotion_of_same_image hp hq he
  · exact Submission.Lib.PolygonMotion.projectedMotion_of_fixed_vertices V hV₀ hV₁ hV hc

end Submission.Obl.Piccirillo__projectVertexStep
