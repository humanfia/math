import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Germs
import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Seam

/-!
The slab construction uses the stretch from o039. At the lower end the stretch
is the identity, while at the upper end it is translation by one. Conjugation
therefore matches the original chart to its translated copy across the seam.
-/

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Filter Topology Function
open Change

def carry {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (a : Change X) : Change Y :=
  ⟨fun n y => e (a.f n (e.symm y)), fun n y => e (a.g n (e.symm y))⟩

theorem lift_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    Tendsto (fun p : ℕ × X => (p.1, e p.2)) (near x) (near (e x)) :=
  tendsto_fst.prodMk (e.continuous.continuousAt.tendsto.comp tendsto_snd)

theorem carry_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {a : Change X} {y} (ha : a.At (e.symm y) (e.symm y)) : (carry e a).At y y := by
  have h := lift_homeo e.symm y
  have k : Tendsto (fun p : ℕ × X => (p.1, e p.2)) (near (e.symm y)) (near y) := by
    simpa using lift_homeo e (e.symm y)
  refine ⟨k.comp (ha.toLim.comp h),k.comp (ha.invLim.comp h),?_,?_,?_,?_⟩
  · filter_upwards [h ha.toCont] with p hp
    change ContinuousAt (a.f p.1) (e.symm p.2) at hp
    exact e.continuous.continuousAt.comp (hp.comp e.symm.continuous.continuousAt)
  · filter_upwards [h ha.invCont] with p hp
    change ContinuousAt (a.g p.1) (e.symm p.2) at hp
    exact e.continuous.continuousAt.comp (hp.comp e.symm.continuous.continuousAt)
  · filter_upwards [h ha.leftInv] with p hp
    simpa [carry] using congrArg e hp
  · filter_upwards [h ha.rightInv] with p hp
    simpa [carry] using congrArg e hp

theorem carry_same {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {a b : Change X} {y} (h : Same a b (e.symm y)) : Same (carry e a) (carry e b) y :=
  ⟨((lift_homeo e.symm y).eventually h.1).mono fun _ he => congrArg e he,
    ((lift_homeo e.symm y).eventually h.2).mono fun _ he => congrArg e he⟩

def slide (i : Fin 3) (m : ℤ) : E ≃ₜ E := Homeomorph.addRight (Pi.single i (m : ℝ))

@[simp] theorem slide_same (i : Fin 3) (m : ℤ) (x : E) : slide i m x i = x i + m := by simp [slide]
@[simp] theorem slide_other {i j : Fin 3} (h : j ≠ i) (m : ℤ) (x : E) :
    slide i m x j = x j := by simp [slide,Pi.single_eq_of_ne h]
@[simp] theorem slide_zero (i) (x : E) : slide i 0 x = x := by simp [slide]
theorem slide_add (i) (m n : ℤ) (x : E) :
    slide i m (slide i n x) = slide i (m+n) x := by
  ext j
  by_cases h : j = i
  · subst j; simp; ring
  · simp [slide_other h]
theorem slide_symm (i) (m : ℤ) : ⇑(slide i m).symm = slide i (-m) := by
  funext x
  apply (slide i m).injective
  simp [slide_add]

def stretchAxis (i : Fin 3) : E ≃ₜ E := Homeomorph.piCongrRight fun j =>
  if j = i then Piccirillo__nestedBallAnnulusChart.stretch else Homeomorph.refl ℝ

theorem stretch_axis_low (i) {x : E} (hx : x i < 1/4) :
    ⇑(stretchAxis i) =ᶠ[𝓝 x] id := by
  have he := Piccirillo__nestedBallAnnulusChart.stretch_low i (p := (0,x)) hx
  have ht : Tendsto (fun y : E => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [ht he] with y hy
  ext j
  have hh := congrArg (fun p : ℝ × E => p.2 j) hy
  by_cases h : j = i
  · simpa [stretchAxis, Piccirillo__nestedBallAnnulusChart.stretchIn, h] using hh
  · simp [stretchAxis,h]

theorem stretch_axis_high (i) {x : E} (hx : x i = 1) :
    ⇑(stretchAxis i) =ᶠ[𝓝 x] ⇑(slide i 1) := by
  have he := Piccirillo__nestedBallAnnulusChart.stretch_high i (p := (0,x)) hx
  have ht : Tendsto (fun y : E => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [ht he] with y hy
  ext j
  have hh := congrArg (fun p : ℝ × E => p.2 j) hy
  by_cases h : j = i
  · simpa [stretchAxis, slide, Piccirillo__nestedBallAnnulusChart.stretchIn,
      Piccirillo__nestedBallAnnulusChart.shift, h] using hh
  · simp [stretchAxis,h,slide_other h]

theorem stretch_other {i j : Fin 3} (h : j ≠ i) (x : E) : stretchAxis i x j = x j := by
  simp [stretchAxis,h]

theorem stretch_symm_other {i j : Fin 3} (h : j ≠ i) (x : E) :
    (stretchAxis i).symm x j = x j := by
  simpa using (stretch_other h ((stretchAxis i).symm x)).symm

/-- The change on the slab equals the original change at its lower seam and
its unit translate at its upper seam. -/
def seam (a : Change E) (i : Fin 3) : Change E :=
  let t := carry (slide i 1) a
  let k := ofHomeo (stretchAxis i)
  (((a.trans k).trans t.symm).trans k.symm).trans t

theorem seam_at {a : Change E} {i} {x : E} (h₀ : a.At x x)
    (h₁ : a.At ((slide i 1).symm x) ((slide i 1).symm x))
    (h₂ : a.At ((slide i 1).symm (stretchAxis i x)) ((slide i 1).symm (stretchAxis i x))) :
    (seam a i).At x x := by
  let k := stretchAxis i
  have hk := homeo_at k x
  exact (((h₀.trans hk).trans (carry_at _ h₂).symm).trans hk.symm).trans (carry_at _ h₁)

theorem seam_low {a : Change E} {i} {x : E} (hx : x i < 1/4) (h₀ : a.At x x)
    (h₁ : a.At ((slide i 1).symm x) ((slide i 1).symm x)) :
    Same (seam a i) a x := by
  let t := carry (slide i 1) a
  have ht : t.At x x := carry_at _ h₁
  let k := stretchAxis i
  have low : ∀ᶠ p in near x, k p.2 = p.2 := tendsto_snd.eventually (stretch_axis_low i hx)
  have hK : k x = x := (stretch_axis_low i hx).eq_of_nhds
  apply same_of_forward (seam_at h₀ h₁ (by simpa only [← show k = stretchAxis i from rfl,hK] using h₁)) h₀
  filter_upwards [h₀.toLim low,h₀.toLim (ht.invLim low),h₀.toLim ht.rightInv] with p hp hq hr
  change t.f p.1 (k.symm (t.g p.1 (k (a.f p.1 p.2)))) = _
  change k (a.f p.1 p.2) = a.f p.1 p.2 at hp
  change k (t.g p.1 (a.f p.1 p.2)) = t.g p.1 (a.f p.1 p.2) at hq
  rw [hp,k.symm_apply_eq.mpr hq.symm]
  exact hr

theorem seam_high {a : Change E} {i} {x : E} (hx : x i = 1) (h₀ : a.At x x)
    (h₁ : a.At ((slide i 1).symm x) ((slide i 1).symm x)) :
    Same (seam a i) (carry (slide i 1) a) x := by
  let k := stretchAxis i
  let s := slide i 1
  have high : ∀ᶠ p in near x, k p.2 = s p.2 := tendsto_snd.eventually (stretch_axis_high i hx)
  have hk : k x = s x := (stretch_axis_high i hx).eq_of_nhds
  apply same_of_forward (seam_at h₀ h₁ (by change a.At (s.symm (k x)) (s.symm (k x)); simpa [hk] using h₀)) (carry_at _ h₁)
  filter_upwards [h₀.toLim high, high,h₀.leftInv] with p hp hq hr
  change k (a.f p.1 p.2) = s (a.f p.1 p.2) at hp
  change s (a.f p.1 (s.symm (k.symm (s (a.g p.1 (s.symm (k (a.f p.1 p.2)))))))) = _
  rw [hp,s.symm_apply_apply,hr,← hq,k.symm_apply_apply]
  rfl

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
