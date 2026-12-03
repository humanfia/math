import Submission.Obl.Root.ComparisonAverage

open Set MeasureTheory Filter
open scoped Topology

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftedDomain (D : Set E) (h : E) : Set E :=
  {x | x+h ∈ D ∧ x-h ∈ D}

noncomputable def averageMap (F : E → E) (h : E) (ε : ℝ) (x : E) : E :=
  (2+ε)⁻¹ • (F (x+h)+F (x-h))

noncomputable def averageJacobian (J : E → E →L[ℝ] E) (h : E) (ε : ℝ) (x : E) : E →L[ℝ] E :=
  (2+ε)⁻¹ • (J (x+h)+J (x-h))

lemma hasFDerivWithinAt_averageMap {F : E → E} {J : E → E →L[ℝ] E} {D : Set E}
    (hd : ∀ x ∈ D, HasFDerivWithinAt F (J x) D x)
    {h x : E} (hx : x ∈ shiftedDomain D h) (ε : ℝ) :
    HasFDerivWithinAt (averageMap F h ε) (averageJacobian J h ε x) (shiftedDomain D h) x := by
  have hp := (hd (x+h) hx.1).comp x
    ((hasFDerivAt_id x).add_const h).hasFDerivWithinAt (s := shiftedDomain D h) (fun _ hy => hy.1)
  have hm := (hd (x-h) hx.2).comp x
    ((hasFDerivAt_id x).sub_const h).hasFDerivWithinAt (s := shiftedDomain D h) (fun _ hy => hy.2)
  convert! (hp.add hm).const_smul ((2+ε)⁻¹) using 1

lemma averageMap_tendsto {F : E → E} {h x : E} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => averageMap F h (ε n) x) atTop (𝓝 (averageMap F h 0 x)) := by
  unfold averageMap
  exact ((tendsto_const_nhds.add hε).inv₀ (by norm_num)).smul tendsto_const_nhds

lemma averageJacobian_tendsto {J : E → E →L[ℝ] E} {h x : E} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => averageJacobian J h (ε n) x) atTop (𝓝 (averageJacobian J h 0 x)) := by
  unfold averageJacobian
  exact ((tendsto_const_nhds.add hε).inv₀ (by norm_num)).smul tendsto_const_nhds

variable [MeasurableSpace E] [BorelSpace E]

lemma measurableSet_shiftedDomain {D : Set E} (hD : MeasurableSet D) (h : E) :
    MeasurableSet (shiftedDomain D h) :=
  (hD.preimage (measurable_id.add_const h)).inter (hD.preimage (measurable_id.sub_const h))

lemma shiftedDomain_ae [FiniteDimensional ℝ E] {D : Set E}
    (hD : ∀ᵐ x ∂(volume : Measure E), x ∈ D) (h : E) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ shiftedDomain D h := by
  have hp := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hD
  have hm := (measurePreserving_add_right volume (-h)).quasiMeasurePreserving.ae hD
  filter_upwards [hp,hm] with x hx hy
  exact ⟨hx,by simpa only [sub_eq_add_neg] using hy⟩

end Submission.Obl.Root.WeakMongeAmpere
