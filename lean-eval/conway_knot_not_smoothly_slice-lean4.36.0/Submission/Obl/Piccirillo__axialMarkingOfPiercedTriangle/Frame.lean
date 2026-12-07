import Submission.Lib.MarkedHandles
import Submission.Lib.PolygonRounding.RoundFamily

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function LeanEval.KnotTheory Submission.Lib.MarkedHandles
open scoped Topology

noncomputable section

def vertical : R3 := WithLp.toLp 2 ![0,0,1]

private theorem vertical_z : vertical 2 = 1 := rfl

/-- A shear is an ambient isotopy, including for every real time in the
benchmark's ambient isotopy convention. -/
private theorem shear_isotopy (f : R3 →L[ℝ] ℝ) (v : R3) (h : f v = 0) :
    ∃ (L : R3 ≃L[ℝ] R3) (H : TopAmbientIsotopy),
      (∀ x, L x = x + f x • v) ∧ H.H 1 = L := by
  let L := (LinearEquiv.transvection (f := f.toLinearMap) h).toContinuousLinearEquiv
  let H : TopAmbientIsotopy := {
    H t x := x + (t * f x) • v
    Hinv t x := x - (t * f x) • v
    continuous := by fun_prop
    continuous_inv := by fun_prop
    inv_left t x := by simp [map_add, h]
    inv_right t x := by simp [map_sub, h]
    start := by funext; simp }
  exact ⟨L,H,fun _ => rfl, funext fun x => by change x + (1 * f x) • v = x + f x • v; rw [one_mul]⟩

private theorem tilt (w : R3) (hw : w ≠ 0) :
    ∃ (L : R3 ≃L[ℝ] R3) (H : TopAmbientIsotopy), H.H 1 = L ∧ L w 2 ≠ 0 := by
  by_cases hz : w 2 = 0
  · obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw (by ext i; exact h i)
    have hn : i ≠ 2 := fun e => hi (e ▸ hz)
    have hvi : vertical i = 0 := by fin_cases i <;> simp_all [vertical]
    obtain ⟨L,H,hL,hH⟩ := shear_isotopy (EuclideanSpace.proj i) vertical hvi
    refine ⟨L,H,hH,?_⟩
    rw [hL]
    change w 2 + w i * vertical 2 ≠ 0
    simpa only [hz,vertical_z, mul_one, zero_add] using hi
  · exact ⟨ContinuousLinearEquiv.refl ℝ R3, Lib.PolygonRounding.identityIsotopy, rfl, hz⟩

/-- A transverse line and plane admit linear coordinates, joined to the original
coordinates by an orientation-preserving ambient isotopy. -/
theorem transverse_frame (L : R3 →L[ℝ] ℝ) (w : R3) (trans : L w ≠ 0) :
    ∃ (A : R3 ≃L[ℝ] R3) (H : TopAmbientIsotopy) (k l : ℝ),
      H.H 1 = A ∧ k ≠ 0 ∧ l ≠ 0 ∧ A w = k • vertical ∧ ∀ x, A x 2 = l * L x := by
  obtain ⟨B,F,hF,hk⟩ := tilt w (fun z => trans (z ▸ L.map_zero))
  let k := B w 2
  let v := vertical - k⁻¹ • B w
  have hv : v 2 = 0 := by
    change vertical 2 - k⁻¹ * k = 0
    rw [vertical_z, inv_mul_cancel₀ hk,sub_self]
  obtain ⟨C,G,hC,hG⟩ := shear_isotopy (EuclideanSpace.proj 2) v hv
  let D := B.trans C
  have hD : D w = k • vertical := by
    change C (B w) = _
    rw [hC]
    change B w + k • (vertical - k⁻¹ • B w) = _
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hk, one_smul]
    abel
  let q := L.comp D.symm.toContinuousLinearMap
  have hq : q vertical ≠ 0 := by
    have eq : L w = k*q vertical := by
      have eq := congrArg q hD
      simpa [q] using eq
    exact fun h => trans (by simp [eq,h])
  let f := (q vertical)⁻¹ • q - EuclideanSpace.proj 2
  have hf : f vertical = 0 := by
    change (q vertical)⁻¹ * q vertical - vertical 2 = 0
    rw [vertical_z, inv_mul_cancel₀ hq,sub_self]
  obtain ⟨E,I,hE,hI⟩ := shear_isotopy f vertical hf
  refine ⟨D.trans E, compIsotopy I (compIsotopy G F),k,(q vertical)⁻¹,?_,hk,inv_ne_zero hq,?_,?_⟩
  · funext x
    change I.H 1 (G.H 1 (F.H 1 x)) = _
    rw [hI,hG,hF]
    rfl
  · change E (D w) = _
    rw [hD,map_smul,hE,hf,zero_smul,add_zero]
  · intro x
    change E (D x) 2 = _
    rw [hE]
    change D x 2 + ((q vertical)⁻¹ * q (D x) - D x 2) * vertical 2 = _
    simp [q,vertical_z]

def translateSpace (a : R3) : TopAmbientIsotopy where
  H t x := x + t • a
  Hinv t x := x - t • a
  continuous := by fun_prop
  continuous_inv := by fun_prop
  inv_left _ _ := add_sub_cancel_right ..
  inv_right _ _ := sub_add_cancel ..
  start := by ext1; simp

def rescaleSpace (s : ℝ) (_hs : 0 < s) : TopAmbientIsotopy where
  H t x := Real.exp (t * Real.log s) • x
  Hinv t x := (Real.exp (t * Real.log s))⁻¹ • x
  continuous := by fun_prop
  continuous_inv := by fun_prop (disch := simp)
  inv_left _ _ := by simp [smul_smul]
  inv_right _ _ := by simp [smul_smul]
  start := by ext1; simp

theorem rescale_end (s : ℝ) (hs : 0 < s) (x : R3) :
    (rescaleSpace s hs).H 1 x = s • x := by simp [rescaleSpace, Real.exp_log hs]

end
end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
