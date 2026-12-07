-- Adapted from this LOT tree, o008/x0023 at cdadef8, GaugeGrading.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeSpectrum
import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralHomotopy

/-! # Grading along gauge-equivalent paths -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open SpectralWindows Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

/-- The two boundary gaps and integer window dimension at a single operator. -/
@[ext] structure WindowData where
  gap : ℝ → Prop
  rank : ℝ → ℤ

namespace WindowData

open scoped unitInterval

def HasIndex (p : ℝ → WindowData) (d : ℤ) : Prop :=
  ∃ P : Cover 0 1 (fun x => (p x).gap), d = P.index (fun x => (p x).rank)

def Transport (p : ℝ → WindowData) : Prop := Compatible (fun x => (p x).gap) (fun x => (p x).rank)

theorem index_eq {p : ℝ → WindowData} (hp : Transport p) {m n : ℤ}
    (hm : HasIndex p m) (hn : HasIndex p n) : m = n := by
  obtain ⟨P,rfl⟩ := hm
  obtain ⟨Q,rfl⟩ := hn
  exact index_unique hp P Q

/-- Local gaps and transport of bands whose endpoints remain in gaps. -/
structure RegularSquare (F : ℝ → ℝ → WindowData) : Prop where
  localGap : ∀ t : I × I, ∃ w : ℝ, ∀ᶠ y : I × I in 𝓝 t, (F y.1 y.2).gap w
  horizontal : ∀ y ∈ Icc (0:ℝ) 1, Transport (fun x => F x y)
  vertical : ∀ x ∈ Icc (0:ℝ) 1, Transport (F x)

/-- For a continuous spectral rectangle the four actual edge gradings exist
and their signed sum is zero. -/
theorem RegularSquare.indices {F : ℝ → ℝ → WindowData} (h : RegularSquare F) :
    ∃ b t l r : ℤ, HasIndex (fun x => F x 0) b ∧ HasIndex (fun x => F x 1) t ∧
      HasIndex (F 0) l ∧ HasIndex (F 1) r ∧ t-b = r-l := by
  have hH (y : I) : Nonempty (Cover 0 1 (fun x => (F x y).gap)) := by
    apply exists_cover zero_le_one
    intro x
    obtain ⟨w,hw⟩ := h.localGap (x,y)
    exact ⟨w,((continuous_id.prodMk continuous_const).tendsto x).eventually hw⟩
  have hV (x : I) : Nonempty (Cover 0 1 (fun y => (F x y).gap)) := by
    apply exists_cover zero_le_one
    intro y
    obtain ⟨w,hw⟩ := h.localGap (x,y)
    exact ⟨w,((continuous_const.prodMk continuous_id).tendsto y).eventually hw⟩
  obtain ⟨B⟩ := hH (0:I)
  obtain ⟨T⟩ := hH (1:I)
  obtain ⟨L⟩ := hV (0:I)
  obtain ⟨R⟩ := hV (1:I)
  exact ⟨_,_,_,_,⟨B,rfl⟩,⟨T,rfl⟩,⟨L,rfl⟩,⟨R,rfl⟩,
    rectangle_index (fun x y => (F x y).gap) (fun x y => (F x y).rank)
      h.localGap h.horizontal h.vertical B T L R⟩

end WindowData

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def hessianWindow (r : ℝ) (u : Configuration I M) (t : ℝ) : WindowData :=
  ⟨hessianGap g r u t, fun w => windowRank g r u t w⟩

theorem hasGrading_iff_windowIndex (r : ℝ) (u : Configuration I M) (d : ℤ) :
    HasGrading g r u d ↔ WindowData.HasIndex (hessianWindow g r u) d :=
  grading_iff_index g r u d

private theorem hessianWindow_eq {r r' t t' : ℝ} {u u' : Configuration I M}
    (hs : ∀ w, (inGap g r u t w ↔ inGap g r' u' t' w) ∧
      windowRank g r u t w = windowRank g r' u' t' w) :
    hessianWindow g r u t = hessianWindow g r' u' t' := by
  apply WindowData.ext
  · funext w; exact propext (and_congr_right fun _ => (hs w).1.and (hs (-w)).1)
  · funext w; exact congrArg Int.ofNat (hs w).2

/-- Matching physical coefficients identify the grading Hessian, including
when the two scales and path parameters differ. -/
theorem hessianWindow_rescale {r r' t t' : ℝ} {u u' : Configuration I M}
    (hB : ∀ x j, t * g.frame.components u.potential x j = t' * g.frame.components u'.potential x j)
    (hΦ : ∀ x, (t*Real.sqrt (2*r)) • u.spinor x = (t'*Real.sqrt (2*r')) • u'.spinor x) :
    hessianWindow g r u t = hessianWindow g r' u' t' := by
  apply hessianWindow_eq
  have he (ev : ℝ) (v : M → Variation) : Eigen g r u t ev v ↔ Eigen g r' u' t' ev v := by
    simp only [Eigen, hessian, hB, hΦ]
  exact spectrum_of_eigen_equiv g (LinearEquiv.refl ℝ _) he

/-- The horizontal coordinate introduces a pure gauge at the reference end.
At the terminal end the entire top edge is the same operator. -/
def gaugeSquare {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (u : Configuration I M)
    (x y : ℝ) : Configuration I M :=
  ⟨y • u.potential + (y+x*(1-y)) • phaseConnection hq, u.curvature, fun z => y • (q z • u.spinor z)⟩

def purePhase {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (F : TwoForm I (M := M)) : Configuration I M :=
  ⟨phaseConnection hq, F, fun _ => 0⟩

def gaugeSquareWindow {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (r : ℝ) (u : Configuration I M)
    (x y : ℝ) : WindowData := hessianWindow g r (gaugeSquare hq u x y) 1

theorem gaugeSquare_edges {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (r : ℝ) (u : Configuration I M) :
    (fun x => gaugeSquareWindow g hq r u x 0) = hessianWindow g r (purePhase hq u.curvature) ∧
    (∀ x, gaugeSquareWindow g hq r u x 1 = gaugeSquareWindow g hq r u 0 1) ∧
    gaugeSquareWindow g hq r u 0 = hessianWindow g r (gaugeChange hq u) ∧
    gaugeSquareWindow g hq r u 1 = hessianWindow g r u := by
  refine ⟨?_,?_,?_,?_⟩
  · funext x
    apply hessianWindow_rescale
    · intro z j
      change 1*(0 * _ + (0+x*(1-0))*_) = x*((phaseConnection hq) z (g.frame.vec j z))
      ring_nf
      rfl
    · intro z; simp [gaugeSquare,purePhase]
  · intro x
    apply hessianWindow_rescale
    · intro z j
      change 1*(1*_+(1+x*(1-1))*_) = 1*(1*_+(1+0*(1-1))*_)
      ring
    · intro z; rfl
  · funext y
    apply hessianWindow_rescale
    · intro z j
      change 1*(y*_+(y+0*(1-y))*_) = y*(_+_)
      ring
    · intro z; simp [gaugeSquare,gaugeChange,smul_smul,mul_comm]
  · funext y
    symm
    apply hessianWindow_eq
    apply spectrum_gauge_equivalent g hq h1
    · intro z j
      change 1*(y*_+(y+1*(1-y))*_) = y*(u.potential z (g.frame.vec j z))+(phaseConnection hq) z (g.frame.vec j z)
      ring_nf
      rfl
    · intro z
      change (1*Real.sqrt _) • (y • (q z • u.spinor z)) = q z • ((y*Real.sqrt _) • u.spinor z)
      rw [smul_comm (q z),smul_smul,one_mul,mul_comm y]

/-- The frozen grading is gauge invariant once local gaps and gap-band
transport hold for its explicit two-parameter Hessian. This includes gauges
with nonzero winding and a non-invertible reference operator. -/
theorem hasGrading_gaugeChange {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (r : ℝ) (u : Configuration I M)
    (h : WindowData.RegularSquare (gaugeSquareWindow g hq r u)) (d : ℤ) :
    HasGrading g r (gaugeChange hq u) d ↔ HasGrading g r u d := by
  obtain ⟨bottom,top,left,right⟩ := gaugeSquare_edges g hq h1 r u
  obtain ⟨b,t,l,k,hb,ht,hl,hk,hsum⟩ := h.indices
  have hbot := h.horizontal 0 (Set.left_mem_Icc.mpr zero_le_one)
  rw [bottom] at hbot hb
  have hz : b = 0 := pure_gauge_grading_zero g (u := purePhase hq u.curvature) (fun _ => rfl) hq h1
    (fun j x => unit_phase_derivative hq h1 x (g.frame.vec j x)) hbot ((hasGrading_iff_windowIndex g r _ _).mpr hb)
  obtain ⟨T,rfl⟩ := ht
  have ht : T.index (fun x => (gaugeSquareWindow g hq r u x 1).rank) = 0 :=
    index_zero_of_constant T (fun x _ w => congrArg (fun W : WindowData => W.rank w) (top x))
  rw [ht, hz, sub_self] at hsum
  have hsame : l = k := (sub_eq_zero.mp hsum.symm).symm
  have hcl := h.vertical 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hcr := h.vertical 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [left] at hl hcl
  rw [right] at hk hcr
  rw [hasGrading_iff_windowIndex, hasGrading_iff_windowIndex]
  exact ⟨fun m => ((WindowData.index_eq hcl m hl).trans hsame).symm ▸ hk,
    fun m => ((WindowData.index_eq hcr m hk).trans hsame.symm).symm ▸ hl⟩

end
end Submission.Obl.Weinstein__hessianSpectralWindows
