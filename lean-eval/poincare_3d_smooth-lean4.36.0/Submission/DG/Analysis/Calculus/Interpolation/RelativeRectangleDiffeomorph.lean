-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeRectangleExtension.lean, DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeRectangleDiffeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.Support

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeRectangleExtension.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

def extendRectangleById {P : Type*} (a b c d : ℝ) (f : P × ℂ → ℂ) (q : P × ℂ) : ℂ := by
  classical
  exact if q.2 ∈ Complex.reProdIm (Icc a b) (Icc c d) then f q else q.2

private theorem extendRectangleById_of_mem {P : Type*} {a b c d : ℝ}
    (f : P × ℂ → ℂ) {q : P × ℂ} (hq : q.2 ∈ Complex.reProdIm (Icc a b) (Icc c d)) :
    extendRectangleById a b c d f q = f q := ite_eq_left hq

private theorem extendRectangleById_of_notMem {P : Type*} {a b c d : ℝ}
    (f : P × ℂ → ℂ) {q : P × ℂ} (hq : q.2 ∉ Complex.reProdIm (Icc a b) (Icc c d)) :
    extendRectangleById a b c d f q = q.2 := ite_eq_right hq

theorem contDiffOn_extendRectangleById
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b c d ε : ℝ} {f : P × ℂ → ℂ} {S : Set P} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Complex.reProdIm (Icc a b) (Icc c d)))
    (hfixed : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d),
      z.re ≤ a + ε ∨ b - ε ≤ z.re ∨ z.im ≤ c + ε ∨ d - ε ≤ z.im → f (p, z) = z) :
    ContDiffOn ℝ ∞ (extendRectangleById a b c d f) (S ×ˢ univ) := by
  let Q := Complex.reProdIm (Icc a b) (Icc c d)
  have hr : Continuous (fun q : P × ℂ ↦ q.2.re) := Complex.continuous_re.comp continuous_snd
  have hi : Continuous (fun q : P × ℂ ↦ q.2.im) := Complex.continuous_im.comp continuous_snd
  intro q hq
  by_cases hqint : q.2.re ∈ Ioo a b ∧ q.2.im ∈ Ioo c d
  · have hmem : S ×ˢ Q ∈ 𝓝[S ×ˢ univ] q := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (((isOpen_Ioo.preimage hr).inter (isOpen_Ioo.preimage hi)).mem_nhds hqint)]
        with r hrS hrint
      exact ⟨hrS.1, ⟨hrint.1.1.le, hrint.1.2.le⟩, ⟨hrint.2.1.le, hrint.2.2.le⟩⟩
    have hqin : q ∈ S ×ˢ Q := ⟨hq.1, ⟨hqint.1.1.le, hqint.1.2.le⟩, ⟨hqint.2.1.le, hqint.2.2.le⟩⟩
    apply ((hf q hqin).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hmem] with r hrQ
    exact extendRectangleById_of_mem f hrQ.2
  · let U : Set (P × ℂ) := {r | r.2.re < a + ε ∨ b - ε < r.2.re ∨ r.2.im < c + ε ∨ d - ε < r.2.im}
    have hU : IsOpen U := (isOpen_lt hr continuous_const).union
      ((isOpen_lt continuous_const hr).union ((isOpen_lt hi continuous_const).union
        (isOpen_lt continuous_const hi)))
    have hUq : q ∈ U := by
      simp only [mem_Ioo, not_and_or, not_lt] at hqint
      rcases hqint with (h | h) | h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    apply contDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hUq)] with r hrS hrU
    by_cases hrQ : r.2 ∈ Q
    · rw [extendRectangleById_of_mem f hrQ]
      exact hfixed r.1 hrS.1 r.2 hrQ (hrU.imp le_of_lt
        (Or.imp le_of_lt (Or.imp le_of_lt le_of_lt)))
    · exact extendRectangleById_of_notMem f hrQ

theorem leftInverse_extendRectangleById
    {P : Type*} {a b c d : ℝ} {f g : P × ℂ → ℂ} {p : P}
    (hf : MapsTo (fun z ↦ f (p, z)) (Complex.reProdIm (Icc a b) (Icc c d))
      (Complex.reProdIm (Icc a b) (Icc c d)))
    (hinv : ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d), g (p, f (p, z)) = z) :
    Function.LeftInverse (fun z ↦ extendRectangleById a b c d g (p, z))
      (fun z ↦ extendRectangleById a b c d f (p, z)) := by
  intro z
  change extendRectangleById a b c d g (p, extendRectangleById a b c d f (p, z)) = z
  by_cases hz : z ∈ Complex.reProdIm (Icc a b) (Icc c d)
  · rw [extendRectangleById_of_mem f (q := (p, z)) hz,
      extendRectangleById_of_mem g (q := (p, f (p, z))) (hf hz)]
    exact hinv z hz
  · rw [extendRectangleById_of_notMem f (q := (p, z)) hz,
      extendRectangleById_of_notMem g (q := (p, z)) hz]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeRectangleExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeRectangleDiffeomorph.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_diffeomorph_extension_of_rectangle_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b c d ε : ℝ} (hε : 0 < ε) {f g : P × ℂ → ℂ} {S : Set P}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Complex.reProdIm (Icc a b) (Icc c d)))
    (hg : ContDiffOn ℝ ∞ g (S ×ˢ Complex.reProdIm (Icc a b) (Icc c d)))
    (hfmap : ∀ p ∈ S, MapsTo (fun z ↦ f (p, z)) (Complex.reProdIm (Icc a b) (Icc c d))
      (Complex.reProdIm (Icc a b) (Icc c d)))
    (hgmap : ∀ p ∈ S, MapsTo (fun z ↦ g (p, z)) (Complex.reProdIm (Icc a b) (Icc c d))
      (Complex.reProdIm (Icc a b) (Icc c d)))
    (hleft : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d), g (p, f (p, z)) = z)
    (hright : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d), f (p, g (p, z)) = z)
    (hfixed : ∀ p ∈ S, ∀ z ∈ Complex.reProdIm (Icc a b) (Icc c d),
      z.re ≤ a + ε ∨ b - ε ≤ z.re ∨ z.im ≤ c + ε ∨ d - ε ≤ z.im →
        f (p, z) = z ∧ g (p, z) = z) :
    ∃ D : P → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ D q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ (D q.1).symm q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S,
        (∀ z, D p z = extendRectangleById a b c d f (p, z)) ∧
        (∀ z, (D p).symm z = extendRectangleById a b c d g (p, z)) ∧
        HasCompactSupport (fun z ↦ D p z - z) ∧
        HasCompactSupport (fun z ↦ (D p).symm z - z) ∧
        ∀ z : ℂ, z.re ≤ a + ε ∨ b - ε ≤ z.re ∨ z.im ≤ c + ε ∨ d - ε ≤ z.im →
          D p z = z ∧ (D p).symm z = z := by
  classical
  let Q := Complex.reProdIm (Icc a b) (Icc c d)
  let F := extendRectangleById a b c d f
  let G := extendRectangleById a b c d g
  have hF : ContDiffOn ℝ ∞ F (S ×ˢ univ) :=
    contDiffOn_extendRectangleById hε hf (fun p hp z hz he ↦ (hfixed p hp z hz he).1)
  have hG : ContDiffOn ℝ ∞ G (S ×ˢ univ) :=
    contDiffOn_extendRectangleById hε hg (fun p hp z hz he ↦ (hfixed p hp z hz he).2)
  have hFs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun z ↦ F (p, z)) :=
    contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hGs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun z ↦ G (p, z)) :=
    contDiffOn_univ.mp (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  let D (p : P) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ := if hp : p ∈ S then
    { toEquiv :=
        { toFun := fun z ↦ F (p, z)
          invFun := fun z ↦ G (p, z)
          left_inv := leftInverse_extendRectangleById (hfmap p hp) (hleft p hp)
          right_inv := leftInverse_extendRectangleById (hgmap p hp) (hright p hp) }
      contMDiff_toFun := (hFs p hp).contMDiff
      contMDiff_invFun := (hGs p hp).contMDiff }
    else Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  have hD (p : P) (hp : p ∈ S) (z : ℂ) : D p z = F (p, z) := by
    simp only [D, dite_eq_left hp]; rfl
  have hDi (p : P) (hp : p ∈ S) (z : ℂ) : (D p).symm z = G (p, z) := by
    simp only [D, dite_eq_left hp]; rfl
  have hcompact (H : P × ℂ → ℂ) (p : P) :
      HasCompactSupport (fun z ↦ extendRectangleById a b c d H (p, z) - z) := by
    apply HasCompactSupport.intro (K := Q) (isCompact_Icc.reProdIm isCompact_Icc)
    intro z hz
    have he : extendRectangleById a b c d H (p, z) = z := ite_eq_right hz
    exact sub_eq_zero.mpr he
  refine ⟨D, hF.congr (fun q hq ↦ hD q.1 hq.1 q.2),
    hG.congr (fun q hq ↦ hDi q.1 hq.1 q.2), fun p hp ↦ ⟨hD p hp, hDi p hp, ?_, ?_, ?_⟩⟩
  · have he : (fun z ↦ D p z - z) = fun z ↦ F (p, z) - z := by
      funext z; rw [hD p hp]
    rw [he]
    exact hcompact f p
  · have he : (fun z ↦ (D p).symm z - z) = fun z ↦ G (p, z) - z := by
      funext z; rw [hDi p hp]
    rw [he]
    exact hcompact g p
  · intro z he
    rw [hD p hp, hDi p hp]
    by_cases hz : z ∈ Q
    · have hFz : F (p, z) = f (p, z) := ite_eq_left hz
      have hGz : G (p, z) = g (p, z) := ite_eq_left hz
      exact ⟨hFz.trans (hfixed p hp z hz he).1, hGz.trans (hfixed p hp z hz he).2⟩
    · exact ⟨ite_eq_right hz, ite_eq_right hz⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeRectangleDiffeomorph.lean ======
