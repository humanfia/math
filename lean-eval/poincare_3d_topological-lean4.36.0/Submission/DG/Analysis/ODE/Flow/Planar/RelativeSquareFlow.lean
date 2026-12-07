-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Interpolation/IntervalInterpolation.lean, DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeIntervalExtension.lean, DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeIntervalDiffeomorph.lean, DifferentialGeometry/Analysis/Calculus/Interpolation/VerticalInterpolation.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantSegmentFlow.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SmoothLeftEdgeCoordinates.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareOrbitStrip.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowReparametrization.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowBoundary.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowBoundaryStrips.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/RelativeSquareFlow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Analysis.Calculus.Inverse.InjectiveParameterizedInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Basic
import Submission.DG.Analysis.Calculus.Inverse.IntervalInverseDerivative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Submission.DG.Analysis.ODE.Flow.GlobalSliceSmoothness
import Submission.DG.Analysis.ODE.Flow.Planar.LeftEdgeCoordinates
import Submission.DG.Analysis.ODE.Flow.Planar.TransverseHittingTime
import Submission.DG.Analysis.Calculus.Interpolation.IntervalReparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/IntervalInterpolation.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

def intervalInterpolation {P : Type*} (f : P × ℝ → ℝ) (β : P → ℝ) (q : P × ℝ) : ℝ :=
  (1 - β q.1) * q.2 + β q.1 * f q

theorem exists_diffeomorph_intervalInterpolation
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {S : Set P} (hS : IsOpen S) {f : P × ℝ → ℝ} {β : P → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ univ)) (hβ : ContDiffOn ℝ ∞ β S)
    (hβrange : ∀ p ∈ S, β p ∈ Icc (0 : ℝ) 1)
    (hfpos : ∀ p ∈ S, ∀ y, 0 < deriv (fun y ↦ f (p, y)) y)
    (hfixed : ∀ p ∈ S, ∀ y, y ≤ a ∨ b ≤ y → f (p, y) = y) :
    ∃ D : P → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ D q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (D q.1).symm q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S,
        (∀ y, D p y = intervalInterpolation f β (p, y)) ∧
        (∀ y, 0 < deriv (D p) y) ∧ BijOn (D p) (Icc a b) (Icc a b) ∧
        ∀ y, y ≤ a ∨ b ≤ y → D p y = y := by
  classical
  let H := intervalInterpolation f β
  have hB : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ β q.1) (S ×ˢ univ) :=
    hβ.comp contDiffOn_fst (fun _ hq ↦ hq.1)
  have hH : ContDiffOn ℝ ∞ H (S ×ˢ univ) :=
    ((contDiffOn_const.sub hB).mul contDiffOn_snd).add (hB.mul hf)
  have hfs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ f (p, y)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hhs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ H (p, y)) :=
    contDiffOn_univ.mp (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hd (p : P) (hp : p ∈ S) (y : ℝ) :
      HasDerivAt (fun y ↦ H (p, y)) (1 - β p + β p * deriv (fun y ↦ f (p, y)) y) y := by
    convert
      ((hasDerivAt_id y).const_mul (1 - β p)).add
        (((hfs p hp).differentiable (by simp) y).hasDerivAt.const_mul (β p)) using 1 <;>
      first | rfl | simp only [mul_one]
  have hpos (p : P) (hp : p ∈ S) (y : ℝ) : 0 < deriv (fun y ↦ H (p, y)) y := by
    rw [(hd p hp y).deriv]
    have hb := hβrange p hp
    have hf' := hfpos p hp y
    rcases eq_or_lt_of_le hb.2 with he | he
    · rw [he]
      simpa using hf'
    · have hmul := mul_nonneg hb.1 hf'.le
      linarith
  have hfix (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ≤ a ∨ b ≤ y) : H (p, y) = y := by
    dsimp only [H, intervalInterpolation]
    rw [hfixed p hp y hy]
    ring
  have hbij (p : P) (hp : p ∈ S) : Function.Bijective (fun y ↦ H (p, y)) := by
    refine ⟨(strictMono_of_deriv_pos (hpos p hp)).injective, ?_⟩
    apply (hhs p hp).continuous.surjective
    · apply tendsto_id.congr'
      filter_upwards [eventually_ge_atTop b] with y hy
      exact (hfix p hp y (Or.inr hy)).symm
    · apply tendsto_id.congr'
      filter_upwards [eventually_le_atBot a] with y hy
      exact (hfix p hp y (Or.inl hy)).symm
  have hvert (p : P) (hp : p ∈ S) (y : ℝ) : fderiv ℝ H (p, y) (0, 1) ≠ 0 := by
    have hdf : HasDerivAt (fun y ↦ H (p, y)) (fderiv ℝ H (p, y) (0, 1)) y :=
      ((hH.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y p).prodMk (hasDerivAt_id y))
    rw [← hdf.deriv]
    exact (hpos p hp y).ne'
  obtain ⟨R, hR, hleft, hright⟩ := exists_contDiffOn_inverse_of_bijective hS hH hbij hvert
  have hrs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ R (p, y)) :=
    contDiffOn_univ.mp (hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  let D (p : P) : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ := if hp : p ∈ S then
    { toEquiv :=
        { toFun := fun y ↦ H (p, y)
          invFun := fun y ↦ R (p, y)
          left_inv := hleft p hp
          right_inv := hright p hp }
      contMDiff_toFun := (hhs p hp).contMDiff
      contMDiff_invFun := (hrs p hp).contMDiff }
    else Diffeomorph.refl 𝓘(ℝ) ℝ ∞
  have hD (p : P) (hp : p ∈ S) (y : ℝ) : D p y = H (p, y) := by
    simp only [D, dite_eq_left hp]; rfl
  have hDi (p : P) (hp : p ∈ S) (y : ℝ) : (D p).symm y = R (p, y) := by
    simp only [D, dite_eq_left hp]; rfl
  refine ⟨D, hH.congr (fun q hq ↦ hD q.1 hq.1 q.2),
    hR.congr (fun q hq ↦ hDi q.1 hq.1 q.2), fun p hp ↦ ?_⟩
  have he : (D p : ℝ → ℝ) = fun y ↦ H (p, y) := funext (hD p hp)
  have hmono := strictMono_of_deriv_pos (hpos p hp)
  have himage : (fun y ↦ H (p, y)) '' Icc a b = Icc a b := by
    rcases le_total a b with hab | hba
    · rw [(hhs p hp).continuous.continuousOn.image_Icc_of_monotoneOn hab (hmono.monotone.monotoneOn _),
        hfix p hp a (Or.inl le_rfl), hfix p hp b (Or.inr le_rfl)]
    · by_cases hab : a = b
      · subst b
        simp only [Icc_self, image_singleton, hfix p hp a (Or.inl le_rfl)]
      · simp only [Icc_eq_empty_of_lt (lt_of_le_of_ne hba (Ne.symm hab)), image_empty]
  refine ⟨hD p hp, fun y ↦ by rw [he]; exact hpos p hp y, ?_,
    fun y hy ↦ (hD p hp y).trans (hfix p hp y hy)⟩
  rw [he]
  refine ⟨fun y hy ↦ himage ▸ mem_image_of_mem _ hy, hmono.injective.injOn, ?_⟩
  intro y hy
  have hm : y ∈ (fun y ↦ H (p, y)) '' Icc a b := by rwa [himage]
  exact hm

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/IntervalInterpolation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeIntervalExtension.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

def extendIntervalById {P : Type*} (a b : ℝ) (f : P × ℝ → ℝ) (q : P × ℝ) : ℝ :=
  if q.2 ∈ Icc a b then f q else q.2

theorem contDiffOn_extendIntervalById
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b ε : ℝ} {f : P × ℝ → ℝ} {S : Set P} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc a b))
    (hfixed : ∀ p ∈ S, ∀ y ∈ Icc a b, y ≤ a + ε ∨ b - ε ≤ y → f (p, y) = y) :
    ContDiffOn ℝ ∞ (extendIntervalById a b f) (S ×ˢ univ) := by
  intro q hq
  by_cases hqint : q.2 ∈ Ioo a b
  · have hmem : S ×ˢ Icc a b ∈ 𝓝[S ×ˢ univ] q := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds hqint)] with r hr hri
      exact ⟨hr.1, ⟨hri.1.le, hri.2.le⟩⟩
    apply ((hf q ⟨hq.1, ⟨hqint.1.le, hqint.2.le⟩⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hmem] with r hr
    simp only [extendIntervalById, ite_eq_left hr.2]
  · let U : Set (P × ℝ) := {r | r.2 < a + ε ∨ b - ε < r.2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
    have hUq : q ∈ U := by
      simp only [mem_Ioo, not_and_or, not_lt] at hqint
      rcases hqint with hqint | hqint
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    apply contDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hUq)] with r hr hUr
    by_cases hri : r.2 ∈ Icc a b
    · simp only [extendIntervalById, ite_eq_left hri]
      exact hfixed r.1 hr.1 r.2 hri (hUr.imp le_of_lt le_of_lt)
    · simp only [extendIntervalById, ite_eq_right hri]

theorem leftInverse_extendIntervalById
    {P : Type*} {a b : ℝ} {f g : P × ℝ → ℝ} {p : P}
    (hf : MapsTo (fun y ↦ f (p, y)) (Icc a b) (Icc a b))
    (hinv : ∀ y ∈ Icc a b, g (p, f (p, y)) = y) :
    Function.LeftInverse (fun y ↦ extendIntervalById a b g (p, y))
      (fun y ↦ extendIntervalById a b f (p, y)) := by
  intro y
  by_cases hy : y ∈ Icc a b
  · simp only [extendIntervalById, ite_eq_left hy, ite_eq_left (hf hy)]
    exact hinv y hy
  · simp only [extendIntervalById, ite_eq_right hy]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeIntervalExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeIntervalDiffeomorph.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_diffeomorph_extension_of_interval_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {f g : P × ℝ → ℝ} {S : Set P}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc a b)) (hg : ContDiffOn ℝ ∞ g (S ×ˢ Icc a b))
    (hfmap : ∀ p ∈ S, MapsTo (fun y ↦ f (p, y)) (Icc a b) (Icc a b))
    (hgmap : ∀ p ∈ S, MapsTo (fun y ↦ g (p, y)) (Icc a b) (Icc a b))
    (hleft : ∀ p ∈ S, ∀ y ∈ Icc a b, g (p, f (p, y)) = y)
    (hright : ∀ p ∈ S, ∀ y ∈ Icc a b, f (p, g (p, y)) = y)
    (hfixed : ∀ p ∈ S, ∀ y ∈ Icc a b, y ≤ a + ε ∨ b - ε ≤ y →
      f (p, y) = y ∧ g (p, y) = y) :
    ∃ D : P → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ D q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (D q.1).symm q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S,
        (∀ y, D p y = extendIntervalById a b f (p, y)) ∧
        (∀ y, (D p).symm y = extendIntervalById a b g (p, y)) ∧
        BijOn (D p) (Icc a b) (Icc a b) ∧ ∀ y, 0 < deriv (D p) y := by
  classical
  let F := extendIntervalById a b f
  let G := extendIntervalById a b g
  have hF : ContDiffOn ℝ ∞ F (S ×ˢ univ) :=
    contDiffOn_extendIntervalById hε hf (fun p hp y hy he ↦ (hfixed p hp y hy he).1)
  have hG : ContDiffOn ℝ ∞ G (S ×ˢ univ) :=
    contDiffOn_extendIntervalById hε hg (fun p hp y hy he ↦ (hfixed p hp y hy he).2)
  have hFs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ F (p, y)) :=
    contDiffOn_univ.mp (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hGs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ G (p, y)) :=
    contDiffOn_univ.mp (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hGF (p : P) (hp : p ∈ S) : Function.LeftInverse (fun y ↦ G (p, y)) (fun y ↦ F (p, y)) :=
    leftInverse_extendIntervalById (hfmap p hp) (hleft p hp)
  have hFG (p : P) (hp : p ∈ S) : Function.LeftInverse (fun y ↦ F (p, y)) (fun y ↦ G (p, y)) :=
    leftInverse_extendIntervalById (hgmap p hp) (hright p hp)
  let D (p : P) : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ := if hp : p ∈ S then
    { toEquiv :=
        { toFun := fun y ↦ F (p, y)
          invFun := fun y ↦ G (p, y)
          left_inv := hGF p hp
          right_inv := hFG p hp }
      contMDiff_toFun := (hFs p hp).contMDiff
      contMDiff_invFun := (hGs p hp).contMDiff }
    else Diffeomorph.refl 𝓘(ℝ) ℝ ∞
  have hD (p : P) (hp : p ∈ S) (y : ℝ) : D p y = F (p, y) := by
    simp only [D, dite_eq_left hp]; rfl
  have hDi (p : P) (hp : p ∈ S) (y : ℝ) : (D p).symm y = G (p, y) := by
    simp only [D, dite_eq_left hp]; rfl
  refine ⟨D, hF.congr (fun q hq ↦ hD q.1 hq.1 q.2),
    hG.congr (fun q hq ↦ hDi q.1 hq.1 q.2), fun p hp ↦ ⟨hD p hp, hDi p hp, ?_, ?_⟩⟩
  · have hDf (y : ℝ) (hy : y ∈ Icc a b) : D p y = f (p, y) := by
      rw [hD p hp]
      exact ite_eq_left hy
    refine ⟨fun y hy ↦ (hDf y hy).symm ▸ hfmap p hp hy, (D p).injective.injOn, ?_⟩
    intro y hy
    exact ⟨g (p, y), hgmap p hp hy, (hDf _ (hgmap p hp hy)).trans (hright p hp y hy)⟩
  · have hend : F (p, a) = a ∧ F (p, b) = b := by
      constructor
      · simp only [F, extendIntervalById, ite_eq_left (left_mem_Icc.mpr hab.le)]
        exact (hfixed p hp a (left_mem_Icc.mpr hab.le) (Or.inl (by linarith))).1
      · simp only [F, extendIntervalById, ite_eq_left (right_mem_Icc.mpr hab.le)]
        exact (hfixed p hp b (right_mem_Icc.mpr hab.le) (Or.inr (by linarith))).1
    have hmono : StrictMono (fun y ↦ F (p, y)) := by
      rcases (hFs p hp).continuous.strictMono_of_inj (hGF p hp).injective with hm | hm
      · exact hm
      · have h := hm hab
        change F (p, b) < F (p, a) at h
        rw [hend.1, hend.2] at h
        exact (hab.asymm h).elim
    intro y
    have he : (D p : ℝ → ℝ) = fun y ↦ F (p, y) := funext (hD p hp)
    rw [he]
    exact deriv_pos_of_monotone_left_inverse ((hFs p hp).differentiable (by simp))
      ((hGs p hp).differentiable (by simp)) (hGF p hp) hmono.monotone y

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/RelativeIntervalDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/VerticalInterpolation.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_vertical_interpolation_diffeomorphs
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P × ℝ → ℝ} {β : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hβ : ContDiff ℝ ∞ β)
    (hβrange : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hfpos : ∀ p y, 0 < deriv (fun y ↦ f (p, y)) y)
    (hfixed : ∀ p y, y ≤ a ∨ b ≤ y → f (p, y) = y) :
    ∃ K : P → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : P × ℂ ↦ K q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : P × ℂ ↦ (K q.1).symm q.2) ∧
      ∀ p,
        (∀ z : ℂ, K p z = (z.re : ℂ) +
          ((1 - β z.re) * z.im + β z.re * f (p, z.im)) • Complex.I) ∧
        ∀ u w : ℝ, BijOn (K p) (Complex.reProdIm (Icc u w) (Icc a b))
          (Complex.reProdIm (Icc u w) (Icc a b)) := by
  let F : (P × ℝ) × ℝ → ℝ := fun q ↦ f (q.1.1, q.2)
  let B : P × ℝ → ℝ := fun q ↦ β q.2
  obtain ⟨D, hD, hDi, hprop⟩ := exists_diffeomorph_intervalInterpolation
    (S := univ) isOpen_univ (f := F) (β := B) (a := a) (b := b)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
    (hβ.comp contDiff_snd).contDiffOn (fun p _ ↦ hβrange p.2)
    (fun p _ y ↦ hfpos p.1 y) (fun p _ y hy ↦ hfixed p.1 y hy)
  have hDs : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ ↦ D q.1 q.2) :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hD)
  have hDis : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ ↦ (D q.1).symm q.2) :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hDi)
  let A : P × ℂ → ℂ := fun q ↦ (q.2.re : ℂ) + D (q.1, q.2.re) q.2.im • Complex.I
  let R : P × ℂ → ℂ := fun q ↦ (q.2.re : ℂ) + (D (q.1, q.2.re)).symm q.2.im • Complex.I
  have hcoords : ContDiff ℝ ∞ (fun q : P × ℂ ↦ ((q.1, q.2.re), q.2.im)) :=
    (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd)
  have hreal : ContDiff ℝ ∞ (fun q : P × ℂ ↦ (q.2.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ A := hreal.add ((hDs.comp hcoords).smul contDiff_const)
  have hR : ContDiff ℝ ∞ R := hreal.add ((hDis.comp hcoords).smul contDiff_const)
  have hAre (p : P) (z : ℂ) : (A (p, z)).re = z.re := by simp [A, Complex.real_smul]
  have hAim (p : P) (z : ℂ) : (A (p, z)).im = D (p, z.re) z.im := by simp [A, Complex.real_smul]
  have hRre (p : P) (z : ℂ) : (R (p, z)).re = z.re := by simp [R, Complex.real_smul]
  have hRim (p : P) (z : ℂ) : (R (p, z)).im = (D (p, z.re)).symm z.im := by simp [R, Complex.real_smul]
  have hRA (p : P) (z : ℂ) : R (p, A (p, z)) = z := by
    apply Complex.ext
    · rw [hRre, hAre]
    · rw [hRim, hAre, hAim, Diffeomorph.symm_apply_apply]
  have hAR (p : P) (z : ℂ) : A (p, R (p, z)) = z := by
    apply Complex.ext
    · rw [hAre, hRre]
    · rw [hAim, hRre, hRim, Diffeomorph.apply_symm_apply]
  let K (p : P) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toEquiv :=
        { toFun := fun z ↦ A (p, z)
          invFun := fun z ↦ R (p, z)
          left_inv := hRA p
          right_inv := hAR p }
      contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hR.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨K, hA, hR, fun p ↦ ⟨fun z ↦ ?_, fun u w ↦ ?_⟩⟩
  · change A (p, z) = _
    dsimp only [A]
    rw [(hprop (p, z.re) (mem_univ _)).1]
    rfl
  · have hmap : MapsTo (fun z ↦ A (p, z)) (Complex.reProdIm (Icc u w) (Icc a b))
        (Complex.reProdIm (Icc u w) (Icc a b)) := by
      intro z hz
      change (A (p, z)).re ∈ Icc u w ∧ (A (p, z)).im ∈ Icc a b
      rw [hAre, hAim]
      exact ⟨hz.1, (hprop (p, z.re) (mem_univ _)).2.2.1.mapsTo hz.2⟩
    refine ⟨hmap, (K p).injective.injOn, fun z hz ↦ ?_⟩
    refine ⟨R (p, z), ?_, hAR p z⟩
    change (R (p, z)).re ∈ Icc u w ∧ (R (p, z)).im ∈ Icc a b
    rw [hRre, hRim]
    refine ⟨hz.1, ?_⟩
    obtain ⟨y, hy, he⟩ := (hprop (p, z.re) (mem_univ _)).2.2.1.surjOn hz.2
    rw [← he, Diffeomorph.symm_apply_apply]
    exact hy

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/VerticalInterpolation.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantSegmentFlow.lean ======
section


noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem integralCurve_eq_translation_in_constant_halfSpace_of_endpoints
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : E → E} (hv : ContDiff ℝ ∞ v) (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ}
    (hfixed : ∀ x, b ≤ ℓ x → v x = c)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (v (γ t)) t) (s t : ℝ)
    (ht : b ≤ ℓ (γ t)) (hend : b ≤ ℓ (γ t + (s - t) • c)) :
    γ s = γ t + (s - t) • c := by
  let η : ℝ → E := fun r ↦ γ (t + r * (s - t))
  let ξ : ℝ → E := fun r ↦ γ t + (r * (s - t)) • c
  let w : E → E := fun x ↦ (s - t) • v x
  have hw : ContDiff ℝ ∞ w := contDiff_const.smul hv
  have hη (r : ℝ) : HasDerivAt η (w (η r)) r := by
    simpa only [η, w, Function.comp_def, mul_one, one_mul, zero_add, id_eq] using
      (hγ (t + r * (s - t))).scomp r
        (((hasDerivAt_id r).mul_const (s - t)).const_add t)
  have hξmem (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : b ≤ ℓ (ξ r) := by
    have he : ℓ (ξ r) = (1 - r) * ℓ (γ t) + r * ℓ (γ t + (s - t) • c) := by
      simp only [ξ, map_add, map_smul, smul_eq_mul]
      ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ht),
      mul_nonneg hr.1 (sub_nonneg.mpr hend)]
  have hξ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt ξ (w (ξ r)) r := by
    rw [show w (ξ r) = (s - t) • c from congrArg ((s - t) • ·) (hfixed _ (hξmem r hr))]
    simpa only [ξ, one_mul, id_eq] using
      ((((hasDerivAt_id r).mul_const (s - t)).smul_const c).const_add (γ t))
  have he := DifferentialGeometry.Analysis.ODE.Flow.orbit_unique_Icc hw
    (a := 0) (b := 1) (fun r _ ↦ (hη r).hasDerivWithinAt)
    (fun r hr ↦ (hξ r hr).hasDerivWithinAt) (by simp [η, ξ])
  simpa only [η, ξ, one_mul, add_sub_cancel] using he ⟨zero_le_one, le_rfl⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantSegmentFlow.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SmoothLeftEdgeCoordinates.lean ======
section


open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_leftEdge_coordinates
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2)) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1) :
    ∃ R : P × ℂ → ℝ × ℝ,
      ContDiffOn ℝ ∞ R (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ∀ p ∈ S, ∀ z : ℂ, z.re ∈ Icc 0 1 → z.im ∈ Icc 0 1 →
        (R (p, z)).1 ∈ Icc 0 1 ∧ 0 ≤ (R (p, z)).2 ∧
        φ p (R (p, z)).2 ((R (p, z)).1 • Complex.I) = z ∧
        ∀ y t, φ p t (y • Complex.I) = z → (y, t) = R (p, z) := by
  let Q : Set (P × ℂ) := S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)
  let H : (P × ℂ) × ℝ → ℝ := fun q ↦ (φ q.1.1 q.2 q.1.2).re
  have hH : ContDiff ℝ ∞ H := Complex.reCLM.contDiff.comp
    (hφ.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))
  have hvs (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hcoords (q : P × ℂ) (hq : q ∈ Q) :=
    exists_leftEdge_flow_coordinates (φ q.1) (hvs q.1) (hnz q.1 hq.1)
      (hderiv q.1 hq.1) (hfixed q.1 hq.1) hq.2.1 hq.2.2
  have hback (p : P) (z : ℂ) (y t : ℝ) (he : φ p t (y • Complex.I) = z) :
      φ p (-t) z = y • Complex.I := by
    rw [← he, ← (φ p).map_add, neg_add_cancel, (φ p).map_zero_apply]
  have hunique (q : P × ℂ) (hq : q ∈ Q) : ∃! t : ℝ, H (q, t) = 0 := by
    obtain ⟨y, _, t, _, he, _⟩ := hcoords q hq
    have ht : H (q, -t) = 0 := by
      dsimp only [H]
      rw [hback q.1 q.2 y t he]
      simp [Complex.real_smul]
    refine ⟨-t, ht, fun s hs ↦ ?_⟩
    exact eq_of_integralCurve_constant_incoming_halfSpace_crossings (hvs q.1)
      Complex.reCLM (1 : ℂ) (by simp)
      (fun z hz ↦ hfixed q.1 hq.1 z (Or.inl hz)) (hderiv q.1 hq.1 q.2) hs ht
  have htrans (q : P × ℂ) (hq : q ∈ Q) (t : ℝ) (ht : H (q, t) = 0) :
      fderiv ℝ H (q, t) (0, 1) ≠ 0 := by
    have hd : HasDerivAt (fun t ↦ H (q, t)) (1 : ℝ) t := by
      have hd' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv q.1 hq.1 q.2 t)
      simpa only [H, Function.comp_def,
        hfixed q.1 hq.1 _ (Or.inl ht.le), Complex.reCLM_apply, Complex.one_re] using hd'
    have hdf : HasDerivAt (fun t ↦ H (q, t)) (fderiv ℝ H (q, t) (0, 1)) t :=
      (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))
    exact (hdf.unique hd).trans_ne one_ne_zero
  obtain ⟨θ, hθ, _, hθunique⟩ := exists_contDiffOn_transverse_hittingTime
    (V := univ) isOpen_univ (subset_univ Q) hH.contDiffOn contDiffOn_const hunique htrans
  let R : P × ℂ → ℝ × ℝ := fun q ↦ ((φ q.1 (θ q) q.2).im, -θ q)
  have hR : ContDiffOn ℝ ∞ R Q :=
    (Complex.imCLM.contDiff.comp_contDiffOn
      (hφ.comp_contDiffOn (contDiffOn_fst.prodMk (hθ.prodMk contDiffOn_snd)))).prodMk hθ.neg
  refine ⟨R, hR, fun p hp z hzre hzim ↦ ?_⟩
  have hq : (p, z) ∈ Q := ⟨hp, hzre, hzim⟩
  obtain ⟨y, hy, t, ht, he, huniq⟩ := hcoords (p, z) hq
  have hroot : H ((p, z), -t) = 0 := by
    dsimp only [H]
    rw [hback p z y t he]
    simp [Complex.real_smul]
  have hθeq : θ (p, z) = -t := (hθunique (p, z) hq (-t) hroot).symm
  have hReq : R (p, z) = (y, t) := by
    dsimp only [R]
    rw [hθeq, hback p z y t he]
    simp [Complex.real_smul]
  rw [hReq]
  refine ⟨hy, ht, he, fun y' t' he' ↦ ?_⟩
  exact Prod.ext (huniq y' t' he').1 (huniq y' t' he').2

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SmoothLeftEdgeCoordinates.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareOrbitStrip.lean ======
section


open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem mem_square_iff_time_mem_Icc
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {y T : ℝ} (hy : y ∈ Icc 0 1) (hT : (φ T (y • Complex.I)).re = 1) (t : ℝ) :
    φ t (y • Complex.I) ∈ Complex.reProdIm (Icc 0 1) (Icc 0 1) ↔ t ∈ Icc 0 T := by
  let γ : ℝ → ℂ := fun t ↦ φ t (y • Complex.I)
  have hγ (t : ℝ) : HasDerivAt γ (v (γ t)) t := hderiv (y • Complex.I) t
  have hright (z : ℂ) (hz : 1 ≤ z.re) : v z = 1 := hfixed z (Or.inr (Or.inl hz))
  have hrealray {s r : ℝ} (hs : 1 ≤ (γ s).re) (hr : 0 ≤ r) :
      (γ (s + r)).re = (γ s).re + r := by
    have he := integralCurve_eq_translation_in_constant_halfSpace hv Complex.reCLM (1 : ℂ)
      (by simp) hright hγ hs hr
    simpa [Complex.real_smul] using congrArg Complex.re he
  constructor
  · intro hz
    obtain ⟨u, _, s, hs, _, huniq⟩ := exists_leftEdge_flow_coordinates φ hv hnz hderiv hfixed
      hz.1 hz.2
    have hts : t = s := (huniq y t rfl).2
    refine ⟨hts ▸ hs, ?_⟩
    by_contra ht
    have he := hrealray hT.ge (sub_nonneg.mpr (lt_of_not_ge ht).le)
    rw [add_sub_cancel] at he
    have hzre : (γ t).re ≤ 1 := hz.1.2
    linarith [hzre]
  · intro ht
    have hleft : 0 ≤ (γ t).re :=
      le_of_integralCurve_constant_incoming_halfSpace hv Complex.reCLM (1 : ℂ)
        (by simp) (fun z hz ↦ hfixed z (Or.inl hz)) hγ
        (by simp [γ, Complex.real_smul]) ht.1
    have hupper : (γ t).re ≤ 1 := by
      by_contra hu
      have he := hrealray (lt_of_not_ge hu).le (sub_nonneg.mpr ht.2)
      rw [add_sub_cancel] at he
      linarith [ht.2]
    have hlo := le_iff_of_integralCurve_constant_hyperplane (hv.of_le (by simp))
      (-Complex.imCLM) 1 (by simp) (b := 0)
      (fun z hz ↦ hfixed z (Or.inr (Or.inr (Or.inl (by simpa using hz.ge))))) hγ t 0
    have hhi := le_iff_of_integralCurve_constant_hyperplane (hv.of_le (by simp))
      Complex.imCLM 1 (by simp) (b := 1)
      (fun z hz ↦ hfixed z (Or.inr (Or.inr (Or.inr hz.ge)))) hγ t 0
    refine ⟨⟨hleft, hupper⟩, ?_, ?_⟩
    · simpa [γ] using hlo.mpr (by simpa [γ, Complex.real_smul] using hy.1)
    · exact hhi.mpr (by simpa [γ, Complex.real_smul] using hy.2)

theorem bijOn_leftEdge_flow_strip
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {τ : ℝ → ℝ} (hexit : ∀ y ∈ Icc (0 : ℝ) 1, (φ (τ y) (y • Complex.I)).re = 1) :
    BijOn (fun p : ℝ × ℝ ↦ φ p.2 (p.1 • Complex.I))
      {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (τ p.1)}
      (Complex.reProdIm (Icc 0 1) (Icc 0 1)) := by
  refine ⟨fun p hp ↦ (mem_square_iff_time_mem_Icc φ hv hnz hderiv hfixed hp.1
      (hexit p.1 hp.1) p.2).mpr hp.2,
    (injective_leftEdge_flow_coordinates φ hv hderiv (fun z hz ↦ hfixed z (Or.inl hz))).injOn, ?_⟩
  intro z hz
  obtain ⟨y, hy, t, _, he, _⟩ := exists_leftEdge_flow_coordinates φ hv hnz hderiv hfixed hz.1 hz.2
  refine ⟨(y, t), ⟨hy, ?_⟩, he⟩
  exact (mem_square_iff_time_mem_Icc φ hv hnz hderiv hfixed hy (hexit y hy) t).mp (he.symm ▸ hz)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareOrbitStrip.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowReparametrization.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

def leftEdgeSquareMap {P : Type*} (φ : P → _root_.Flow ℝ ℂ) (τ : P × ℝ → ℝ)
    (D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞) (q : P × ℂ) : ℂ :=
  φ q.1 (D (τ (q.1, q.2.im)) q.2.re) (q.2.im • Complex.I)

theorem exists_smooth_inverse_leftEdgeSquareMap
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2)) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1)
    {τ : P × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, (φ p (τ (p, y)) (y • Complex.I)).re = 1)
    (D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞)
    (hD : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ D q.1 q.2) (Ioi 0 ×ˢ univ))
    (hDi : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (D q.1).symm q.2) (Ioi 0 ×ˢ univ))
    (hDmap : ∀ r : ℝ, 0 < r → BijOn (D r) (Icc 0 1) (Icc 0 r)) :
    ∃ G : P × ℂ → ℂ,
      ContDiffOn ℝ ∞ (leftEdgeSquareMap φ τ D)
        (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ContDiffOn ℝ ∞ G (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ∀ p ∈ S,
        MapsTo (fun z ↦ leftEdgeSquareMap φ τ D (p, z))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        MapsTo (fun z ↦ G (p, z))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        (∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), G (p, leftEdgeSquareMap φ τ D (p, z)) = z) ∧
        ∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), leftEdgeSquareMap φ τ D (p, G (p, z)) = z := by
  let K : Set ℂ := Complex.reProdIm (Icc 0 1) (Icc 0 1)
  let Q : Set (P × ℂ) := S ×ˢ K
  let F := leftEdgeSquareMap φ τ D
  have hvs (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have htime : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ τ (q.1, q.2.im)) Q :=
    hτ.comp (contDiffOn_fst.prodMk (Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun q hq ↦ ⟨hq.1, hq.2.2⟩)
  have hchange : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ D (τ (q.1, q.2.im)) q.2.re) Q :=
    hD.comp (htime.prodMk (Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun q hq ↦ ⟨hτpos q.1 hq.1 q.2.im hq.2.2, mem_univ _⟩)
  have hF : ContDiffOn ℝ ∞ F Q :=
    hφ.comp_contDiffOn (contDiffOn_fst.prodMk (hchange.prodMk
      ((Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_snd).smul contDiffOn_const)))
  have hFmap (p : P) (hp : p ∈ S) : MapsTo (fun z ↦ F (p, z)) K K := by
    intro z hz
    exact (mem_square_iff_time_mem_Icc (φ p) (hvs p) (hnz p hp) (hderiv p hp)
      (hfixed p hp) hz.2 (hexit p hp z.im hz.2) _).mpr
      ((hDmap _ (hτpos p hp z.im hz.2)).mapsTo hz.1)
  obtain ⟨R, hR, hcoords⟩ := exists_smooth_leftEdge_coordinates hv φ hφ hnz hderiv hfixed
  have hlength : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ τ (q.1, (R q).1)) Q :=
    hτ.comp (contDiffOn_fst.prodMk hR.fst)
      (fun q hq ↦ ⟨hq.1, (hcoords q.1 hq.1 q.2 hq.2.1 hq.2.2).1⟩)
  have hX : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ (D (τ (q.1, (R q).1))).symm (R q).2) Q :=
    hDi.comp (hlength.prodMk hR.snd) (fun q hq ↦
      ⟨hτpos q.1 hq.1 _ (hcoords q.1 hq.1 q.2 hq.2.1 hq.2.2).1, mem_univ _⟩)
  let G : P × ℂ → ℂ := fun q ↦
    ((D (τ (q.1, (R q).1))).symm (R q).2 : ℂ) + (R q).1 • Complex.I
  have hG : ContDiffOn ℝ ∞ G Q :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hX).add (hR.fst.smul contDiffOn_const)
  have hGre (q : P × ℂ) : (G q).re = (D (τ (q.1, (R q).1))).symm (R q).2 := by
    simp [G, Complex.real_smul]
  have hGim (q : P × ℂ) : (G q).im = (R q).1 := by simp [G, Complex.real_smul]
  have hDimap (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 r) :
      (D r).symm t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨s, hs, he⟩ := (hDmap r hr).surjOn ht
    rw [← he, (D r).symm_apply_apply]
    exact hs
  refine ⟨G, hF, hG, fun p hp ↦ ⟨hFmap p hp, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hc := hcoords p hp z hz.1 hz.2
    have ht : (R (p, z)).2 ∈ Icc 0 (τ (p, (R (p, z)).1)) :=
      (mem_square_iff_time_mem_Icc (φ p) (hvs p) (hnz p hp) (hderiv p hp)
        (hfixed p hp) hc.1 (hexit p hp _ hc.1) _).mp (hc.2.2.1.symm ▸ hz)
    change (G (p, z)).re ∈ Icc 0 1 ∧ (G (p, z)).im ∈ Icc 0 1
    exact ⟨by rw [hGre]; exact hDimap _ (hτpos p hp _ hc.1) ht, by rw [hGim]; exact hc.1⟩
  · intro z hz
    have hFz := hFmap p hp hz
    have hRF : R (p, F (p, z)) = (z.im, D (τ (p, z.im)) z.re) :=
      ((hcoords p hp (F (p, z)) hFz.1 hFz.2).2.2.2 _ _ rfl).symm
    change G (p, F (p, z)) = z
    dsimp only [G]
    rw [hRF]
    simp only [Diffeomorph.symm_apply_apply]
    apply Complex.ext <;> simp [Complex.real_smul]
  · intro z hz
    change φ p (D (τ (p, (G (p, z)).im)) (G (p, z)).re) ((G (p, z)).im • Complex.I) = z
    rw [hGre, hGim, Diffeomorph.apply_symm_apply]
    exact (hcoords p hp z hz.1 hz.2).2.2.1

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowReparametrization.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowBoundary.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem leftEdgeSquareMap_eq_on_constant_horizontal
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {y : ℝ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ 1 v)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (φ p t z)) t)
    (hfixed : ∀ z : ℂ, z.im = y → v z = 1)
    (hexit : (φ p (τ (p, y)) (y • Complex.I)).re = 1)
    (hDone : D 1 = Diffeomorph.refl 𝓘(ℝ) ℝ ∞) (x : ℝ) :
    leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) = (x : ℂ) + y • Complex.I := by
  have hline (t : ℝ) : φ p t (y • Complex.I) = y • Complex.I + t • (1 : ℂ) := by
    simpa only [_root_.Flow.map_zero, id_eq, sub_zero] using
      integralCurve_eq_translation_on_constant_hyperplane hv Complex.imCLM 1
        (by simp) hfixed (hderiv (y • Complex.I))
        (t := 0) (by simp [Complex.real_smul]) t
  have ht : τ (p, y) = 1 := by
    rw [hline] at hexit
    simpa [Complex.real_smul] using hexit
  simp only [leftEdgeSquareMap, Complex.add_re, Complex.ofReal_re, Complex.smul_re,
    Complex.I_re, smul_eq_mul, mul_zero, add_zero, Complex.add_im, Complex.ofReal_im,
    Complex.smul_im, Complex.I_im, mul_one, zero_add, ht, hDone]
  change φ p x (y • Complex.I) = (x : ℂ) + y • Complex.I
  simpa only [Complex.real_smul, mul_one, add_comm] using hline x

theorem leftEdgeSquareMap_re_eq_one_iff
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {z : ℂ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ w t, HasDerivAt (fun s ↦ φ p s w) (v (φ p t w)) t)
    (hfixed : ∀ w : ℂ, 1 ≤ w.re → v w = 1)
    (hexit : (φ p (τ (p, z.im)) (z.im • Complex.I)).re = 1)
    (hDend : D (τ (p, z.im)) 1 = τ (p, z.im)) :
    (leftEdgeSquareMap φ τ D (p, z)).re = 1 ↔ z.re = 1 := by
  constructor
  · intro h
    have ht := eq_of_integralCurve_constant_halfSpace_crossings hv Complex.reCLM 1
      (by simp) hfixed (hderiv (z.im • Complex.I)) h hexit
    exact (D (τ (p, z.im))).injective (ht.trans hDend.symm)
  · intro hz
    simpa only [leftEdgeSquareMap, hz, hDend] using hexit

def rightEdgeExitMap {P : Type*} (φ : P → _root_.Flow ℝ ℂ) (τ : P × ℝ → ℝ)
    (q : P × ℝ) : ℝ := (φ q.1 (τ q) (q.2 • Complex.I)).im

theorem exists_smooth_inverse_rightEdgeExitMap
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2)) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1)
    {τ : P × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, (φ p (τ (p, y)) (y • Complex.I)).re = 1) :
    ∃ g : P × ℝ → ℝ,
      ContDiffOn ℝ ∞ (rightEdgeExitMap φ τ) (S ×ˢ Icc 0 1) ∧
      ContDiffOn ℝ ∞ g (S ×ˢ Icc 0 1) ∧
      ∀ p ∈ S,
        MapsTo (fun y ↦ rightEdgeExitMap φ τ (p, y)) (Icc 0 1) (Icc 0 1) ∧
        MapsTo (fun y ↦ g (p, y)) (Icc 0 1) (Icc 0 1) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, g (p, rightEdgeExitMap φ τ (p, y)) = y) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, rightEdgeExitMap φ τ (p, g (p, y)) = y) ∧
        ∀ y ∈ Icc (0 : ℝ) 1, (∀ z : ℂ, z.im = y → v (p, z) = 1) →
          rightEdgeExitMap φ τ (p, y) = y ∧ g (p, y) = y := by
  obtain ⟨D, hD, hDi, hDone, hDprop⟩ := exists_smooth_interval_reparametrization_diffeomorph
  have hDend (r : ℝ) (hr : 0 < r) : D r 1 = r := by
    obtain ⟨ε, hε, _, _, _, he⟩ := (hDprop r hr).2.2
    simpa only [add_sub_cancel_left] using he 1 (by linarith)
  obtain ⟨G, hF, hG, hinv⟩ := exists_smooth_inverse_leftEdgeSquareMap hv φ hφ hnz hderiv
    hfixed hτ hτpos hexit D hD hDi (fun r hr ↦ (hDprop r hr).2.1)
  let F := leftEdgeSquareMap φ τ D
  let e : ℝ → ℂ := fun y ↦ 1 + y • Complex.I
  have he (y : ℝ) : (e y).re = 1 ∧ (e y).im = y := by simp [e, Complex.real_smul]
  have hemap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
      e y ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1) := by
    change (e y).re ∈ Icc 0 1 ∧ (e y).im ∈ Icc 0 1
    rw [(he y).1, (he y).2]
    exact ⟨⟨zero_le_one, le_rfl⟩, hy⟩
  have hreconstruct {z : ℂ} (hz : z.re = 1) : e z.im = z := by
    apply Complex.ext
    · exact (he z.im).1.trans hz.symm
    · exact (he z.im).2
  have hFe (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      F (p, e y) = φ p (τ (p, y)) (y • Complex.I) := by
    dsimp only [F, leftEdgeSquareMap]
    rw [(he y).1, (he y).2, hDend _ (hτpos p hp y hy)]
  have hFem (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      F (p, e y) = e (rightEdgeExitMap φ τ (p, y)) := by
    rw [hFe p hp y hy]
    exact (hreconstruct (hexit p hp y hy)).symm
  have hvp (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hGere (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (G (p, e y)).re = 1 := by
    have hGy := (hinv p hp).2.1 (hemap hy)
    apply (leftEdgeSquareMap_re_eq_one_iff (hvp p) (hderiv p hp)
      (fun z hz ↦ hfixed p hp z (Or.inr (Or.inl hz)))
      (hexit p hp _ hGy.2) (hDend _ (hτpos p hp _ hGy.2))).mp
    rw [(hinv p hp).2.2.2 _ (hemap hy)]
    exact (he y).1
  let g : P × ℝ → ℝ := fun q ↦ (G (q.1, e q.2)).im
  have hGe (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      G (p, e y) = e (g (p, y)) := (hreconstruct (hGere p hp y hy)).symm
  have hpair : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (q.1, e q.2)) (S ×ˢ Icc 0 1) :=
    contDiffOn_fst.prodMk (contDiffOn_const.add (contDiffOn_snd.smul contDiffOn_const))
  have hpairmap : MapsTo (fun q : P × ℝ ↦ (q.1, e q.2))
      (S ×ˢ Icc 0 1) (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) :=
    fun q hq ↦ ⟨hq.1, hemap hq.2⟩
  have hforward : ContDiffOn ℝ ∞ (rightEdgeExitMap φ τ) (S ×ˢ Icc 0 1) := by
    apply (Complex.imCLM.contDiff.comp_contDiffOn (hF.comp hpair hpairmap)).congr
    intro q hq
    exact congrArg Complex.im (hFe q.1 hq.1 q.2 hq.2).symm
  have hg : ContDiffOn ℝ ∞ g (S ×ˢ Icc 0 1) :=
    Complex.imCLM.contDiff.comp_contDiffOn (hG.comp hpair hpairmap)
  refine ⟨g, hforward, hg, fun p hp ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    have hm := ((hinv p hp).1 (hemap hy)).2
    change (F (p, e y)).im ∈ Icc 0 1 at hm
    rw [hFe p hp y hy] at hm
    exact hm
  · intro y hy
    exact ((hinv p hp).2.1 (hemap hy)).2
  · intro y hy
    change (G (p, e (rightEdgeExitMap φ τ (p, y)))).im = y
    rw [← hFem p hp y hy, (hinv p hp).2.2.1 _ (hemap hy)]
    exact (he y).2
  · intro y hy
    have hgy : g (p, y) ∈ Icc (0 : ℝ) 1 := ((hinv p hp).2.1 (hemap hy)).2
    have hf := (hinv p hp).2.2.2 _ (hemap hy)
    change F (p, G (p, e y)) = e y at hf
    rw [hGe p hp y hy, hFe p hp _ hgy] at hf
    exact (congrArg Complex.im hf).trans (he y).2
  · intro y hy hline
    have hf : F (p, e y) = e y :=
      leftEdgeSquareMap_eq_on_constant_horizontal ((hvp p).of_le (by simp)) (hderiv p hp)
        hline (hexit p hp y hy) hDone 1
    have heq : rightEdgeExitMap φ τ (p, y) = y := by
      rw [hFe p hp y hy] at hf
      exact (congrArg Complex.im hf).trans (he y).2
    refine ⟨heq, ?_⟩
    have hi := (hinv p hp).2.2.1 _ (hemap hy)
    change G (p, F (p, e y)) = e y at hi
    rw [hf] at hi
    exact (congrArg Complex.im hi).trans (he y).2

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowBoundaryStrips.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem leftEdgeSquareMap_eq_on_left_strip
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {δ ε x y : ℝ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hδ : 0 ≤ δ)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (φ p t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ δ → v z = 1)
    (hDlower : ∀ u ≤ ε, D (τ (p, y)) u = u) (hxε : x ≤ ε) (hxδ : x ≤ δ) :
    leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) = (x : ℂ) + y • Complex.I := by
  have he := integralCurve_eq_translation_in_constant_halfSpace_of_endpoints
    hv (-Complex.reCLM) 1 (b := -δ)
    (fun z hz ↦ hfixed z (by simpa only [neg_apply, neg_le_neg_iff, Complex.reCLM_apply] using hz))
    (hderiv (y • Complex.I)) x 0
    (by simpa [Complex.real_smul] using hδ)
    (by simpa [Complex.real_smul] using hxδ)
  have hflow : φ p x (y • Complex.I) = (x : ℂ) + y • Complex.I := by
    simpa [Complex.real_smul, add_comm] using he
  simpa [leftEdgeSquareMap, Complex.real_smul, hDlower x hxε] using hflow

theorem leftEdgeSquareMap_eq_on_right_strip
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {δ ε x y : ℝ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hδ : 0 ≤ δ)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (φ p t z)) t)
    (hfixed : ∀ z : ℂ, 1 - δ ≤ z.re → v z = 1)
    (hexit : (φ p (τ (p, y)) (y • Complex.I)).re = 1)
    (hDupper : ∀ u, 1 - ε ≤ u → D (τ (p, y)) u = u + τ (p, y) - 1)
    (hxε : 1 - ε ≤ x) (hxδ : 1 - δ ≤ x) :
    leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) =
      (x : ℂ) + rightEdgeExitMap φ τ (p, y) • Complex.I := by
  have he := integralCurve_eq_translation_in_constant_halfSpace_of_endpoints
    hv Complex.reCLM 1 (b := 1 - δ) hfixed (hderiv (y • Complex.I))
    (x + τ (p, y) - 1) (τ (p, y))
    (by change 1 - δ ≤ (φ p (τ (p, y)) (y • Complex.I)).re; rw [hexit]; linarith)
    (by simp only [map_add, map_smul, Complex.reCLM_apply, Complex.one_re, smul_eq_mul, mul_one, hexit]; linarith)
  have hflow : φ p (x + τ (p, y) - 1) (y • Complex.I) =
      (x : ℂ) + rightEdgeExitMap φ τ (p, y) • Complex.I := by
    rw [he]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one,
        hexit, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
      ring
    · simp [rightEdgeExitMap, Complex.real_smul]
  simpa [leftEdgeSquareMap, Complex.real_smul, hDupper x hxε] using hflow

theorem exists_reparametrization_with_uniform_square_strips
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    {S : Set P} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → v (p, z) = 1)
    {τ : P × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, (φ p (τ (p, y)) (y • Complex.I)).re = 1) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ D q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (D q.1).symm q.2) (Ioi 0 ×ˢ univ) ∧
      D 1 = Diffeomorph.refl 𝓘(ℝ) ℝ ∞ ∧
      (∀ r : ℝ, 0 < r → BijOn (D r) (Icc 0 1) (Icc 0 r)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ε ≤ δ ∧ ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1,
        (∀ x ≤ ε, leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) =
          (x : ℂ) + y • Complex.I) ∧
        (∀ x, 1 - ε ≤ x → leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) =
          (x : ℂ) + rightEdgeExitMap φ τ (p, y) • Complex.I) ∧
        ∀ x : ℝ, y ≤ δ ∨ 1 - δ ≤ y →
          leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) = (x : ℂ) + y • Complex.I := by
  obtain ⟨D, hD, hDi, hDone, hprop, huniform⟩ := exists_smooth_interval_diffeomorphs_uniform_ends
  let K := τ '' (S ×ˢ Icc 0 1)
  have hK : IsCompact K := (hS.prod isCompact_Icc).image_of_continuousOn hτ.continuousOn
  have hKpos : K ⊆ Ioi 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hτpos q.1 hq.1 q.2 hq.2
  obtain ⟨η, hη, hηhalf, hends⟩ := huniform K hK hKpos
  let ε := min η δ
  have hε : 0 < ε := lt_min hη hδ
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  have hvp (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨D, hD, hDi, hDone, fun r hr ↦ (hprop r hr).2.1,
    ε, hε, hεη.trans_lt hηhalf, hεδ, fun p hp y hy ↦ ?_⟩
  have hlength : τ (p, y) ∈ K := mem_image_of_mem _ ⟨hp, hy⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hyedge ↦ ?_⟩
  · exact leftEdgeSquareMap_eq_on_left_strip (hvp p) hδ.le (hderiv p hp)
      (fun z hz ↦ hfixed p hp z (Or.inl hz)) (hends _ hlength).2.1
      (hx.trans hεη) (hx.trans hεδ)
  · exact leftEdgeSquareMap_eq_on_right_strip (hvp p) hδ.le (hderiv p hp)
      (fun z hz ↦ hfixed p hp z (Or.inr (Or.inl hz))) (hexit p hp y hy)
      (hends _ hlength).2.2 (by linarith) (by linarith)
  · apply leftEdgeSquareMap_eq_on_constant_horizontal ((hvp p).of_le (by simp))
      (hderiv p hp) _ (hexit p hp y hy) hDone x
    intro z hz
    apply hfixed p hp z
    rcases hyedge with hyedge | hyedge
    · exact Or.inr (Or.inr (Or.inl (hz ▸ hyedge)))
    · exact Or.inr (Or.inr (Or.inr (hz ▸ hyedge)))

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareFlowBoundaryStrips.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/RelativeSquareFlow.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_boundary_fixed_square_reconstruction
    {v : ℝ × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : ℝ → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2))
    {δ : ℝ} (hδ : 0 < δ)
    (hnz : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z t,
      HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
      z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → v (p, z) = 1)
    {τ : ℝ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Icc 0 1 ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (φ p (τ (p, y)) (y • Complex.I)).re = 1) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      D 1 = Diffeomorph.refl 𝓘(ℝ) ℝ ∞ ∧ ∃ F G : ℝ × ℂ → ℂ,
      ContDiffOn ℝ ∞ F (univ ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ContDiffOn ℝ ∞ G (univ ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      (∀ i : ℝ, i = 0 ∨ i = 1 →
        (∀ y ∈ Icc (0 : ℝ) 1, rightEdgeExitMap φ τ (i, y) = y) →
        ∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1),
          F (i, z) = leftEdgeSquareMap φ τ D (i, z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ p : ℝ,
        MapsTo (fun z ↦ F (p, z)) (Complex.reProdIm (Icc 0 1) (Icc 0 1))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        MapsTo (fun z ↦ G (p, z)) (Complex.reProdIm (Icc 0 1) (Icc 0 1))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        (∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), G (p, F (p, z)) = z) ∧
        (∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), F (p, G (p, z)) = z) ∧
        ∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1),
          z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im →
            F (p, z) = z ∧ G (p, z) = z := by
  let Q : Set ℂ := Complex.reProdIm (Icc 0 1) (Icc 0 1)
  have hunit (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (z : ℂ)
      (hz : z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im) : v (p, z) = 1 := by
    apply hfixed p hp z
    rcases hz with hz | hz | hz | hz
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  obtain ⟨D, hD, hDi, hDone, hDmap, η, hη, hηhalf, hηδ, hstrips⟩ :=
    exists_reparametrization_with_uniform_square_strips hv φ isCompact_Icc hδ hderiv hfixed hτ hτpos hexit
  obtain ⟨J, hA, hJ, hAJ⟩ := exists_smooth_inverse_leftEdgeSquareMap hv φ hφ hnz hderiv
    hunit hτ hτpos hexit D hD hDi hDmap
  let A := leftEdgeSquareMap φ τ D
  obtain ⟨g, hgplus, hg, hgprop⟩ := exists_smooth_inverse_rightEdgeExitMap hv φ hφ hnz hderiv
    hunit hτ hτpos hexit
  have hgfix (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
      (he : y ≤ δ ∨ 1 - δ ≤ y) : rightEdgeExitMap φ τ (p, y) = y ∧ g (p, y) = y := by
    apply (hgprop p hp).2.2.2.2 y hy
    intro z hz
    apply hfixed p hp z
    rcases he with he | he
    · exact Or.inr (Or.inr (Or.inl (hz ▸ he)))
    · exact Or.inr (Or.inr (Or.inr (hz ▸ he)))
  obtain ⟨E, hE, hEi, hEprop⟩ := exists_diffeomorph_extension_of_interval_family
    (a := 0) (b := 1) (ε := δ) (by norm_num) hδ hg hgplus
    (fun p hp ↦ (hgprop p hp).2.1) (fun p hp ↦ (hgprop p hp).1)
    (fun p hp ↦ (hgprop p hp).2.2.2.1) (fun p hp ↦ (hgprop p hp).2.2.1)
    (fun p hp y hy he ↦ (hgfix p hp y hy (by simpa only [zero_add] using he)).symm)
  let κ := Real.smoothTransition
  have hκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff
  have hκrange (p : ℝ) : κ p ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩
  let f : ℝ × ℝ → ℝ := fun q ↦ E (κ q.1) q.2
  have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp
    (hE.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q _ ↦ ⟨hκrange q.1, mem_univ _⟩))
  have hfpos (p y : ℝ) : 0 < deriv (fun y ↦ f (p, y)) y := (hEprop _ (hκrange p)).2.2.2 y
  have hfid (p y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) : f (p, y) = y := by
    rw [show f (p, y) = extendIntervalById 0 1 g (κ p, y) from (hEprop _ (hκrange p)).1 y]
    by_cases hi : y ∈ Icc (0 : ℝ) 1
    · rw [extendIntervalById, ite_eq_left hi]
      exact (hgfix _ (hκrange p) y hi (hy.imp (fun h ↦ by linarith) (fun h ↦ by linarith))).2
    · exact ite_eq_right hi
  let ε : ℝ := min η (1 / 4)
  have hε : 0 < ε := lt_min hη (by norm_num)
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε ≤ δ := hεη.trans hηδ
  have hεquarter : ε ≤ 1 / 4 := min_le_right _ _
  let β : ℝ → ℝ := fun x ↦ Real.smoothTransition ((x - (1 - 2 * ε)) / ε)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ε)
  have hβrange (x : ℝ) : β x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβzero (x : ℝ) (hx : x ≤ ε) : β x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hβone (x : ℝ) (hx : 1 - ε ≤ x) : β x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith))
  obtain ⟨K, hK, hKi, hKprop⟩ := exists_vertical_interpolation_diffeomorphs hf hβ hβrange hfpos hfid
  have hKmap (p : ℝ) : BijOn (K p) Q Q := (hKprop p).2 0 1
  have hKimap (p : ℝ) : MapsTo (K p).symm Q Q := by
    intro z hz
    obtain ⟨w, hw, he⟩ := (hKmap p).surjOn hz
    rw [← he, Diffeomorph.symm_apply_apply]
    exact hw
  let F : ℝ × ℂ → ℂ := fun q ↦ K q.1 (A (κ q.1, q.2))
  let G : ℝ × ℂ → ℂ := fun q ↦ J (κ q.1, (K q.1).symm q.2)
  have hAflat : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ A (κ q.1, q.2)) (univ ×ˢ Q) :=
    hA.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq ↦ ⟨hκrange q.1, hq.2⟩)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ Q) :=
    hK.comp_contDiffOn (contDiffOn_fst.prodMk hAflat)
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ Q) :=
    hJ.comp ((hκ.comp contDiff_fst).contDiffOn.prodMk hKi.contDiffOn)
      (fun q hq ↦ ⟨hκrange q.1, hKimap q.1 hq.2⟩)
  have hFG (p : ℝ) (z : ℂ) (hz : z ∈ Q) : F (p, G (p, z)) = z := by
    change K p (leftEdgeSquareMap φ τ D (κ p, J (κ p, (K p).symm z))) = z
    rw [(hAJ _ (hκrange p)).2.2.2 _ (hKimap p hz), Diffeomorph.apply_symm_apply]
  have hGF (p : ℝ) (z : ℂ) (hz : z ∈ Q) : G (p, F (p, z)) = z := by
    change J (κ p, (K p).symm (K p (A (κ p, z)))) = z
    rw [Diffeomorph.symm_apply_apply]
    exact (hAJ _ (hκrange p)).2.2.1 z hz
  have hrepr (z : ℂ) : (z.re : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hKfix (p : ℝ) (z : ℂ) (he : f (p, z.im) = z.im) : K p z = z := by
    rw [(hKprop p).1, he]
    have hs : (1 - β z.re) * z.im + β z.re * z.im = z.im := by ring
    rw [hs]
    exact hrepr z
  have hboundary (p : ℝ) (z : ℂ) (hz : z ∈ Q)
      (he : z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im) : F (p, z) = z := by
    have hstrip := hstrips (κ p) (hκrange p) z.im hz.2
    have hAy : z.im ∈ Icc (0 : ℝ) 1 := hz.2
    rcases he with he | he | he | he
    · have ha : A (κ p, z) = z := by simpa only [hrepr] using hstrip.1 z.re (he.trans hεη)
      change K p (A (κ p, z)) = z
      rw [ha, (hKprop p).1, hβzero z.re he]
      simp
    · have ha : A (κ p, z) = (z.re : ℂ) + rightEdgeExitMap φ τ (κ p, z.im) • Complex.I := by
        simpa only [hrepr] using hstrip.2.1 z.re (by linarith)
      have hyplus := (hgprop _ (hκrange p)).1 hAy
      have heinv : f (p, rightEdgeExitMap φ τ (κ p, z.im)) = z.im := by
        rw [show f (p, rightEdgeExitMap φ τ (κ p, z.im)) =
          extendIntervalById 0 1 g (κ p, rightEdgeExitMap φ τ (κ p, z.im)) from
            (hEprop _ (hκrange p)).1 _]
        rw [extendIntervalById, ite_eq_left hyplus]
        exact (hgprop _ (hκrange p)).2.2.1 z.im hAy
      change K p (A (κ p, z)) = z
      rw [ha, (hKprop p).1]
      simp [Complex.real_smul, hβone z.re he, heinv]
    · have hyedge : z.im ≤ δ ∨ 1 - δ ≤ z.im := Or.inl (he.trans hεδ)
      have ha : A (κ p, z) = z := by simpa only [hrepr] using hstrip.2.2 z.re hyedge
      change K p (A (κ p, z)) = z
      rw [ha]
      apply hKfix
      rw [show f (p, z.im) = extendIntervalById 0 1 g (κ p, z.im) from (hEprop _ (hκrange p)).1 _]
      rw [extendIntervalById, ite_eq_left hAy]
      exact (hgfix _ (hκrange p) z.im hAy hyedge).2
    · have hyedge : z.im ≤ δ ∨ 1 - δ ≤ z.im := Or.inr (by linarith)
      have ha : A (κ p, z) = z := by simpa only [hrepr] using hstrip.2.2 z.re hyedge
      change K p (A (κ p, z)) = z
      rw [ha]
      apply hKfix
      rw [show f (p, z.im) = extendIntervalById 0 1 g (κ p, z.im) from (hEprop _ (hκrange p)).1 _]
      rw [extendIntervalById, ite_eq_left hAy]
      exact (hgfix _ (hκrange p) z.im hAy hyedge).2
  refine ⟨D, hDone, F, G, hF, hG, ?_, ε, hε, by linarith, fun p ↦ ?_⟩
  · intro i hi hexitid z _
    have hκi : κ i = i := by rcases hi with rfl | rfl <;> simp [κ]
    have hfi (y : ℝ) : f (i, y) = y := by
      rw [show f (i, y) = extendIntervalById 0 1 g (κ i, y) from (hEprop _ (hκrange i)).1 y, hκi]
      by_cases hy : y ∈ Icc (0 : ℝ) 1
      · rw [extendIntervalById, ite_eq_left hy]
        have hip : i ∈ Icc (0 : ℝ) 1 := hκi ▸ hκrange i
        have he := (hgprop i hip).2.2.1 y hy
        rw [hexitid y hy] at he
        exact he
      · exact ite_eq_right hy
    change K i (A (κ i, z)) = A (i, z)
    rw [hκi]
    exact hKfix i _ (hfi _)
  · refine ⟨fun z hz ↦ (hKmap p).mapsTo ((hAJ _ (hκrange p)).1 hz),
      fun z hz ↦ (hAJ _ (hκrange p)).2.1 (hKimap p hz), hGF p, hFG p, fun z hz he ↦ ?_⟩
    have hfz := hboundary p z hz he
    exact ⟨hfz, by have hi := hGF p z hz; rw [hfz] at hi; exact hi⟩

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/RelativeSquareFlow.lean ======
