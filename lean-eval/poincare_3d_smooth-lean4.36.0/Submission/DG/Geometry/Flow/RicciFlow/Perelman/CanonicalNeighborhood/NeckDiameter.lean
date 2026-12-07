-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TransverseCrossingArm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/GoodPointNeckArmFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckDiameter.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckArmNoReturn
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingPath
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CollarDiameter

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TransverseCrossingArm.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]


theorem exists_transversePath_of_neg_pos [T2Space M] {J : RealTimeInterval}
    {S : SolutionOn (I := I3) (M := M) J} {eps : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S eps x t) (a b : MinimizingArm (S.base.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a.length) (hv : v ∈ Icc (0 : ℝ) b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkneg : k < 0) (hlpos : 0 < l) (hk : -k < eps⁻¹) (hl : l < eps⁻¹)
    (hano : ∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ)))
    (hbno : ∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :
    ∃ path : TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      path.intersection = 1 := by
  obtain ⟨path, h1, -⟩ := exists_transversePath_of_opposite_arms neck a b hs hv ha hb
    (mul_neg_of_neg_of_pos hkneg hlpos) (by rw [abs_of_neg hkneg]; exact hk)
    (by rw [abs_of_pos hlpos]; exact hl) hano hbno
  exact ⟨path, h1 hlpos⟩


theorem exists_transversePath_of_pos_neg [T2Space M] {J : RealTimeInterval}
    {S : SolutionOn (I := I3) (M := M) J} {eps : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S eps x t) (a b : MinimizingArm (S.base.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a.length) (hv : v ∈ Icc (0 : ℝ) b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkpos : 0 < k) (hlneg : l < 0) (hk : k < eps⁻¹) (hl : -l < eps⁻¹)
    (hano : ∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ)))
    (hbno : ∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :
    ∃ path : TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      path.intersection = -1 := by
  obtain ⟨path, -, h2⟩ := exists_transversePath_of_opposite_arms neck a b hs hv ha hb
    (mul_neg_of_pos_of_neg hkpos hlneg) (by rw [abs_of_pos hkpos]; exact hk)
    (by rw [abs_of_neg hlneg]; exact hl) hano hbno
  exact ⟨path, h2 hlneg⟩


theorem exists_transversePath_of_far_arms [T2Space M] :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (J : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) J)
      (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S eps x t)
      (a b : MinimizingArm (S.base.metric t) x) (s v : ℝ),
      s ∈ Icc (0 : ℝ) a.length → v ∈ Icc (0 : ℝ) b.length →
      ∀ (p q : Sphere 2) (k l : ℝ),
      a.point s = neck.map (p, k) → b.point v = neck.map (q, l) →
      k * l < 0 → H₀ ≤ |k| → |k| < eps⁻¹ → H₀ ≤ |l| → |l| < eps⁻¹ →
      ∃ path : TransversePath (a.point a.length) (b.point b.length)
          (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
        (path.intersection = 1 ∨ path.intersection = -1) ∧
        (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
        (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) := by
  obtain ⟨H₀, hH₀, hno⟩ := exists_fixed_neck_two_arm_no_return_depth (M := M)
  refine ⟨H₀, hH₀, ?_⟩
  intro J S eps x t neck a b s v hs hv p q k l ha hb hkl hkdeep hk hldeep hl
  obtain ⟨hano, hbno⟩ :=
    hno J S eps x t neck a b s v hs hv p q k l ha hb hkdeep hk hldeep hl
  obtain ⟨path, h1, h2⟩ :=
    exists_transversePath_of_opposite_arms neck a b hs hv ha hb hkl hk hl hano hbno
  refine ⟨path, ?_, hano, hbno⟩
  rcases lt_trichotomy l 0 with hneg | hzero | hpos
  · exact Or.inr (h2 hneg)
  · exfalso
    rw [hzero, mul_zero] at hkl
    exact absurd hkl (lt_irrefl 0)
  · exact Or.inl (h1 hpos)


noncomputable def twoArmNoReturnDepth [T2Space M] : ℝ :=
  Classical.choose (exists_transversePath_of_far_arms (M := M))

theorem twoArmNoReturnDepth_pos [T2Space M] : 0 < twoArmNoReturnDepth (M := M) :=
  (Classical.choose_spec (exists_transversePath_of_far_arms (M := M))).1

theorem twoArmNoReturnDepth_spec [T2Space M]
    {J : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) J} {eps : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S eps x t) (a b : MinimizingArm (S.base.metric t) x) {s v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) a.length) (hv : v ∈ Icc (0 : ℝ) b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkl : k * l < 0) (hk : twoArmNoReturnDepth (M := M) ≤ |k|) (hk' : |k| < eps⁻¹)
    (hl : twoArmNoReturnDepth (M := M) ≤ |l|) (hl' : |l| < eps⁻¹) :
    ∃ path : TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      (path.intersection = 1 ∨ path.intersection = -1) ∧
      (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :=
  (Classical.choose_spec (exists_transversePath_of_far_arms (M := M))).2 J S eps x t neck a b s v
    hs hv p q k l ha hb hkl hk hk' hl hl'

theorem exists_transversePath_of_neck_heights [T2Space M] {J : RealTimeInterval}
    {S : SolutionOn (I := I3) (M := M) J} {alpha : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S (2 * alpha) x t) (a b : MinimizingArm (S.base.metric t) x)
    {s v : ℝ} (hs : s ∈ Set.Ioc 0 a.length) (hv : v ∈ Set.Ioc 0 b.length)
    {p q : Sphere 2} {k l : ℝ}
    (ha : a.point s = neck.map (p, k)) (hb : b.point v = neck.map (q, l))
    (hkl : k * l < 0) (hk : twoArmNoReturnDepth (M := M) ≤ |k|)
    (hk' : |k| < (2 * alpha)⁻¹) (hl : twoArmNoReturnDepth (M := M) ≤ |l|)
    (hl' : |l| < (2 * alpha)⁻¹) :
    ∃ path : TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (univ ×ˢ ({0} : Set ℝ))),
      (path.intersection = 1 ∨ path.intersection = -1) ∧
      (∀ w ∈ Icc s a.length, a.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Icc v b.length, b.point w ∉ neck.map '' (univ ×ˢ ({0} : Set ℝ))) :=
  twoArmNoReturnDepth_spec neck a b ⟨hs.1.le, hs.2⟩ ⟨hv.1.le, hv.2⟩ ha hb hkl hk hk' hl hl'


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TransverseCrossingArm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/GoodPointNeckArmFrontier.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def ArmNeckHeights {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] {D : RealTimeInterval}
    {S : SolutionOn (I := I3) (M := M) D} {alpha : ℝ} {x : M} {t : ℝ}
    (neck : StrongNeck S (2 * alpha) x t) (a b : MinimizingArm (S.base.metric t) x)
    (s v : ℝ) : Prop :=
  ∃ (p q : Sphere 2) (k l : ℝ),
    a.point s = neck.map (p, k) ∧ b.point v = neck.map (q, l) ∧
      k * l < 0 ∧
      twoArmNoReturnDepth (M := M) ≤ |k| ∧ |k| < (2 * alpha)⁻¹ ∧
      twoArmNoReturnDepth (M := M) ≤ |l| ∧ |l| < (2 * alpha)⁻¹

theorem exists_transversePath_of_armNeckHeights {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold I3 ∞ M] [T2Space M]
    {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D} {alpha : ℝ}
    {x : M} {t : ℝ} (neck : StrongNeck S (2 * alpha) x t)
    (a b : MinimizingArm (S.base.metric t) x) {s v : ℝ}
    (hs : s ∈ Set.Ioc 0 a.length) (hv : v ∈ Set.Ioc 0 b.length)
    (h : ArmNeckHeights neck a b s v) :
    ∃ path : TransversePath (a.point a.length) (b.point b.length)
        (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))),
      (path.intersection = 1 ∨ path.intersection = -1) ∧
      (∀ w ∈ Set.Icc s a.length,
        a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
      (∀ w ∈ Set.Icc v b.length,
        b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) := by
  obtain ⟨p, q, k, l, ha, hb, hkl, hk, hk', hl, hl'⟩ := h
  exact exists_transversePath_of_neck_heights neck a b hs hv ha hb hkl hk hk' hl hl'

def GoodPointNeckArmFrontier (kappa alpha theta C epsStar : ℝ) (Lmin Lmax : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
    (o : TangentOrientationSection M) (x : M) (t : ℝ),
    OrientedWitness S o epsStar kappa x t →
    ∀ a b : MinimizingArm (S.base.metric t) x, ∀ s v : ℝ,
      s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
      Real.sqrt (S.scalar t x) * s ∈ Set.Icc Lmin Lmax →
      Real.sqrt (S.scalar t x) * v ∈ Set.Icc Lmin Lmax →
      theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
        metricDistance (S.base.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
      ∃ neck : StrongNeck S (2 * alpha) x t,
        ArmNeckHeights neck a b s v ∧
        (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
          ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
            metricDistance (S.base.metric t) y z ≤ C / Real.sqrt (S.scalar t x))

theorem good_point_neck_separation_of_frontier {kappa alpha theta C epsStar : ℝ}
    {Lmin Lmax : ℝ}
    (h : GoodPointNeckArmFrontier.{u} kappa alpha theta C epsStar Lmin Lmax) :
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) D)
      (o : TangentOrientationSection M) (x : M) (t : ℝ),
      OrientedWitness S o epsStar kappa x t →
      ∀ a b : MinimizingArm (S.base.metric t) x, ∀ s v : ℝ,
        s ∈ Set.Ioc 0 a.length → v ∈ Set.Ioc 0 b.length →
        Real.sqrt (S.scalar t x) * s ∈ Set.Icc Lmin Lmax →
        Real.sqrt (S.scalar t x) * v ∈ Set.Icc Lmin Lmax →
        theta ≤ Real.arccos ((s ^ 2 + v ^ 2 -
          metricDistance (S.base.metric t) (a.point s) (b.point v) ^ 2) / (2 * s * v)) →
        ∃ (neck : StrongNeck S (2 * alpha) x t)
          (path : TransversePath (a.point a.length) (b.point b.length)
            (neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)))),
          (path.intersection = 1 ∨ path.intersection = -1) ∧
          (∀ w ∈ Set.Icc s a.length,
            a.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
          (∀ w ∈ Set.Icc v b.length,
            b.point w ∉ neck.map '' (Set.univ ×ˢ ({0} : Set ℝ))) ∧
          (∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
            ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10) 10),
              metricDistance (S.base.metric t) y z ≤ C / Real.sqrt (S.scalar t x)) := by
  intro M _ _ _ _ _ D S o x t hw a b s v hs hv hsL hvL hang
  obtain ⟨neck, hheights, hdiam⟩ := h M D S o x t hw a b s v hs hv hsL hvL hang
  obtain ⟨path, hsign, hnoA, hnoB⟩ :=
    exists_transversePath_of_armNeckHeights neck a b hs hv hheights
  exact ⟨neck, path, hsign, hnoA, hnoB, hdiam⟩

def NeckCoreDiameterBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) J)
      (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S eps x t),
      ∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
        ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
          riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) y z ≤
            ENNReal.ofReal C

def NeckAxialBound : Prop :=
  ∃ Ax : ℝ, 0 < Ax ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
      (J : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) J)
      (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S eps x t)
      (p : Sphere 2) (k : ℝ), |k| ≤ 10 →
        riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0)
          (neck.map (p, k)) (neck.map (p, 0)) ≤ ENNReal.ofReal Ax

theorem metricDistance_core_le_of_neckCoreDiameterBound
    (h : NeckCoreDiameterBound.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (J : RealTimeInterval) (S : SolutionOn (I := I3) (M := M) J)
        (eps : ℝ) (x : M) (t : ℝ) (neck : StrongNeck S eps x t),
        ∀ y ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
          ∀ z ∈ neck.map '' (Set.univ ×ˢ Set.Icc (-10 : ℝ) 10),
            metricDistance (S.base.metric t) y z ≤ C / Real.sqrt (S.scalar t x) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ J S eps x t neck y hy z hz
  have hb := hbound M J S eps x t neck y hy z hz
  have hscale : riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) y z =
      ENNReal.ofReal (Real.sqrt (S.scalar t x)) *
        riemannianEDistOf (S.base.metric t) y z :=
    edistOf_rescaledMetric_zero S t (S.scalar t x) neck.Q_pos y z
  rw [hscale] at hb
  have hQpos : 0 < Real.sqrt (S.scalar t x) := Real.sqrt_pos.mpr neck.Q_pos
  have hreal : Real.sqrt (S.scalar t x) *
      (riemannianEDistOf (S.base.metric t) y z).toReal ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQpos.le, ENNReal.toReal_ofReal hC.le] at h1
  have hdiv : (riemannianEDistOf (S.base.metric t) y z).toReal ≤
      C / Real.sqrt (S.scalar t x) := by
    rw [le_div_iff₀ hQpos]
    simpa only [mul_comm] using hreal
  simpa only [metricDistance] using hdiv

theorem two_mul_lt_one_div_eleven_of_lt_one_div_fortyfour {a : ℝ} (h : a < 1 / 44) :
    2 * a < 1 / 11 := by
  linarith

theorem ten_lt_inv_two_mul_of_pos_of_lt_one_div_fortyfour {a : ℝ} (ha : 0 < a) (h : a < 1 / 44) :
    10 < (2 * a)⁻¹ := by
  have hpos : 0 < 2 * a := by linarith
  rw [inv_eq_one_div, lt_div_iff₀ hpos]
  linarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/GoodPointNeckArmFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckDiameter.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem collar_edist_comm (g : SmoothRiemannianMetric I3 M) (x y : M) :
    riemannianEDistOf (I := I3) g x y = riemannianEDistOf (I := I3) g y x := by
  let : Bundle.RiemannianBundle (TangentSpace I3 : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_comm

omit [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem collar_edist_triangle (g : SmoothRiemannianMetric I3 M) (x y z : M) :
    riemannianEDistOf (I := I3) g x z ≤
      riemannianEDistOf (I := I3) g x y + riemannianEDistOf (I := I3) g y z := by
  let : Bundle.RiemannianBundle (TangentSpace I3 : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_triangle

theorem collarSectionDiameter_exists :
    ∃ D : ℝ, 0 < D ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (C : CylinderReference) (h : ℝ → SmoothRiemannianMetric IC Cylinder)
        (g : ℝ → SmoothRiemannianMetric I3 M) (F : PartialDiffeomorph IC I3 Cylinder M ∞)
        (U : Set Cylinder) (times : Set ℝ) (order : ℕ) (eps z : ℝ),
        MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 → 0 ≤ eps →
        eps ≤ 1 → 0 ∈ times → U ⊆ F.source → (∀ y : Sphere 2, (y, z) ∈ U) →
          ∀ x y : Sphere 2,
          riemannianEDistOf (g 0) (F (x, z)) (F (y, z)) ≤ ENNReal.ofReal D := by
  obtain ⟨B, hB, hpaths⟩ := exists_roundSphere_path_length_bound
  refine ⟨2 * B, by positivity, ?_⟩
  intro M _ _ _ _ _ C h g F U times order eps z cmp hmetric heps heps1 hzero hsource hlevel x y
  obtain ⟨gamma, hstart, hend, hgamma, hlen⟩ := hpaths x y
  have hcyl : ContMDiffOn 𝓘(ℝ, ℝ) IC 1 (fun s : ℝ => (gamma s, z)) (Set.Icc 0 1) :=
    hgamma.prodMk contMDiffOn_const
  have hinside : ∀ s ∈ Set.Icc (0 : ℝ) 1, (gamma s, z) ∈ U := fun s _ => hlevel (gamma s)
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) I3 1
      ((F : Cylinder → M) ∘ (fun s : ℝ => (gamma s, z))) (Set.Icc 0 1) :=
    (F.contMDiffOn_toFun.of_le (by simp)).comp hcyl fun s hs => hsource (hinside s hs)
  have hdist := edistOf_le_metricPathELength (g 0) (by norm_num : (0 : ℝ) ≤ 1) hcomp
  simp only [Function.comp_apply, hstart, hend] at hdist
  have hlen' := (collar_pathELength_bounds C g F cmp hmetric heps heps1 hzero hsource
    hcyl hinside).2
  have htrans := C.transverse_length_le z hgamma
  have hsqrt : ENNReal.ofReal (Real.sqrt (1 + eps)) ≤ ENNReal.ofReal (Real.sqrt 2) :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))
  calc riemannianEDistOf (g 0) (F (x, z)) (F (y, z))
      ≤ metricPathELength (g 0) ((F : Cylinder → M) ∘
          (fun s : ℝ => (gamma s, z))) 0 1 := hdist
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
          metricPathELength (C.metric 0) (fun s : ℝ => (gamma s, z)) 0 1 := hlen'
    _ ≤ ENNReal.ofReal (Real.sqrt 2) *
          (ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal B) :=
          mul_le_mul' hsqrt (htrans.trans (mul_le_mul' le_rfl hlen.le))
    _ = ENNReal.ofReal (2 * B) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← pow_two,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by norm_num)]

theorem collarAxialBound_exists :
    ∃ V : ℝ, 0 < V ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
        (C : CylinderReference) (g : ℝ → SmoothRiemannianMetric I3 M)
        (F : PartialDiffeomorph IC I3 Cylinder M ∞) (U : Set Cylinder) (times : Set ℝ)
        (order : ℕ) (eps : ℝ) (h : ℝ → SmoothRiemannianMetric IC Cylinder),
        MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 → 0 ≤ eps →
        eps ≤ 1 → 0 ∈ times → U ⊆ F.source →
        Set.univ ×ˢ Set.Icc (-10 : ℝ) 10 ⊆ U →
          ∀ (p : Sphere 2) (k : ℝ), |k| ≤ 10 →
            riemannianEDistOf (g 0) (F (p, k)) (F (p, 0)) ≤ ENNReal.ofReal V := by
  refine ⟨Real.sqrt 2 * 10, by positivity, ?_⟩
  intro M _ _ _ _ _ C g F U times order eps h cmp hmetric heps heps1 hzero hsource hslab p k hk
  refine (collar_axial_edist_le (M := M) C g F cmp hmetric heps hzero hsource hslab p
    (Set.mem_Icc.mpr (abs_le.mp hk))).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (1 + eps) * |k| ≤ Real.sqrt 2 * |k| :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg k)
    _ ≤ Real.sqrt 2 * 10 := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg 2)

theorem neckAxialBound_holds : NeckAxialBound.{u} := by
  obtain ⟨V, hV, hax⟩ := collarAxialBound_exists
  refine ⟨V, hV, ?_⟩
  intro M _ _ _ _ _ J S eps x t neck p k hk
  have heps1 : eps ≤ 1 := by linarith [neck.eps_small]
  have h11 : (11 : ℝ) < eps⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ neck.eps_pos]
    linarith [neck.eps_small]
  have hslab : Set.univ ×ˢ Set.Icc (-10 : ℝ) 10 ⊆
      (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Cylinder) := by
    rintro ⟨u, v⟩ ⟨-, hv⟩
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hv
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  exact hax M neck.cylinder (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps
    neck.cylinder.metric neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain
    hslab p k hk

theorem neckCoreDiameterBound_holds : NeckCoreDiameterBound.{u} := by
  obtain ⟨D, hD, hsec⟩ := collarSectionDiameter_exists
  obtain ⟨V, hV, hax⟩ := collarAxialBound_exists
  refine ⟨D + 2 * V, by positivity, ?_⟩
  intro M _ _ _ _ _ J S eps x t neck y hy z hz
  obtain ⟨vx, hvx, rfl⟩ := hy
  obtain ⟨wx, hwx, rfl⟩ := hz
  have heps1 : eps ≤ 1 := by linarith [neck.eps_small]
  have h11 : (11 : ℝ) < eps⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ neck.eps_pos]
    linarith [neck.eps_small]
  have hU : Set.univ ×ˢ Set.Icc (-10 : ℝ) 10 ⊆
      (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Cylinder) := by
    rintro ⟨u, v⟩ ⟨-, hv⟩
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hv
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hzero : (0 : ℝ) ∈ Set.Ioo (-eps⁻¹) eps⁻¹ := by constructor <;> linarith
  have hlevel : ∀ w : Sphere 2,
      (w, (0 : ℝ)) ∈ (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ : Set Cylinder) :=
    fun w => ⟨mem_univ _, hzero⟩
  have hvV := hax M neck.cylinder (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps
    neck.cylinder.metric neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain hU
    vx.1 vx.2
    (abs_le.mpr hvx.2)
  have hwV : riemannianEDistOf (rescaledMetric S t (S.scalar t x) neck.Q_pos 0)
      (neck.map (wx.1, 0)) (neck.map wx) ≤ ENNReal.ofReal V :=
    (collar_edist_comm (rescaledMetric S t (S.scalar t x) neck.Q_pos 0) (neck.map (wx.1, 0))
      (neck.map wx)).trans_le
      (hax M neck.cylinder (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
        (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps
        neck.cylinder.metric neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain
        hU wx.1 wx.2 (abs_le.mpr hwx.2))
  have hsection := hsec M neck.cylinder neck.cylinder.metric
    (rescaledMetric S t (S.scalar t x) neck.Q_pos) neck.map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0) ⌈eps⁻¹⌉₊ eps 0
    neck.comparison rfl neck.eps_pos.le heps1 (by simp) neck.domain hlevel vx.1 wx.1
  have htri := collar_edist_triangle (rescaledMetric S t (S.scalar t x) neck.Q_pos 0)
    (neck.map vx) (neck.map (vx.1, 0)) (neck.map wx)
  have htri' := collar_edist_triangle (rescaledMetric S t (S.scalar t x) neck.Q_pos 0)
    (neck.map (vx.1, 0)) (neck.map (wx.1, 0)) (neck.map wx)
  have hsum : ENNReal.ofReal V + (ENNReal.ofReal D + ENNReal.ofReal V) =
      ENNReal.ofReal (D + 2 * V) := by
    rw [← add_assoc, ← ENNReal.ofReal_add hV.le hD.le,
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ V + D) hV.le]
    congr 1
    ring
  refine htri.trans ((add_le_add hvV (htri'.trans (add_le_add hsection hwV))).trans hsum.le)


end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/NeckDiameter.lean ======
