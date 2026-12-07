import Mathlib
import Submission.SameFiberFirstJetNormalization

/-!
# The frame route to the first-jet input of the bridge entry

`SameFiberFirstJetNormalization` reduced the bridge entry to two inputs: the
uniform outer bound, and *first-jet closeness on the canonical fiber*

`‖D(placed head) - D(harmonized endpoint)‖ < tubeThreshold (harmonized)`.

That closeness cannot be produced by generic analysis.  Linearizing the shell
condition at a fiber point shows that what is really being asked for is that
the **transition automorphism** of the normal space,

`Φ(p) = D Y(p) ∘ D X(p)⁻¹ ∈ GL(m+2)`,

be deformable to the identity; over the fiber circle `Φ` is a *loop* in
`GL⁺(m+2)`, and its contraction obstruction is `π₁(GL⁺(m+2)) = ℤ/2` — exactly
the invariant this development computes.  So no unconditional near-identity
normalizing gauge can exist: the closeness has to be manufactured from the
frame-matching data `M`/`F`, which exist precisely to trivialize that loop
class.

This module supplies the missing interface in that currency.  Its two
observations are:

* **Gauges act on first jets along the fiber by their value.**  For a smooth
  pointwise-invertible codomain gauge `Q` the product-rule correction dies on
  the fiber, because the value field vanishes there
  (`fderiv_gauge_apply_of_eq_zero`, committed).  Hence
  `D (Q · X.g)(p) = Q(p) ∘ D X.g(p)` for `p` in the fiber, and a gauge
  normalizes the first jet *exactly* iff its fiber values solve the pointwise
  linear equation `Q(p) ∘ D X(p) = D Y(p)`.

* **A gauge joined to the identity costs nothing.**  A gauge *path* from the
  identity is already a defining-map homotopy
  (`SameFiberGaugeAlignment.Path.homotopy`), i.e. an extra cobordism leg, and
  its endpoint is unconstrained.  Consequently **no near-identity hypothesis
  is needed at all**: the caller may use an arbitrary `SO(m+2)` field, as long
  as it is connected to the identity through `SO(m+2)` fields — which is
  precisely the null-homotopy statement that the `ℤ/2` loop-class matching of
  `M.ActualFrameLoopMatch` provides.

Contents:

* `SameFiberFrameJetNormalization.fderivBound` / `jetThreshold` — the
  quantitative form: a strictly positive tolerance, depending on `X` alone,
  such that a transition automorphism field within `jetThreshold X` of the
  identity on the fiber already implies the `tubeThreshold`-closeness demanded
  by `SameFiberFirstJetNormalization`.  This is the exact conversion of the
  analytic input into a statement about `Φ` alone.

* `SameFiberFrameJetNormalization.nonempty_signedCobordism_of_gaugePathJet`
  and its `SO`-specialization `…_of_rotationJet` — the generic
  gauge-normalized Sard connector: an arbitrary gauge path from the identity
  whose endpoint solves the fiberwise jet equation, plus the outer bound,
  produces the signed cobordism.  No shell, no antiparallelism, no
  near-identity, no global division.

* `ConcreteConfigurationEntryFrameJet.nonempty_toFirstSource_of_rotationJet`
  and `ofRotationJetAndTrace` — the concrete bridge entry: from an `SO(m+2)`
  gauge path from the identity solving the fiberwise jet equation between the
  harmonized gauge endpoint and the placed literal first head, plus the outer
  bound and a compact trace, the complete
  `ConcreteConfigurationBridgeCobordismTrace.Data m B`.

* `outer_of_gauge_eq_id_outside` — the outer bound of the gauge-deformed pair
  reduces to the outer bound of the undeformed pair whenever the normalizing
  gauge is the identity outside a ball, which is how a tube-supported frame
  alignment is built.  The undeformed outer bound itself is kept as an
  explicit hypothesis: the committed placement/isotopy interfaces do not
  export their compact supports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace SameFiberFrameJetNormalization

open Set Function Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {n : ℕ}

/-! ## The uniform derivative bound on the fiber -/

/-- The derivative of a presentation is uniformly bounded on its compact
fiber.  The bound is taken strictly positive so that it may be divided by. -/
theorem exists_fderiv_bound_on_fiber (X : FramedLevelSet n) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ X.fiber, ‖fderiv ℝ X.g p‖ ≤ C := by
  obtain ⟨C, hC⟩ := X.isCompact_fiber.exists_bound_of_continuousOn
    (X.smooth.continuous_fderiv infty_ne_zero).continuousOn
  refine ⟨1 + |C|, by positivity, ?_⟩
  intro p hp
  have h1 := hC p hp
  have h2 : C ≤ |C| := le_abs_self C
  linarith

/-- A uniform bound for `‖D X.g‖` on the fiber of `X`. -/
def fderivBound (X : FramedLevelSet n) : ℝ :=
  (exists_fderiv_bound_on_fiber X).choose

theorem fderivBound_pos (X : FramedLevelSet n) : 0 < fderivBound X :=
  (exists_fderiv_bound_on_fiber X).choose_spec.1

theorem norm_fderiv_le_fderivBound (X : FramedLevelSet n)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    ‖fderiv ℝ X.g p‖ ≤ fderivBound X :=
  (exists_fderiv_bound_on_fiber X).choose_spec.2 p hp

/-! ## The transition-automorphism tolerance -/

/-- **The first-jet tolerance of a presentation in transition currency.**  A
transition automorphism field staying within `jetThreshold X` of the identity
on the fiber produces the `tubeThreshold X`-closeness required by
`SameFiberFirstJetNormalization`.  It is strictly positive and depends on `X`
alone. -/
def jetThreshold (X : FramedLevelSet n) : ℝ :=
  SameFiberFirstJetNormalization.tubeThreshold X / fderivBound X

theorem jetThreshold_pos (X : FramedLevelSet n) : 0 < jetThreshold X :=
  div_pos (SameFiberFirstJetNormalization.tubeThreshold_pos X)
    (fderivBound_pos X)

theorem jetThreshold_mul_fderivBound (X : FramedLevelSet n) :
    jetThreshold X * fderivBound X =
      SameFiberFirstJetNormalization.tubeThreshold X := by
  have h : fderivBound X ≠ 0 := (fderivBound_pos X).ne'
  rw [jetThreshold, div_mul_eq_mul_div, mul_div_assoc, div_self h, mul_one]

/-- The jet discrepancy factors through the transition automorphism. -/
theorem norm_fderiv_sub_le_of_transition (X Y : FramedLevelSet n)
    (Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (heq : fderiv ℝ Y.g p = (Phi p).comp (fderiv ℝ X.g p)) :
    ‖fderiv ℝ Y.g p - fderiv ℝ X.g p‖ ≤ ‖Phi p - 1‖ * ‖fderiv ℝ X.g p‖ := by
  have hsplit : fderiv ℝ Y.g p - fderiv ℝ X.g p =
      (Phi p - 1).comp (fderiv ℝ X.g p) := by
    rw [heq]
    ext v
    simp
  rw [hsplit]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **The analytic input in gauge currency.**  If the two first jets on the
fiber are related by a transition automorphism field that stays within
`jetThreshold X` of the identity, then the derivatives are
`tubeThreshold X`-close on the fiber — exactly the hypothesis consumed by
`SameFiberFirstJetNormalization.dataOfFderivClose`. -/
theorem fderiv_close_of_transition (X Y : FramedLevelSet n)
    (Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (heq : ∀ p ∈ X.fiber,
      fderiv ℝ Y.g p = (Phi p).comp (fderiv ℝ X.g p))
    (hsmall : ∀ p ∈ X.fiber, ‖Phi p - 1‖ < jetThreshold X) :
    ∀ p ∈ X.fiber, ‖fderiv ℝ Y.g p - fderiv ℝ X.g p‖ <
      SameFiberFirstJetNormalization.tubeThreshold X := by
  intro p hp
  have h1 := norm_fderiv_sub_le_of_transition X Y Phi (heq p hp)
  have h2 : ‖Phi p - 1‖ * ‖fderiv ℝ X.g p‖ ≤ ‖Phi p - 1‖ * fderivBound X :=
    mul_le_mul_of_nonneg_left (norm_fderiv_le_fderivBound X hp) (norm_nonneg _)
  have h3 : ‖Phi p - 1‖ * fderivBound X < jetThreshold X * fderivBound X :=
    mul_lt_mul_of_pos_right (hsmall p hp) (fderivBound_pos X)
  have h4 := jetThreshold_mul_fderivBound X
  linarith

/-! ## The transition automorphism is canonical and lies in `GL` -/

/-- **Uniqueness of the transition automorphism.**  Because `D X.g p` is
surjective at a fiber point, at most one linear map relates the two first
jets.  So the frame-jet residual is a canonical object attached to the pair,
not a choice: there is nothing to optimize, only the loop class of `Φ` along
the fiber to trivialize. -/
theorem transition_unique (X Y : FramedLevelSet n)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber)
    (Phi Psi : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h₁ : fderiv ℝ Y.g p = Phi.comp (fderiv ℝ X.g p))
    (h₂ : fderiv ℝ Y.g p = Psi.comp (fderiv ℝ X.g p)) :
    Phi = Psi := by
  have hp0 : X.g p = 0 := hp
  have hsurj : Function.Surjective (fderiv ℝ X.g p) := X.regular p hp0
  ext v
  obtain ⟨u, hu⟩ := hsurj v
  have e₁ : Phi (fderiv ℝ X.g p u) = fderiv ℝ Y.g p u := by
    rw [h₁]; rfl
  have e₂ : Psi (fderiv ℝ X.g p u) = fderiv ℝ Y.g p u := by
    rw [h₂]; rfl
  rw [← hu, e₁, e₂]

/-- **The transition automorphism is surjective**, hence (finite equal
dimension) invertible: it genuinely lands in `GL(n)`.  This is the formal
content of the statement that the obstruction to first-jet normalization is a
loop class in `GL⁺(n)`. -/
theorem transition_surjective (X Y : FramedLevelSet n)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber)
    (hpY : p ∈ Y.fiber)
    (Phi : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : fderiv ℝ Y.g p = Phi.comp (fderiv ℝ X.g p)) :
    Function.Surjective Phi := by
  have hpY0 : Y.g p = 0 := hpY
  have hsurjY : Function.Surjective (fderiv ℝ Y.g p) := Y.regular p hpY0
  intro v
  obtain ⟨u, hu⟩ := hsurjY v
  exact ⟨fderiv ℝ X.g p u, by rw [← hu, h]; rfl⟩

theorem transition_bijective (X Y : FramedLevelSet n)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber)
    (hpY : p ∈ Y.fiber)
    (Phi : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h : fderiv ℝ Y.g p = Phi.comp (fderiv ℝ X.g p)) :
    Function.Bijective Phi := by
  have hsurj : Function.Surjective Phi := transition_surjective X Y hp hpY Phi h
  have hsurj' : Function.Surjective (Phi : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) := hsurj
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj', hsurj⟩

/-! ## Damping a transition automorphism to a global near-identity gauge -/

/-- A transition automorphism field cut off by a smooth `[0,1]`-valued
function: the identity where the cutoff vanishes, the transition itself where
the cutoff is one. -/
def dampedGauge
    (Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (chi : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fun x => 1 - chi x • ((1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n)) - Phi x)

theorem contDiff_dampedGauge
    {Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {chi : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hPhi : ContDiff ℝ ∞ Phi) (hchi : ContDiff ℝ ∞ chi) :
    ContDiff ℝ ∞ (dampedGauge Phi chi) :=
  contDiff_const.sub (hchi.smul (contDiff_const.sub hPhi))

theorem norm_one_sub_dampedGauge
    (Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (chi : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
        dampedGauge Phi chi x‖ =
      |chi x| * ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) - Phi x‖ := by
  rw [dampedGauge, sub_sub_cancel, norm_smul, Real.norm_eq_abs]

/-- Where the cutoff is one, the damped gauge is the transition itself. -/
theorem dampedGauge_of_chi_eq_one
    (Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (chi : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : chi x = 1) :
    dampedGauge Phi chi x = Phi x := by
  rw [dampedGauge, hx, one_smul, sub_sub_cancel]

/-- Where the cutoff vanishes, the damped gauge is the identity — so a
tube-supported cutoff makes the gauge compactly supported, and
`outer_of_gauge_eq_id_outside` applies. -/
theorem dampedGauge_of_chi_eq_zero
    (Phi : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (chi : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : chi x = 0) :
    dampedGauge Phi chi x =
      (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext u
  simp [dampedGauge, hx]

/-! ## Gauges act on the first jet along the fiber by their value -/

/-- **The fiberwise first jet of a gauge transform.**  On the fiber the
product-rule correction vanishes, so the gauge acts on the first jet by its
pointwise value.  Consequently a gauge normalizes the first jet exactly when
its fiber values solve a pointwise linear equation. -/
theorem fderiv_gaugeTransform_eq (X : FramedLevelSet n)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ContDiff ℝ ∞ Q) (hQbij : ∀ x, Function.Bijective (Q x))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    fderiv ℝ (X.gaugeTransform Q hQ hQbij).g p =
      (Q p).comp (fderiv ℝ X.g p) := by
  have hp0 : X.g p = 0 := hp
  have hg : (X.gaugeTransform Q hQ hQbij).g = fun y => Q y (X.g y) := rfl
  rw [hg]
  exact fderiv_gauge_apply_of_eq_zero hQ X.smooth hp0

/-! ## The gauge-normalized Sard connector -/

/-- **The generic frame-jet connector.**  An arbitrary smooth path of
pointwise-invertible codomain gauges starting at the identity, whose endpoint
solves the *fiberwise* first-jet equation `Q 1 p ∘ D X(p) = D Y(p)`, plus the
uniform outer bound and sign agreement on the fiber, produces the signed
framed level cobordism from `X` to `Y`.

There is **no near-identity condition, no shell, no antiparallelism condition
and no global division**: the gauge path is itself a cobordism leg
(`Path.homotopy`), and after it the two presentations have literally equal
first jets on their common fiber, so
`SameFiberFirstJetNormalization.dataOfFirstJet` closes the remainder. -/
theorem nonempty_signedCobordism_of_gaugePathJet
    (X Y : FramedLevelSet n) (S : FiberSign X) (T : FiberSign Y)
    (Q : ℝ → EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => Q p.1 p.2))
    (hQzero : ∀ x, Q 0 x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (hQbij : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Function.Bijective (Q s x))
    (fiber_eq : Y.fiber = X.fiber)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • Q 1 x (X.g x) + r • Y.g x‖)
    (hagree : ∀ x ∈ X.fiber, 0 < S x * T x)
    (hjet : ∀ p ∈ X.fiber,
      fderiv ℝ Y.g p = (Q 1 p).comp (fderiv ℝ X.g p)) :
    Nonempty (SignedFramedLevelCobordism S T) := by
  have hA : ContDiff ℝ ∞ (Q 1) := contDiff_gauge_slice hQ 1
  have hAbij : ∀ x, Function.Bijective (Q 1 x) := fun x =>
    hQbij 1 ⟨zero_le_one, le_rfl⟩ x
  have hfib : (X.gaugeTransform (Q 1) hA hAbij).fiber = X.fiber :=
    FramedLevelSet.gaugeTransform_fiber X (Q 1) hA hAbij
  have hP : SameFiberGaugeAlignment.Path X (X.gaugeTransform (Q 1) hA hAbij) :=
    { Q := Q
      smooth := hQ
      zero := hQzero
      bijective := hQbij
      endpoint := fun _ => rfl }
  have h₂ : DefiningMapHomotopy X (X.gaugeTransform (Q 1) hA hAbij) :=
    hP.homotopy
  have hdata :=
    SameFiberFirstJetNormalization.dataOfFirstJet
      (X.gaugeTransform (Q 1) hA hAbij) Y
      (S.restrict h₂.fiber_subset) T
      (by rw [hfib]; exact fiber_eq)
      R eps eps_pos
      (fun x hx r hr0 hr1 => outer x hx r hr0 hr1)
      (by
        intro x hx
        rw [hfib] at hx
        simpa using hagree x hx)
      (by
        intro x hx
        rw [hfib] at hx
        rw [fderiv_gaugeTransform_eq X (Q 1) hA hAbij hx]
        exact hjet x hx)
  exact SignedFramedLevelCobordism.nonempty_trans
    ⟨h₂.signedCobordism S⟩ hdata.nonempty_signedCobordism

/-- **The `SO`-field specialization.**  A jointly smooth `SO(n)`-valued field
starting at the identity whose endpoint solves the fiberwise first-jet
equation produces the signed cobordism.  This is the shape the frame data of
the development actually manufactures: an `SO` loop family together with a
null-homotopy of its class. -/
theorem nonempty_signedCobordism_of_rotationJet
    (X Y : FramedLevelSet n) (S : FiberSign X) (T : FiberSign Y)
    (Rot : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → SOGroup n)
    (hRot : ∀ i j, ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        ((Rot p.1 p.2 : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) i j))
    (hRotZero : ∀ x, Rot 0 x = 1)
    (fiber_eq : Y.fiber = X.fiber)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • SOFrameGauge.toCLM (Rot 1 x) (X.g x) + r • Y.g x‖)
    (hagree : ∀ x ∈ X.fiber, 0 < S x * T x)
    (hjet : ∀ p ∈ X.fiber, fderiv ℝ Y.g p =
      (SOFrameGauge.toCLM (Rot 1 p)).comp (fderiv ℝ X.g p)) :
    Nonempty (SignedFramedLevelCobordism S T) :=
  nonempty_signedCobordism_of_gaugePathJet X Y S T
    (fun s x => SOFrameGauge.toCLM (Rot s x))
    (SOFrameGauge.contDiff_toCLM hRot)
    (fun x => by rw [hRotZero x, SOFrameGauge.toCLM_one])
    (fun s _ x => SOFrameGauge.toCLM_bijective (Rot s x))
    fiber_eq R eps eps_pos outer hagree hjet

/-- **The near-identity specialization.**  A single smooth gauge field with
operator-norm distortion below one, solving the fiberwise jet equation,
produces the signed cobordism: the joining path is supplied by
`Path.ofNearIdentity`.  This is the form that pairs with `dampedGauge`: a
transition automorphism which is near the identity *on the tube where the
cutoff lives* extends to a globally admissible normalizing gauge. -/
theorem nonempty_signedCobordism_of_nearIdentityGaugeJet
    (X Y : FramedLevelSet n) (S : FiberSign X) (T : FiberSign Y)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ContDiff ℝ ∞ A)
    (hnorm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        - A x‖ < 1)
    (fiber_eq : Y.fiber = X.fiber)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • A x (X.g x) + r • Y.g x‖)
    (hagree : ∀ x ∈ X.fiber, 0 < S x * T x)
    (hjet : ∀ p ∈ X.fiber,
      fderiv ℝ Y.g p = (A p).comp (fderiv ℝ X.g p)) :
    Nonempty (SignedFramedLevelCobordism S T) := by
  have hAbij : ∀ x, Function.Bijective (A x) := fun x =>
    SameFiberFirstJetNormalization.bijective_of_one_sub_norm_lt (A x) (hnorm x)
  have hfib : (X.gaugeTransform A hA hAbij).fiber = X.fiber :=
    FramedLevelSet.gaugeTransform_fiber X A hA hAbij
  have hP : SameFiberGaugeAlignment.Path X (X.gaugeTransform A hA hAbij) :=
    SameFiberGaugeAlignment.Path.ofNearIdentity A hA hnorm (fun _ => rfl)
  have h₂ : DefiningMapHomotopy X (X.gaugeTransform A hA hAbij) := hP.homotopy
  have hdata :=
    SameFiberFirstJetNormalization.dataOfFirstJet
      (X.gaugeTransform A hA hAbij) Y
      (S.restrict h₂.fiber_subset) T
      (by rw [hfib]; exact fiber_eq)
      R eps eps_pos
      (fun x hx r hr0 hr1 => outer x hx r hr0 hr1)
      (by
        intro x hx
        rw [hfib] at hx
        simpa using hagree x hx)
      (by
        intro x hx
        rw [hfib] at hx
        rw [fderiv_gaugeTransform_eq X A hA hAbij hx]
        exact hjet x hx)
  exact SignedFramedLevelCobordism.nonempty_trans
    ⟨h₂.signedCobordism S⟩ hdata.nonempty_signedCobordism

/-! ## Compactly supported gauges do not change the outer bound -/

/-- If the normalizing gauge is the identity outside a ball — which is how a
tube-supported frame alignment is built — the outer bound of the deformed
pair is the outer bound of the undeformed pair. -/
theorem outer_of_gauge_eq_id_outside
    (X Y : FramedLevelSet n)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (R R₀ eps : ℝ)
    (hA : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R₀ ≤ ‖x‖ →
      A x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (outer : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 → eps ≤ ‖(1 - r) • X.g x + r • Y.g x‖) :
    ∀ x : EuclideanSpace ℝ (Fin (n + 1)), max R R₀ ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • A x (X.g x) + r • Y.g x‖ := by
  intro x hx r hr0 hr1
  rw [hA x (le_trans (le_max_right R R₀) hx)]
  simpa using outer x (le_trans (le_max_left R R₀) hx) r hr0 hr1

end SameFiberFrameJetNormalization

/-! ## The concrete pair -/

namespace ConcreteConfigurationEntryFrameJet

open Set Function
open scoped Topology ContDiff RealInnerProductSpace
open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationBridgeEntryChain
open ConcreteConfigurationBridgeEntryClosure
open SameFiberSegmentComparison

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-- **Bridge-entry connector from a gauge path solving the fiberwise jet
equation.**  The remaining geometric input is exactly: a smooth path of
pointwise-invertible codomain gauges starting at the identity whose endpoint
carries the *first jet* of the harmonized gauge endpoint onto the first jet
of the placed literal first head, **on the canonical fiber only**.  Nothing is
asked away from the fiber, no near-identity bound is imposed, and no global
division of value fields occurs. -/
theorem nonempty_toFirstSource_of_gaugePathJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Q : ℝ → EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hQ : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) => Q p.1 p.2))
    (hQzero : ∀ x, Q 0 x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (hQbij : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Function.Bijective (Q s x))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • Q 1 x ((harmonizedEndpoint hm M F G).g x) +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (Q 1 p).comp (fderiv ℝ (harmonizedEndpoint hm M F G).g p)) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  refine SignedFramedLevelCobordism.nonempty_trans
    ⟨(legOne hm M F G).signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      (SameFiberFrameJetNormalization.nonempty_signedCobordism_of_gaugePathJet
        (harmonizedEndpoint hm M F G)
        (firstSourcePlacement hm Z kind tail).endpointX
        (harmonizedSign hm M F G)
        (placedSign hm Z kind tail)
        Q hQ hQzero hQbij
        (placed_fiber_eq_harmonized_fiber hm M F G)
        R eps eps_pos outer
        (harmonized_mul_pos_on_fiber hm M F G)
        hjet)
      (SignedFramedLevelCobordism.nonempty_symm
        ⟨(firstSourcePlacement hm Z kind tail).signedCobordism
          (firstSourceFlat Z kind tail).sign⟩))

/-- **Bridge-entry connector from an `SO(m+2)` frame gauge solving the
fiberwise jet equation.**  This is the frame-theoretic form of the residual:
an `SO(m+2)`-valued field on space-time, starting at the identity — i.e. an
`SO` gauge *null-homotopic* as a family, which is exactly what equality of
the `ℤ/2` orbit frame classes recorded in `M.ActualFrameLoopMatch` delivers —
whose endpoint carries the normal first jet of the harmonized endpoint onto
that of the placed head along the canonical fiber. -/
theorem nonempty_toFirstSource_of_rotationJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Rot : ℝ → EuclideanSpace ℝ (Fin (m + 3)) → SOGroup (m + 2))
    (hRot : ∀ i j, ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) =>
        ((Rot p.1 p.2 : SOGroup (m + 2)) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i j))
    (hRotZero : ∀ x, Rot 0 x = 1)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • SOFrameGauge.toCLM (Rot 1 x)
            ((harmonizedEndpoint hm M F G).g x) +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (SOFrameGauge.toCLM (Rot 1 p)).comp
          (fderiv ℝ (harmonizedEndpoint hm M F G).g p)) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_gaugePathJet hm M F G
    (fun s x => SOFrameGauge.toCLM (Rot s x))
    (SOFrameGauge.contDiff_toCLM hRot)
    (fun x => by rw [hRotZero x, SOFrameGauge.toCLM_one])
    (fun s _ x => SOFrameGauge.toCLM_bijective (Rot s x))
    R eps eps_pos outer hjet

/-- **Complete bridge cobordism-trace data from an `SO(m+2)` frame gauge, the
outer bound, and a compact trace.**  This is the strongest available closure
of the bridge entry in frame currency. -/
def ofRotationJetAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Rot : ℝ → EuclideanSpace ℝ (Fin (m + 3)) → SOGroup (m + 2))
    (hRot : ∀ i j, ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) =>
        ((Rot p.1 p.2 : SOGroup (m + 2)) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i j))
    (hRotZero : ∀ x, Rot 0 x = 1)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • SOFrameGauge.toCLM (Rot 1 x)
            ((harmonizedEndpoint hm M F G).g x) +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (SOFrameGauge.toCLM (Rot 1 p)).comp
          (fderiv ℝ (harmonizedEndpoint hm M F G).g p))
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B := by
  let P : ConcreteConfigurationBridgeCobordismTrace.Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    ConcreteConfigurationBridgeCobordismTrace.Plan.ofLocalHeadTrace
      kind tail trace
  refine
    { zeroPairSaddle := Z
      plan := P
      initial := ?_ }
  exact SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm M F)
    (nonempty_toFirstSource_of_rotationJet hm M F G Rot hRot hRotZero
      R eps eps_pos outer hjet)

/-- **Bridge-entry connector from a near-identity gauge solving the fiberwise
jet equation.**  The companion of `nonempty_toFirstSource_of_rotationJet` for
gauges built by damping a transition automorphism to the identity outside a
tube (`SameFiberFrameJetNormalization.dampedGauge`). -/
theorem nonempty_toFirstSource_of_nearIdentityGaugeJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (A : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA : ContDiff ℝ ∞ A)
    (hnorm : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A x‖ < 1)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • A x ((harmonizedEndpoint hm M F G).g x) +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (A p).comp (fderiv ℝ (harmonizedEndpoint hm M F G).g p)) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  SignedFramedLevelCobordism.nonempty_trans
    ⟨(legOne hm M F G).signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      (SameFiberFrameJetNormalization.nonempty_signedCobordism_of_nearIdentityGaugeJet
        (harmonizedEndpoint hm M F G)
        (firstSourcePlacement hm Z kind tail).endpointX
        (harmonizedSign hm M F G)
        (placedSign hm Z kind tail)
        A hA hnorm
        (placed_fiber_eq_harmonized_fiber hm M F G)
        R eps eps_pos outer
        (harmonized_mul_pos_on_fiber hm M F G)
        hjet)
      (SignedFramedLevelCobordism.nonempty_symm
        ⟨(firstSourcePlacement hm Z kind tail).signedCobordism
          (firstSourceFlat Z kind tail).sign⟩))

/-! ## The quantitative transition form -/

/-- **`ShellData` from near-identity of the transition automorphism.**  The
analytic input of `SameFiberFirstJetNormalization` is restated purely in terms
of the transition automorphism field `Φ` of the normal space along the
canonical fiber: it suffices that `Φ` stay within the explicit positive
tolerance `jetThreshold (harmonizedEndpoint hm M F G)` of the identity. -/
def shellDataOfTransitionClose
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Phi : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
          (firstSourcePlacement hm Z kind tail).endpointX r x‖)
    (heq : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (Phi p).comp (fderiv ℝ (harmonizedEndpoint hm M F G).g p))
    (hsmall : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      ‖Phi p - 1‖ <
        SameFiberFrameJetNormalization.jetThreshold
          (harmonizedEndpoint hm M F G)) :
    ShellData hm M F G :=
  ConcreteConfigurationBridgeEntryFirstJet.shellDataOfFderivClose
    hm M F G R eps eps_pos outer
    (SameFiberFrameJetNormalization.fderiv_close_of_transition
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX
      Phi heq hsmall)

/-- Bridge-entry connector from near-identity of the transition automorphism
on the canonical fiber. -/
theorem nonempty_toFirstSource_of_transitionClose
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Phi : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
          (firstSourcePlacement hm Z kind tail).endpointX r x‖)
    (heq : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (Phi p).comp (fderiv ℝ (harmonizedEndpoint hm M F G).g p))
    (hsmall : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      ‖Phi p - 1‖ <
        SameFiberFrameJetNormalization.jetThreshold
          (harmonizedEndpoint hm M F G)) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_shellData hm M F G
    (shellDataOfTransitionClose hm M F G Phi R eps eps_pos outer heq hsmall)

/-- **Complete bridge cobordism-trace data from near-identity of the
transition automorphism, the outer bound, and a compact trace.** -/
def ofTransitionCloseAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Phi : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
          (firstSourcePlacement hm Z kind tail).endpointX r x‖)
    (heq : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g p =
        (Phi p).comp (fderiv ℝ (harmonizedEndpoint hm M F G).g p))
    (hsmall : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      ‖Phi p - 1‖ <
        SameFiberFrameJetNormalization.jetThreshold
          (harmonizedEndpoint hm M F G))
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofShellDataAndTrace hm Z kind tail M F G
    (shellDataOfTransitionClose hm M F G Phi R eps eps_pos outer heq hsmall)
    trace

end ConcreteConfigurationEntryFrameJet
end Submission
