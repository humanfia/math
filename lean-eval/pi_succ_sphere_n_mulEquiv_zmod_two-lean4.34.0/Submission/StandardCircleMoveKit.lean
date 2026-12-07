import Mathlib
import Submission.StandardCircleLedgerCobordismTrace
import Submission.CompactHopfPairPantsFrameLedger

/-!
# Connector-level move kit for the standard circle ledger configurations

`StandardCircleLedgerCobordismTrace` isolates two residual interfaces for the
final bridge normalization: local endpoint normalizations along the standard
circle configuration state family, and one terminal connector to the diagonal
standard.  This file discharges the connector-level content of both.

The engine is a small calculus of *spatially flat signed cobordisms*:

* `retype` — re-read the two endpoints of a signed cobordism along literal
  equalities of defining maps and of sign functions;
* `gEqCobordism` — two presentations with the same defining map and the same
  fiber sign pattern are joined by a flat signed cobordism (constant
  defining-map homotopy plus sign interpolation);
* `spatialFlatOutside_trans` / `spatialFlatOutside_juxtapose` — spatial
  flatness composes along `trans` and `juxtapose`;
* `translateCobordism` — translation of a signed cobordism by a spatial
  vector, with its flatness transported.

On this calculus a `Killable` predicate is defined: a flat configuration is
killable when a flat signed cobordism collapses it to the empty background
presentation inside a controlled ball.  The key recursion is
`Killable.cons`: adjoining a killable piece on the standard axis preserves
killability — the placed piece is collapsed by the translated kill cobordism
juxtaposed against the cylinder on the unchanged head, and the residual
constant factor is absorbed by `gEqCobordism`.

The four reducible standard pieces (`onePos`, `oneNeg`, `zeroPairPos`,
`zeroPairNeg`) are killable given two bare geometric inputs, recorded in
`PieceKillInput`:

* `oneKill` — a flat connector from the harmonized tube circle to the compact
  birth circle (the death model source);
* `saddleTargetKill` — a flat connector from the pants saddle target circle
  to the compact birth circle;
* `splitToOne` — a connector from the standard split Hopf pair to the
  harmonized once-twisted tube (`DiagonalStandardConfiguration.one`).

Everything else is proved here: the class-zero pieces enter the concrete
pants `zeroPairSaddleModel` by literal retyping, deaths are the compact death
model, the empty-fiber residue of a death is removed by an explicit
straight-line defining-map homotopy, and the negative-sheet moves are the
`neg` of the positive ones.

Main results:

* `nonempty_standard_to_diagonal` — a signed connector from the standard
  circle configuration of any ledger pair to the diagonal standard of its
  positive invariant;
* `finish_connector` — the exact terminal connector consumed by
  `Data.ofStandardLedgerKit` (the canonical-ledger standard configuration to
  the diagonal standard);
* `nonempty_bridgeData_of_entry` — the capstone: given only an entry
  connector from a bridge fiber to its standard circle configuration, the
  full `ConcreteConfigurationBridgeCobordismTrace.Data` exists.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Submission
namespace StandardCircleMoveKit

open Set Function Metric

variable {n : ℕ}

/-! ## Spatial flatness calculus -/

/-- Enlarging the radius and moving the center preserves spatial flatness. -/
theorem spatialFlatOutside_mono
    {X Y : FramedLevelSet n} {S : FiberSign X} {T : FiberSign Y}
    {c : EuclideanSpace ℝ (Fin n)}
    {p q : EuclideanSpace ℝ (Fin (n + 1))} {R R' : ℝ}
    {C : SignedFramedLevelCobordism S T}
    (h : C.SpatialFlatOutside c p R) (hle : R + dist p q ≤ R') :
    C.SpatialFlatOutside c q R' := by
  intro v hv
  apply h
  have htri := dist_triangle (initCLM (n + 1) v) p q
  have htri' := dist_triangle (initCLM (n + 1) v) q p
  have hqp : dist q p = dist p q := dist_comm q p
  linarith

/-- Spatial flatness composes along `trans`. -/
theorem spatialFlatOutside_trans
    {X₀ X₁ X₂ : FramedLevelSet n}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁} {S₂ : FiberSign X₂}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R₁ R₂ : ℝ}
    {C₁ : SignedFramedLevelCobordism S₀ S₁}
    {C₂ : SignedFramedLevelCobordism S₁ S₂}
    (h₁ : C₁.SpatialFlatOutside c p R₁)
    (h₂ : C₂.SpatialFlatOutside c p R₂) :
    (C₁.trans C₂).SpatialFlatOutside c p (max R₁ R₂) := by
  intro v hv
  show Submission.transFun C₁.cobordism C₂.cobordism v = c
  rw [Submission.transFun]
  by_cases hlt : vertC v < 1 / 2
  · rw [ite_eq_left hlt]
    apply h₁
    rw [reparamMap, initCLM_spaceTime]
    exact le_trans (le_max_left _ _) hv
  · rw [ite_eq_right hlt]
    apply h₂
    rw [reparamMap, initCLM_spaceTime]
    exact le_trans (le_max_right _ _) hv

/-- Spatial flatness is unchanged by sign negation. -/
theorem spatialFlatOutside_neg
    {X₀ X₁ : FramedLevelSet n}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {C : SignedFramedLevelCobordism S₀ S₁}
    (h : C.SpatialFlatOutside c p R) :
    (C.neg).SpatialFlatOutside c p R :=
  h

/-- Spatial flatness of a juxtaposition, measured from the first center. -/
theorem spatialFlatOutside_juxtapose
    {X₁ Y₁ X₂ Y₂ : FramedLevelSet n}
    {S₁ : FiberSign X₁} {T₁ : FiberSign Y₁}
    {S₂ : FiberSign X₂} {T₂ : FiberSign Y₂}
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    {p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))} {R₁ R₂ : ℝ}
    {C : SignedFramedLevelCobordism S₁ T₁}
    {D : SignedFramedLevelCobordism S₂ T₂}
    (hC : C.SpatialFlatOutside c p₁ R₁)
    (hD : D.SpatialFlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂) :
    (C.juxtapose D hc hC hD hsep).SpatialFlatOutside c p₁
      (max R₁ (dist p₁ p₂ + R₂)) := by
  intro v hv
  show C.cobordism.G v + D.cobordism.G v - c = c
  have h1 : C.cobordism.G v = c := by
    apply hC
    exact le_trans (le_max_left _ _) hv
  have h2 : D.cobordism.G v = c := by
    apply hD
    have htri := dist_triangle (initCLM (n + 1) v) p₂ p₁
    have hd : dist p₂ p₁ = dist p₁ p₂ := dist_comm _ _
    have hge : dist p₁ p₂ + R₂ ≤ dist (initCLM (n + 1) v) p₁ :=
      le_trans (le_max_right _ _) hv
    linarith
  rw [h1, h2, add_sub_cancel_right]

/-! ## Endpoint retyping -/

/-- Re-read the endpoints of a signed cobordism along literal equalities of
the defining maps and of the sign functions.  The underlying cobordism and
label are unchanged. -/
def retype {X₀ X₀' X₁ X₁' : FramedLevelSet n}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    (C : SignedFramedLevelCobordism S₀ S₁)
    (S₀' : FiberSign X₀') (S₁' : FiberSign X₁')
    (hX₀ : X₀.g = X₀'.g) (hX₁ : X₁.g = X₁'.g)
    (hS₀ : ∀ x, S₀ x = S₀' x) (hS₁ : ∀ x, S₁ x = S₁' x) :
    SignedFramedLevelCobordism S₀' S₁' where
  cobordism := C.cobordism
  source_eq := C.source_eq.trans (FramedLevelSet.eq_of_g_eq hX₀)
  target_eq := C.target_eq.trans (FramedLevelSet.eq_of_g_eq hX₁)
  toFun := C.toFun
  continuous := C.continuous
  nonzero := C.nonzero
  collar_zero := fun x t ht => (C.collar_zero x t ht).trans (hS₀ x)
  collar_one := fun x t ht => (C.collar_one x t ht).trans (hS₁ x)

theorem retype_flat {X₀ X₀' X₁ X₁' : FramedLevelSet n}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    {C : SignedFramedLevelCobordism S₀ S₁}
    {S₀' : FiberSign X₀'} {S₁' : FiberSign X₁'}
    {hX₀ : X₀.g = X₀'.g} {hX₁ : X₁.g = X₁'.g}
    {hS₀ : ∀ x, S₀ x = S₀' x} {hS₁ : ∀ x, S₁ x = S₁' x}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : C.SpatialFlatOutside c p R) :
    (retype C S₀' S₁' hX₀ hX₁ hS₀ hS₁).SpatialFlatOutside c p R :=
  h

/-! ## Equal defining maps -/

/-- The constant defining-map homotopy between two presentations with equal
defining maps. -/
def constantHomotopy {X Y : FramedLevelSet n} (hg : X.g = Y.g) :
    DefiningMapHomotopy X Y where
  H _ := X.g
  smooth := X.smooth.comp contDiff_snd
  H_zero := rfl
  H_one := hg
  fiber_eq := fun _ _ _ => rfl
  regular := fun _ _ _ x hx => X.regular x hx

/-- Presentations with the same defining map and the same fiber sign pattern
are joined by an explicit signed cobordism. -/
def gEqCobordism {X Y : FramedLevelSet n} (hg : X.g = Y.g)
    (S : FiberSign X) (T : FiberSign Y)
    (hsign : ∀ x ∈ Y.fiber, (0 < S x ↔ 0 < T x)) :
    SignedFramedLevelCobordism S T :=
  ((constantHomotopy hg).signedCobordism S).trans
    (signInterpolationCobordism
      (S.restrict (constantHomotopy hg).fiber_subset) T
      (by
        intro x hx
        simpa using hsign x hx))

theorem gEqCobordism_flat {X Y : FramedLevelSet n} {hg : X.g = Y.g}
    {S : FiberSign X} {T : FiberSign Y}
    {hsign : ∀ x ∈ Y.fiber, (0 < S x ↔ 0 < T x)}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hX : X.FlatOutside c p R) :
    (gEqCobordism hg S T hsign).SpatialFlatOutside c p R := by
  have h₁ : ((constantHomotopy hg).signedCobordism S).SpatialFlatOutside
      c p R := by
    intro v hv
    show X.g (initCLM (n + 1) v) = c
    exact hX _ hv
  have h₂ : (signInterpolationCobordism
      (S.restrict (constantHomotopy hg).fiber_subset) T
      (by intro x hx; simpa using hsign x hx)).SpatialFlatOutside c p R := by
    intro v hv
    show Y.g (initCLM (n + 1) v) = c
    rw [← hg]
    exact hX _ hv
  have := spatialFlatOutside_trans h₁ h₂
  rwa [max_self] at this

/-- Connector form of `gEqCobordism`. -/
theorem gEqConnector {X Y : FramedLevelSet n} (hg : X.g = Y.g)
    (S : FiberSign X) (T : FiberSign Y)
    (hsign : ∀ x ∈ Y.fiber, (0 < S x ↔ 0 < T x)) :
    SignedConnector S T :=
  ⟨gEqCobordism hg S T hsign⟩

/-! ## Translation of signed cobordisms -/

/-- The space-time translation of a spatial vector acts on `spaceTime`
coordinates as a spatial translation. -/
theorem spaceTime_sub_embed (x w : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    spaceTime x t - embedCLM (n + 1) w = spaceTime (x - w) t := by
  rw [spaceTime_eq_affine, spaceTime_eq_affine, map_sub]
  abel

/-- Translation of a framed level cobordism by a spatial vector. -/
def translateFramed (C : FramedLevelCobordism n)
    (w : EuclideanSpace ℝ (Fin (n + 1))) : FramedLevelCobordism n where
  X₀ := C.X₀.translate w
  X₁ := C.X₁.translate w
  G v := C.G (v - embedCLM (n + 1) w)
  smooth := C.smooth.comp (contDiff_id.sub contDiff_const)
  spatial_bounded := by
    obtain ⟨R, hR⟩ := C.spatial_bounded
    refine ⟨R + ‖w‖, ?_⟩
    intro v hv
    have h := hR (v - embedCLM (n + 1) w) hv
    have hinit : initCLM (n + 1) (v - embedCLM (n + 1) w) =
        initCLM (n + 1) v - initCLM (n + 1) (embedCLM (n + 1) w) :=
      map_sub _ _ _
    have hie : initCLM (n + 1) (embedCLM (n + 1) w) = w := by
      apply (WithLp.equiv 2 _).injective
      funext j
      show (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp w) 0) j.castSucc = w j
      exact Fin.snoc_castSucc _ _ j
    rw [hinit, hie] at h
    calc ‖initCLM (n + 1) v‖ =
        ‖(initCLM (n + 1) v - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖initCLM (n + 1) v - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ R + ‖w‖ := by linarith
  regular := by
    intro v hv
    have hgd : HasFDerivAt C.G
        (fderiv ℝ C.G (v - embedCLM (n + 1) w))
        (v - embedCLM (n + 1) w) :=
      (C.smooth.differentiable infty_ne_zero _).hasFDerivAt
    have haff : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin (n + 1 + 1)) =>
          u - embedCLM (n + 1) w)
        (ContinuousLinearMap.id ℝ _) v :=
      (hasFDerivAt_id v).sub_const _
    have hEq : fderiv ℝ
        (fun u => C.G (u - embedCLM (n + 1) w)) v =
        (fderiv ℝ C.G (v - embedCLM (n + 1) w)).comp
          (ContinuousLinearMap.id ℝ _) :=
      (hgd.comp v haff).fderiv
    rw [hEq, ContinuousLinearMap.comp_id]
    exact C.regular _ hv
  collar_zero := by
    intro x t ht
    show C.G (spaceTime x t - embedCLM (n + 1) w) = (C.X₀.translate w).g x
    rw [spaceTime_sub_embed]
    exact C.collar_zero (x - w) t ht
  collar_one := by
    intro x t ht
    show C.G (spaceTime x t - embedCLM (n + 1) w) = (C.X₁.translate w).g x
    rw [spaceTime_sub_embed]
    exact C.collar_one (x - w) t ht

/-- Translation of a signed framed level cobordism by a spatial vector. -/
def translateCobordism {X₀ X₁ : FramedLevelSet n}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    (C : SignedFramedLevelCobordism S₀ S₁)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    SignedFramedLevelCobordism (S₀.translate w) (S₁.translate w) where
  cobordism := translateFramed C.cobordism w
  source_eq := by
    show C.cobordism.X₀.translate w = X₀.translate w
    rw [C.source_eq]
  target_eq := by
    show C.cobordism.X₁.translate w = X₁.translate w
    rw [C.target_eq]
  toFun v := C (v - embedCLM (n + 1) w)
  continuous := C.continuous.comp (continuous_id.sub continuous_const)
  nonzero := fun v hv => C.nonzero _ hv
  collar_zero := by
    intro x t ht
    show C (spaceTime x t - embedCLM (n + 1) w) = S₀ (x - w)
    rw [spaceTime_sub_embed]
    exact C.collar_zero (x - w) t ht
  collar_one := by
    intro x t ht
    show C (spaceTime x t - embedCLM (n + 1) w) = S₁ (x - w)
    rw [spaceTime_sub_embed]
    exact C.collar_one (x - w) t ht

theorem translateCobordism_flat {X₀ X₁ : FramedLevelSet n}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    {C : SignedFramedLevelCobordism S₀ S₁}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : C.SpatialFlatOutside c p R)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (translateCobordism C w).SpatialFlatOutside c (p + w) R := by
  intro v hv
  show C.cobordism.G (v - embedCLM (n + 1) w) = c
  apply h
  have hinit : initCLM (n + 1) (v - embedCLM (n + 1) w) =
      initCLM (n + 1) v - initCLM (n + 1) (embedCLM (n + 1) w) :=
    map_sub _ _ _
  have hie : initCLM (n + 1) (embedCLM (n + 1) w) = w := by
    apply (WithLp.equiv 2 _).injective
    funext j
    show (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp w) 0) j.castSucc = w j
    exact Fin.snoc_castSucc _ _ j
  rw [hinit, hie]
  have hdist : dist (initCLM (n + 1) v - w) p =
      dist (initCLM (n + 1) v) (p + w) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  rwa [hdist]

/-! ## The ambient translation connector -/

/-- A configuration is signed-cobordant to any of its translates. -/
theorem translationConnector {c : EuclideanSpace ℝ (Fin n)}
    (A : FlatSignedConfiguration n c)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    SignedConnector A.sign (A.translate w).sign := by
  refine ⟨retype
    ((SmoothAmbientIsotopy.translation w).signedCobordism A.sign)
    A.sign (A.translate w).sign rfl ?_ (fun _ => rfl) ?_⟩
  · funext x
    show A.X.g ((SmoothAmbientIsotopy.translation w).inverse 1 x) =
      A.X.g (x - w)
    rw [SmoothAmbientIsotopy.translation_inverse_endpoint]
  · intro x
    show A.sign ((SmoothAmbientIsotopy.translation w).inverse 1 x) =
      A.sign (x - w)
    rw [SmoothAmbientIsotopy.translation_inverse_endpoint]

/-! ## Certificate independence of juxtaposed signs -/

/-- On the common fiber, two juxtapositions of the same signs with different
flatness certificates agree. -/
theorem juxtapose_sign_eq_on_fiber
    {X₁ X₂ : FramedLevelSet n} (S₁ : FiberSign X₁) (S₂ : FiberSign X₂)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    {p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1))} {R₁ R₂ Q₁ Q₂ : ℝ}
    (h₁ : X₁.FlatOutside c p₁ R₁) (h₂ : X₂.FlatOutside c p₂ R₂)
    (hsep : R₁ + R₂ < dist p₁ p₂)
    (h₁' : X₁.FlatOutside c q₁ Q₁) (h₂' : X₂.FlatOutside c q₂ Q₂)
    (hsep' : Q₁ + Q₂ < dist q₁ q₂)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ X₁.fiber ∪ X₂.fiber) :
    S₁.juxtapose S₂ hc h₁ h₂ hsep x =
      S₁.juxtapose S₂ hc h₁' h₂' hsep' x := by
  rcases hx with hx | hx
  · rw [FiberSign.juxtapose_apply_left S₁ S₂ hc h₁ h₂ hsep
        (Metric.mem_ball.mp (h₁.fiber_subset_ball hc hx)).le,
      FiberSign.juxtapose_apply_left S₁ S₂ hc h₁' h₂' hsep'
        (Metric.mem_ball.mp (h₁'.fiber_subset_ball hc hx)).le]
  · rw [FiberSign.juxtapose_apply_right S₁ S₂ hc h₁ h₂ hsep
        (Metric.mem_ball.mp (h₂.fiber_subset_ball hc hx)).le,
      FiberSign.juxtapose_apply_right S₁ S₂ hc h₁' h₂' hsep'
        (Metric.mem_ball.mp (h₂'.fiber_subset_ball hc hx)).le]

/-! ## The kill predicate -/

/-- A flat configuration is killable when a spatially flat signed cobordism
collapses it to the empty background presentation, inside its certified ball
enlarged by one half. -/
def Killable {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    (A : FlatSignedConfiguration n c) : Prop :=
  ∃ C : SignedFramedLevelCobordism A.sign
      (FlatSignedConfiguration.empty c hc).sign,
    C.SpatialFlatOutside c A.center (A.radius + 1 / 2)

namespace Killable

variable {c : EuclideanSpace ℝ (Fin n)} {hc : c ≠ 0}

/-- Killability is translation invariant. -/
theorem translate {A : FlatSignedConfiguration n c}
    (h : Killable hc A) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    Killable hc (A.translate w) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨retype (translateCobordism C w)
    (A.translate w).sign (FlatSignedConfiguration.empty c hc).sign
    rfl rfl (fun _ => rfl) (fun _ => rfl), ?_⟩
  exact retype_flat (translateCobordism_flat hC w)

/-- Adjoining a killable piece on the standard axis preserves killability. -/
theorem cons {A : FlatSignedConfiguration n c} {p : FlatSignedConfiguration n c}
    (hA : Killable hc A) (hp : Killable hc p) :
    Killable hc (FlatSignedConfiguration.cons hc A p) := by
  classical
  set P := FlatSignedConfiguration.placeAfter A p with hPdef
  have hPkill : Killable hc P := by
    rw [hPdef]
    exact hp.translate _
  obtain ⟨Cp, hCp⟩ := hPkill
  obtain ⟨CA, hCA⟩ := hA
  have hdist : dist A.center P.center = A.radius + p.radius + 1 :=
    FlatSignedConfiguration.dist_center_placeAfter A p
  have hPrad : P.radius = p.radius := rfl
  -- separation for the extension: kill ball of `P` against the head ball
  have hsep₂ : A.radius + (P.radius + 1 / 2) < dist A.center P.center := by
    rw [hdist, hPrad]
    linarith
  -- the extension: cylinder on `A` against the kill of the placed piece
  have hreflFlat :
      (SignedFramedLevelCobordism.refl A.sign).SpatialFlatOutside
        c A.center A.radius :=
    SignedFramedLevelCobordism.spatialFlatOutside_refl A.sign A.flatOutside
  set Cext := (SignedFramedLevelCobordism.refl A.sign).juxtapose Cp hc
    hreflFlat hCp hsep₂ with hCext
  have hCextFlat := spatialFlatOutside_juxtapose hc hreflFlat hCp hsep₂
  -- entry: the cons sign against the extension source sign
  have hconsFlat := (FlatSignedConfiguration.cons hc A p).flatOutside
  have hstartSign : ∀ x ∈ (A.X.juxtapose P.X hc
        hreflFlat.flatOutside_source hCp.flatOutside_source hsep₂).fiber,
      (0 < (FlatSignedConfiguration.cons hc A p).sign x ↔
        0 < (A.sign.juxtapose P.sign hc
          hreflFlat.flatOutside_source hCp.flatOutside_source hsep₂) x) := by
    intro x hx
    rw [FramedLevelSet.fiber_juxtapose] at hx
    show 0 < (A.sign.juxtapose P.sign hc A.flatOutside P.flatOutside
        (FlatSignedConfiguration.separated_placeAfter A p)) x ↔
      0 < (A.sign.juxtapose P.sign hc hreflFlat.flatOutside_source
        hCp.flatOutside_source hsep₂) x
    rw [juxtapose_sign_eq_on_fiber A.sign P.sign hc
      A.flatOutside P.flatOutside
      (FlatSignedConfiguration.separated_placeAfter A p)
      hreflFlat.flatOutside_source hCp.flatOutside_source hsep₂ hx]
  set Cstart := gEqCobordism (rfl :
      (FlatSignedConfiguration.cons hc A p).X.g =
        (A.X.juxtapose P.X hc hreflFlat.flatOutside_source
          hCp.flatOutside_source hsep₂).g)
    (FlatSignedConfiguration.cons hc A p).sign
    (A.sign.juxtapose P.sign hc
      hreflFlat.flatOutside_source hCp.flatOutside_source hsep₂)
    hstartSign with hCstart
  have hCstartFlat : Cstart.SpatialFlatOutside c
      (FlatSignedConfiguration.cons hc A p).center
      (FlatSignedConfiguration.cons hc A p).radius :=
    gEqCobordism_flat hconsFlat
  -- exit: absorb the constant residue of the killed piece
  have hgend : (A.X.juxtapose
      (FlatSignedConfiguration.empty c hc).X hc
      hreflFlat.flatOutside_target hCp.flatOutside_target hsep₂).g =
      A.X.g := by
    funext v
    show A.X.g v + c - c = A.X.g v
    abel
  have hendSign : ∀ x ∈ A.X.fiber,
      (0 < (A.sign.juxtapose (FlatSignedConfiguration.empty c hc).sign hc
        hreflFlat.flatOutside_target hCp.flatOutside_target hsep₂) x ↔
        0 < A.sign x) := by
    intro x hx
    rw [FiberSign.juxtapose_apply_left A.sign _ hc
      hreflFlat.flatOutside_target hCp.flatOutside_target hsep₂
      (Metric.mem_ball.mp (A.flatOutside.fiber_subset_ball hc hx)).le]
  set Cend := gEqCobordism hgend
    (A.sign.juxtapose (FlatSignedConfiguration.empty c hc).sign hc
      hreflFlat.flatOutside_target hCp.flatOutside_target hsep₂)
    A.sign hendSign with hCend
  have hjuxtFlat : (A.X.juxtapose (FlatSignedConfiguration.empty c hc).X hc
      hreflFlat.flatOutside_target hCp.flatOutside_target
      hsep₂).FlatOutside c A.center A.radius := by
    intro v hv
    show A.X.g v + c - c = c
    rw [A.flatOutside v hv]
    abel
  have hCendFlat : Cend.SpatialFlatOutside c A.center A.radius :=
    gEqCobordism_flat hjuxtFlat
  -- compose everything
  refine ⟨Cstart.trans (Cext.trans (Cend.trans CA)), ?_⟩
  have h34 := spatialFlatOutside_trans hCendFlat hCA
  have h234 := spatialFlatOutside_trans hCextFlat h34
  have hCstartFlat' : Cstart.SpatialFlatOutside c A.center
      (dist A.center P.center + P.radius) := hCstartFlat
  have h1234 := spatialFlatOutside_trans hCstartFlat' h234
  have hcenter : (FlatSignedConfiguration.cons hc A p).center = A.center :=
    rfl
  have hradius : (FlatSignedConfiguration.cons hc A p).radius =
      dist A.center P.center + P.radius :=
    rfl
  have hgoal : (Cstart.trans (Cext.trans (Cend.trans CA))).SpatialFlatOutside
      c A.center
      (max (dist A.center P.center + P.radius)
        (max (max A.radius (dist A.center P.center + (P.radius + 1 / 2)))
          (max A.radius (A.radius + 1 / 2)))) := h1234
  have hbound : max (dist A.center P.center + P.radius)
      (max (max A.radius (dist A.center P.center + (P.radius + 1 / 2)))
        (max A.radius (A.radius + 1 / 2))) ≤
      (FlatSignedConfiguration.cons hc A p).radius + 1 / 2 := by
    rw [hradius, hdist, hPrad]
    have hp0 := p.radius_nonneg
    have hA0 := A.radius_nonneg
    apply max_le
    · linarith
    · apply max_le
      · apply max_le
        · linarith
        · linarith
      · apply max_le
        · linarith
        · linarith
  rw [hcenter]
  intro v hv
  apply hgoal
  have := hbound
  linarith

end Killable

/-- Reduction of a whole axial assembly: if the base and every listed piece
are killable, so is the assembled configuration. -/
theorem killable_assembleFrom {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0)
    (B : FlatSignedConfiguration n c)
    (l : List (FlatSignedConfiguration n c))
    (hB : Killable hc B) (hl : ∀ q ∈ l, Killable hc q) :
    Killable hc (FlatSignedConfiguration.assembleFrom hc B l) := by
  induction l using List.reverseRecOn with
  | nil => exact hB
  | append_singleton t q ih =>
      have hfold : FlatSignedConfiguration.assembleFrom hc B (t ++ [q]) =
          FlatSignedConfiguration.cons hc
            (FlatSignedConfiguration.assembleFrom hc B t) q := by
        rw [FlatSignedConfiguration.assembleFrom, List.foldl_append]
        rfl
      rw [hfold]
      refine Killable.cons ?_ (hl q (by simp))
      exact ih fun r hr => hl r (by simp [hr])

/-- Radius monotonicity of spatial flatness. -/
theorem spatialFlatOutside_mono_radius
    {X Y : FramedLevelSet n} {S : FiberSign X} {T : FiberSign Y}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R R' : ℝ}
    {C : SignedFramedLevelCobordism S T}
    (h : C.SpatialFlatOutside c p R) (hle : R ≤ R') :
    C.SpatialFlatOutside c p R' :=
  fun v hv => h v (le_trans hle hv)

/-- The background presentation has empty fiber. -/
theorem backgroundFLS_fiber_eq_empty {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ≠ 0) :
    (FlatSignedConfiguration.backgroundFLS c hc).fiber = (∅ : Set _) := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun h => hc h

/-! ## Removing the empty-fiber residue of a compact death -/

/-- The incoming compactified birth map has last output coordinate at least
one. -/
theorem sourceLevelMap_last_ge_one (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 3))) :
    1 ≤ CompactBirth.levelMap (m + 1) (-1) x (Fin.last (m + 1)) := by
  rw [CompactBirth.levelMap_apply_last]
  have h1 := CompactBirth.cutoff_nonneg x
  have h2 := CompactBirth.cutoff_le_one x
  have h3 : 0 ≤ StandardBirth.radialSq (m + 1) x := by
    unfold StandardBirth.radialSq
    positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - CompactBirth.cutoff x) h3]

/-- No convex combination of the empty-fiber birth source and the background
vanishes. -/
theorem ghost_interp_ne_zero (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : EuclideanSpace ℝ (Fin (m + 3))) :
    (1 - s) • CompactBirth.levelMap (m + 1) (-1) x +
      s • ConcreteConfigurationMorseReduction.compactBackground m ≠ 0 := by
  intro h
  have hlast := congrArg (fun q : EuclideanSpace ℝ (Fin (m + 2)) =>
    q (Fin.last (m + 1))) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hlast
  have hbg : ConcreteConfigurationMorseReduction.compactBackground m
      (Fin.last (m + 1)) = 1 := CompactBirth.background_apply_last (m + 1)
  rw [hbg] at hlast
  have hge := sourceLevelMap_last_ge_one m x
  nlinarith

/-- The flat birth source has empty fiber. -/
theorem sourceFLS_fiber_eq_empty (m : ℕ) :
    (CompactBirth.sourceFLS (m + 1)).fiber = (∅ : Set _) := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : CompactBirth.levelMap (m + 1) (-1) x = 0 := hx
  have hlast := congrArg (fun q : EuclideanSpace ℝ (Fin (m + 2)) =>
    q (Fin.last (m + 1))) hx'
  simp only [PiLp.zero_apply] at hlast
  have hge := sourceLevelMap_last_ge_one m x
  rw [hlast] at hge
  norm_num at hge

/-- The straight-line defining-map homotopy dissolving the empty-fiber death
residue into the constant background presentation. -/
def ghostHomotopy (m : ℕ) :
    DefiningMapHomotopy (CompactBirth.sourceFLS (m + 1))
      (FlatSignedConfiguration.backgroundFLS
        (ConcreteConfigurationMorseReduction.compactBackground m)
        (CompactBirth.background_ne_zero (m + 1))) where
  H s x := (1 - s) • CompactBirth.levelMap (m + 1) (-1) x +
    s • ConcreteConfigurationMorseReduction.compactBackground m
  smooth :=
    ((contDiff_const.sub contDiff_fst).smul
      ((CompactBirth.contDiff_levelMap (m + 1) (-1)).comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)
  H_zero := by
    funext x
    show (1 - 0 : ℝ) • CompactBirth.levelMap (m + 1) (-1) x +
      (0 : ℝ) • ConcreteConfigurationMorseReduction.compactBackground m =
      CompactBirth.levelMap (m + 1) (-1) x
    simp
  H_one := by
    funext x
    show (1 - 1 : ℝ) • CompactBirth.levelMap (m + 1) (-1) x +
      (1 : ℝ) • ConcreteConfigurationMorseReduction.compactBackground m =
      ConcreteConfigurationMorseReduction.compactBackground m
    simp
  fiber_eq := by
    intro s hs0 hs1
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      exact absurd h (ghost_interp_ne_zero m hs0 hs1 x)
    · intro hx
      rw [sourceFLS_fiber_eq_empty] at hx
      exact absurd hx (Set.notMem_empty x)
  regular := by
    intro s hs0 hs1 x hx
    rw [sourceFLS_fiber_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)

/-- The ghost dissolution is spatially flat. -/
theorem ghostHomotopy_flat (m : ℕ)
    (S : FiberSign (CompactBirth.sourceFLS (m + 1))) :
    ((ghostHomotopy m).signedCobordism S).SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 2 := by
  intro v hv
  show (1 - normRamp (vertC v)) •
      CompactBirth.levelMap (m + 1) (-1) (initCLM (m + 2 + 1) v) +
    normRamp (vertC v) •
      ConcreteConfigurationMorseReduction.compactBackground m =
    ConcreteConfigurationMorseReduction.compactBackground m
  have hsrc : (CompactBirth.sourceFLS (m + 1)).FlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 2 :=
    (CompactBirth.cobordism_spatialFlatOutside (m + 1)).flatOutside_X₀
  have hval : CompactBirth.levelMap (m + 1) (-1) (initCLM (m + 2 + 1) v) =
      ConcreteConfigurationMorseReduction.compactBackground m :=
    hsrc _ hv
  rw [hval, ← add_smul, sub_add_cancel, one_smul]

/-! ## Kill chains through the compact death -/

/-- A flat connector to the compact birth circle kills a radius-two piece at
the origin. -/
theorem killable_of_chain (m : ℕ)
    {A : FlatSignedConfiguration (m + 2)
      (ConcreteConfigurationMorseReduction.compactBackground m)}
    (hcenter : A.center = 0) (hradius : A.radius = 2)
    (h : ∃ C : SignedFramedLevelCobordism A.sign
        (CompactBirth.targetSign (m + 1)),
      C.SpatialFlatOutside
        (ConcreteConfigurationMorseReduction.compactBackground m) 0 (5 / 2)) :
    Killable (CompactBirth.background_ne_zero (m + 1)) A := by
  obtain ⟨C, hC⟩ := h
  have hdeath := CompactBirth.signedDeathCobordism_spatialFlatOutside (m + 1)
  have hghost := ghostHomotopy_flat m (CompactBirth.sourceSign (m + 1))
  have hbgflat : (FlatSignedConfiguration.backgroundFLS
      (ConcreteConfigurationMorseReduction.compactBackground m)
      (CompactBirth.background_ne_zero (m + 1))).FlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 0 :=
    fun v _ => rfl
  have hvac : ∀ x ∈ (FlatSignedConfiguration.backgroundFLS
      (ConcreteConfigurationMorseReduction.compactBackground m)
      (CompactBirth.background_ne_zero (m + 1))).fiber,
      (0 < (CompactBirth.sourceSign (m + 1)).restrict
        (ghostHomotopy m).fiber_subset x ↔
        0 < (FlatSignedConfiguration.empty
          (ConcreteConfigurationMorseReduction.compactBackground m)
          (CompactBirth.background_ne_zero (m + 1))).sign x) := by
    intro x hx
    rw [backgroundFLS_fiber_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)
  set Ci := signInterpolationCobordism
    ((CompactBirth.sourceSign (m + 1)).restrict (ghostHomotopy m).fiber_subset)
    (FlatSignedConfiguration.empty
      (ConcreteConfigurationMorseReduction.compactBackground m)
      (CompactBirth.background_ne_zero (m + 1))).sign hvac with hCi
  have hCiflat : Ci.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 0 :=
    fun v hv => hbgflat _ hv
  refine ⟨C.trans ((CompactBirth.signedDeathCobordism (m + 1)).trans
    (((ghostHomotopy m).signedCobordism
      (CompactBirth.sourceSign (m + 1))).trans Ci)), ?_⟩
  have h34 := spatialFlatOutside_trans hghost hCiflat
  have h234 := spatialFlatOutside_trans hdeath h34
  have h1234 := spatialFlatOutside_trans hC h234
  rw [hcenter, hradius]
  apply spatialFlatOutside_mono_radius h1234
  apply max_le
  · norm_num
  · apply max_le
    · norm_num
    · apply max_le <;> norm_num

/-- The negative-sheet version of `killable_of_chain`. -/
theorem killable_of_chain_neg (m : ℕ)
    {A : FlatSignedConfiguration (m + 2)
      (ConcreteConfigurationMorseReduction.compactBackground m)}
    (hcenter : A.center = 0) (hradius : A.radius = 2)
    (h : ∃ C : SignedFramedLevelCobordism A.sign
        (CompactBirth.targetSign (m + 1)).neg,
      C.SpatialFlatOutside
        (ConcreteConfigurationMorseReduction.compactBackground m) 0 (5 / 2)) :
    Killable (CompactBirth.background_ne_zero (m + 1)) A := by
  obtain ⟨C, hC⟩ := h
  have hdeath : ((CompactBirth.signedDeathCobordism (m + 1)).neg).SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 2 :=
    spatialFlatOutside_neg
      (CompactBirth.signedDeathCobordism_spatialFlatOutside (m + 1))
  have hghost := ghostHomotopy_flat m (CompactBirth.sourceSign (m + 1)).neg
  have hbgflat : (FlatSignedConfiguration.backgroundFLS
      (ConcreteConfigurationMorseReduction.compactBackground m)
      (CompactBirth.background_ne_zero (m + 1))).FlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 0 :=
    fun v _ => rfl
  have hvac : ∀ x ∈ (FlatSignedConfiguration.backgroundFLS
      (ConcreteConfigurationMorseReduction.compactBackground m)
      (CompactBirth.background_ne_zero (m + 1))).fiber,
      (0 < (CompactBirth.sourceSign (m + 1)).neg.restrict
        (ghostHomotopy m).fiber_subset x ↔
        0 < (FlatSignedConfiguration.empty
          (ConcreteConfigurationMorseReduction.compactBackground m)
          (CompactBirth.background_ne_zero (m + 1))).sign x) := by
    intro x hx
    rw [backgroundFLS_fiber_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)
  set Ci := signInterpolationCobordism
    ((CompactBirth.sourceSign (m + 1)).neg.restrict
      (ghostHomotopy m).fiber_subset)
    (FlatSignedConfiguration.empty
      (ConcreteConfigurationMorseReduction.compactBackground m)
      (CompactBirth.background_ne_zero (m + 1))).sign hvac with hCi
  have hCiflat : Ci.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 0 :=
    fun v hv => hbgflat _ hv
  refine ⟨C.trans (((CompactBirth.signedDeathCobordism (m + 1)).neg).trans
    (((ghostHomotopy m).signedCobordism
      (CompactBirth.sourceSign (m + 1)).neg).trans Ci)), ?_⟩
  have h34 := spatialFlatOutside_trans hghost hCiflat
  have h234 := spatialFlatOutside_trans hdeath h34
  have h1234 := spatialFlatOutside_trans hC h234
  rw [hcenter, hradius]
  apply spatialFlatOutside_mono_radius h1234
  apply max_le
  · norm_num
  · apply max_le
    · norm_num
    · apply max_le <;> norm_num

/-! ## The residual geometric interface -/

/-- The two bare flat connectors and the one split identification not
constructed in this file.  `oneKill` matches the harmonized tube circle with
the compact birth circle; `saddleTargetKill` matches the pants saddle target
with the compact birth circle; `splitToOne` identifies the standard split
Hopf pair with the harmonized once-twisted tube. -/
structure PieceKillInput (m : ℕ) (hm : 0 < m) : Prop where
  oneKill : ∃ C : SignedFramedLevelCobordism
      (StandardCircleLedgerConfiguration.onePos m).sign
      (CompactBirth.targetSign (m + 1)),
    C.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 (5 / 2)
  saddleTargetKill : ∃ C : SignedFramedLevelCobordism
      (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel m hm).target.sign
      (CompactBirth.targetSign (m + 1)),
    C.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground m) 0 (5 / 2)
  splitToOne : SignedConnector
    (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
      [(0 : ZMod 2)] [(0 : ZMod 2)]).sign
    (DiagonalStandardConfiguration.one m).sign

/-! ## Killability of the four reducible standard pieces -/

theorem killable_onePos (k : ℕ) (hm : 0 < k + 1)
    (D : PieceKillInput (k + 1) hm) :
    Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.onePos (k + 1)) := by
  apply killable_of_chain (k + 1) rfl rfl
  exact D.oneKill

theorem killable_oneNeg (k : ℕ) (hm : 0 < k + 1)
    (D : PieceKillInput (k + 1) hm) :
    Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.oneNeg (k + 1)) := by
  apply killable_of_chain_neg (k + 1) rfl rfl
  obtain ⟨C, hC⟩ := D.oneKill
  exact ⟨retype C.neg (StandardCircleLedgerConfiguration.oneNeg (k + 1)).sign
    (CompactBirth.targetSign (k + 2)).neg rfl rfl (fun _ => rfl)
    (fun _ => rfl), retype_flat (spatialFlatOutside_neg hC)⟩

theorem killable_zeroPairPos (k : ℕ) (hm : 0 < k + 1)
    (D : PieceKillInput (k + 1) hm) :
    Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.zeroPairPos k) := by
  apply killable_of_chain (k + 1) rfl rfl
  obtain ⟨C', hC'⟩ := D.saddleTargetKill
  set Cz := retype
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel (k + 1) hm).cobordism
    (StandardCircleLedgerConfiguration.zeroPairPos k).sign
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).target.sign
    rfl rfl (fun _ => rfl) (fun _ => rfl) with hCzdef
  refine ⟨Cz.trans C', ?_⟩
  have hZflat : (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).cobordism.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0 2 :=
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel (k + 1) hm).flatOutside
  have hCzflat : Cz.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0 2 :=
    retype_flat hZflat
  have h := spatialFlatOutside_trans hCzflat hC'
  apply spatialFlatOutside_mono_radius h
  apply max_le <;> norm_num

theorem killable_zeroPairNeg (k : ℕ) (hm : 0 < k + 1)
    (D : PieceKillInput (k + 1) hm) :
    Killable (CompactBirth.background_ne_zero (k + 2))
      (StandardCircleLedgerConfiguration.zeroPairNeg k) := by
  apply killable_of_chain_neg (k + 1) rfl rfl
  obtain ⟨C', hC'⟩ := D.saddleTargetKill
  set Cz := retype
    ((CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).cobordism.trans C').neg
    (StandardCircleLedgerConfiguration.zeroPairNeg k).sign
    (CompactBirth.targetSign (k + 2)).neg
    rfl rfl (fun _ => rfl) (fun _ => rfl) with hCzdef
  refine ⟨Cz, ?_⟩
  have hZflat : (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel
      (k + 1) hm).cobordism.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0 2 :=
    (CompactHopfPairPantsFrameLedger.zeroPairSaddleModel (k + 1) hm).flatOutside
  have h := spatialFlatOutside_trans hZflat hC'
  have h' := spatialFlatOutside_mono_radius h
    (by apply max_le <;> norm_num :
      max 2 (5 / 2) ≤ (5 / 2 : ℝ))
  have hCzflat : Cz.SpatialFlatOutside
      (ConcreteConfigurationMorseReduction.compactBackground (k + 1)) 0
      (5 / 2) :=
    retype_flat (spatialFlatOutside_neg h')
  exact hCzflat

/-! ## Surviving last piece -/

/-- Collapse a killable assembly underneath a surviving last piece: the
kill cobordism extends over the placed piece by juxtaposition with its
cylinder, the constant residue is absorbed, and the survivor is translated
back to its home position. -/
theorem connector_cons_of_killable {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ≠ 0) {F s : FlatSignedConfiguration n c}
    (hF : Killable hc F) :
    SignedConnector (FlatSignedConfiguration.cons hc F s).sign s.sign := by
  classical
  set P := FlatSignedConfiguration.placeAfter F s with hPdef
  obtain ⟨CF, hCF⟩ := hF
  have hdist : dist F.center P.center = F.radius + s.radius + 1 :=
    FlatSignedConfiguration.dist_center_placeAfter F s
  have hPrad : P.radius = s.radius := rfl
  have hsep : (F.radius + 1 / 2) + P.radius < dist F.center P.center := by
    rw [hdist, hPrad]
    linarith
  have hreflFlat :
      (SignedFramedLevelCobordism.refl P.sign).SpatialFlatOutside
        c P.center P.radius :=
    SignedFramedLevelCobordism.spatialFlatOutside_refl P.sign P.flatOutside
  set Cext := CF.juxtapose (SignedFramedLevelCobordism.refl P.sign) hc
    hCF hreflFlat hsep with hCext
  have hstart : SignedConnector (FlatSignedConfiguration.cons hc F s).sign
      (F.sign.juxtapose P.sign hc hCF.flatOutside_source
        hreflFlat.flatOutside_source hsep) := by
    apply gEqConnector
      (show (FlatSignedConfiguration.cons hc F s).X.g =
        (F.X.juxtapose P.X hc hCF.flatOutside_source
          hreflFlat.flatOutside_source hsep).g from rfl)
    intro x hx
    rw [FramedLevelSet.fiber_juxtapose] at hx
    show 0 < (F.sign.juxtapose P.sign hc F.flatOutside P.flatOutside
        (FlatSignedConfiguration.separated_placeAfter F s)) x ↔
      0 < (F.sign.juxtapose P.sign hc hCF.flatOutside_source
        hreflFlat.flatOutside_source hsep) x
    rw [juxtapose_sign_eq_on_fiber F.sign P.sign hc
      F.flatOutside P.flatOutside
      (FlatSignedConfiguration.separated_placeAfter F s)
      hCF.flatOutside_source hreflFlat.flatOutside_source hsep hx]
  have hgexit : ((FlatSignedConfiguration.empty c hc).X.juxtapose P.X hc
      hCF.flatOutside_target hreflFlat.flatOutside_target hsep).g =
      P.X.g := by
    funext v
    show c + P.X.g v - c = P.X.g v
    abel
  have hexit : SignedConnector
      ((FlatSignedConfiguration.empty c hc).sign.juxtapose P.sign hc
        hCF.flatOutside_target hreflFlat.flatOutside_target hsep)
      P.sign := by
    apply gEqConnector hgexit
    intro x hx
    rw [FiberSign.juxtapose_apply_right _ _ hc
      hCF.flatOutside_target hreflFlat.flatOutside_target hsep
      (Metric.mem_ball.mp (P.flatOutside.fiber_subset_ball hc hx)).le]
  have hback : SignedConnector P.sign s.sign :=
    SignedConnector.symm (translationConnector s _)
  exact SignedConnector.trans hstart
    (SignedConnector.trans ⟨Cext⟩ (SignedConnector.trans hexit hback))

/-! ## The main reduction -/

theorem standardSucc_to_diagonal (k : ℕ) (hm : 0 < k + 1)
    (D : PieceKillInput (k + 1) hm) (P N : MorseLedger) :
    SignedConnector
      (StandardCircleLedgerConfiguration.flatConfigOfLedgersSucc k P N).sign
      (DiagonalStandardConfiguration.standard (k + 1) P.delta).sign := by
  classical
  have hkill : ∀ q ∈ (List.replicate (P.count 1)
        (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
      List.replicate (N.count 1)
        (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairPos k) ++
      List.replicate (N.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairNeg k)),
      Killable (CompactBirth.background_ne_zero (k + 2)) q := by
    intro q hq
    simp only [List.mem_append, List.mem_replicate] at hq
    rcases hq with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact killable_onePos k hm D
    · exact killable_oneNeg k hm D
    · exact killable_zeroPairPos k hm D
    · exact killable_zeroPairNeg k hm D
  have hdelta : P.delta = ((P.count (0 : ZMod 2) % 2 : ℕ) : ZMod 2) :=
    (StandardCircleLedgerConfiguration.delta_eq_count_zero P).trans
      (ZMod.natCast_mod _ 2).symm
  rcases Nat.mod_two_eq_zero_or_one (P.count (0 : ZMod 2)) with he | he
  · -- delta zero: everything is killable
    have hd0 : P.delta = 0 := by
      rw [hdelta, he]
      simp
    have hstd : DiagonalStandardConfiguration.standard (k + 1) P.delta =
        DiagonalStandardConfiguration.zero (k + 1) := by
      rw [hd0]
      unfold DiagonalStandardConfiguration.standard
      rw [ite_eq_left rfl]
    rw [hstd]
    have hlist : StandardCircleLedgerConfiguration.pieces k P N =
        List.replicate (P.count 1)
          (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
        List.replicate (N.count 1)
          (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
        List.replicate (P.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairPos k) ++
        List.replicate (N.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairNeg k) := by
      show _ ++ List.replicate (P.count 0 % 2)
        (StandardCircleLedgerConfiguration.zeroSplit k) = _
      rw [he]
      simp
    show SignedConnector
      (FlatSignedConfiguration.assemble _
        (CompactBirth.background_ne_zero (k + 2))
        (StandardCircleLedgerConfiguration.pieces k P N)).sign
      (DiagonalStandardConfiguration.zero (k + 1)).sign
    rw [hlist]
    cases hL : List.replicate (P.count 1)
        (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
      List.replicate (N.count 1)
        (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairPos k) ++
      List.replicate (N.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairNeg k) with
      | nil => exact SignedConnector.refl _
      | cons Ahead t =>
        have hK := killable_assembleFrom
          (CompactBirth.background_ne_zero (k + 2)) Ahead t
          (hkill Ahead (by rw [hL]; simp))
          (fun r hr => hkill r (by rw [hL]; exact List.mem_cons_of_mem _ hr))
        obtain ⟨C, -⟩ := hK
        exact ⟨C⟩
  · -- delta one: the split survives at the end of the list
    have hd1 : P.delta = 1 := by
      rw [hdelta, he]
      simp
    have hstd : DiagonalStandardConfiguration.standard (k + 1) P.delta =
        DiagonalStandardConfiguration.one (k + 1) := by
      rw [hd1]
      unfold DiagonalStandardConfiguration.standard
      rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
    rw [hstd]
    have hsplitSrc : StandardCircleLedgerConfiguration.flatConfigOfLedgers
        (k + 1) hm [(0 : ZMod 2)] [(0 : ZMod 2)] =
        StandardCircleLedgerConfiguration.zeroSplit k := by
      show StandardCircleLedgerConfiguration.flatConfigOfLedgersSucc k
        [(0 : ZMod 2)] [(0 : ZMod 2)] = _
      have h01 : ([(0 : ZMod 2)]).count (1 : ZMod 2) = 0 := by decide
      have h00 : ([(0 : ZMod 2)]).count (0 : ZMod 2) = 1 := by decide
      show FlatSignedConfiguration.assemble _ _
        (StandardCircleLedgerConfiguration.pieces k
          [(0 : ZMod 2)] [(0 : ZMod 2)]) = _
      rw [StandardCircleLedgerConfiguration.pieces, h01, h00]
      norm_num
    have hsplit : SignedConnector
        (StandardCircleLedgerConfiguration.zeroSplit k).sign
        (DiagonalStandardConfiguration.one (k + 1)).sign := by
      have h := D.splitToOne
      rwa [hsplitSrc] at h
    have hlist : StandardCircleLedgerConfiguration.pieces k P N =
        (List.replicate (P.count 1)
          (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
        List.replicate (N.count 1)
          (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
        List.replicate (P.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairPos k) ++
        List.replicate (N.count 0 / 2)
          (StandardCircleLedgerConfiguration.zeroPairNeg k)) ++
        [StandardCircleLedgerConfiguration.zeroSplit k] := by
      show _ ++ List.replicate (P.count 0 % 2)
        (StandardCircleLedgerConfiguration.zeroSplit k) = _
      rw [he]
      simp
    show SignedConnector
      (FlatSignedConfiguration.assemble _
        (CompactBirth.background_ne_zero (k + 2))
        (StandardCircleLedgerConfiguration.pieces k P N)).sign
      (DiagonalStandardConfiguration.one (k + 1)).sign
    rw [hlist]
    cases hL : List.replicate (P.count 1)
        (StandardCircleLedgerConfiguration.onePos (k + 1)) ++
      List.replicate (N.count 1)
        (StandardCircleLedgerConfiguration.oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairPos k) ++
      List.replicate (N.count 0 / 2)
        (StandardCircleLedgerConfiguration.zeroPairNeg k) with
      | nil =>
        simp only [List.nil_append]
        exact hsplit
      | cons Ahead t =>
        have hfold : FlatSignedConfiguration.assemble _
            (CompactBirth.background_ne_zero (k + 2))
            ((Ahead :: t) ++ [StandardCircleLedgerConfiguration.zeroSplit k]) =
            FlatSignedConfiguration.cons
              (CompactBirth.background_ne_zero (k + 2))
              (FlatSignedConfiguration.assembleFrom
                (CompactBirth.background_ne_zero (k + 2)) Ahead t)
              (StandardCircleLedgerConfiguration.zeroSplit k) := by
          show FlatSignedConfiguration.assembleFrom _ Ahead
            (t ++ [StandardCircleLedgerConfiguration.zeroSplit k]) = _
          rw [FlatSignedConfiguration.assembleFrom, List.foldl_append]
          rfl
        rw [hfold]
        have hKF := killable_assembleFrom
          (CompactBirth.background_ne_zero (k + 2)) Ahead t
          (hkill Ahead (by rw [hL]; simp))
          (fun r hr => hkill r (by rw [hL]; exact List.mem_cons_of_mem _ hr))
        exact SignedConnector.trans
          (connector_cons_of_killable
            (CompactBirth.background_ne_zero (k + 2)) hKF)
          hsplit

/-! ## Dimension-generic wrappers -/

/-- **The standard-to-diagonal connector.**  From the standard circle
configuration of any ledger pair to the diagonal standard of its positive
invariant. -/
theorem nonempty_standard_to_diagonal (m : ℕ) (hm : 0 < m)
    (D : PieceKillInput m hm) (P N : MorseLedger) :
    SignedConnector
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign :=
  match m, hm, D with
  | (k + 1), hm, D => standardSucc_to_diagonal k hm D P N

/-- **The finish connector** of the ledger trace recursion: the standard
circle configuration of the canonical ledger pair maps to the diagonal
standard.  This is literally the `finish` argument consumed by
`ConcreteConfigurationBridgeCobordismTrace.Data.ofStandardLedgerKit` and by
`cobordismTraceOfLedgers`. -/
theorem finish_connector (m : ℕ) (hm : 0 < m) (D : PieceKillInput m hm)
    (P N : MorseLedger) :
    SignedConnector
      (ConcreteConfigurationBridgeCobordismTrace.standardState m hm
        (MorseLedger.canonical P.delta) (MorseLedger.canonical N.delta)).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign := by
  have h := nonempty_standard_to_diagonal m hm D
    (MorseLedger.canonical P.delta) (MorseLedger.canonical N.delta)
  rw [MorseLedger.delta_canonical] at h
  exact h

/-! ## The capstone: bridge data from one entry connector -/

/-- **Bridge reduction to the entry connector.**  Given only a signed
connector from a bridge fiber to the standard circle configuration of its
own ledgers, the complete cobordism-trace bridge datum exists.  The whole
`Kbridge` supply therefore reduces to the family of entry connectors. -/
theorem nonempty_bridgeData_of_entry {m : ℕ} {z : StableSpherePi (m + 2)}
    {B : BridgeData (m + 2) z} (hm : 0 < m) (D : PieceKillInput m hm)
    (entry : SignedConnector B.fiberSign
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
        (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)).sign) :
    Nonempty (ConcreteConfigurationBridgeCobordismTrace.Data m B) := by
  refine ⟨?_⟩
  exact
    { zeroPairSaddle :=
        CompactHopfPairPantsFrameLedger.zeroPairSaddleModel m hm
      plan :=
        { source := DiagonalStandardConfiguration.standard m
            (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta
          trace :=
            ConcreteConfigurationBridgeCobordismTrace.CobordismTrace.refl _ }
      initial := SignedConnector.trans entry
        (nonempty_standard_to_diagonal m hm D
          (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
          (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)) }

end StandardCircleMoveKit
end Submission
