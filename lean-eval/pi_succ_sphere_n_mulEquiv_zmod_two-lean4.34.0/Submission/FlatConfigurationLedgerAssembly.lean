import Mathlib
import Submission.FlatConfigurationLedger

/-!
# Frame ledgers of translated and assembled flat configurations

`FlatConfigurationAssembly` places finitely many flat signed configurations
on the standard axis by translation and juxtaposition.  This file completes
the ledger calculus for that assembly language:

* translation does not change the positive or negative frame ledger (up to
  the permutation of the classical enumeration);
* consequently the axial `cons` and the full `assemble` fold split their
  ledgers as concatenations.

The `cons` computation is stated as a first-class lemma so that downstream
List recursions over compact head moves can consume it one step at a time.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

open Set Function Metric

variable {n : ℕ}

/-! ## The translated tamed field -/

namespace FramedLevelSet

/-- The derivative of a translated presentation. -/
theorem fderiv_translate_g (X : FramedLevelSet n)
    (w x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (X.translate w).g x = fderiv ℝ X.g (x - w) := by
  have hgd : HasFDerivAt X.g (fderiv ℝ X.g (x - w)) (x - w) :=
    (X.smooth.differentiable infty_ne_zero _).hasFDerivAt
  have haff : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u - w)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const w
  have hEq : fderiv ℝ (fun u => X.g (u - w)) x =
      (fderiv ℝ X.g (x - w)).comp (ContinuousLinearMap.id ℝ _) :=
    (hgd.comp x haff).fderiv
  rw [show (X.translate w).g = fun u => X.g (u - w) from rfl, hEq,
    ContinuousLinearMap.comp_id]

/-- The translated fiber is the translation image of the fiber. -/
theorem fiber_translate_eq_image (X : FramedLevelSet n)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (X.translate w).fiber =
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) '' X.fiber := by
  ext v
  rw [X.mem_fiber_translate]
  constructor
  · intro h
    exact ⟨v - w, h, sub_add_cancel v w⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_right] using hy

/-- Translation by a fixed vector is an isometry. -/
theorem isometry_add_const (w : EuclideanSpace ℝ (Fin (n + 1))) :
    Isometry (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) :=
  Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]

end FramedLevelSet

namespace TamedField

variable {X : FramedLevelSet n}

/-- Translation of a tamed field along the translated presentation. -/
def translate (V : TamedField X) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    TamedField (X.translate w) where
  v x := V.v (x - w)
  delta := V.delta
  delta_pos := V.delta_pos
  smooth := V.smooth.comp (contDiff_id.sub contDiff_const)
  norm_le x := V.norm_le (x - w)
  eq_tau x hx := by
    have hx' : x - w ∈ Metric.cthickening V.delta X.fiber := by
      rw [X.fiber_translate_eq_image w] at hx
      rw [Metric.mem_cthickening_iff] at hx ⊢
      have himg := Metric.infEDist_image (x := x - w) (t := X.fiber)
        (FramedLevelSet.isometry_add_const w)
      rw [sub_add_cancel x w] at himg
      rw [← himg]
      exact hx
    have htau := V.eq_tau (x - w) hx'
    have hfd : fderiv ℝ X.g (x - w) = fderiv ℝ (X.translate w).g x :=
      (X.fderiv_translate_g w x).symm
    calc
      V.v (x - w) = tauField X.g (x - w) := htau
      _ = tauField (X.translate w).g x := tauField_eq_of_fderiv_eq hfd
  fderiv_zero x := by
    rw [X.fderiv_translate_g w x]
    exact V.fderiv_zero (x - w)
  lipschitz := by
    obtain ⟨K, hK⟩ := V.lipschitz
    refine ⟨K, fun a b => ?_⟩
    have h := hK (a - w) (b - w)
    have hd : dist (a - w) (b - w) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    have he : edist (a - w) (b - w) = edist a b := by
      rw [edist_dist, edist_dist, hd]
    rwa [he] at h

@[simp] theorem translate_v (V : TamedField X)
    (w x : EuclideanSpace ℝ (Fin (n + 1))) :
    (V.translate w).v x = V.v (x - w) :=
  rfl

/-- The flow of the translated field is the translated flow. -/
theorem translate_flow (V : TamedField X)
    (w p : EuclideanSpace ℝ (Fin (n + 1))) :
    (V.translate w).flow p = fun t => V.flow (p - w) t + w := by
  apply (V.translate w).solution_unique (t₀ := 0)
  · exact (V.translate w).hasDerivAt_flow p
  · intro t
    have h := (V.hasDerivAt_flow (p - w) t).add_const w
    have hval : V.v (V.flow (p - w) t) =
        (V.translate w).v (V.flow (p - w) t + w) := by
      rw [translate_v, add_sub_cancel_right]
    rwa [hval] at h
  · rw [(V.translate w).flow_zero, V.flow_zero, sub_add_cancel]

/-- The orbits of the translated field are the translated orbits. -/
theorem translate_orbit (V : TamedField X)
    (w p : EuclideanSpace ℝ (Fin (n + 1))) :
    (V.translate w).orbit p =
      (fun y : EuclideanSpace ℝ (Fin (n + 1))
        => y + w) '' V.orbit (p - w) := by
  unfold TamedField.orbit
  rw [V.translate_flow w p]
  exact Set.range_comp
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) (V.flow (p - w))

/-- Adding a constant does not change periodicity. -/
private theorem periodic_add_const_iff
    {f : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {w : EuclideanSpace ℝ (Fin (n + 1))} {T : ℝ} :
    Function.Periodic (fun t => f t + w) T ↔ Function.Periodic f T := by
  constructor
  · intro h t
    exact add_right_cancel (h t)
  · intro h t
    show f (t + T) + w = f t + w
    rw [h t]

/-- The fundamental period is translation invariant. -/
theorem translate_fundamentalPeriod (V : TamedField X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : q ∈ (X.translate w).fiber) :
    (V.translate w).fundamentalPeriod hq =
      V.fundamentalPeriod (X.mem_fiber_translate.mp hq) := by
  have hp : q - w ∈ X.fiber := X.mem_fiber_translate.mp hq
  apply le_antisymm
  · apply (V.translate w).fundamentalPeriod_le_period hq
      (V.fundamentalPeriod_pos hp)
    rw [V.translate_flow w q]
    exact periodic_add_const_iff.mpr (V.fundamentalPeriod_periodic hp)
  · apply V.fundamentalPeriod_le_period hp
      ((V.translate w).fundamentalPeriod_pos hq)
    have h := (V.translate w).fundamentalPeriod_periodic hq
    rw [V.translate_flow w q] at h
    exact periodic_add_const_iff.mp h

/-- The intrinsic frame class is translation invariant. -/
theorem translate_fundamentalFrameClass (V : TamedField X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : q ∈ (X.translate w).fiber) :
    (V.translate w).fundamentalFrameClass hq =
      V.fundamentalFrameClass (X.mem_fiber_translate.mp hq) := by
  have hp : q - w ∈ X.fiber := X.mem_fiber_translate.mp hq
  apply loopClassZ2_congr_fun ((V.translate w).fundamentalFrameLoop_closed hq)
    (V.fundamentalFrameLoop_closed hp)
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  change frameLoop (X.translate w) ((V.translate w).flow q)
      ((u : ℝ) * (V.translate w).fundamentalPeriod hq) =
    frameLoop X (V.flow (q - w)) ((u : ℝ) * V.fundamentalPeriod hp)
  rw [V.translate_fundamentalPeriod w hq, V.translate_flow w q]
  unfold frameLoop
  have hfd : fderiv ℝ (X.translate w).g
      (V.flow (q - w) ((u : ℝ) * V.fundamentalPeriod hp) + w) =
      fderiv ℝ X.g (V.flow (q - w) ((u : ℝ) * V.fundamentalPeriod hp)) := by
    rw [X.fderiv_translate_g w, add_sub_cancel_right]
  rw [frameAt_eq_of_fderiv_eq hfd]

end TamedField

/-! ## Translation invariance of the positive frame ledger -/

section TranslateLedger

variable {X : FramedLevelSet n}

/-- Translated components are components of the translated field. -/
theorem translate_image_mem_orbitFinset (V : TamedField X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    {O : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hO : O ∈ V.orbitFinset) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1))
      => y + w) '' O ∈ (V.translate w).orbitFinset := by
  obtain ⟨p, hp, rfl⟩ := V.mem_orbitFinset.mp hO
  rw [(V.translate w).mem_orbitFinset]
  refine ⟨p + w, ?_, ?_⟩
  · rw [X.mem_fiber_translate, add_sub_cancel_right]
    exact hp
  · rw [V.translate_orbit w (p + w), add_sub_cancel_right]

/-- Untranslated components of the translated field are components of the
original field. -/
theorem translate_preimage_mem_orbitFinset (V : TamedField X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hP : P ∈ (V.translate w).orbitFinset) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1))
      => y - w) '' P ∈ V.orbitFinset := by
  obtain ⟨q, hq, rfl⟩ := (V.translate w).mem_orbitFinset.mp hP
  rw [V.mem_orbitFinset]
  refine ⟨q - w, X.mem_fiber_translate.mp hq, ?_⟩
  rw [V.translate_orbit w q, Set.image_image]
  have : (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x + w - w) = id := by
    funext x
    simp
  rw [this, Set.image_id]

private theorem image_sub_add_cancel
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) ''
      ((fun y : EuclideanSpace ℝ (Fin (n + 1))
        => y - w) '' A) = A := by
  rw [Set.image_image]
  have : (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x - w + w) = id := by
    funext x
    simp
  rw [this, Set.image_id]

private theorem image_add_sub_cancel
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y - w) ''
      ((fun y : EuclideanSpace ℝ (Fin (n + 1))
        => y + w) '' A) = A := by
  rw [Set.image_image]
  have : (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x + w - w) = id := by
    funext x
    simp
  rw [this, Set.image_id]

/-- Positive membership transfers along translation of a component. -/
theorem translate_image_subset_positivePart_iff (S : FiberSign X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) '' O ⊆
        (S.translate w).positivePart ↔ O ⊆ S.positivePart := by
  constructor
  · intro h x hx
    have hmem := h ⟨x, hx, rfl⟩
    rw [S.mem_positivePart_translate] at hmem
    rwa [add_sub_cancel_right] at hmem
  · rintro h y ⟨x, hx, rfl⟩
    rw [S.mem_positivePart_translate, add_sub_cancel_right]
    exact h hx

/-- Frame classes are translation invariant, componentwise. -/
theorem translate_orbitFrameClass (V : TamedField X)
    (w : EuclideanSpace ℝ (Fin (n + 1))) (O : V.OrbitIndex)
    (hmem : (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) ''
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈
        (V.translate w).orbitFinset) :
    V.orbitFrameClass O =
      (V.translate w).orbitFrameClass ⟨_, hmem⟩ := by
  set q := (V.translate w).orbitPoint ⟨_, hmem⟩ with hqdef
  have hqfib : q ∈ (X.translate w).fiber :=
    (V.translate w).orbitPoint_mem_fiber ⟨_, hmem⟩
  have hqmem : q ∈ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y + w) ''
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have h := (V.translate w).orbitPoint_orbit ⟨_, hmem⟩
    exact h.symm.subset ((V.translate w).mem_orbit_self q)
  obtain ⟨x, hxO, hxq⟩ := hqmem
  have hx : q - w ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← hxq, add_sub_cancel_right]
    exact hxO
  have hp := V.orbitPoint_mem_fiber O
  have hxOrbit : q - w ∈ V.orbit (V.orbitPoint O) := by
    rw [← V.orbitPoint_orbit O]
    exact hx
  calc
    V.orbitFrameClass O = V.fundamentalFrameClass hp := rfl
    _ = V.fundamentalFrameClass (V.orbit_subset_fiber hp hxOrbit) :=
      (V.fundamentalFrameClass_eq_of_mem_orbit hp hxOrbit).symm
    _ = (V.translate w).fundamentalFrameClass hqfib :=
      (V.translate_fundamentalFrameClass w hqfib).symm
    _ = (V.translate w).orbitFrameClass ⟨_, hmem⟩ := rfl

/-- The selected positive components are translation equivariant. -/
def translateSelectedOrbitEquiv (S : FiberSign X) (V : TamedField X)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    V.SelectedOrbitIndex (S.positiveOrbitCollection V) ≃
      (V.translate w).SelectedOrbitIndex
        ((S.translate w).positiveOrbitCollection (V.translate w)) where
  toFun O :=
    ⟨⟨(fun y : EuclideanSpace ℝ (Fin (n + 1))
        => y + w) '' O.1.1, translate_image_mem_orbitFinset V w O.1.2⟩,
      (translate_image_subset_positivePart_iff S w O.1.1).mpr O.2⟩
  invFun P :=
    ⟨⟨(fun y : EuclideanSpace ℝ (Fin (n + 1))
        => y - w) '' P.1.1, translate_preimage_mem_orbitFinset V w P.1.2⟩, by
      apply (translate_image_subset_positivePart_iff S w _).mp
      rw [image_sub_add_cancel]
      exact P.2⟩
  left_inv O := selected_ext (image_add_sub_cancel O.1.1 w)
  right_inv P := selected_ext (image_sub_add_cancel P.1.1 w)

/-- The translated selected equivalence preserves frame classes. -/
theorem translateSelectedOrbitEquiv_frameClass (S : FiberSign X)
    (V : TamedField X) (w : EuclideanSpace ℝ (Fin (n + 1)))
    (O : V.SelectedOrbitIndex (S.positiveOrbitCollection V)) :
    V.orbitFrameClass O.1 =
      (V.translate w).orbitFrameClass
        ((translateSelectedOrbitEquiv S V w O).1) :=
  translate_orbitFrameClass V w O.1 _

namespace FiberSign

/-- **Translation invariance of the positive frame ledger.** -/
theorem positiveFrameLedger_translate (S : FiberSign X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (W : TamedField (X.translate w)) (V : TamedField X) :
    ((S.translate w).positiveFrameLedger W).Perm
      (S.positiveFrameLedger V) := by
  have h1 : ((S.translate w).positiveFrameLedger W).Perm
      ((S.translate w).positiveFrameLedger (V.translate w)) :=
    (S.translate w).positiveFrameLedger_perm_of_tamedField W (V.translate w)
  have h2 : (S.positiveFrameLedger V).Perm
      ((S.translate w).positiveFrameLedger (V.translate w)) :=
    V.selectedFrameLedger_perm_of_equiv (V.translate w) _ _
      (translateSelectedOrbitEquiv S V w)
      (translateSelectedOrbitEquiv_frameClass S V w)
  exact h1.trans h2.symm

/-- Negation commutes with translation of sign labels. -/
theorem neg_translate (S : FiberSign X)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    (S.translate w).neg = S.neg.translate w :=
  FiberSign.eq_of_toFun_eq rfl

/-- **Translation invariance of the negative frame ledger.** -/
theorem negativeFrameLedger_translate (S : FiberSign X)
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (W : TamedField (X.translate w)) (V : TamedField X) :
    ((S.translate w).neg.positiveFrameLedger W).Perm
      (S.neg.positiveFrameLedger V) := by
  rw [S.neg_translate w]
  exact S.neg.positiveFrameLedger_translate w W V

end FiberSign

end TranslateLedger

/-! ## Ledgers of flat signed configurations -/

namespace FlatSignedConfiguration

variable {c : EuclideanSpace ℝ (Fin n)}

/-- The positive frame ledger of a flat signed configuration, with the
canonical tamed-field choice. -/
def positiveLedger (A : FlatSignedConfiguration n c) : MorseLedger :=
  A.sign.positiveFrameLedger A.X.exists_tamedField.some

/-- The negative frame ledger of a flat signed configuration, with the
canonical tamed-field choice. -/
def negativeLedger (A : FlatSignedConfiguration n c) : MorseLedger :=
  A.sign.neg.positiveFrameLedger A.X.exists_tamedField.some

/-- Any tamed field computes the canonical positive ledger up to
permutation. -/
theorem positiveFrameLedger_perm_positiveLedger
    (A : FlatSignedConfiguration n c) (V : TamedField A.X) :
    (A.sign.positiveFrameLedger V).Perm A.positiveLedger :=
  A.sign.positiveFrameLedger_perm_of_tamedField V A.X.exists_tamedField.some

/-- Any tamed field computes the canonical negative ledger up to
permutation. -/
theorem negativeFrameLedger_perm_negativeLedger
    (A : FlatSignedConfiguration n c) (V : TamedField A.X) :
    (A.sign.neg.positiveFrameLedger V).Perm A.negativeLedger :=
  A.sign.neg.positiveFrameLedger_perm_of_tamedField V
    A.X.exists_tamedField.some

/-- Translation preserves the positive ledger. -/
theorem positiveLedger_translate (A : FlatSignedConfiguration n c)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ((A.translate w).positiveLedger).Perm A.positiveLedger :=
  A.sign.positiveFrameLedger_translate w
    (A.translate w).X.exists_tamedField.some A.X.exists_tamedField.some

/-- Translation preserves the negative ledger. -/
theorem negativeLedger_translate (A : FlatSignedConfiguration n c)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ((A.translate w).negativeLedger).Perm A.negativeLedger :=
  A.sign.negativeFrameLedger_translate w
    (A.translate w).X.exists_tamedField.some A.X.exists_tamedField.some

/-- Recentering preserves the positive ledger. -/
theorem positiveLedger_recenter (A : FlatSignedConfiguration n c)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ((A.recenter p).positiveLedger).Perm A.positiveLedger :=
  A.positiveLedger_translate (p - A.center)

/-- Recentering preserves the negative ledger. -/
theorem negativeLedger_recenter (A : FlatSignedConfiguration n c)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ((A.recenter p).negativeLedger).Perm A.negativeLedger :=
  A.negativeLedger_translate (p - A.center)

/-- The positive ledger of a juxtaposition is the concatenation of the two
positive ledgers, up to permutation. -/
theorem positiveLedger_juxtapose (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c)
    (hsep : A.radius + B.radius < dist A.center B.center) :
    ((juxtapose hc A B hsep).positiveLedger).Perm
      (A.positiveLedger ++ B.positiveLedger) :=
  FiberSign.positiveFrameLedger_juxtapose A.sign B.sign hc
    A.flatOutside B.flatOutside hsep
    (juxtapose hc A B hsep).X.exists_tamedField.some
    A.X.exists_tamedField.some B.X.exists_tamedField.some

/-- The negative ledger of a juxtaposition is the concatenation of the two
negative ledgers, up to permutation. -/
theorem negativeLedger_juxtapose (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c)
    (hsep : A.radius + B.radius < dist A.center B.center) :
    ((juxtapose hc A B hsep).negativeLedger).Perm
      (A.negativeLedger ++ B.negativeLedger) :=
  FiberSign.negativeFrameLedger_juxtapose A.sign B.sign hc
    A.flatOutside B.flatOutside hsep
    (juxtapose hc A B hsep).X.exists_tamedField.some
    A.X.exists_tamedField.some B.X.exists_tamedField.some

/-- **Axial cons splits the positive ledger.**  This is the step lemma for
List recursions over assembled configurations. -/
theorem positiveLedger_cons (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c) :
    ((cons hc A B).positiveLedger).Perm
      (A.positiveLedger ++ B.positiveLedger) := by
  refine (positiveLedger_juxtapose hc A (placeAfter A B)
    (separated_placeAfter A B)).trans ?_
  exact (List.Perm.refl A.positiveLedger).append
    (B.positiveLedger_recenter
      (axisPoint A.center (A.radius + B.radius + 1)))

/-- **Axial cons splits the negative ledger.** -/
theorem negativeLedger_cons (hc : c ≠ 0)
    (A B : FlatSignedConfiguration n c) :
    ((cons hc A B).negativeLedger).Perm
      (A.negativeLedger ++ B.negativeLedger) := by
  refine (negativeLedger_juxtapose hc A (placeAfter A B)
    (separated_placeAfter A B)).trans ?_
  exact (List.Perm.refl A.negativeLedger).append
    (B.negativeLedger_recenter
      (axisPoint A.center (A.radius + B.radius + 1)))

/-- The empty configuration has empty fiber. -/
theorem empty_fiber (hc : c ≠ 0) :
    (empty c hc).X.fiber = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun h => hc h

/-- The empty configuration has empty positive ledger. -/
theorem empty_positiveLedger (hc : c ≠ 0) :
    (empty c hc).positiveLedger = [] := by
  apply FiberSign.positiveFrameLedger_eq_nil_of_positivePart_eq_empty
  apply Set.eq_empty_of_subset_empty
  rw [← empty_fiber hc]
  exact (empty c hc).sign.positivePart_subset_fiber

/-- The empty configuration has empty negative ledger. -/
theorem empty_negativeLedger (hc : c ≠ 0) :
    (empty c hc).negativeLedger = [] := by
  apply FiberSign.positiveFrameLedger_eq_nil_of_positivePart_eq_empty
  apply Set.eq_empty_of_subset_empty
  rw [← empty_fiber hc]
  exact (empty c hc).sign.neg.positivePart_subset_fiber

/-- The recursive fold splits the positive ledger over the whole list. -/
theorem positiveLedger_assembleFrom (hc : c ≠ 0)
    (A : FlatSignedConfiguration n c)
    (tail : List (FlatSignedConfiguration n c)) :
    ((assembleFrom hc A tail).positiveLedger).Perm
      (A.positiveLedger ++ (tail.map positiveLedger).flatten) := by
  induction tail generalizing A with
  | nil =>
      exact List.Perm.of_eq (by simp)
  | cons B t ih =>
      rw [assembleFrom_cons]
      refine (ih (cons hc A B)).trans ?_
      refine ((positiveLedger_cons hc A B).append
        (List.Perm.refl (t.map positiveLedger).flatten)).trans ?_
      exact List.Perm.of_eq
        (by rw [List.map_cons, List.flatten_cons, List.append_assoc])

/-- The recursive fold splits the negative ledger over the whole list. -/
theorem negativeLedger_assembleFrom (hc : c ≠ 0)
    (A : FlatSignedConfiguration n c)
    (tail : List (FlatSignedConfiguration n c)) :
    ((assembleFrom hc A tail).negativeLedger).Perm
      (A.negativeLedger ++ (tail.map negativeLedger).flatten) := by
  induction tail generalizing A with
  | nil =>
      exact List.Perm.of_eq (by simp)
  | cons B t ih =>
      rw [assembleFrom_cons]
      refine (ih (cons hc A B)).trans ?_
      refine ((negativeLedger_cons hc A B).append
        (List.Perm.refl (t.map negativeLedger).flatten)).trans ?_
      exact List.Perm.of_eq
        (by rw [List.map_cons, List.flatten_cons, List.append_assoc])

/-- **The assembled positive ledger is the concatenation of the piece
ledgers.** -/
theorem positiveLedger_assemble (hc : c ≠ 0)
    (pieces : List (FlatSignedConfiguration n c)) :
    ((assemble c hc pieces).positiveLedger).Perm
      (pieces.map positiveLedger).flatten := by
  cases pieces with
  | nil =>
      exact List.Perm.of_eq (by simp [empty_positiveLedger hc])
  | cons A tail =>
      rw [assemble_cons]
      refine (positiveLedger_assembleFrom hc A tail).trans ?_
      exact List.Perm.of_eq
        (by rw [List.map_cons, List.flatten_cons])

/-- **The assembled negative ledger is the concatenation of the piece
ledgers.** -/
theorem negativeLedger_assemble (hc : c ≠ 0)
    (pieces : List (FlatSignedConfiguration n c)) :
    ((assemble c hc pieces).negativeLedger).Perm
      (pieces.map negativeLedger).flatten := by
  cases pieces with
  | nil =>
      exact List.Perm.of_eq (by simp [empty_negativeLedger hc])
  | cons A tail =>
      rw [assemble_cons]
      refine (negativeLedger_assembleFrom hc A tail).trans ?_
      exact List.Perm.of_eq
        (by rw [List.map_cons, List.flatten_cons])

end FlatSignedConfiguration

end Submission
