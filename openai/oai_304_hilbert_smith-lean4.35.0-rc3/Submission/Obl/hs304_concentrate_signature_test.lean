import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_concentrate_signature_test.Helpers

/-!
# `Submission.hs304_concentrate_signature_test` (Proposition 5.8)

Transport the pinch into a ball inside the invariant open set `U` given by the
finite sheets (`PinchTransport`); then the test is nullhomotopic on the closed
invariant complement `E` of `U` in `W⁺`; descend that nullhomotopy up to a
self-map of nonzero degree (`OrbitNullhomotopy`) to `E/G`, which is a closed
subset `F` of `Y = W⁺/G` through a closed embedding; extend the homotopy over
`Y` (`SphereHomotopyExtension`). Its endpoint is constant off `V = q(U)`.
-/

namespace Submission.Obl.hs304_concentrate_signature_test

open Set Metric Topology Filter
open Submission.Lib.HS304LocalInterfaces Submission.Seed.HSPort.hs_newman

noncomputable section

/-- Proposition 5.8 for a given nonempty invariant open `U ⊆ W`. -/
theorem concentrate (hP : PinchTransport) (hN : OrbitNullhomotopy)
    (hext : SphereHomotopyExtension) {p j : ℕ} [Fact p.Prime]
    (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) (hW : IsOpen W) (hWc : IsConnected W)
    [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W]
    [AddAction (PadicInt p) (OnePoint W)] [ContinuousVAdd (PadicInt p) (OnePoint W)]
    [TopologicalSpace.MetrizableSpace (OnePoint W)]
    [TopologicalSpace.MetrizableSpace (Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W)))]
    (hsome : ∀ (b : PadicInt p) (x : W), b +ᵥ OnePoint.some x = OnePoint.some (b +ᵥ x))
    (hinfty : ∀ b : PadicInt p, b +ᵥ (OnePoint.infty : OnePoint W) = OnePoint.infty)
    (a : C(Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W)), Sphere (2 * j + 3)))
    (z : EuclideanSpace ℝ (Fin (2 * j + 3))) (r : ℝ) (hr : 0 < r) (hzr : closedBall z r ⊆ W)
    (f : C(OnePoint W, OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (hf : ∀ w : W, f (OnePoint.some w) = ballCollapse z r (w : EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hfi : f OnePoint.infty = OnePoint.infty)
    (hhom : (a.comp (orbitMap (PadicInt p) (OnePoint W))).Homotopic
      ((onePointSphereHomeomorph (2 * j + 2) :
        C(OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))), Sphere (2 * j + 3))).comp f))
    (U : Set W) (hU : IsOpen U) (hUne : U.Nonempty)
    (hUinv : ∀ (b : PadicInt p), ∀ x ∈ U, b +ᵥ x ∈ U) :
    ∃ (D : C(Sphere (2 * j + 3), Sphere (2 * j + 3)))
      (h : C(Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W)), Sphere (2 * j + 3))),
      sphereDegree (2 * j + 2) D ≠ 0 ∧ (D.comp a).Homotopic h ∧
      ∀ x : OnePoint W, x ∉ OnePoint.some '' U →
        h (orbitMap (PadicInt p) (OnePoint W) x) =
          h (orbitMap (PadicInt p) (OnePoint W) OnePoint.infty) := by
  classical
  set q : C(OnePoint W, Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W))) :=
    orbitMap (PadicInt p) (OnePoint W)
  set φ : OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))) ≃ₜ Sphere (2 * j + 3) :=
    onePointSphereHomeomorph (2 * j + 2)
  -- a closed ball inside `U`
  obtain ⟨w₀, hw₀⟩ := hUne
  have hUo : IsOpen (Subtype.val '' U : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) :=
    hW.isOpenMap_subtype_val U hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo (w₀ : EuclideanSpace ℝ (Fin (2 * j + 3)))
    ⟨w₀, hw₀, rfl⟩
  set z' : EuclideanSpace ℝ (Fin (2 * j + 3)) := (w₀ : EuclideanSpace ℝ (Fin (2 * j + 3)))
  have hr' : (0 : ℝ) < ε / 2 := half_pos hε
  have hzr'U : closedBall z' (ε / 2) ⊆ Subtype.val '' U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hzr' : closedBall z' (ε / 2) ⊆ W := by
    refine hzr'U.trans ?_
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  -- transport the pinch into that ball
  obtain ⟨H₀, -, -, -⟩ := hP (2 * j + 3) W hW hWc z z' r (ε / 2) hr hr' hzr hzr'
    f (pinch₀ W z' (ε / 2) hr' hzr') hf (pinch₀_coe W z' (ε / 2) hr' hzr')
    hfi (pinch₀_infty W z' (ε / 2) hr' hzr')
  set P' : C(OnePoint W, Sphere (2 * j + 3)) :=
    (φ : C(OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))), Sphere (2 * j + 3))).comp
      (pinch₀ W z' (ε / 2) hr' hzr')
  set g : C(OnePoint W, Sphere (2 * j + 3)) := a.comp q
  have hgP' : g.Homotopic P' :=
    hhom.trans (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) ⟨H₀⟩)
  -- the new pinch is constant off `U`
  set ξ : Sphere (2 * j + 3) := φ OnePoint.infty
  have hP'off : ∀ x : OnePoint W, x ∉ OnePoint.some '' U → P' x = ξ := by
    intro x hx
    change φ (pinch₀ W z' (ε / 2) hr' hzr' x) = ξ
    rw [pinch₀_of_notMem W z' (ε / 2) hr' hzr' x]
    rintro ⟨w, hw, rfl⟩
    obtain ⟨w', hw'U, hw'⟩ := hzr'U hw
    exact hx ⟨w, (Subtype.ext hw' : w' = w) ▸ hw'U, rfl⟩
  have hq : ∀ (b : PadicInt p) (x : OnePoint W), q (b +ᵥ x) = q x := fun b x => mk_vadd b x
  have hg : ∀ (b : PadicInt p) (x : OnePoint W), g (b +ᵥ x) = g x := by
    intro b x
    change a (q (b +ᵥ x)) = a (q x)
    rw [hq]
  -- the closed invariant complement `E` of `U`
  set Eset : Set (OnePoint W) := (OnePoint.some '' U)ᶜ
  have hEinv : ∀ (b : PadicInt p), ∀ x ∈ Eset, b +ᵥ x ∈ Eset := by
    intro b x hx hbx
    induction x using OnePoint.rec with
    | infty => exact OnePoint.infty_notMem_image_coe (hinfty b ▸ hbx)
    | coe w =>
      rw [hsome] at hbx
      obtain ⟨w', hw'U, hw'⟩ := hbx
      apply hx
      refine ⟨w, ?_, rfl⟩
      have : w' = b +ᵥ w := OnePoint.coe_injective hw'
      have hw : w = (-b) +ᵥ w' := by rw [this, neg_vadd_vadd]
      rw [hw]
      exact hUinv _ _ hw'U
  have hEclosed : IsClosed Eset :=
    (OnePoint.isOpen_image_coe.mpr hU).isClosed_compl
  letI actE : AddAction (PadicInt p) ↥Eset := subAction Eset hEinv
  haveI : ContinuousVAdd (PadicInt p) ↥Eset := continuousVAdd_subAction Eset hEinv
  haveI : CompactSpace ↥Eset := isCompact_iff_compactSpace.mp hEclosed.isCompact
  -- the restricted test descends to `E/G` and is nullhomotopic upstairs
  let gE : C(↥Eset, Sphere (2 * j + 3)) := g.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hgE : ∀ (b : PadicInt p) (x : ↥Eset), gE (b +ᵥ x) = gE x := fun b x => hg b x
  let v : C(Quotient (AddAction.orbitRel (PadicInt p) ↥Eset), Sphere (2 * j + 3)) :=
    descend gE hgE
  have hvnull : (v.comp (orbitMap (PadicInt p) ↥Eset)).Nullhomotopic := by
    have heq : v.comp (orbitMap (PadicInt p) ↥Eset) = gE := by
      ext x
      rfl
    rw [heq]
    refine ⟨ξ, ?_⟩
    have h1 : gE.Homotopic (P'.comp ⟨Subtype.val, continuous_subtype_val⟩) :=
      ContinuousMap.Homotopic.comp hgP' (ContinuousMap.Homotopic.refl _)
    have h2 : P'.comp ⟨Subtype.val, continuous_subtype_val⟩ =
        ContinuousMap.const ↥Eset ξ :=
      ContinuousMap.ext (fun x => hP'off x.1 x.2)
    rw [h2] at h1
    exact h1
  obtain ⟨D, hD, hDv⟩ := hN p ↥Eset j v hvnull
  -- `E/G` as a closed subset `F` of `Y`
  let ι : C(Quotient (AddAction.orbitRel (PadicInt p) ↥Eset),
      Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W))) :=
    descend (q.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun b x => hq b x.1)
  have hι : Function.Injective ι := by
    intro y₁ y₂ h
    induction y₁ using Quotient.inductionOn with
    | h x₁ =>
    induction y₂ using Quotient.inductionOn with
    | h x₂ =>
    have h' : Quotient.mk (AddAction.orbitRel (PadicInt p) (OnePoint W)) x₁.1 =
        Quotient.mk _ x₂.1 := h
    obtain ⟨b, hb⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp (Quotient.exact h'))
    apply Quotient.sound
    apply AddAction.orbitRel_apply.mpr
    apply AddAction.mem_orbit_iff.mpr
    exact ⟨b, Subtype.ext hb⟩
  have hιemb : IsClosedEmbedding ι := ι.continuous.isClosedEmbedding hι
  set F : Set (Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W))) := range ι
  have hF : IsClosed F := hιemb.isClosed_range
  let e : Quotient (AddAction.orbitRel (PadicInt p) ↥Eset) ≃ₜ ↥F :=
    hιemb.isEmbedding.toHomeomorph
  have haι : ∀ y, a (ι y) = v y := by
    intro y
    induction y using Quotient.inductionOn with
    | h x => rfl
  -- the nullhomotopy of `D ∘ v`, moved to `F` and extended over `Y`
  obtain ⟨b, hb⟩ := hDv
  let N := hb.some
  let HF : C(unitInterval × ↥F, Sphere (2 * j + 3)) :=
    N.toContinuousMap.comp ⟨Prod.map id e.symm, continuous_id.prodMap e.symm.continuous⟩
  have hHF0 : ∀ y : ↥F, HF (0, y) = (D.comp a) (y : Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W))) := by
    intro y
    change N (0, e.symm y) = D (a y)
    rw [N.apply_zero]
    change D (v (e.symm y)) = D (a y)
    rw [← haι]
    congr 2
    exact congrArg Subtype.val (e.apply_symm_apply y)
  obtain ⟨H', hH'0, hH'F⟩ := hext _ F hF (2 * j + 3) (D.comp a) HF hHF0
  let h : C(Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W)), Sphere (2 * j + 3)) :=
    H'.comp ⟨fun y => ((1 : unitInterval), y), continuous_const.prodMk continuous_id⟩
  have hFb : ∀ y ∈ F, h y = b := by
    rintro y hy
    change H' (1, y) = b
    rw [show y = ((⟨y, hy⟩ : ↥F) : Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W)))
      from rfl, hH'F]
    change N (1, e.symm ⟨y, hy⟩) = b
    rw [N.apply_one]
    rfl
  refine ⟨D, h, hD, ⟨{ toContinuousMap := H', map_zero_left := hH'0, map_one_left := fun _ => rfl }⟩, ?_⟩
  intro x hx
  have hxF : q x ∈ F := ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
  have hiF : q OnePoint.infty ∈ F :=
    ⟨Quotient.mk _ ⟨OnePoint.infty, OnePoint.infty_notMem_image_coe⟩, rfl⟩
  rw [hFb _ hxF, hFb _ hiF]

end

end Submission.Obl.hs304_concentrate_signature_test

theorem Submission.hs304_concentrate_signature_test : Submission.Lib.HS304LocalInterfaces.PinchTransport → Submission.Lib.HS304LocalInterfaces.OrbitNullhomotopy → Submission.Lib.HS304LocalInterfaces.SphereHomotopyExtension → Submission.Lib.HS304LocalInterfaces.FiniteSheets → ∀ (p j : ℕ) [Fact p.Prime], (fun (S : Type) [TopologicalSpace S] (e : OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))) ≃ₜ S) (deg : C(S, S) → ℤ) => ∀ (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))) (_hW : IsOpen W), IsConnected W → ∀ [AddAction (PadicInt p) W] [ContinuousVAdd (PadicInt p) W] [AddAction (PadicInt p) (OnePoint W)] [ContinuousVAdd (PadicInt p) (OnePoint W)] [TopologicalSpace.MetrizableSpace (OnePoint W)], (fun (Y : Type) [TopologicalSpace Y] (q : C(OnePoint W, Y)) => ∀ [TopologicalSpace.MetrizableSpace Y], (∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = b +ᵥ x) → (∀ (b : PadicInt p) (x : W), b +ᵥ OnePoint.some x = OnePoint.some (b +ᵥ x)) → (∀ b : PadicInt p, b +ᵥ (OnePoint.infty : OnePoint W) = OnePoint.infty) → ∀ c : C(S, OnePoint W), (∀ x : W, c (e (OnePoint.some (x : (EuclideanSpace ℝ (Fin (2 * j + 3)))))) = OnePoint.some x) → (∀ x : (EuclideanSpace ℝ (Fin (2 * j + 3))), x ∉ W → c (e (OnePoint.some x)) = OnePoint.infty) → c (e OnePoint.infty) = OnePoint.infty → ∀ a : C(Y, S), (∀ b : PadicInt p, b ≠ 0 → ∃ x : W, b +ᵥ x ≠ x) → (∃ (z : (EuclideanSpace ℝ (Fin (2 * j + 3)))) (r : ℝ), 0 < r ∧ Metric.closedBall z r ⊆ W ∧ ∃ f : C(OnePoint W, OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3)))), (∀ w : W, f (OnePoint.some w) = Submission.Seed.HSPort.hs_newman.ballCollapse z r (w : (EuclideanSpace ℝ (Fin (2 * j + 3))))) ∧ f OnePoint.infty = OnePoint.infty ∧ (a.comp q).Homotopic ((e : C(OnePoint (EuclideanSpace ℝ (Fin (2 * j + 3))), S)).comp f)) → ∀ k : ℕ, 0 < k → ∃ V : Set Y, (IsOpen V ∧ V.Nonempty ∧ q OnePoint.infty ∉ V ∧ (∃ β : W → ZMod (p ^ k), IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict β) ∧ ∀ (b : PadicInt p) (w : W), q (OnePoint.some w) ∈ V → β (b +ᵥ w) = β w + PadicInt.toZModPow k b)) ∧ ∃ (D : C(S, S)) (h : C(Y, S)), deg D ≠ 0 ∧ (D.comp a).Homotopic h ∧ (∀ y : Y, y ∉ V → h y = h (q OnePoint.infty))) (Quotient (AddAction.orbitRel (PadicInt p) (OnePoint W))) (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) (OnePoint W))) (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) (Submission.Seed.HSPort.hs_newman.onePointSphereHomeomorph (2 * j + 2)) (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)) := by
  intro hP hN hext hsheets p j _ W hW hWc _ _ _ _ _ _ _ hsome hinfty c _ _ _ a hfaith hpinch k _
  obtain ⟨z, r, hr, hzr, f, hf, hfi, hhom⟩ := hpinch
  haveI : FaithfulVAdd (PadicInt p) W := by
    constructor
    intro b₁ b₂ h
    by_contra hne
    obtain ⟨x, hx⟩ := hfaith (b₁ - b₂) (sub_ne_zero.mpr hne)
    apply hx
    have := h ((-b₂) +ᵥ x)
    rw [vadd_neg_vadd, ← add_vadd] at this
    rw [sub_eq_add_neg, this]
  obtain ⟨U, β, hU, hUne, hUinv, hβloc, hβ⟩ := hsheets p W k
  obtain ⟨D, h, hD, hDh, hconc⟩ :=
    Submission.Obl.hs304_concentrate_signature_test.concentrate hP hN hext W hW hWc hsome hinfty
      a z r hr hzr f hf hfi hhom U hU hUne hUinv
  set q := Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) (OnePoint W)
  -- the region `V = q(U)` of the orbit space
  have hqopen : IsOpenMap q := (AddAction.isOpenQuotientMap_quotientMk).isOpenMap
  have hpre : ∀ w : W, q (OnePoint.some w) ∈ q '' (OnePoint.some '' U) ↔ w ∈ U := by
    intro w
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, hux⟩
      obtain ⟨b, hb⟩ := AddAction.mem_orbit_iff.mp
        (AddAction.orbitRel_apply.mp (Quotient.exact hux.symm))
      rw [hsome] at hb
      have : w = b +ᵥ u := (OnePoint.coe_injective hb).symm
      rw [this]
      exact hUinv b u hu
    · intro hw
      exact ⟨OnePoint.some w, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨q '' (OnePoint.some '' U), ⟨hqopen _ (OnePoint.isOpen_image_coe.mpr hU),
    (hUne.image _).image _, ?_, β, ?_, ?_⟩, D, h, hD, hDh, ?_⟩
  · rintro ⟨x, ⟨u, hu, rfl⟩, hux⟩
    obtain ⟨b, hb⟩ := AddAction.mem_orbit_iff.mp
      (AddAction.orbitRel_apply.mp (Quotient.exact hux))
    rw [hinfty] at hb
    exact OnePoint.infty_ne_coe u hb
  · have hset : {w : W | q (OnePoint.some w) ∈ q '' (OnePoint.some '' U)} = U := by
      ext w
      exact hpre w
    rw [hset]
    exact hβloc
  · intro b w hw
    exact hβ b w ((hpre w).mp hw)
  · intro y hy
    induction y using Quotient.inductionOn with
    | h x =>
    apply hconc x
    intro hx
    exact hy ⟨x, hx, rfl⟩
