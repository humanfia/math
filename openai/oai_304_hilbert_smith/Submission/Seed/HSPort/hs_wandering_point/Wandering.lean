-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o002 `hs_wandering_point` (accepted at 4841db76d72d),
-- file Submission/Obl/hs_wandering_point/Wandering.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
import Submission.Seed.HSPort.HilbertSmith.Padic

/-!
# A point at which the p-adic action is not locally finite

This is the part of Pardon's reduction that uses Newman's theorem, which stays an
explicit premise throughout.

Adapted from this tree's own work on the root obligation: `Submission/Seed/HSPort/Root/Wandering.lean`
of commit f6be6d5 (session x0002, branch `x0001` of the root's repository), moved into this
obligation's namespace since the parent's modules cannot be imported here.
-/

namespace Submission.Seed.HSPort.hs_wandering_point

open Set Filter Topology

/-- Fixing the generator `p^k` is equivalent to fixing its entire closed p-adic
subgroup, since the nonnegative integers are dense in the p-adic integers. -/
theorem pow_fixed_of_generator
    {p : ℕ} [Fact p.Prime] {M : Type*} [TopologicalSpace M] [T2Space M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    (k : ℕ) (x : M) (hx : (p : PadicInt p) ^ k +ᵥ x = x) :
    ∀ a : PadicInt p, ((p : PadicInt p) ^ k * a) +ᵥ x = x := by
  have hn : ∀ n : ℕ, ((p : PadicInt p) ^ k * (n : PadicInt p)) +ᵥ x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa [Nat.cast_add, Nat.cast_one, mul_add, add_vadd, hx] using ih
  have heq : (fun a : PadicInt p => ((p : PadicInt p) ^ k * a) +ᵥ x) =
      fun _ => x :=
    PadicInt.denseRange_natCast.equalizer (by fun_prop) continuous_const (funext hn)
  exact congrFun heq

/-- A compact group acting on a locally connected space has arbitrarily small
open connected invariant neighborhoods at any globally fixed point. The action
is supplied as a jointly continuous family to permit restriction along a group
homomorphism without changing typeclass instances. -/
theorem exists_invariant_connected_nhds
    {G : Type*} [AddGroup G] [TopologicalSpace G] [CompactSpace G]
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (A : G → M → M)
    (hA : Continuous (fun z : G × M => A z.1 z.2))
    (h0 : ∀ x, A 0 x = x)
    (hadd : ∀ a b x, A (a + b) x = A a (A b x))
    (m : M) (hm : ∀ a, A a m = m) {U : Set M} (hU : U ∈ 𝓝 m) :
    ∃ W : Set M, IsOpen W ∧ IsConnected W ∧ m ∈ W ∧ W ⊆ U ∧
      ∀ a, MapsTo (A a) W W := by
  have hevent : ∀ᶠ x in 𝓝 m, ∀ a : G, A a x ∈ U := by
    have haux : ∀ᶠ x in 𝓝 m, ∀ a ∈ (univ : Set G), A a x ∈ U := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro a _
      have hc : Continuous (fun z : M × G => A z.2 z.1) := hA.comp continuous_swap
      exact hc.continuousAt.preimage_mem_nhds (by simpa [hm a] using hU)
    simpa using haux
  obtain ⟨B, ⟨hBo, hmB, hBc⟩, hB⟩ :=
    (LocallyConnectedSpace.open_connected_basis m).mem_iff.mp hevent
  have hAc (a : G) : Continuous (A a) := hA.comp (continuous_const.prodMk continuous_id)
  have hAo (a : G) : IsOpenMap (A a) := by
    let e : M ≃ₜ M :=
      { toFun := A a
        invFun := A (-a)
        left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
        right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
        continuous_toFun := hAc a
        continuous_invFun := hAc (-a) }
    exact e.isOpenMap
  let W := ⋃ a : G, A a '' B
  have hmW : m ∈ W := mem_iUnion.mpr ⟨0, m, hmB, h0 m⟩
  refine ⟨W, isOpen_iUnion (fun a => hAo a B hBo), ⟨⟨m, hmW⟩, ?_⟩, hmW, ?_, ?_⟩
  · apply isPreconnected_iUnion
    · exact ⟨m, mem_iInter.mpr (fun a => ⟨m, hmB, hm a⟩)⟩
    · exact fun a => hBc.isPreconnected.image (A a) (hAc a).continuousOn
  · intro x hx
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact hB hy a
  · intro a x hx
    obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a + b, y, hy, hadd a b y⟩

/-- The periodic-homeomorphism form of Newman's theorem transports through a
chart to any open connected set contained in its source. -/
theorem newman_in_chart
    {E : Type*} [TopologicalSpace E]
    (hN : ∀ V : Set E, IsOpen V → IsConnected V →
      ∀ (h : V ≃ₜ V) (n : ℕ), 0 < n → (⇑h)^[n] = id →
      (∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) →
      ∀ x, h x = x)
    {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M E) {W : Set M}
    (hWo : IsOpen W) (hWc : IsConnected W) (hWS : W ⊆ e.source)
    (h : W ≃ₜ W) (n : ℕ) (hn : 0 < n) (hperiod : (⇑h)^[n] = id)
    (hfix : ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) :
    ∀ x, h x = x := by
  let V := e '' W
  let c : W ≃ₜ V := e.homeomorphOfImageSubsetSource hWS rfl
  let g : V ≃ₜ V := c.symm.trans (h.trans c)
  have hsem : Function.Semiconj c h g := by
    intro x
    simp [g]
  have hgperiod : (⇑g)^[n] = id := by
    funext y
    obtain ⟨x, rfl⟩ := c.surjective y
    rw [← hsem.iterate_right n x, hperiod]
    rfl
  obtain ⟨U, hUo, hUne, hUfix⟩ := hfix
  have hgfix : ∃ U' : Set V, IsOpen U' ∧ U'.Nonempty ∧ ∀ x ∈ U', g x = x := by
    refine ⟨c '' U, c.isOpenMap U hUo, hUne.image c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← hsem x, hUfix x hx]
  have hgall := hN V (e.isOpen_image_of_subset_source hWo hWS)
    (hWc.image e (e.continuousOn.mono hWS)) g n hn hgperiod hgfix
  intro x
  exact c.injective ((hsem x).trans (hgall (c x)))

/-- Given Newman's theorem for the model space, a faithful p-adic action on a
connected charted space has a point at which no open subgroup fixes a neighborhood. -/
theorem wandering_point_of_newman
    {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E]
    (hN : ∀ V : Set E, IsOpen V → IsConnected V →
      ∀ (h : V ≃ₜ V) (n : ℕ), 0 < n → (⇑h)^[n] = id →
      (∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x) →
      ∀ x, h x = x)
    {p : ℕ} [Fact p.Prime]
    (M : Type*) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    [FaithfulVAdd (PadicInt p) M] :
    ∃ m : M, ∀ k : ℕ, ∀ U ∈ 𝓝 m, ∃ x ∈ U, ∃ a : PadicInt p,
      ((p : PadicInt p) ^ k * a) +ᵥ x ≠ x := by
  classical
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  by_contra hnone
  push Not at hnone
  let F : ℕ → Set M := fun k => {x | ∀ a : PadicInt p,
    ((p : PadicInt p) ^ k * a) +ᵥ x = x}
  have hFclosed (k : ℕ) : IsClosed (F k) := by
    simp only [F, ofPred_forall]
    exact isClosed_iInter (fun a => isClosed_eq (by fun_prop) continuous_id)
  have hlocal (m : M) : ∃ k, m ∈ interior (F k) := by
    obtain ⟨k, U, hmU, hU⟩ := hnone m
    exact ⟨k, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hmU hU)⟩
  have hclosed (k : ℕ) : IsClosed (interior (F k)) := by
    apply isClosed_of_closure_subset
    intro m hmcl
    have hmF : m ∈ F k := closure_minimal interior_subset (hFclosed k) hmcl
    obtain ⟨l, hml⟩ := hlocal m
    let e := chartAt E m
    have hUnhds : interior (F l) ∩ e.source ∈ 𝓝 m :=
      inter_mem (isOpen_interior.mem_nhds hml) (chart_source_mem_nhds E m)
    let A : PadicInt p → M → M := fun a x => ((p : PadicInt p) ^ k * a) +ᵥ x
    have hA : Continuous (fun z : PadicInt p × M => A z.1 z.2) := by
      dsimp [A]
      fun_prop
    have hA0 (x : M) : A 0 x = x := by simp [A]
    have hAadd (a b : PadicInt p) (x : M) : A (a + b) x = A a (A b x) := by
      simp only [A, mul_add, add_vadd]
    obtain ⟨W, hWo, hWc, hmW, hWU, hAW⟩ :=
      exists_invariant_connected_nhds A hA hA0 hAadd m hmF hUnhds
    have hWS : W ⊆ e.source := fun x hx => (hWU hx).2
    have hWl : W ⊆ F l := fun x hx => interior_subset (hWU hx).1
    let f : W ≃ₜ W :=
      { toFun := fun x => ⟨A 1 x, hAW 1 x.property⟩
        invFun := fun x => ⟨A (-1) x, hAW (-1) x.property⟩
        left_inv := fun x => Subtype.ext (by
          change A (-1) (A 1 x) = x
          rw [← hAadd, neg_add_cancel, hA0])
        right_inv := fun x => Subtype.ext (by
          change A 1 (A (-1) x) = x
          rw [← hAadd, add_neg_cancel, hA0])
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact (hA.comp (continuous_const.prodMk continuous_id)).comp continuous_subtype_val
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact (hA.comp (continuous_const.prodMk continuous_id)).comp continuous_subtype_val }
    have hsem : Function.Semiconj (Subtype.val : W → M) f
        (fun x : M => (p : PadicInt p) ^ k +ᵥ x) := by
      intro x
      simp [f, A]
    have hperiod : (⇑f)^[p ^ l] = id := by
      funext x
      apply Subtype.ext
      have hit := hsem.iterate_right (p ^ l) x
      rw [vadd_iterate_apply, nsmul_eq_mul, Nat.cast_pow] at hit
      exact hit.trans (hWl x.property ((p : PadicInt p) ^ k))
    have hfix : ∃ U : Set W, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, f x = x := by
      refine ⟨Subtype.val ⁻¹' interior (F k),
        isOpen_interior.preimage continuous_subtype_val, ?_, ?_⟩
      · obtain ⟨z, hzW, hzF⟩ := mem_closure_iff_nhds.mp hmcl W (hWo.mem_nhds hmW)
        exact ⟨⟨z, hzW⟩, hzF⟩
      · intro x hx
        apply Subtype.ext
        exact interior_subset hx 1
    have hall := newman_in_chart hN e hWo hWc hWS f (p ^ l)
      (pow_pos (Fact.out : p.Prime).pos l) hperiod hfix
    have hWF : W ⊆ F k := by
      intro x hx
      apply pow_fixed_of_generator k x
      have hfx := congrArg Subtype.val (hall ⟨x, hx⟩)
      simpa [f, A] using hfx
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hWo.mem_nhds hmW) hWF)
  obtain ⟨m⟩ := (inferInstance : Nonempty M)
  obtain ⟨k, hmk⟩ := hlocal m
  have hwhole : interior (F k) = univ :=
    (show IsClopen (interior (F k)) from ⟨hclosed k, isOpen_interior⟩).eq_univ ⟨m, hmk⟩
  obtain ⟨x, a, ha⟩ := Submission.Seed.HSPort.HilbertSmith.exists_pow_vadd_ne (p := p) (M := M) k
  apply ha
  have hx : x ∈ interior (F k) := by rw [hwhole]; trivial
  exact interior_subset hx a

end Submission.Seed.HSPort.hs_wandering_point
