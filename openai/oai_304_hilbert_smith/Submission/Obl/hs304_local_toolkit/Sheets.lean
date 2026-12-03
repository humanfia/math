import Mathlib

open Set Filter Topology

namespace Submission.Obl.hs304_local_toolkit

/-- A point whose stabilizer is in an open kernel has a labeled invariant open
neighborhood of its orbit. -/
theorem labeled_open_of_stabilizer
    {K A W : Type*} [AddGroup K] [AddCommGroup A]
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace W] [T2Space W] [AddAction K W] [ContinuousVAdd K W]
    (φ : K →+ A) (hker : IsOpen {a : K | φ a = 0})
    (x : W) (hx : ∀ a : K, a +ᵥ x = x → φ a = 0) :
    ∃ (U : Set W) (β : W → A), IsOpen U ∧ U.Nonempty ∧
      (∀ (a : K), ∀ y ∈ U, a +ᵥ y ∈ U) ∧
      IsLocallyConstant (U.domRestrict β) ∧
      ∀ (a : K), ∀ y ∈ U, β (a +ᵥ y) = β y + φ a := by
  classical
  have hc : IsCompact {a : K | φ a ≠ 0} := hker.isClosed_compl.isCompact
  have haux : ∀ᶠ q : W × W in 𝓝 (x,x), ∀ a : K, φ a ≠ 0 → a +ᵥ q.1 ≠ q.2 := by
    apply hc.eventually_forall_of_forall_eventually
    intro a ha
    have hne : a +ᵥ x ≠ x := fun h => ha (hx a h)
    have hc : Continuous (fun z : (W × W) × K => z.2 +ᵥ z.1.1) := by fun_prop
    have hd : Continuous (fun z : (W × W) × K => z.1.2) := by fun_prop
    exact (isClosed_eq hc hd).isOpen_compl.mem_nhds hne
  obtain ⟨V₀, V₁, hV₀, hx₀, hV₁, hx₁, hVV⟩ := mem_nhds_prod_iff'.mp haux
  let V := V₀ ∩ V₁
  have hV : IsOpen V := hV₀.inter hV₁
  have hxV : x ∈ V := ⟨hx₀,hx₁⟩
  have hsep {a : K} (ha : φ a ≠ 0) {u v : W} (hu : u ∈ V) (hv : v ∈ V) :
      a +ᵥ u ≠ v := hVV (show (u,v) ∈ V₀ ×ˢ V₁ from ⟨hu.1,hv.2⟩) a ha
  have hlabel {a b : K} {u v : W} (hu : u ∈ V) (hv : v ∈ V)
      (hab : a +ᵥ u = b +ᵥ v) : φ a = φ b := by
    have heq : (-b + a) +ᵥ u = v := by rw [add_vadd, hab, neg_vadd_vadd]
    have hz : φ (-b + a) = 0 := by
      by_contra hh
      exact hsep hh hu hv heq
    exact (show φ b = φ a from by
      simpa only [map_add, map_neg, neg_add_eq_zero] using hz).symm
  let U : Set W := ⋃ a : K, (fun v : W => a +ᵥ v) '' V
  have hU : IsOpen U := isOpen_iUnion (fun a => isOpenMap_vadd a V hV)
  have hUinv (a : K) {y : W} (hy : y ∈ U) : a +ᵥ y ∈ U := by
    obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨a+b, v, hv, add_vadd a b v⟩
  let repr (y : W) (hy : y ∈ U) : K := (mem_iUnion.mp hy).choose
  have hrepr (y : W) (hy : y ∈ U) : ∃ v ∈ V, repr y hy +ᵥ v = y :=
    (mem_iUnion.mp hy).choose_spec
  let β (y : W) : A := if hy : y ∈ U then φ (repr y hy) else 0
  have hβ (a : K) (v : W) (hv : v ∈ V) : β (a +ᵥ v) = φ a := by
    have hy : a +ᵥ v ∈ U := mem_iUnion.mpr ⟨a,v,hv,rfl⟩
    change (if hy : a +ᵥ v ∈ U then φ (repr (a +ᵥ v) hy) else 0) = φ a
    rw [dite_eq_left hy]
    obtain ⟨w,hw,heq⟩ := hrepr (a +ᵥ v) hy
    exact hlabel hw hv heq
  refine ⟨U, β, hU, ?_, fun a y hy => hUinv a hy, ?_, ?_⟩
  · refine ⟨x, mem_iUnion.mpr ⟨0,x,hxV, ?_⟩⟩
    exact zero_vadd K x
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro y
    obtain ⟨a, v, hv, heq⟩ := mem_iUnion.mp y.property
    refine ⟨Subtype.val ⁻¹' ((fun v : W => a +ᵥ v) '' V),
      (isOpenMap_vadd a V hV).preimage continuous_subtype_val, ⟨v,hv,heq⟩, ?_⟩
    intro y' hy'
    obtain ⟨v',hv',heq'⟩ := hy'
    change β y' = β y
    rw [← heq', ← heq, hβ a v' hv', hβ a v hv]
  · intro a y hy
    obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.mp hy
    rw [← add_vadd, hβ (a+b) v hv, hβ b v hv, map_add, add_comm]

end Submission.Obl.hs304_local_toolkit
