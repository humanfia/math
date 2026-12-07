-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/DisjointSurgery.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/DisjointSurgery.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/DisjointSurgery.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.DoubleSurgery
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ResolveSeams

/-! Component decrease for the disjoint-cap surgery on a prescribed disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open ProjectedTube (sideOf)

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] {A B : Set X}

/-- Swapping two caps maps the preimage of any old exterior
homeomorphically onto that exterior once both omissions contain the seams. -/
def swap_on_exterior (e : A ≃ₜ B) (disj : Disjoint A B) (ca : IsClosed A) (cb : IsClosed B)
    (Q : Set X) (clear : ∀ x ∈ Q ∪ (swapCaps e ⁻¹' Q), x ∉ frontier A ∧ x ∉ frontier B) :
    (swapCaps e ⁻¹' Q) ≃ₜ Q := by
  let σ := swapCaps e
  have back (x : Q) : σ x.val ∈ σ ⁻¹' Q := by
    change swapCaps e (swapCaps e x.val) ∈ Q
    rw [swap_involutive e disj x.val]
    exact x.property
  have cont (S : Set X) (sub : S ⊆ Q ∪ (σ ⁻¹' Q)) : ContinuousOn σ S := fun x hx =>
    (continuousAt_swap_away e ca cb (clear x (sub hx)).1 (clear x (sub hx)).2).continuousWithinAt
  exact {
    toFun := fun x => ⟨σ x.val,x.property⟩
    invFun := fun x => ⟨σ x.val,back x⟩
    left_inv := fun x => Subtype.ext (swap_involutive e disj x.val)
    right_inv := fun x => Subtype.ext (swap_involutive e disj x.val)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp (cont _ subset_union_right)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp (cont _ subset_union_left)).subtype_mk _ }

variable [TopologicalSpace Y] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] {q : Y → E} {K P : Set Y} {ε r : ℝ}

/-- Exchanging the disjoint cap fillings and separating their two corners
gives a continuous finite-affine disk with strictly fewer double components.
All parameters outside the caps and the physical tube keep their values. -/
theorem disjoint_cap_surgery (T : ProjectedTube q K P ε) (e : A ≃ₜ B)
    (disj : Disjoint A B) (ca : IsClosed A) (cb : IsClosed B) (f : X → Y) (cf : Continuous f)
    (ma : ∀ x : A, x.val ∈ frontier A → f (e x).val = f x.val)
    (mb : ∀ y : B, y.val ∈ frontier B → f (e.symm y).val = f y.val)
    (small : r ≤ ε) (positive : 0 < r) (closed : IsClosed P)
    (wall : ∀ y : P, y.val ∈ frontier P → r ≤ radial (T.chart.symm y).val.2)
    (rim : ∀ x ∈ frontier A ∪ frontier B, f x ∈ P)
    (H : Set X) (clearSide : ∀ x ∈ frontier H, (f ∘ swapCaps e) x ∉ P)
    (rays : T.OnRays H (f ∘ swapCaps e)) (single : ∀ x y, (f ∘ swapCaps e) x ∈ P →
      (f ∘ swapCaps e) x = (f ∘ swapCaps e) y → sideOf H x = sideOf H y → x = y)
    [Finite (ConnectedComponents (orderedDoubles f))]
    (isolated : ∀ p : orderedDoubles f, f p.val.1 ∉ frontier P)
    (removed : ∃ p : orderedDoubles f, f p.val.1 ∈ P)
    (parameter : X → V)
    (formulas : ∃ F : Finset (V →ᵃ[ℝ] E), ∀ x, ∃ M ∈ F, q ((f ∘ swapCaps e) x) = M (parameter x)) :
    ∃ g : X → Y, Continuous g ∧
      (∃ F : Finset (V →ᵃ[ℝ] E), ∀ x, ∃ M ∈ F, q (g x) = M (parameter x)) ∧
      (∀ x, x ∉ A ∪ B → f x ∉ P → g x = f x) ∧ range g ⊆ range f ∪ P ∧
      Finite (ConnectedComponents (orderedDoubles g)) ∧
        Nat.card (ConnectedComponents (orderedDoubles g)) < Nat.card (ConnectedComponents (orderedDoubles f)) := by
  classical
  let σ := swapCaps e
  let raw := f ∘ σ
  let g := T.resolve small H raw
  have cr : Continuous raw := continuous_swap_disk e disj ca cb f cf ma mb
  have fixedRim (x : X) (hx : x ∈ frontier A ∪ frontier B) : raw x = f x := by
    rcases hx with h|h
    · change f (swapCaps e x) = f x
      rw [swap_first e ⟨x,ca.frontier_subset h⟩]
      exact ma _ h
    · change f (swapCaps e x) = f x
      rw [swap_second e disj ⟨x,cb.frontier_subset h⟩]
      exact mb _ h
  let Q := f ⁻¹' Pᶜ
  have seamFree (x : X) (hx : x ∈ Q ∪ (σ ⁻¹' Q)) : x ∉ frontier A ∧ x ∉ frontier B := by
    have no : x ∉ frontier A ∪ frontier B := by
      intro h
      rcases hx with old|switched
      · exact old (rim x h)
      · change raw x ∉ P at switched
        exact switched ((fixedRim x h) ▸ rim x h)
    exact ⟨fun h => no (Or.inl h),fun h => no (Or.inr h)⟩
  let ext := swap_on_exterior e disj ca cb Q seamFree
  have outside (p : orderedDoubles g) : p.val.1 ∈ σ ⁻¹' Q ∧ p.val.2 ∈ σ ⁻¹' Q := by
    have a := ((T.resolve_coincidences small positive H raw rays single p.val.1 p.val.2).mp p.property.2).resolve_left p.property.1
    change raw p.val.1 ∉ P ∧ raw p.val.2 ∉ P
    exact ⟨a.1,a.2 ▸ a.1⟩
  have matchExt (p : σ ⁻¹' Q) : g p.val = f (ext p).val := T.resolve_out small p.property
  have openQ : IsOpen Q := closed.isOpen_compl.preimage cf
  have eq : exteriorDoubles f Q = {p : orderedDoubles f | f p.val.1 ∉ interior P} := by
    ext p
    constructor
    · intro h hi
      exact h.1 (interior_subset hi)
    · intro h
      have away : f p.val.1 ∉ P := fun hy => isolated p ⟨subset_closure hy,h⟩
      change f p.val.1 ∉ P ∧ f p.val.2 ∉ P
      exact ⟨away,p.property.2 ▸ away⟩
  have cproj : Continuous (fun p : orderedDoubles f => f p.val.1) :=
    cf.comp (continuous_fst.comp continuous_subtype_val)
  have clopen : IsClopen (exteriorDoubles f Q) := ⟨eq ▸ (isOpen_interior.isClosed_compl.preimage cproj),
    (openQ.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (openQ.preimage (continuous_snd.comp continuous_subtype_val))⟩
  have proper : exteriorDoubles f Q ≠ univ := by
    obtain ⟨p,hp⟩ := removed
    exact fun eq => (show p ∈ exteriorDoubles f Q from eq ▸ mem_univ p).1 hp
  have decrease := components_of_clopen_homeomorph (exteriorDoubleHomeomorph ext f g outside matchExt) clopen proper
  refine ⟨g,T.continuous_resolve small H raw cr closed wall clearSide,T.resolve_formulas small H raw parameter formulas,
    ?_,(T.resolve_range small H raw).trans (union_subset_union_left _ (range_comp_subset_range ..)),decrease⟩
  intro x hx fx
  have outsideRaw : raw x = f x := congrArg f (swap_exterior e hx)
  exact (T.resolve_out small (outsideRaw ▸ fx)).trans outsideRaw

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
