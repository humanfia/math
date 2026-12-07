-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CutBallGluing.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CutBallGluing.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.BoundaryMarking

open Set Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Glue two compact charts for which precisely the common source points
have the same image. -/
theorem glue_compact_charts {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {A B : Set X} {S T : Set Y}
    (hA : IsCompact A) (hB : IsCompact B) (a : A ≃ₜ S) (b : B ≃ₜ T)
    (overlap : ∀ (x : A) (y : B), (a x).val = (b y).val ↔ x.val = y.val) :
    ∃ e : (A ∪ B : Set X) ≃ₜ (S ∪ T : Set Y),
      (∀ (x : (A ∪ B : Set X)) (hx : x.val ∈ A), (e x).val = (a ⟨x.val,hx⟩).val) ∧
      ∀ (x : (A ∪ B : Set X)) (hx : x.val ∈ B), (e x).val = (b ⟨x.val,hx⟩).val := by
  classical
  let f (x : (A ∪ B : Set X)) : (S ∪ T : Set Y) := if hx : x.val ∈ A then
    ⟨(a ⟨x.val,hx⟩).val,Or.inl (a ⟨x.val,hx⟩).2⟩ else
    ⟨(b ⟨x.val,x.2.resolve_left hx⟩).val,Or.inr (b ⟨x.val,x.2.resolve_left hx⟩).2⟩
  have fa (x : (A ∪ B : Set X)) (hx : x.val ∈ A) : (f x).val = (a ⟨x.val,hx⟩).val := by
    simp only [f,dite_eq_left hx]
  have fb (x : (A ∪ B : Set X)) (hx : x.val ∈ B) : (f x).val = (b ⟨x.val,hx⟩).val := by
    by_cases hy : x.val ∈ A
    · exact (fa x hy).trans ((overlap _ _).mpr rfl)
    · simp only [f,dite_eq_right hy]
  let S₀ := ((↑) : (A ∪ B : Set X) → X) ⁻¹' A
  let S₁ := ((↑) : (A ∪ B : Set X) → X) ⁻¹' B
  have cont {D : Set X} {R : Set Y} (g : D ≃ₜ R)
      (hg : ∀ (x : (A ∪ B : Set X)) (hx : x.val ∈ D), (f x).val = (g ⟨x.val,hx⟩).val) :
      ContinuousOn f (((↑) : (A ∪ B : Set X) → X) ⁻¹' D) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Continuous.subtype_mk
    let d (z : ((↑) : (A ∪ B : Set X) → X) ⁻¹' D) : D := ⟨z.val.val,z.2⟩
    have cd : Continuous d := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_subtype_val.comp (g.continuous.comp cd)).congr (fun z => (hg z.val z.2).symm)
  have cov : S₀ ∪ S₁ = univ := eq_univ_of_forall (fun z => z.2)
  have cf : Continuous f := continuousOn_univ.mp (cov ▸
    (cont a fa).union_of_isClosed (cont b fb)
      (hA.isClosed.preimage continuous_subtype_val) (hB.isClosed.preimage continuous_subtype_val))
  have fi : Injective f := by
    intro x y eq
    have v := congrArg Subtype.val eq
    apply Subtype.ext
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · rw [fa x hx,fa y hy] at v
      exact congrArg ((↑) : A → X) (a.injective (Subtype.ext v))
    · exact (overlap _ _).mp ((fa x hx).symm.trans (v.trans (fb y hy)))
    · exact ((overlap _ _).mp ((fa y hy).symm.trans (v.symm.trans (fb x hx)))).symm
    · rw [fb x hx,fb y hy] at v
      exact congrArg ((↑) : B → X) (b.injective (Subtype.ext v))
  have fs : Surjective f := by
    rintro ⟨y,hy⟩
    rcases hy with hy | hy
    · let x := a.symm ⟨y,hy⟩
      exact ⟨⟨x.val,Or.inl x.2⟩,Subtype.ext ((fa _ x.2).trans
        (congrArg Subtype.val (a.apply_symm_apply _)))⟩
    · let x := b.symm ⟨y,hy⟩
      exact ⟨⟨x.val,Or.inr x.2⟩,Subtype.ext ((fb _ x.2).trans
        (congrArg Subtype.val (b.apply_symm_apply _)))⟩
  let : CompactSpace (A ∪ B : Set X) := isCompact_iff_compactSpace.mp (hA.union hB)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi,fs⟩) cf,fa,fb⟩

/-- A homeomorphism of compact regions in three-space restricts to their
ambient frontiers. -/
theorem region_frontier_map {A B : Set R3} (hA : IsClosed A) (hB : IsClosed B) (e : A ≃ₜ B) :
    ∃ d : frontier A ≃ₜ frontier B,
      ∀ x : frontier A, (d x).val = (e ⟨x.val,hA.frontier_subset x.2⟩).val := by
  let f {S T : Set R3} (hS : IsClosed S) (k : S ≃ₜ T) (x : frontier S) : frontier T :=
    let y : S := ⟨x.val,hS.frontier_subset x.2⟩
    ⟨(k y).val,subset_closure (k y).2,fun hy => x.2.2 ((interior_iff_interior_image k y).mpr hy)⟩
  have cf {S T : Set R3} (hS : IsClosed S) (k : S ≃ₜ T) : Continuous (f hS k) :=
    (continuous_subtype_val.comp (k.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have inv {S T : Set R3} (hS : IsClosed S) (hT : IsClosed T) (k : S ≃ₜ T) :
      LeftInverse (f hT k.symm) (f hS k) :=
    fun x => Subtype.ext (congrArg ((↑) : S → R3) (k.symm_apply_apply ⟨x.val,hS.frontier_subset x.2⟩))
  exact ⟨⟨⟨f hA e,f hB e.symm,inv hA hB e,inv hB hA e.symm⟩,cf hA e,cf hB e.symm⟩,fun _ => rfl⟩

/-- An unmarked ball chart on a convex source realizes any prescribed
homeomorphism of its full frontier. -/
theorem fill_convex_boundary_chart {A B : Set R3} (hA : IsCompact A) (cv : Convex ℝ A)
    (hin : (interior A).Nonempty) (u : A ≃ₜ B) (d : frontier A ≃ₜ frontier B) :
    ∃ e : A ≃ₜ B, ∀ (x : A) (hx : x.val ∈ frontier A), (e x).val = (d ⟨x.val,hx⟩).val := by
  have cmpB : IsCompact B := by
    rw [isCompact_iff_compactSpace] at hA ⊢
    let := hA
    exact u.compactSpace
  obtain ⟨D,hD⟩ := region_frontier_map hA.isClosed cmpB.isClosed u
  obtain ⟨c,hc⟩ := hin
  have hn := nonempty_frontier_iff.mpr ⟨⟨c,interior_subset hc⟩,hA.ne_univ⟩
  obtain ⟨g,ray,_⟩ := extend_convex_boundary hA cv hc hn (d.trans D.symm)
  refine ⟨g.trans u,?_⟩
  intro x hx
  let w : frontier A := ⟨x.val,hx⟩
  let z := D.symm (d w)
  have hr := ray w 1
  have heq : c + (1:ℝ) • (w.val-c) = x.val := by simp [w]
  rw [show (⟨c + (1:unitInterval).val • (w.val-c),heq.symm ▸ x.2⟩ : A) = x from Subtype.ext heq] at hr
  have out : (g x).val = z.val := by simpa [z] using hr
  have gx : g x = ⟨z.val,hA.isClosed.frontier_subset z.2⟩ := Subtype.ext out
  change (u (g x)).val = (d w).val
  rw [gx,← hD z]
  exact congrArg Subtype.val (D.apply_symm_apply _)

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
