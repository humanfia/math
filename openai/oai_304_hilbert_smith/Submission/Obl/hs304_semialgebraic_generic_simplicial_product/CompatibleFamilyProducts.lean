import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.GenericOpen
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.FiniteModels

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The union of a family over a relative parameter open. -/
def relativeFamilyUnion {B E I : Type} [TopologicalSpace B]
    (S : I → Set (B × E)) (W : TopologicalSpace.Opens B) : Set (W × E) :=
  {z | ∃ i, (z.1.val, z.2) ∈ S i}

/-- A simultaneous finite coefficient model over the parameter, with every
family member represented by a fixed subcomplex of one common complex. -/
structure CompatibleFamilyProduct {B E I : Type} [TopologicalSpace B] [TopologicalSpace E]
    (S : I → Set (B × E)) (W : TopologicalSpace.Opens B) where
  vertices : ℕ
  complex : PreAbstractSimplicialComplex (Fin vertices)
  subcomplex : I → PreAbstractSimplicialComplex (Fin vertices)
  faces_subset : ∀ i, (subcomplex i).faces ⊆ complex.faces
  homeomorph : relativeFamilyUnion S W ≃ₜ (W × realization complex)
  base_preserved : ∀ z, (homeomorph z).1 = z.val.1
  member_iff : ∀ i z, (z.val.1.val, z.val.2) ∈ S i ↔
    (homeomorph z).2.val ∈ realization (subcomplex i)

namespace CompatibleFamilyProduct

variable {B E I : Type} [TopologicalSpace B] [TopologicalSpace E]
    {S : I → Set (B × E)} {W : TopologicalSpace.Opens B}

theorem inverse_base (M : CompatibleFamilyProduct S W)
    (y : W × realization M.complex) : (M.homeomorph.symm y).val.1 = y.1 := by
  have h := M.base_preserved (M.homeomorph.symm y)
  rw [M.homeomorph.apply_symm_apply] at h
  exact h.symm

/-- Actual source coordinates supplied by the inverse product chart. -/
def sourceCoordinates (M : CompatibleFamilyProduct S W) : C(W × realization M.complex, E) :=
  ⟨fun y => (M.homeomorph.symm y).val.2,
    continuous_snd.comp (continuous_subtype_val.comp M.homeomorph.symm.continuous)⟩

theorem sourceCoordinates_member_iff (M : CompatibleFamilyProduct S W)
    (i : I) (y : W × realization M.complex) :
    (y.1.val, M.sourceCoordinates y) ∈ S i ↔ y.2.val ∈ realization (M.subcomplex i) := by
  have h := M.member_iff i (M.homeomorph.symm y)
  rw [M.inverse_base, M.homeomorph.apply_symm_apply] at h
  exact h

/-- Further open shrinking retains the same common complex and every
subcomplex, with exactly the restricted parameter. -/
def restrict (M : CompatibleFamilyProduct S W)
    (U : TopologicalSpace.Opens B) (hUW : U ≤ W) : CompatibleFamilyProduct S U := by
  let inc : C(U, W) := ⟨Set.inclusion hUW, continuous_subtype_val.subtype_mk _⟩
  let sourceInc : C(relativeFamilyUnion S U, relativeFamilyUnion S W) :=
    ⟨fun z => ⟨(inc z.val.1, z.val.2), z.property⟩, by
      apply Continuous.subtype_mk
      exact (inc.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  let targetInc : C(U × realization M.complex, W × realization M.complex) :=
    inc.prodMap (ContinuousMap.id _)
  have hfrom (y : U × realization M.complex) :
      (y.1.val, M.sourceCoordinates (targetInc y)) ∈ ⋃ i, S i := by
    have h := (M.homeomorph.symm (targetInc y)).property
    change ∃ i, ((M.homeomorph.symm (targetInc y)).val.1.val,
      M.sourceCoordinates (targetInc y)) ∈ S i at h
    rw [M.inverse_base] at h
    exact Set.mem_iUnion.mpr h
  let inv : C(U × realization M.complex, relativeFamilyUnion S U) :=
    ⟨fun y => ⟨(y.1, M.sourceCoordinates (targetInc y)), Set.mem_iUnion.mp (hfrom y)⟩, by
      apply Continuous.subtype_mk
      exact continuous_fst.prodMk (M.sourceCoordinates.continuous.comp targetInc.continuous)⟩
  have hsourceInv (y : U × realization M.complex) :
      sourceInc (inv y) = M.homeomorph.symm (targetInc y) := by
    apply Subtype.ext
    apply Prod.ext
    · exact (M.inverse_base (targetInc y)).symm
    · rfl
  let e : relativeFamilyUnion S U ≃ₜ (U × realization M.complex) :=
    { toFun := fun z => (z.val.1, (M.homeomorph (sourceInc z)).2)
      invFun := inv
      left_inv := by
        intro z
        have htarget : targetInc (z.val.1, (M.homeomorph (sourceInc z)).2) =
            M.homeomorph (sourceInc z) := by
          apply Prod.ext
          · exact (M.base_preserved (sourceInc z)).symm
          · rfl
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (M.homeomorph.symm
            (targetInc (z.val.1, (M.homeomorph (sourceInc z)).2))).val.2 = z.val.2
          rw [htarget, M.homeomorph.symm_apply_apply]
          rfl
      right_inv := by
        intro y
        apply Prod.ext
        · rfl
        · change (M.homeomorph (sourceInc (inv y))).2 = y.2
          rw [hsourceInv, M.homeomorph.apply_symm_apply]
          rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp (M.homeomorph.continuous.comp sourceInc.continuous))
      continuous_invFun := inv.continuous }
  refine {
    vertices := M.vertices
    complex := M.complex
    subcomplex := M.subcomplex
    faces_subset := M.faces_subset
    homeomorph := e
    base_preserved := fun _ => rfl
    member_iff := ?_ }
  intro i z
  exact M.member_iff i (sourceInc z)

end CompatibleFamilyProduct

/-- Membership in finitely many closed sets is constant on a nonempty
subopen of every nonempty prescribed open. -/
theorem exists_open_constant_closed_memberships {B I : Type}
    [TopologicalSpace B] [Finite I] (S : I → Set B) (hS : ∀ i, IsClosed (S i))
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      ∀ i, (W : Set B) ⊆ S i ∨ (W : Set B) ⊆ (S i)ᶜ := by
  classical
  let Q (i : I) (W : TopologicalSpace.Opens B) : Prop :=
    (W : Set B) ⊆ S i ∨ (W : Set B) ⊆ (S i)ᶜ
  apply exists_open_all_finite_generic Q ?_ ?_ V hV
  · intro i U W hUW hW
    rcases hW with hW | hW
    · exact Or.inl (fun b hb => hW (hUW hb))
    · exact Or.inr (fun b hb => hW (hUW hb))
  · intro i U hU
    by_cases hUS : (U : Set B) ⊆ S i
    · exact ⟨U, le_rfl, hU, Or.inl hUS⟩
    · obtain ⟨b, hbU, hbS⟩ := Set.not_subset.mp hUS
      let W : TopologicalSpace.Opens B := U ⊓ ⟨(S i)ᶜ, (hS i).isOpen_compl⟩
      exact ⟨W, inf_le_left, ⟨b, hbU, hbS⟩, Or.inr (fun _ h => h.2)⟩

/-- The simultaneous relative-model induction starts in zero source
coordinates. Only closedness is needed in this base case. -/
theorem generic_compatible_family_product_zero {B I : Type}
    [TopologicalSpace B] [Finite I]
    (S : I → Set (B × (Fin 0 → ℝ))) (hS : ∀ i, IsClosed (S i))
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      Nonempty (CompatibleFamilyProduct S W) := by
  classical
  let a : Fin 0 → ℝ := Fin.elim0
  obtain ⟨W, hWV, hW, hstatus⟩ := exists_open_constant_closed_memberships
    (fun i => {b | (b, a) ∈ S i})
    (fun i => (hS i).preimage (continuous_id.prodMk continuous_const)) V hV
  obtain ⟨b₀, hb₀⟩ := hW
  have hmem (i : I) (b c : W) (x : Fin 0 → ℝ) :
      (b.val, x) ∈ S i ↔ (c.val, x) ∈ S i := by
    have hxa : x = a := Subsingleton.elim _ _
    rw [hxa]
    rcases hstatus i with hi | hi
    · exact iff_of_true (hi b.property) (hi c.property)
    · exact iff_of_false (hi b.property) (hi c.property)
  let F : Set (Fin 0 → ℝ) := {x | ∃ i, (b₀, x) ∈ S i}
  obtain ⟨m, K, ⟨eF⟩⟩ := finite_set_coefficient_model F (Set.toFinite F)
  have htoF (z : relativeFamilyUnion S W) : z.val.2 ∈ F := by
    obtain ⟨i, hi⟩ := z.property
    exact ⟨i, (hmem i z.val.1 ⟨b₀, hb₀⟩ z.val.2).mp hi⟩
  have hfromF (z : W × F) : (z.1, z.2.val) ∈ relativeFamilyUnion S W := by
    obtain ⟨i, hi⟩ := z.2.property
    exact ⟨i, (hmem i z.1 ⟨b₀, hb₀⟩ z.2.val).mpr hi⟩
  let H : relativeFamilyUnion S W ≃ₜ (W × F) :=
    { toFun := fun z => (z.val.1, ⟨z.val.2, htoF z⟩)
      invFun := fun z => ⟨(z.1, z.2.val), hfromF z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk htoF)
      continuous_invFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk hfromF }
  let e := H.trans (Homeomorph.prodCongr (Homeomorph.refl W) eF)
  let D : I → PreAbstractSimplicialComplex (Fin m) :=
    fun i => if (b₀, a) ∈ S i then K else ⊥
  refine ⟨W, hWV, ⟨b₀, hb₀⟩, ⟨{
    vertices := m
    complex := K
    subcomplex := D
    faces_subset := ?_
    homeomorph := e
    base_preserved := fun _ => rfl
    member_iff := ?_ }⟩⟩
  · intro i
    dsimp only [D]
    split_ifs
    · exact Set.Subset.rfl
    · exact bot_le
  · intro i z
    have hxa : z.val.2 = a := Subsingleton.elim _ _
    have hm : (z.val.1.val, z.val.2) ∈ S i ↔ (b₀, a) ∈ S i := by
      simpa only [hxa] using hmem i z.val.1 ⟨b₀, hb₀⟩ z.val.2
    by_cases hi : (b₀, a) ∈ S i
    · refine iff_of_true (hm.mpr hi) ?_
      simpa only [D, ite_eq_left hi] using (e z).2.property
    · refine iff_of_false (fun hz => hi (hm.mp hz)) ?_
      dsimp only [D]
      rw [ite_eq_right hi]
      exact fun hz => hz

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
