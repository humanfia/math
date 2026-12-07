import Submission.Obl.Configuration__existsPoweredPairDirection.FaceProducts

/-!
# Symmetrizing an ordered product on cubical faces

After multiplying over all orders, changing the order of the factors on a cell
is a homotopy relative to its boundary. Use the coordinate projection onto that
cell to extend the change, tapering the homotopy to time zero on opposite faces.
-/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Set Function Topology ContinuousMap
open scoped unitInterval

set_option linter.unusedSectionVars false
noncomputable section

variable {J M G : Type*} [Fintype J] [DecidableEq J] [Fintype M] [DecidableEq M]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]

theorem box_null (h : C(Box J,G)) : h.Homotopic 1 := by
  let H : h.Homotopy (ContinuousMap.const _ (h 0)) :=
    { toFun := fun z ↦ h (fun j ↦ σ z.1 * z.2 j)
      continuous_toFun := h.continuous.comp (continuous_pi fun j ↦
        (unitInterval.continuous_symm.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd))
      map_zero_left := by simp
      map_one_left := by simp; rfl }
  let p := PathConnectedSpace.somePath (h 0) (1:G)
  exact ⟨H.trans { toFun := fun z ↦ p z.1
                   continuous_toFun := p.continuous.comp continuous_fst
                   map_zero_left := by simp [p]
                   map_one_left := by simp [p] }⟩

namespace ProductRule

variable (A : ProductRule J M G) (f : Face J)

def slice (a : Tuple J M G) : C(Box J,G) :=
  orderedProduct fun e : Equiv.Perm M ↦ (A.op (a ∘ e)).comp (clamp f)

theorem slice_apply (a : Tuple J M G) (x : Box J) : A.slice f a x = A.productOrbit a (clamp f x) := by
  simp only [slice,productOrbit,orderedProduct_apply,ContinuousMap.comp_apply]

theorem reorder_slice (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e)
    (a : Tuple J M G) (perm : Equiv.Perm M) :
    (A.slice f a).HomotopicRel (A.slice f (a ∘ perm)) ((clamp f) ⁻¹' walls f) := by
  let v (e : Equiv.Perm M) := (A.op (a ∘ e)).comp (clamp f)
  have hv (i j : Equiv.Perm M) : EqOn (v i) (v j) ((clamp f) ⁻¹' walls f) := by
    intro x hx
    obtain ⟨g,hd,hx'⟩ := wall_lower_cell f (clamp_mem f x) hx
    exact (hs g hd a i hx').trans (hs g hd a j hx').symm
  have h := perm_prod_rel v hv (fun e ↦ box_null (v e))
    (perm_enumeration (Equiv.mulLeft perm)).symm
  have hl (q : Equiv.Perm M) (j : M) : ((Equiv.mulLeft perm) q) j = perm (q j) := rfl
  simpa only [slice, orderedProduct, v, List.map_map, Function.comp_def, hl] using h

def chosenChange (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G) :
    (A.slice f a).HomotopyRel (A.slice f (representative a)) ((clamp f) ⁻¹' walls f) :=
  Classical.choice (by
    obtain ⟨e,he⟩ := representative_spec a
    rw [he]
    exact A.reorder_slice f hs a e)

/-- Multiply on the right by this map to change the ordered product on the cell. -/
def correction (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G) : C(Box J,G) := by
  classical
  let B := A.slice f a
  let C := A.slice f (representative a)
  exact if B = C then 1 else
    ⟨fun x ↦ (B x)⁻¹ * A.chosenChange f hs a (faceWeight f x,x),
      B.continuous.inv.mul ((A.chosenChange f hs a).continuous.comp
        ((continuous_faceWeight f).prodMk continuous_id))⟩

theorem correction_of_eq (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    (h : A.slice f a = A.slice f (representative a)) : A.correction f hs a = 1 := by
  simp [correction,h]

theorem correction_on (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    {x : Box J} (hx : x ∈ cell f) :
    A.correction f hs a x = (A.slice f a x)⁻¹ * A.slice f (representative a) x := by
  classical
  unfold correction
  dsimp only
  split
  · rename_i he
    rw [he,inv_mul_cancel,ContinuousMap.one_apply]
  · simp [faceWeight_mem hx]

theorem correction_off (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    {e : Face J} (hf : ¬ cell f ⊆ cell e) {x : Box J} (hx : x ∈ cell e) :
    A.correction f hs a x = 1 := by
  classical
  unfold correction
  dsimp only
  split
  · rfl
  · rcases clamp_other hf hx with hh | hh
    · simp [hh]
    · exact (congrArg ((A.slice f a x)⁻¹ * ·) ((A.chosenChange f hs a).prop (faceWeight f x) x hh)).trans
        (inv_mul_cancel _)

def improvedOp (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G) : C(Box J,G) :=
  A.productOrbit a * A.correction f hs (restricted f a)

theorem improved_on (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) (a : Tuple J M G)
    {x : Box J} (hx : x ∈ cell f) :
    A.improvedOp f hs a x = A.productOrbit (representative (restricted f a)) x := by
  rw [improvedOp, ContinuousMap.mul_apply, correction_on _ _ _ _ hx, slice_apply,slice_apply,
    productOrbit_clamp,clamp_eq hx,mul_inv_cancel_left]

def improve (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) : ProductRule J M G where
  D := A.D * Fintype.card (Equiv.Perm M)
  positive := Nat.mul_pos A.positive Fintype.card_pos
  op := A.improvedOp f hs
  restrict_face e a b he x hx := by
    rw [improvedOp,improvedOp,ContinuousMap.mul_apply,ContinuousMap.mul_apply,A.productOrbit_local he hx]
    by_cases hfe : cell f ⊆ cell e
    · rw [restricted_eq hfe he]
    · rw [A.correction_off f hs _ hfe hx,A.correction_off f hs _ hfe hx]
  single a i hi := by
    rw [improvedOp, A.productOrbit_single i hi]
    apply (mul_eq_left).mpr
    apply A.correction_of_eq
    obtain ⟨e,he⟩ := representative_spec (restricted f a)
    rw [he]
    ext x
    rw [slice_apply,slice_apply,productOrbit_single A i]
    · rw [productOrbit_single A (e.symm i)]
      · simp
      · intro j hj
        change (a (e j)).comp (clamp f) = 1
        rw [hi _ (fun h ↦ hj (e.eq_symm_apply.mpr h)), one_comp]
    · intro j hj
      simp [restricted, hi j hj]

theorem improve_new (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e) :
    (A.improve f hs).SymmetricOn f := by
  intro a e x hx
  change A.improvedOp f hs (a ∘ e) x = A.improvedOp f hs a x
  rw [improved_on _ _ _ _ hx, improved_on _ _ _ _ hx]
  exact congrArg (fun b ↦ A.productOrbit b x) (representative_perm (restricted f a) e)

theorem improve_keeps (hs : ∀ e, dimFace e < dimFace f → A.SymmetricOn e)
    {g : Face J} (hg : A.SymmetricOn g) : (A.improve f hs).SymmetricOn g := by
  intro a e x hx
  have hprod (b : Tuple J M G) {z : Box J} (hz : z ∈ cell g) :
      A.productOrbit b z = A.op b z ^ Fintype.card (Equiv.Perm M) := by
    unfold productOrbit
    rw [orderedProduct_apply]
    simp only [hg b _ hz,orderedProduct_const]
  change A.improvedOp f hs (a ∘ e) x = A.improvedOp f hs a x
  rw [improvedOp,improvedOp,ContinuousMap.mul_apply,ContinuousMap.mul_apply,hprod _ hx,hprod _ hx,hg a e hx]
  by_cases hfg : cell f ⊆ cell g
  · have hc (b : Tuple J M G) : A.correction f hs b = 1 := by
      apply A.correction_of_eq
      obtain ⟨k,hk⟩ := representative_spec b
      ext z
      rw [hk,slice_apply,slice_apply,hprod _ (hfg (clamp_mem f z)),hprod _ (hfg (clamp_mem f z)),
        hg b k (hfg (clamp_mem f z))]
    rw [hc,hc]
  · rw [A.correction_off f hs _ hfg hx,A.correction_off f hs _ hfg hx]

end ProductRule

/-- A symmetric product on cubical families, compatible with restrictions to
any coordinate face. On a tuple with only one nonidentity entry it is a fixed
positive power of that entry. -/
theorem exists_symmetric_rule : ∃ A : ProductRule J M G, ∀ f, A.SymmetricOn f := by
  classical
  have step (n : ℕ) : ∃ A : ProductRule J M G, ∀ f, dimFace f < n → A.SymmetricOn f := by
    induction n with
    | zero => exact ⟨startingRule,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      have aux (T : Finset (Face J)) :
          ∃ A : ProductRule J M G, (∀ f, dimFace f < n → A.SymmetricOn f) ∧
            ∀ f ∈ T, dimFace f = n → A.SymmetricOn f := by
        induction T using Finset.induction_on with
        | empty => exact ⟨ih.choose,ih.choose_spec,by simp⟩
        | insert f T _ h =>
          obtain ⟨A,ha,ht⟩ := h
          by_cases hf : dimFace f = n
          · have hl : ∀ e, dimFace e < dimFace f → A.SymmetricOn e := hf ▸ ha
            refine ⟨A.improve f hl,fun e he ↦ A.improve_keeps f hl (ha e he),?_⟩
            intro e he hd
            rcases Finset.mem_insert.mp he with rfl | hT
            · exact A.improve_new _ _
            · exact A.improve_keeps _ _ (ht e hT hd)
          · refine ⟨A,ha,?_⟩
            intro e he hd
            rcases Finset.mem_insert.mp he with rfl | hT
            · exact (hf hd).elim
            · exact ht e hT hd
      obtain ⟨A,ha,ht⟩ := aux Finset.univ
      exact ⟨A,fun f hf ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hf)).elim (ha f) (ht f (Finset.mem_univ _))⟩
  obtain ⟨A,ha⟩ := step (Fintype.card J + 1)
  exact ⟨A,fun f ↦ ha f (Nat.lt_succ_of_le (Finset.card_le_univ _))⟩

end
end Submission.Obl.Configuration__existsPoweredPairDirection
