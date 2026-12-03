import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ClosedStacks

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

namespace SupportedStacks

/-- Each closed band may be selected over its own subset of the base. -/
def region {X : Type*} [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(X, ℝ)) (A : Fin (n + 1) → Set X) : Set (X × ℝ) :=
  {z | ∃ i, z.1 ∈ A i ∧ z ∈ closedBand (r i.castSucc) (r i.succ)}

theorem region_subset_closedStack {X : Type*} [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(X, ℝ)) (A : Fin (n + 1) → Set X) :
    region r A ⊆ closedStack r := by
  rintro z ⟨i, _, hi⟩
  exact mem_iUnion.mpr ⟨i, hi⟩

theorem region_univ_eq {X : Type*} [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(X, ℝ)) :
    region r (fun _ => Set.univ) = closedSubstack r Set.univ := by
  ext z
  simp [region, closedSubstack]

def baseHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (e : X ≃ₜ Y) (r : Fin (n + 2) → C(Y, ℝ)) (A : Fin (n + 1) → Set Y) :
    region (fun i => (r i).comp ⟨e, e.continuous⟩) (fun i => e ⁻¹' A i) ≃ₜ region r A :=
  (e.prodCongr (Homeomorph.refl ℝ)).subtype (fun _ => Iff.rfl)

theorem transport_mem_band {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (i : Fin (n + 1)) (z : closedStack r) :
    z.val ∈ closedBand (r i.castSucc) (r i.succ) ↔
      (closedStackHomeomorph r s hr hs heq z).val ∈
        closedBand (s i.castSucc) (s i.succ) := by
  let e := closedStackHomeomorph r s hr hs heq
  let ei := orderedBandHomeomorph r s hr hs heq i
  constructor
  · intro hz
    have h := closedStackHomeomorph_apply_band r s hr hs heq i ⟨z.val, hz⟩
    exact h.symm ▸ (ei ⟨z.val, hz⟩).property
  · intro hz
    let y := ei.symm ⟨(e z).val, hz⟩
    let y' : closedStack r := ⟨y.val, mem_iUnion.mpr ⟨i, y.property⟩⟩
    have hey : e y' = e z := by
      apply Subtype.ext
      exact (closedStackHomeomorph_apply_band r s hr hs heq i y).trans
        (congrArg Subtype.val (ei.apply_symm_apply ⟨(e z).val, hz⟩))
    exact (congrArg Subtype.val (e.injective hey)) ▸ y.property

/-- One stack transport preserves every base-dependent band selection at
once, without requiring any selection subset to be open or closed. -/
theorem transport_mem_region {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (A : Fin (n + 1) → Set X) (z : closedStack r) :
    z.val ∈ region r A ↔ (closedStackHomeomorph r s hr hs heq z).val ∈ region s A := by
  have hbase := closedStackHomeomorph_fst r s hr hs heq z
  constructor
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hbase.symm ▸ hi, (transport_mem_band r s hr hs heq i z).mp hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hbase ▸ hi, (transport_mem_band r s hr hs heq i z).mpr hz⟩

def restrictionHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S U : Set X} {T V : Set Y} (hU : U ⊆ S) (hV : V ⊆ T)
    (e : S ≃ₜ T) (hmem : ∀ x : S, x.val ∈ U ↔ (e x).val ∈ V) : U ≃ₜ V where
  toFun z := ⟨(e ⟨z.val, hU z.property⟩).val, (hmem _).mp z.property⟩
  invFun z := ⟨(e.symm ⟨z.val, hV z.property⟩).val,
    (hmem _).mpr (by simpa only [Homeomorph.apply_symm_apply] using z.property)⟩
  left_inv z := by
    apply Subtype.ext
    exact congrArg (Subtype.val : S → X) (e.symm_apply_apply ⟨z.val, hU z.property⟩)
  right_inv z := by
    apply Subtype.ext
    exact congrArg (Subtype.val : T → Y) (e.apply_symm_apply ⟨z.val, hV z.property⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

def homeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (A : Fin (n + 1) → Set X) : region r A ≃ₜ region s A :=
  restrictionHomeomorph (region_subset_closedStack r A) (region_subset_closedStack s A)
    (closedStackHomeomorph r s hr hs heq) (transport_mem_region r s hr hs heq A)

theorem homeomorph_fst {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (A : Fin (n + 1) → Set X) (z : region r A) :
    (homeomorph r s hr hs heq A z).val.1 = z.val.1 :=
  closedStackHomeomorph_fst r s hr hs heq _

theorem homeomorph_mem_region {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (A D : Fin (n + 1) → Set X) (z : region r A) :
    z.val ∈ region r D ↔ (homeomorph r s hr hs heq A z).val ∈ region s D :=
  transport_mem_region r s hr hs heq D ⟨z.val, region_subset_closedStack r A z.property⟩

def liftSections {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(X, ℝ)) : Fin (n + 2) → C(B × X, ℝ) :=
  fun i => (r i).comp ⟨Prod.snd, continuous_snd⟩

def sliceSections {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ)) (b : B) : Fin (n + 2) → C(X, ℝ) :=
  fun i => (r i).comp ⟨fun x => (b, x), continuous_const.prodMk continuous_id⟩

theorem slice_coincidences {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (b₀ : B)
    (hadj : ∀ b x (j : Fin (n + 1)),
      r j.castSucc (b, x) = r j.succ (b, x) ↔
        r j.castSucc (b₀, x) = r j.succ (b₀, x)) :
    ∀ b x i j, r i (b, x) = r j (b, x) ↔
      sliceSections r b₀ i x = sliceSections r b₀ j x := by
  intro b x
  exact monotone_fin_coincidences_of_adjacent (fun i => r i (b, x))
    (fun i => r i (b₀, x)) (hr (b, x)) (hr (b₀, x)) (hadj b x)

def constantRegionHomeomorph (B : Type*) [TopologicalSpace B] {X : Type*}
    [TopologicalSpace X] {n : ℕ} (r : Fin (n + 2) → C(X, ℝ))
    (A : Fin (n + 1) → Set X) :
    region (liftSections (B := B) r) (fun i => Prod.snd ⁻¹' A i) ≃ₜ (B × region r A) where
  toFun z := (z.val.1.1, ⟨(z.val.1.2, z.val.2), z.property⟩)
  invFun z := ⟨((z.1, z.2.val.1), z.2.val.2), z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.fst.prodMk
    ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
  continuous_invFun :=
    ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _

/-- A weak stack whose collisions are independent of an external parameter
has an actual product chart preserving every supported band selection. -/
def parameterHomeomorph {B X : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ)) (s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ b x i j, r i (b, x) = r j (b, x) ↔ s i x = s j x)
    (A : Fin (n + 1) → Set X) :
    region r (fun i => Prod.snd ⁻¹' A i) ≃ₜ (B × region s A) :=
  (homeomorph r (liftSections s) hr (fun z => hs z.2)
    (fun z => heq z.1 z.2) (fun i => Prod.snd ⁻¹' A i)).trans
      (constantRegionHomeomorph B s A)

theorem parameterHomeomorph_fst {B X : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ)) (s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ b x i j, r i (b, x) = r j (b, x) ↔ s i x = s j x)
    (A : Fin (n + 1) → Set X) (z : region r (fun i => Prod.snd ⁻¹' A i)) :
    (parameterHomeomorph r s hr hs heq A z).1 = z.val.1.1 :=
  congrArg Prod.fst (homeomorph_fst r (liftSections s) hr
    (fun z => hs z.2) (fun z => heq z.1 z.2) (fun i => Prod.snd ⁻¹' A i) z)

theorem parameterHomeomorph_base {B X : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ)) (s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ b x i j, r i (b, x) = r j (b, x) ↔ s i x = s j x)
    (A : Fin (n + 1) → Set X) (z : region r (fun i => Prod.snd ⁻¹' A i)) :
    ((parameterHomeomorph r s hr hs heq A z).2).val.1 = z.val.1.2 :=
  congrArg Prod.snd (homeomorph_fst r (liftSections s) hr
    (fun z => hs z.2) (fun z => heq z.1 z.2) (fun i => Prod.snd ⁻¹' A i) z)

/-- The same parameter product chart preserves every further family of band
supports, so it can carry several closed sets to subcomplexes simultaneously. -/
theorem parameterHomeomorph_mem_region {B X : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ)) (s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ b x i j, r i (b, x) = r j (b, x) ↔ s i x = s j x)
    (A D : Fin (n + 1) → Set X) (z : region r (fun i => Prod.snd ⁻¹' A i)) :
    z.val ∈ region r (fun i => Prod.snd ⁻¹' D i) ↔
      ((parameterHomeomorph r s hr hs heq A z).2).val ∈ region s D :=
  homeomorph_mem_region r (liftSections s) hr (fun z => hs z.2)
    (fun z => heq z.1 z.2) (fun i => Prod.snd ⁻¹' A i) (fun i => Prod.snd ⁻¹' D i) z

def parameterAtHomeomorph {B X : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r : Fin (n + 2) → C(B × X, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (b₀ : B)
    (hadj : ∀ b x (j : Fin (n + 1)),
      r j.castSucc (b, x) = r j.succ (b, x) ↔
        r j.castSucc (b₀, x) = r j.succ (b₀, x))
    (A : Fin (n + 1) → Set X) :
    region r (fun i => Prod.snd ⁻¹' A i) ≃ₜ (B × region (sliceSections r b₀) A) :=
  parameterHomeomorph r (sliceSections r b₀) hr (fun x => hr (b₀, x))
    (slice_coincidences r hr b₀ hadj) A

end SupportedStacks

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
