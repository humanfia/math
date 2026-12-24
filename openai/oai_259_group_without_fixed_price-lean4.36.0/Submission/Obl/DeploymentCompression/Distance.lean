import Submission.Obl.DeploymentCompression.Selection

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

def IsInvariant (U : Setoid Z) (B : Set Z) : Prop :=
  ∀ ⦃x y⦄, U.r x y → (x ∈ B ↔ y ∈ B)

theorem invariant_sat (U : Setoid Z) (B : Set Z) : IsInvariant U (sat U B) :=
  fun {_ _} h => sat_congr U B h

/-- The points joined to the indicated set by a single edge in either direction. -/
def near (E : FixedPrice.Graphing ν) (B : Set Z) : Set Z :=
  ⋃ i, ((E i).dom ∩ (E i).toFun ⁻¹' B) ∪ ((E i).cod ∩ (E i).invFun ⁻¹' B)

theorem measurableSet_near (E : FixedPrice.Graphing ν) {B : Set Z}
    (hB : MeasurableSet B) : MeasurableSet (near E B) :=
  MeasurableSet.iUnion fun i =>
    ((E i).measurableSet_dom.inter ((Partial.measurable (E i)) hB)).union
      ((E i).measurableSet_cod.inter ((E i).measurable_invFun hB))

theorem mem_near (E : FixedPrice.Graphing ν) (B : Set Z) (x : Z) :
    x ∈ near E B ↔ ∃ y ∈ B,
      FixedPrice.Graphing.Step E x y ∨ FixedPrice.Graphing.Step E y x := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases hi with hi | hi
    · exact ⟨(E i).toFun x, hi.2, Or.inl ⟨i, hi.1, rfl⟩⟩
    · exact ⟨(E i).invFun x, hi.2,
        Or.inr ⟨i, (E i).mapsTo_invFun hi.1, Partial.toFun_inv _ hi.1⟩⟩
  · rintro ⟨y, hy, hxy | hyx⟩
    · obtain ⟨i, hx, rfl⟩ := hxy
      exact mem_iUnion.mpr ⟨i, Or.inl ⟨hx, hy⟩⟩
    · obtain ⟨i, hyi, rfl⟩ := hyx
      exact mem_iUnion.mpr ⟨i, Or.inr ⟨(E i).mapsTo_toFun hyi,
        by simpa only [mem_preimage, Partial.inv_toFun _ hyi] using hy⟩⟩

/-- Distance sublevel sets when steps in `S` have zero cost. -/
def levels (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z) : ℕ → Set Z
  | 0 => Y
  | n + 1 => sat S (levels S E Y n ∪ near E (levels S E Y n))

theorem levels_mono (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z) :
    Monotone (levels S E Y) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact subset_sat S _ (Or.inl hx)

theorem levels_invariant (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hY : IsInvariant S Y) (n : ℕ) : IsInvariant S (levels S E Y n) := by
  cases n with
  | zero => exact hY
  | succ n => exact invariant_sat S _

theorem measurableSet_levels (A E : FixedPrice.Graphing ν) (S : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    {Y : Set Z} (hY : MeasurableSet Y) (n : ℕ) :
    MeasurableSet (levels S E Y n) := by
  induction n with
  | zero => exact hY
  | succ n ih => exact measurableSet_sat A S hA (ih.union (measurableSet_near E ih))

theorem mem_levels_of_adjacent (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    {x y : Z} {n : ℕ} (hy : y ∈ levels S E Y n)
    (hxy : FixedPrice.Graphing.Step E x y ∨ FixedPrice.Graphing.Step E y x) :
    x ∈ levels S E Y (n + 1) :=
  subset_sat S _ (Or.inr ((mem_near E _ x).mpr ⟨y, hy, hxy⟩))

theorem invariant_of_join (S Q : Setoid Z) (E : FixedPrice.Graphing ν)
    (hQ : Q = S ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step E))
    {B : Set Z} (hS : IsInvariant S B)
    (hE : ∀ x y, FixedPrice.Graphing.Step E x y → (x ∈ B ↔ y ∈ B)) :
    IsInvariant Q B := by
  have hle : Q ≤ Setoid.ker (fun x => x ∈ B) := by
    rw [hQ]
    exact sup_le (fun x y h => propext (hS h))
      (Setoid.eqvGen_le fun x y h => propext (hE x y h))
  intro x y h
  exact Iff.of_eq (hle h)

theorem levels_cover (S Q : Setoid Z) (E : FixedPrice.Graphing ν)
    (hQ : Q = S ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step E))
    (Y : Set Z) (hY : IsInvariant S Y)
    (hcomplete : ∀ x, ∃ y ∈ Y, Q.r x y) : ∀ x, ∃ n, x ∈ levels S E Y n := by
  let B := ⋃ n, levels S E Y n
  have hS : IsInvariant S B := by
    intro x y hxy
    simp only [B, mem_iUnion]
    exact exists_congr fun n => levels_invariant S E Y hY n hxy
  have hE : ∀ x y, FixedPrice.Graphing.Step E x y → (x ∈ B ↔ y ∈ B) := by
    intro x y hxy
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n + 1, mem_levels_of_adjacent S E Y hn (Or.inr hxy)⟩
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨n + 1, mem_levels_of_adjacent S E Y hn (Or.inl hxy)⟩
  have hQB := invariant_of_join S Q E hQ hS hE
  intro x
  obtain ⟨y, hy, hxy⟩ := hcomplete x
  have hyB : y ∈ B := mem_iUnion.mpr ⟨0, hy⟩
  exact mem_iUnion.mp ((hQB hxy).mpr hyB)

noncomputable def distance (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hcover : ∀ x, ∃ n, x ∈ levels S E Y n) (x : Z) : ℕ := by
  classical
  exact Nat.find (hcover x)

theorem distance_le (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hcover : ∀ x, ∃ n, x ∈ levels S E Y n) (x : Z) (n : ℕ) :
    distance S E Y hcover x ≤ n ↔ x ∈ levels S E Y n := by
  classical
  constructor
  · intro hn
    exact levels_mono S E Y hn (Nat.find_spec (hcover x))
  · intro hx
    exact Nat.find_min' (hcover x) hx

theorem distance_eq_zero (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hcover : ∀ x, ∃ n, x ∈ levels S E Y n) (x : Z) :
    distance S E Y hcover x = 0 ↔ x ∈ Y := by
  simpa only [Nat.le_zero_eq, levels] using distance_le S E Y hcover x 0

theorem distance_congr (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hY : IsInvariant S Y) (hcover : ∀ x, ∃ n, x ∈ levels S E Y n)
    {x y : Z} (hxy : S.r x y) : distance S E Y hcover x = distance S E Y hcover y := by
  apply le_antisymm
  · apply (distance_le S E Y hcover x _).mpr
    apply (levels_invariant S E Y hY _ hxy).mpr
    exact (distance_le S E Y hcover y _).mp le_rfl
  · apply (distance_le S E Y hcover y _).mpr
    apply (levels_invariant S E Y hY _ hxy).mp
    exact (distance_le S E Y hcover x _).mp le_rfl

theorem measurable_distance (A E : FixedPrice.Graphing ν) (S : Setoid Z)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    {Y : Set Z} (hY : MeasurableSet Y)
    (hcover : ∀ x, ∃ n, x ∈ levels S E Y n) : Measurable (distance S E Y hcover) := by
  classical
  exact measurable_find hcover (measurableSet_levels A E S hA hY)

theorem distance_le_of_adjacent (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hcover : ∀ x, ∃ n, x ∈ levels S E Y n) {x y : Z}
    (hxy : FixedPrice.Graphing.Step E x y ∨ FixedPrice.Graphing.Step E y x) :
    distance S E Y hcover x ≤ distance S E Y hcover y + 1 := by
  apply (distance_le S E Y hcover x _).mpr
  exact mem_levels_of_adjacent S E Y ((distance_le S E Y hcover y _).mp le_rfl) hxy

/-- Every class at positive distance has an edge instance leading strictly closer. -/
theorem exists_descending_edge (S : Setoid Z) (E : FixedPrice.Graphing ν) (Y : Set Z)
    (hY : IsInvariant S Y) (hcover : ∀ x, ∃ n, x ∈ levels S E Y n)
    {x : Z} (hx : x ∉ Y) : ∃ z y, S.r x z ∧
      (FixedPrice.Graphing.Step E z y ∨ FixedPrice.Graphing.Step E y z) ∧
      distance S E Y hcover y < distance S E Y hcover z := by
  have hd : distance S E Y hcover x ≠ 0 := mt (distance_eq_zero S E Y hcover x).mp hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hxL : x ∈ levels S E Y (n + 1) := by
    apply (distance_le S E Y hcover x _).mp
    omega
  obtain ⟨z, hz, hxz⟩ := hxL
  have hxnot : x ∉ levels S E Y n := by
    intro hx'
    have := (distance_le S E Y hcover x n).mpr hx'
    omega
  rcases hz with hz | hz
  · exact False.elim (hxnot ((levels_invariant S E Y hY n hxz).mpr hz))
  · obtain ⟨y, hy, hzy⟩ := (mem_near E _ z).mp hz
    refine ⟨z, y, hxz, hzy, ?_⟩
    have hdy := (distance_le S E Y hcover y n).mpr hy
    have hdz := distance_congr S E Y hY hcover hxz
    omega

end Submission.Obl.DeploymentCompression
