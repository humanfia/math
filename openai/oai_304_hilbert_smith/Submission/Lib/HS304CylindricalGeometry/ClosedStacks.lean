-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.ClosedBands
import Submission.Lib.HS304CylindricalGeometry.ClosedUnionModels
import Submission.Lib.HS304CylindricalGeometry.IntervalInterpolation

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set

noncomputable section

theorem isClosed_closedBand {X : Type*} [TopologicalSpace X]
    (l u : C(X, ℝ)) : IsClosed (closedBand l u) :=
  (isClosed_le (l.continuous.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (u.continuous.comp continuous_fst))

/-- The normalized homeomorphism on one interval in an ordered stack. -/
def orderedBandHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x) (i : Fin (n + 1)) :
    closedBand (r i.castSucc) (r i.succ) ≃ₜ closedBand (s i.castSucc) (s i.succ) :=
  closedBandHomeomorph _ _ _ _
    (fun x => hr x (by change i.val ≤ i.val + 1; omega))
    (fun x => hs x (by change i.val ≤ i.val + 1; omega)) (fun x => heq x _ _)

/-- Normalized interval maps agree on every identification in a weakly
ordered stack, even where several consecutive bands collapse together. -/
theorem orderedBandHomeomorph_compatible
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (i j : Fin (n + 1))
    (x : closedBand (r i.castSucc) (r i.succ))
    (y : closedBand (r j.castSucc) (r j.succ)) :
    x.val = y.val ↔
      (orderedBandHomeomorph r s hr hs heq i x).val =
        (orderedBandHomeomorph r s hr hs heq j y).val := by
  have hlu (i : Fin (n + 1)) (x : X) : r i.castSucc x ≤ r i.succ x :=
    hr x (by change i.val ≤ i.val + 1; omega)
  have hlu' (i : Fin (n + 1)) (x : X) : s i.castSucc x ≤ s i.succ x :=
    hs x (by change i.val ≤ i.val + 1; omega)
  have he (i : Fin (n + 1)) (a : X × unitInterval) :
      (orderedBandHomeomorph r s hr hs heq i (closedBandParam _ _ (hlu i) a)).val =
        (closedBandParam _ _ (hlu' i) a).val :=
    congrArg Subtype.val (closedBandHomeomorph_param _ _ _ _ _ _ _ a)
  obtain ⟨a, rfl⟩ := closedBandParam_surjective _ _ (hlu i) x
  obtain ⟨b, rfl⟩ := closedBandParam_surjective _ _ (hlu j) y
  rw [he, he]
  rcases a with ⟨x, a⟩
  rcases b with ⟨y, b⟩
  change (x, r i.castSucc x + a.val * (r i.succ x - r i.castSucc x)) =
      (y, r j.castSucc y + b.val * (r j.succ y - r j.castSucc y)) ↔
    (x, s i.castSucc x + a.val * (s i.succ x - s i.castSucc x)) =
      (y, s j.castSucc y + b.val * (s j.succ y - s j.castSucc y))
  simp only [Prod.mk.injEq]
  by_cases hxy : x = y
  · subst y
    simpa only [true_and] using orderedIntervalInterpolation_eq_iff
      (fun i => r i x) (fun i => s i x) (hr x) (hs x) (heq x) i j a b
  · simp only [hxy, false_and]

/-- A finite closed stack of consecutive real intervals over the same base. -/
def closedStack {X : Type*} [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(X, ℝ)) : Set (X × ℝ) :=
  ⋃ i : Fin (n + 1), closedBand (r i.castSucc) (r i.succ)

/-- A chosen union of bands in an ordered stack. Repeated consecutive endpoint
sections allow isolated sections to be included as degenerate bands. -/
def closedSubstack {X : Type*} [TopologicalSpace X] {n : ℕ}
    (r : Fin (n + 2) → C(X, ℝ)) (J : Set (Fin (n + 1))) : Set (X × ℝ) :=
  ⋃ i : J, closedBand (r i.val.castSucc) (r i.val.succ)

/-- A weakly ordered continuous stack is determined up to homeomorphism over
its base by the equality pattern of its endpoint sections. Collisions may
occur on arbitrary subsets of the base. -/
def closedStackHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x) :
    closedStack r ≃ₜ closedStack s :=
  finiteClosedUnionHomeomorph _ _ (fun _ => isClosed_closedBand _ _)
    (fun _ => isClosed_closedBand _ _) (orderedBandHomeomorph r s hr hs heq)
    (orderedBandHomeomorph_compatible r s hr hs heq)

/-- The same transport restricts to any fixed selection of the closed bands. -/
def closedSubstackHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x) (J : Set (Fin (n + 1))) :
    closedSubstack r J ≃ₜ closedSubstack s J :=
  finiteClosedUnionHomeomorph _ _ (fun _ => isClosed_closedBand _ _)
    (fun _ => isClosed_closedBand _ _) (fun i : J => orderedBandHomeomorph r s hr hs heq i.val)
    (fun i j => orderedBandHomeomorph_compatible r s hr hs heq i.val j.val)

@[simp]
theorem closedStackHomeomorph_apply_band
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (i : Fin (n + 1)) (z : closedBand (r i.castSucc) (r i.succ)) :
    (closedStackHomeomorph r s hr hs heq
      ⟨z.val, mem_iUnion.mpr ⟨i, z.property⟩⟩).val =
        (orderedBandHomeomorph r s hr hs heq i z).val :=
  finiteClosedUnionHomeomorph_apply_piece
    (fun k : Fin (n + 1) => closedBand (r k.castSucc) (r k.succ))
    (fun k : Fin (n + 1) => closedBand (s k.castSucc) (s k.succ))
    (fun _ => isClosed_closedBand _ _) (fun _ => isClosed_closedBand _ _)
    (orderedBandHomeomorph r s hr hs heq)
    (orderedBandHomeomorph_compatible r s hr hs heq) i z

@[simp]
theorem closedSubstackHomeomorph_apply_band
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (J : Set (Fin (n + 1))) (i : J) (z : closedBand (r i.val.castSucc) (r i.val.succ)) :
    (closedSubstackHomeomorph r s hr hs heq J
      ⟨z.val, mem_iUnion.mpr ⟨i, z.property⟩⟩).val =
        (orderedBandHomeomorph r s hr hs heq i.val z).val :=
  finiteClosedUnionHomeomorph_apply_piece
    (fun k : J => closedBand (r k.val.castSucc) (r k.val.succ))
    (fun k : J => closedBand (s k.val.castSucc) (s k.val.succ))
    (fun _ => isClosed_closedBand _ _) (fun _ => isClosed_closedBand _ _)
    (fun k : J => orderedBandHomeomorph r s hr hs heq k.val)
    (fun k l => orderedBandHomeomorph_compatible r s hr hs heq k.val l.val) i z

@[simp]
theorem closedStackHomeomorph_fst
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x) (z : closedStack r) :
    (closedStackHomeomorph r s hr hs heq z).val.1 = z.val.1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
  have h := closedStackHomeomorph_apply_band r s hr hs heq i ⟨z.val, hi⟩
  exact (congrArg Prod.fst h).trans (closedBandHomeomorph_fst _ _ _ _ _ _ _ _)

@[simp]
theorem closedSubstackHomeomorph_fst
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (r s : Fin (n + 2) → C(X, ℝ))
    (hr : ∀ x, Monotone (fun i => r i x)) (hs : ∀ x, Monotone (fun i => s i x))
    (heq : ∀ x i j, r i x = r j x ↔ s i x = s j x)
    (J : Set (Fin (n + 1))) (z : closedSubstack r J) :
    (closedSubstackHomeomorph r s hr hs heq J z).val.1 = z.val.1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp z.property
  have h := closedSubstackHomeomorph_apply_band r s hr hs heq J i ⟨z.val, hi⟩
  exact (congrArg Prod.fst h).trans (closedBandHomeomorph_fst _ _ _ _ _ _ _ _)

end

end Submission.Lib.HS304CylindricalGeometry
