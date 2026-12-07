import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedGeometry
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.OutgoingCredit

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation

private theorem card_filter_image_injective {T O : Type*} [DecidableEq T] [DecidableEq O]
    (s : Finset T) (f : T → O) (hf : Function.Injective f) (P : O → Prop)
    [DecidablePred P] : ((s.image f).filter P).card = (s.filter (fun i => P (f i))).card := by
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ hf

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H)

/-- The literal two-coordinate prepared retained population in one
localizer, with the absolute fine-velocity offset. -/
noncomputable def preparedSubclass (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ) (j : GeometricIndex S r 0)
    (whole : Finset (Fin (F.roots j).n)) (a b : ℕ) : Finset (Fin (F.roots j).n) :=
  FiberSubdivision.subclass 2 whole
    (PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j))
    (PacketSystem.cellBin (F.localSystem j) LinearIsometry.id
      (fun q => geometricVelocity S r 0 j q)) a b

noncomputable def classSites (j : GeometricIndex S r 0)
    (ret : Finset (Fin (F.roots j).n)) : Finset (Fin (Fintype.card F.EarlierIndex)) :=
  ret.image (F.earlierSite j)

theorem classSites_card (j : GeometricIndex S r 0) (ret : Finset (Fin (F.roots j).n)) :
    (F.classSites j ret).card = ret.card :=
  Finset.card_image_of_injective ret (F.earlierSite_injective j)

theorem classSites_mem_same (j : GeometricIndex S r 0) (ret : Finset (Fin (F.roots j).n))
    (i : Fin (F.roots j).n) : F.earlierSite j i ∈ F.classSites j ret ↔ i ∈ ret := by
  constructor
  · intro hi
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hi
    exact F.earlierSite_injective j he ▸ hl
  · exact fun hi => Finset.mem_image_of_mem _ hi

theorem classSites_mem_other {j l : GeometricIndex S r 0} (hjl : j ≠ l)
    (ret : Finset (Fin (F.roots l).n)) (i : Fin (F.roots j).n) :
    F.earlierSite j i ∉ F.classSites l ret := by
  rintro hi
  obtain ⟨k, -, he⟩ := Finset.mem_image.mp hi
  have hgeo := congrArg (fun O => (F.earlierRoot O).1) he
  rw [F.earlierRoot_earlierSite, F.earlierRoot_earlierSite] at hgeo
  exact hjl hgeo.symm

/-- Re-express the returned physical row law as one uniform-class
mixture over the entire current joint label. Empty classes are included
with the usual totalized reciprocal and cause no exceptional term. -/
theorem physical_rows_eq_class_mixture {q : ℕ}
    (π : (GeometricIndex S r 0 × Fin q) → ℝ)
    (ret : ∀ j : GeometricIndex S r 0 × Fin q, Finset (Fin (F.roots j.1).n))
    (O : Fin (Fintype.card F.EarlierIndex)) :
    (∑ a : Fin q, π ((F.earlierRoot O).1, a) *
      (if (F.earlierRoot O).2 ∈ ret ((F.earlierRoot O).1, a) then
        1 / ((ret ((F.earlierRoot O).1, a)).card : ℝ) else 0)) =
      ∑ j, π j / ((F.classSites j.1 (ret j)).card : ℝ) *
        (if O ∈ F.classSites j.1 (ret j) then 1 else 0) := by
  classical
  obtain ⟨⟨g, i⟩, rfl⟩ := (Fintype.equivFin F.EarlierIndex).surjective O
  have hleft := congrArg (fun z : F.EarlierIndex =>
    ∑ a : Fin q, π (z.1, a) *
      (if z.2 ∈ ret (z.1, a) then 1 / ((ret (z.1, a)).card : ℝ) else 0))
        (F.earlierRoot_earlierSite g i)
  change (∑ a : Fin q, π ((F.earlierRoot (F.earlierSite g i)).1, a) *
      (if (F.earlierRoot (F.earlierSite g i)).2 ∈
          ret ((F.earlierRoot (F.earlierSite g i)).1, a) then
        1 / ((ret ((F.earlierRoot (F.earlierSite g i)).1, a)).card : ℝ) else 0)) = _
  rw [hleft, Fintype.sum_prod_type, Finset.sum_eq_single g]
  · apply Finset.sum_congr rfl
    intro a _
    rw [F.classSites_card]
    change (π (g, a) * if i ∈ ret (g, a) then 1 / ((ret (g, a)).card : ℝ) else 0) =
      π (g, a) / ((ret (g, a)).card : ℝ) *
        (if F.earlierSite g i ∈ F.classSites g (ret (g, a)) then 1 else 0)
    simp only [F.classSites_mem_same]
    by_cases hi : i ∈ ret (g, a) <;> simp only [hi, ite_true, ite_false, mul_zero]
    ring
  · intro l _ hlg
    apply Finset.sum_eq_zero
    intro a _
    change (π (l, a) / ((F.classSites l (ret (l, a))).card : ℝ) *
      (if F.earlierSite g i ∈ F.classSites l (ret (l, a)) then 1 else 0)) = 0
    rw [if_neg (F.classSites_mem_other (Ne.symm hlg) (ret (l, a)) i), mul_zero]
  · simp

/-- The uniform prepared subclass's exact two-coordinate credit survives
its inclusion into the actual canonical earlier physical sites. Both
coarse and fine labels are the next state's own absolute grid labels. -/
theorem preparedClassSites_ratio (hS : S.InClass B) (R' : ℝ)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ) (j : GeometricIndex S r 0)
    (whole : Finset (Fin (F.roots j).n)) (a b : ℕ)
    (O : Fin (Fintype.card F.EarlierIndex))
    (hO : O ∈ F.classSites j (FiberSubdivision.subclass 2 whole
      (PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j))
      (PacketSystem.cellBin (F.localSystem j) LinearIsometry.id
        (fun q => geometricVelocity S r 0 j q)) a b)) :
    (((F.classSites j (FiberSubdivision.subclass 2 whole
        (PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j))
        (PacketSystem.cellBin (F.localSystem j) LinearIsometry.id
          (fun q => geometricVelocity S r 0 j q)) a b)).filter
        (fun P => F.preparedCoarseKey R' shift off P = F.preparedCoarseKey R' shift off O ∧
          F.earlierFineIndex color P = F.earlierFineIndex color O)).card : ℝ) ≤
      (2 / (2 : ℝ) ^ b) *
        ((F.classSites j (FiberSubdivision.subclass 2 whole
          (PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j))
          (PacketSystem.cellBin (F.localSystem j) LinearIsometry.id
            (fun q => geometricVelocity S r 0 j q)) a b)).filter
          (fun P => F.preparedCoarseKey R' shift off P = F.preparedCoarseKey R' shift off O)).card := by
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hO
  have hh := Cell.subclass_fiber_ratio whole
    (PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j))
    (PacketSystem.cellBin (F.localSystem j) LinearIsometry.id
      (fun q => geometricVelocity S r 0 j q)) a b
    (fun l => F.preparedCoarseKey R' shift off (F.earlierSite j l))
    (fun l => F.earlierFineIndex color (F.earlierSite j l))
    (F.preparedCoarseKey_fibers R' shift off j) (F.earlierFineIndex_fibers hS color j) i hi
  simpa only [classSites, card_filter_image_injective _ _ (F.earlierSite_injective j)] using hh

end GeometricCutFamily

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
