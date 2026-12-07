import Mathlib
import ChallengeDeps
import Submission.Obl.vertex_sep
import Submission.Obl.sigma_power
import Submission.Obl.concyclic_of_power
set_option linter.unusedVariables false

/-!
# `Submission.cdqs_concyclic`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.cdqs_concyclic`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/cdqs_concyclic/`
belong to this obligation.

This is the glue of the split of `o002`: the proof is
* `Submission.vertex_sep` — the line through a vertex and the interior point `T` separates the
  two neighbouring vertices (`B, E` across `line(AT)`, `B, D` across `line(CT)`, `C, E` across
  `line(DT)`);
* `Submission.sigma_power` — the indirect similarity of centre `T` sending `B` to `E` sends
  `Q` to `S`, giving `TC * TQ = TD * TS`, and the two ray systems agree;
* `Submission.concyclic_of_power` — the power-of-a-point criterion for the two secants
  through `T`, in both order cases.

The only work done here is deriving `¬ Collinear {C, D, T}` from the strict side conditions.
-/

theorem Submission.cdqs_concyclic : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → EuclideanGeometry.Concyclic ({C, D, Q, S} : Set Pt) := by
  intro V Pt hNAC hIPS hMS hNAT hFR A B C D E T Q S h1 h2 h3 h4 h5 hBC hT hTB hTC hAng hABT hQAB hQCT hSAE hSDT
  -- The three separation facts: `B, E` across `line(AT)`, `B, D` across `line(CT)`,
  -- `C, E` across `line(DT)`.
  have hsep : (line[ℝ, A, T]).SOppSide B E ∧ (line[ℝ, C, T]).SOppSide B D ∧
      (line[ℝ, D, T]).SOppSide C E :=
    Submission.vertex_sep h1 h2 h3 h4 h5 hT
  -- The similarity core: the power relation and the two possible order types.
  have hmain := Submission.sigma_power h1 h2 h3 h4 h5 hBC hT hTB hTC hAng hABT
    hQAB hQCT hSAE hSDT hsep.1 hsep.2.1 hsep.2.2
  -- `C ≠ D`: the third vertex of the pentagon is off the side line `line(BC)`.
  have hCD : C ≠ D := by
    rintro rfl
    exact h2.1.left_notMem (right_mem_affineSpan_pair ℝ B C)
  -- `C, D, T` are not collinear: `T` is strictly off the side line `line(CD)`.
  have hnotcol : ¬ Collinear ℝ ({C, D, T} : Set Pt) := by
    intro h
    exact hT.2.2.1.left_notMem (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCD)
  exact Submission.concyclic_of_power hnotcol hQCT hSDT hmain.1 hmain.2
