import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SlabClearance

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

/-- A finite family of straight strands between consecutive height planes.
The transverse positions at the ends may depend continuously on time. -/
structure Tracks (E T : Type*) [TopologicalSpace T] where
  band : E → ℤ
  lo : E → T → ℝ × ℝ
  hi : E → T → ℝ × ℝ
  cont_lo : ∀ e, Continuous (lo e)
  cont_hi : ∀ e, Continuous (hi e)

namespace Tracks

variable {E T : Type*} [TopologicalSpace T] (M : Tracks E T)

def atHeight (e : E) (t : T) (s : unitInterval) : ℝ × ℝ :=
  slabDifference (M.lo e) (M.hi e) t s

/-- Open strands in one slab are disjoint. Each pair of endpoints either agrees
for the whole movie or stays disjoint for the whole movie. -/
def Regular : Prop :=
  ∀ e f, e ≠ f → M.band e = M.band f →
    ((∀ t, M.lo e t = M.lo f t) ∨ ∀ t, M.lo e t ≠ M.lo f t) ∧
    ((∀ t, M.hi e t = M.hi f t) ∨ ∀ t, M.hi e t ≠ M.hi f t) ∧
    ∀ t (s : unitInterval), 0 < (s : ℝ) → (s : ℝ) < 1 → M.atHeight e t s ≠ M.atHeight f t s

/-- At a tie on one axis in one section, the other axis orders these strands
the same way in every section within `ε` where they have distinct endpoints. -/
def Clearance (ε : ℝ) : Prop :=
  ∀ e f, M.band e = M.band f → ∀ t u v, dist u v < ε →
    M.atHeight e t u ≠ M.atHeight f t u → M.atHeight e t v ≠ M.atHeight f t v →
    sameSide (M.atHeight e t u - M.atHeight f t u) (M.atHeight e t v - M.atHeight f t v)

/-- A finite minimum assembles all pairwise mesh bounds. -/
theorem clearance_of_pair [Finite E] (pair : ∀ e f : E, ∃ δ > (0:ℝ), M.band e=M.band f →
    ∀ t u v, dist u v<δ → M.atHeight e t u≠M.atHeight f t u → M.atHeight e t v≠M.atHeight f t v →
      sameSide (M.atHeight e t u-M.atHeight f t u) (M.atHeight e t v-M.atHeight f t v)) :
    ∃ ε > (0:ℝ), M.Clearance ε := by
  classical
  let : Fintype E := Fintype.ofFinite E
  choose δ pos works using pair
  let allSizes := insert 1 (Finset.univ.image (fun p : E × E => δ p.1 p.2))
  have hne : allSizes.Nonempty := Finset.insert_nonempty ..
  let ε := allSizes.min' hne
  have hε : 0 < ε := by
    change 0 < allSizes.min' hne
    rcases Finset.mem_insert.mp (allSizes.min'_mem hne) with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨p,_,h⟩ := Finset.mem_image.mp h
      rw [← h]; exact pos _ _
  refine ⟨ε, hε, fun e f b t u v huv => works e f b t u v (huv.trans_le ?_)⟩
  exact allSizes.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(e,f),by simp,rfl⟩))

end Tracks

namespace Tracks

variable {E T : Type*} [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] (M : Tracks E T)

/-- A single transverse clearance works for all pairs in a finite straight-strand movie. -/
theorem exists_clearance [Finite E] (hm : M.Regular) : ∃ ε > (0 : ℝ), M.Clearance ε := by
  classical
  have pair (e f : E) : ∃ ε > (0 : ℝ), M.band e = M.band f → ∀ t u v, dist u v < ε →
      M.atHeight e t u ≠ M.atHeight f t u → M.atHeight e t v ≠ M.atHeight f t v →
      sameSide (M.atHeight e t u-M.atHeight f t u) (M.atHeight e t v-M.atHeight f t v) := by
    by_cases eq : e = f
    · subst f; exact ⟨1,zero_lt_one,fun _ _ _ _ _ h => (h rfl).elim⟩
    by_cases b : M.band e = M.band f
    · obtain ⟨lo,hi,reg⟩ := hm e f eq b
      let l t := M.lo e t - M.lo f t
      let h t := M.hi e t - M.hi f t
      have F (t : T) (u : unitInterval) : slabDifference l h t u = M.atHeight e t u - M.atHeight f t u := by
        dsimp [slabDifference, l, h, atHeight]
        simp only [smul_sub]
        abel
      obtain ⟨ε,hε,works⟩ := uniform_slab_clearance l h ((M.cont_lo e).sub (M.cont_lo f))
        ((M.cont_hi e).sub (M.cont_hi f)) (by simpa only [l, sub_eq_zero, sub_ne_zero] using lo) (by simpa only [h, sub_eq_zero, sub_ne_zero] using hi)
        (fun t s pos lt => by simpa only [F, sub_ne_zero] using reg t s pos lt)
      exact ⟨ε,hε,fun _ t u v huv hu hv => by
        simpa only [F] using works t u v huv (by simpa only [F, sub_ne_zero] using hu)
          (by simpa only [F, sub_ne_zero] using hv)⟩
    · exact ⟨1,zero_lt_one,fun he => (b he).elim⟩
  exact M.clearance_of_pair pair

end Tracks

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
