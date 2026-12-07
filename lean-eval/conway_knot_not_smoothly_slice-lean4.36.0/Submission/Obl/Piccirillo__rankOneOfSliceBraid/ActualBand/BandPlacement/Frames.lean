-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/BandPlacement/Frames.lean.
-- Adapted from o030/x0078, branch x0056 at 73d5bfa, Submission/Lib/SpatialBandWindows/Frames.lean.
import Submission.Lib.KnotTrace

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.BandPlacement

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Submodule Function Module
open scoped unitInterval

private noncomputable def matrix (x y : R3) : Plane →L[ℝ] R3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y

private theorem matrix_columns (A : Plane →L[ℝ] R3) : matrix (A (1,0)) (A (0,1)) = A := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨x,y⟩ := z
  change x • A (1,0) + y • A (0,1) = _
  rw [← map_smul, ← map_smul, ← map_add]
  simp

private theorem matrix_continuous : Continuous (fun p : R3 × R3 => matrix p.1 p.2) :=
  ((ContinuousLinearMap.smulRightL ℝ Plane R3 (.fst ℝ ℝ ℝ)).continuous.comp continuous_fst).add
    ((ContinuousLinearMap.smulRightL ℝ Plane R3 (.snd ℝ ℝ ℝ)).continuous.comp continuous_snd)

private theorem matrix_inj (x y : R3) :
    Injective (matrix x y) ↔ LinearIndependent ℝ ![x,y] := by
  change Injective (matrix x y).toLinearMap ↔ _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', LinearIndependent.pair_iff]
  exact ⟨fun h a b hab => Prod.mk.inj (h (a,b) hab),
    fun h ⟨a,b⟩ hab => Prod.ext (h a b hab).1 (h a b hab).2⟩

private theorem col_indep {x y : R3} (hx : x ≠ 0) :
    LinearIndependent ℝ ![x,y] ↔ y ∉ ℝ ∙ x := by
  simp [LinearIndependent.pair_iff' hx, mem_span_singleton]

private theorem compl_line_path {v : R3} (hv : v ≠ 0) : IsPathConnected ((ℝ ∙ v : Set R3)ᶜ) := by
  apply isPathConnected_compl_of_one_lt_codim
  apply one_lt_rank_of_one_lt_finrank
  have h := (ℝ ∙ v).finrank_quotient_add_finrank
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
  omega

private def frameSet := {z : R3 × R3 | LinearIndependent ℝ ![z.1,z.2]}

private theorem move_second {x y z : R3} (hy : LinearIndependent ℝ ![x,y])
    (hz : LinearIndependent ℝ ![x,z]) : JoinedIn frameSet (x,y) (x,z) := by
  have hx : x ≠ 0 := hy.ne_zero 0
  obtain ⟨p, hp⟩ := (compl_line_path hx).joinedIn _ ((col_indep hx).mp hy) _ ((col_indep hx).mp hz)
  exact ⟨(Path.refl x).prod p, fun t => (col_indep hx).mpr (hp t)⟩

private theorem move_first {x y z : R3} (hx : LinearIndependent ℝ ![x,y])
    (hz : LinearIndependent ℝ ![z,y]) : JoinedIn frameSet (x,y) (z,y) := by
  have hy : y ≠ 0 := hx.ne_zero 1
  obtain ⟨p,hp⟩ := (compl_line_path hy).joinedIn _ ((col_indep hy).mp (LinearIndependent.pair_symm_iff.mp hx))
    _ ((col_indep hy).mp (LinearIndependent.pair_symm_iff.mp hz))
  exact ⟨p.prod (Path.refl y), fun t => LinearIndependent.pair_symm_iff.mp ((col_indep hy).mpr (hp t))⟩

/-- Any two ordered independent real two-frames in three-space are joined by
a path through independent frames. With one column fixed the other moves in
the path-connected complement of a line. -/
theorem joined_frames (A B : Plane →L[ℝ] R3) (ha : Injective A) (hb : Injective B) :
    JoinedIn {T : Plane →L[ℝ] R3 | Injective T} A B := by
  classical
  let a := A (1,0)
  let b := A (0,1)
  let c := B (1,0)
  let d := B (0,1)
  have ab : LinearIndependent ℝ ![a,b] := (matrix_inj a b).mp ((matrix_columns A).symm ▸ ha)
  have cd : LinearIndependent ℝ ![c,d] := (matrix_inj c d).mp ((matrix_columns B).symm ▸ hb)
  have hb' : b ≠ 0 := ab.ne_zero 1
  have hd' : d ≠ 0 := cd.ne_zero 1
  let V := span ℝ ({b,d} : Set R3)
  have hV : V ≠ ⊤ := by
    have e : (↑({b,d} : Finset R3) : Set R3) = {b,d} := by ext; simp
    have h := finrank_span_finset_le_card (R := ℝ) ({b,d} : Finset R3)
    change finrank ℝ (span ℝ _) ≤ _ at h
    rw [e] at h
    change finrank ℝ V ≤ _ at h
    intro eq
    have card := Finset.card_insert_le b ({d} : Finset R3)
    rw [eq, finrank_top, finrank_euclideanSpace_fin] at h
    simp only [Finset.card_singleton] at card
    omega
  obtain ⟨e,he⟩ : ∃ e : R3, e ∉ V := by
    by_contra! h
    exact hV (top_unique (fun x _ => h x))
  have eb : LinearIndependent ℝ ![e,b] := LinearIndependent.pair_symm_iff.mp
    ((col_indep hb').mpr fun h => he ((span_mono (by simp : ({b} : Set R3) ⊆ {b,d})) h))
  have ed : LinearIndependent ℝ ![e,d] := LinearIndependent.pair_symm_iff.mp
    ((col_indep hd').mpr fun h => he ((span_mono (by simp : ({d} : Set R3) ⊆ {b,d})) h))
  have h := ((move_first ab eb).trans (move_second eb ed)).trans (move_first ed cd)
  have hm := (h.map matrix_continuous.continuousOn).mono (show
    (fun z : R3 × R3 => matrix z.1 z.2) '' frameSet ⊆ {T | Injective T} from
      fun _ ⟨z,hz,he⟩ => he ▸ (matrix_inj _ _).mpr hz)
  simpa only [a,b,c,d,matrix_columns] using hm

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.BandPlacement
