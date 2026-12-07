import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SheetMove

noncomputable section

open scoped Classical

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:14-22, lib 73afa41051ce.
/-- A parameter family supported inside one of the original isolated double-sheet patches. -/
structure SupportedSheetFamily (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) where
  patch : TwoSheetPatch d
  family : AmbientFamily A q ρ
  K : Set Y
  closed_K : IsClosed K
  subset : K ⊆ patch.O
  fixed : ∀ a y, y ∉ K → family.map a y = y

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.instDecidable, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:27-27, lib 73afa41051ce.
local instance (p : Prop) : Decidable p := Classical.propDecidable p

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Y : Type*} [TopologicalSpace Y]
namespace SupportedSheetFamily
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.precomp, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:29-37, lib 73afa41051ce.
def precomp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : SupportedSheetFamily A q ρ d) {k : B → A}
    (hk : ContDiff ℝ (↑(⊤ : ENat)) k) (hk0 : k 0 = 0) : SupportedSheetFamily B q ρ d where
  patch := M.patch
  family := M.family.precomp hk hk0
  K := M.K
  closed_K := M.closed_K
  subset := M.subset
  fixed := fun b => M.fixed (k b)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.perturb, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:39-42, lib 73afa41051ce.
/-- Apply the motions to their fixed original parameter patches, in list order. -/
def perturb (L : List (SupportedSheetFamily A q ρ d)) (a : A) (z : Disk) : Y := by
  classical
  exact L.foldr (fun m y => if z ∈ m.patch.U then m.family.map a y else y) (d z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.perturb_cons, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:46-50, lib 73afa41051ce.
lemma perturb_cons (m : SupportedSheetFamily A q ρ d) (L : List (SupportedSheetFamily A q ρ d))
    (a : A) (z : Disk) :
    perturb (m :: L) a z = if z ∈ m.patch.U then m.family.map a (perturb L a z) else perturb L a z := by
  classical
  rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.perturb_zero, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:52-57, lib 73afa41051ce.
@[simp] lemma perturb_zero (L : List (SupportedSheetFamily A q ρ d)) (z : Disk) :
    perturb L 0 z = d z := by
  classical
  induction L with
  | nil => rfl
  | cons m L ih => rw [perturb_cons, ih, m.family.zero]; split_ifs <;> rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.perturb_level, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:59-68, lib 73afa41051ce.
lemma perturb_level (L : List (SupportedSheetFamily A q ρ d)) (a : A) (z : Disk) :
    ρ (q (perturb L a z)) = 0 ↔ ρ (q (d z)) = 0 := by
  classical
  induction L with
  | nil => rfl
  | cons m L ih =>
    rw [perturb_cons]
    split_ifs
    · exact (m.family.level a _).trans ih
    · exact ih

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.perturb_eq_base, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:70-76, lib 73afa41051ce.
lemma perturb_eq_base (L : List (SupportedSheetFamily A q ρ d)) (a : A) (z : Disk)
    (h : ∀ m ∈ L, ∀ y, m.family.map a y = y) : perturb L a z = d z := by
  induction L with
  | nil => rfl
  | cons m L ih =>
    rw [perturb_cons, h m List.mem_cons_self, ih (fun n hn => h n (List.mem_cons_of_mem _ hn))]
    split_ifs <;> rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.perturb_map_single, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:78-103, lib 73afa41051ce.
/-- On a coordinate axis, all other factors are identities, leaving exactly
the selected sheet motion. -/
theorem perturb_map_single {ι : Type*} (M : ι → SupportedSheetFamily A q ρ d)
    (I : List ι) (a : A) (z : Disk) :
    I.Nodup → ∀ i ∈ I,
      (∀ j ∈ I, j ≠ i → ∀ y, (M j).family.map a y = y) →
      perturb (I.map M) a z =
        if z ∈ (M i).patch.U then (M i).family.map a (d z) else d z := by
  classical
  induction I with
  | nil => intro _ i hi; simp at hi
  | cons j I ih =>
    intro hI i hi hfix
    obtain ⟨hjI, hndI⟩ := List.nodup_cons.mp hI
    by_cases hji : j = i
    · subst j
      have ht : perturb (I.map M) a z = d z := by
        apply perturb_eq_base
        intro m hm y
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        exact hfix j (List.mem_cons_of_mem _ hj) (fun h => hjI (h ▸ hj)) y
      rw [List.map_cons, perturb_cons, ht]
    · have hiI : i ∈ I := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      rw [List.map_cons, perturb_cons, hfix j List.mem_cons_self hji]
      simp only [ite_self]
      exact ih hndI i hiI (fun k hk => hfix k (List.mem_cons_of_mem _ hk))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.locally_ambient, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SupportedFamily.lean:105-141, lib 73afa41051ce.
/-- Near the zero parameter and any source point, the whole finite sequence is
one fixed composition of ambient families. Support buffers handle the boundaries
of the selected parameter patches. -/
theorem locally_ambient (L : List (SupportedSheetFamily A q ρ d)) (z : Disk) :
    ∃ H : AmbientFamily A q ρ,
      ∀ᶠ p : A × Disk in 𝓝 (0, z), perturb L p.1 p.2 = H.map p.1 (d p.2) := by
  classical
  induction L with
  | nil => exact ⟨AmbientFamily.refl, Eventually.of_forall (fun _ => rfl)⟩
  | cons m L ih =>
    obtain ⟨H, hH⟩ := ih
    by_cases hz : z ∈ m.patch.U
    · refine ⟨H.trans m.family, ?_⟩
      filter_upwards [hH, continuous_snd.continuousAt.preimage_mem_nhds (m.patch.open_U.mem_nhds hz)] with p hp hpU
      change p.2 ∈ m.patch.U at hpU
      rw [perturb_cons, ite_eq_left hpU, hp]
      rfl
    · by_cases hdz : d z ∈ m.K
      · have hzV : z ∈ m.patch.V := by
          have hzUV : z ∈ m.patch.U ∪ m.patch.V := m.patch.cover ▸ m.subset hdz
          exact hzUV.resolve_left hz
        refine ⟨H, ?_⟩
        filter_upwards [hH, continuous_snd.continuousAt.preimage_mem_nhds
          (m.patch.open_V.mem_nhds hzV)] with p hp hpV
        rw [perturb_cons, ite_eq_right (fun hpU => Set.disjoint_left.mp m.patch.disjoint hpU hpV)]
        exact hp
      · have hc : ContinuousAt (fun p : A × Disk => perturb L p.1 p.2) (0, z) :=
          (H.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))).continuousAt
            |>.congr_of_eventuallyEq hH
        have hn : perturb L 0 z ∉ m.K := by rwa [perturb_zero]
        refine ⟨H, ?_⟩
        filter_upwards [hH, hc.preimage_mem_nhds (m.closed_K.isOpen_compl.mem_nhds hn)] with p hp hpK
        rw [perturb_cons]
        split_ifs
        · rw [m.fixed p.1 _ hpK]
          exact hp
        · exact hp

end SupportedSheetFamily
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
