import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.WideBandCells
import Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs.Geometry
import Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs.Density

open Filter MeasureTheory Set
open scoped ENNReal Topology
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

namespace Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs

private theorem cells_of_configuration {m : Model} (L : ResidueProjection m)
    {a b θ : ℝ} (R : Bool → Phase → ℝ) {S : Set m.group}
    (P : Configuration m (fun c p ↦ R c (ordinary m p)) S)
    (hdensity : ∀ p ∈ S, ∀ B : Bounds, (∀ c, R c (ordinary m p) ∈ interval (B c)) →
      ∀ᶠ n in atTop, let k := stageIndex n
        missed m (Ioo a b) k (L.label k p) (fun c ↦ interval (B c)) ≤
          ENNReal.ofReal (θ / (k+1 : ℕ))) :
    ∃ D : Cells, D.BandError m a b θ := by
  classical
  let : Fintype Site := siteFintype
  let point (i : Site × Slot) := P.point i.1 i.2
  let value (i : Site × Slot) (c : Bool) := R c (ordinary m (point i))
  obtain ⟨bounds, hmem, horder⟩ := finite_rank_windows
    (fun i : (Site × Slot) × Bool ↦ value i.1 i.2)
  let bin (i : Site × Slot) (c : Bool) := bounds (value i c)
  have hbefore {i j : Site × Slot} {c : Bool} (h : value i c < value j c) :
      Before (interval (bin i c)) (interval (bin j c)) := horder (i, c) (j, c) h
  have hd := eventually_all.mpr fun i : Site × Slot ↦
    hdensity (point i) (P.mem i.1 i.2) (bin i) (fun c ↦ hmem (value i c))
  have hs := eventually_all.mpr fun i : Site × Slot ↦ eventually_all.mpr fun j : Site × Slot ↦
    L.eventually_separates (point i) (point j)
  obtain ⟨n, herr, hsep⟩ := (hd.and hs).exists
  let k := stageIndex n
  let code (i : Site × Slot) := L.label k (point i)
  let W (z : ZMod (k+1)) (c : Bool) :=
    if h : ∃ i, code i = z then interval (bin h.choose c) else univ
  have hW (i : Site × Slot) (c : Bool) : W (code i) c = interval (bin i c) := by
    have h : ∃ j, code j = code i := ⟨i, rfl⟩
    simp only [W, dite_eq_left h]
    exact congrArg (fun p ↦ interval (bounds (R c p))) (hsep _ _ h.choose_spec)
  let ctr (t : Site) : ℤ := (code (t, none)).val
  have hctr t : (ctr t : ZMod (k+1)) = code (t, none) := by simp [ctr]
  have href (t : Site) (c sign : Bool) :
      2 * code (t, nearSlot c sign) - (ctr t : ZMod (k+1)) = code (t, farSlot c sign) := by
    rw [hctr]
    change 2 * L.label k (P.point t (nearSlot c sign)) - L.label k (P.point t none) =
      L.label k (P.point t (farSlot c sign))
    rw [P.reflected, reflect, map_sub, map_add, two_mul]
  let residues := fun t : Site ↦ range fun s : Slot ↦ code (t, s)
  refine ⟨{
    modulus := k + 1
    positive := Nat.succ_pos _
    opposed := P.opposed
    residues := residues
    centre := ctr
    centre_mem := fun t ↦ (hctr t).symm ▸ ⟨none, rfl⟩
    window := W
    window_open := ?_
    ordered := ?_
    references := ?_
  }, ?_⟩
  · intro z c
    dsimp only [W]
    split
    · exact isOpen_Ioo
    · exact isOpen_univ
  · rintro t u c h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hW, hW]
    exact hbefore (P.ordered t u c h i j)
  · intro t u c _
    constructor
    · refine ⟨code (t, nearSlot c false), ⟨_, rfl⟩, ?_⟩
      dsimp only
      rw [href, hW, hW]
      exact ⟨⟨_, rfl⟩, hbefore (P.falling t c)⟩
    · refine ⟨code (u, nearSlot c true), ⟨_, rfl⟩, ?_⟩
      dsimp only
      rw [href, hW, hW]
      exact ⟨⟨_, rfl⟩, hbefore (P.rising u c)⟩
  · intro z
    suffices h : missed m (Ioo a b) k z (W z) ≤ ENNReal.ofReal (θ / (k+1 : ℕ)) by
      simpa only [missed, ZMod.toAddCircle_apply, Nat.add_one_sub_one] using h
    by_cases h : ∃ i, code i = z
    · obtain ⟨i, rfl⟩ := h
      rw [funext (hW i)]
      exact herr i
    · have hWz (c : Bool) : W z c = univ := dite_eq_right h
      simp [missed, hWz]

end Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs

open Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs in
theorem Submission.E197.ordered_rank_cells_of_atomless_graphs :
    ∀ (e : Bool → ℕ → ℕ) (m : Model), m.Realizes e → HasReferencePairs m →
    ∀ a b : ℝ, 0 < a → a < b → ∀ A : Set Phase, MeasurableSet A → 0 < m.ordinaryHaar A →
    HasRankGraphs m (Ioo a b) A → ∀ θ : ℝ, 0 < θ → ∃ D : Cells, D.BandError m a b θ := by
  intro e m hm href a b _ _ A hA hpos hgraphs θ hθ
  obtain ⟨R, hR, hnull, hgraph⟩ := exists_rank_fields hA measurableSet_Ioo hgraphs
  obtain ⟨L⟩ := exists_projection hm
  obtain ⟨S, hS, hSpos, hSub, hden⟩ :=
    exists_density_domain hm L (Ioo a b) hA hpos R hR hgraph hθ
  have hproj := ordinary_preserving hm
  let r := fun c p ↦ R c (ordinary m p)
  have hn c v : subHaar m (S ∩ r c ⁻¹' {v}) = 0 := by
    apply measure_mono_null (s := S ∩ r c ⁻¹' {v}) (t := ordinary m ⁻¹' (A ∩ R c ⁻¹' {v}))
      (fun p hp ↦ ⟨hSub hp.1, hp.2⟩)
    rw [hproj.measure_preimage (hA.inter (hR c (measurableSet_singleton _))).nullMeasurableSet, hnull]
  let : IsProbabilityMeasure (subHaar m) := Submission.Lib.OrdinaryResidueCells.isProbabilityMeasure_comap_haar hm
  obtain ⟨P⟩ := exists_configuration href r (fun c ↦ (hR c).comp hproj.measurable) S hS hSpos hn
  exact cells_of_configuration L R P hden
