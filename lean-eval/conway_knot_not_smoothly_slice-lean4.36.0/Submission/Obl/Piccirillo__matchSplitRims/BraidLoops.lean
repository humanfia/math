import Submission.Obl.Piccirillo__matchSplitRims.Parameters
import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

namespace Submission.Obl.Piccirillo__matchSplitRims

open Function Set LeanEval.KnotTheory
open Submission.Lib.BraidLee Submission.Lib.BraidBands Submission.Lib.RibbonBoundary
open Submission.Lib.OrientedBraidClosure Submission.Lib.RibbonPresentation

theorem SimpleLoop.of_carries {u v : ℝ → R3} (hv : SimpleLoop v) (H : TopAmbientIsotopy)
    (h : Carries (H.H 1) u v) : SimpleLoop u := by
  obtain ⟨s,hs,he⟩ := h
  have eq : u = H.Hinv 1 ∘ v ∘ s := funext fun t => by
    change u t = H.Hinv 1 (v (s t))
    rw [← he, H.inv_left]
  rw [eq]
  refine ⟨(H.continuous_inv.uncurry_left 1).comp (hv.cont.comp s.continuous),
    fun t => ?_, fun x hx y hy heq => ?_⟩
  · simp only [comp_apply, hs, hv.per (s t)]
  · have hmem {z : ℝ} (hz : z ∈ Ico 0 1) : s z ∈ Ico (s 0) (s 0+1) :=
      ⟨s.monotone hz.1, by simpa using (s.strictMono hz.2).trans_eq (by simpa using hs 0)⟩
    have hive := Lib.PolygonMotion.injOn_shift zero_lt_one hv.per hv.inj (s 0)
    exact s.injective (hive (hmem hx) (hmem hy) ((LeftInverse.injective (H.inv_right 1)) heq))

theorem splitLink_simpleLoop (b : KnotBraid) (d : ℕ) (j : Option (Fin d)) :
    SimpleLoop (splitLink b d j) := by
  let D := withUnknots (.braid b) d
  have hvalid : D.Valid := ⟨Nat.add_pos_left (strands_pos b) _,
    fun g hg => ⟨(b.valid g hg).1, ((b.valid g hg).2).trans_le (Nat.le_add_right _ _)⟩⟩
  obtain ⟨L,hL,hrep⟩ := Submission.Piccirillo.orientedPolygonsOfValidBraid D hvalid
  obtain ⟨H,hH,_⟩ := (closure_splitLink b d).symm
  obtain ⟨i,hi⟩ := hH j
  obtain ⟨P,hP,hc⟩ := hrep.2 i
  exact (polygon_simpleLoop P (hL.2.1 P hP)).of_carries H
    (carries_comp (f := H.H 1) (g := id) hi hc)

theorem braid_polygon_simple (b : KnotBraid) : b.toPL.IsSimple := by
  let n : ℝ := b.toPL.vertices.length
  have hn : 0 < n := Piccirillo__inscribedPolygonRoundings.vertex_count_pos _
  have hmem {s : ℝ} (hs : s ∈ Ico 0 n) : s/n ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 hn.le, (div_lt_one hn).mpr hs.2⟩
  intro s t hs ht he
  apply (div_left_inj₀ hn.ne').mp
  apply (splitLink_simpleLoop b 0 none).inj (hmem hs) (hmem ht)
  simpa only [splitLink, show (b.toPL.vertices.length : ℝ) = n from rfl,
    div_mul_cancel₀ _ hn.ne'] using he

end Submission.Obl.Piccirillo__matchSplitRims
