-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BandInduction.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RegularDivision

/-! Strong induction on the total number of polygons at probes in disjoint height bands. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private theorem regular_probe {B : Mesh} (hb : B.faces.Finite) (q : Frame) {V : Set ℝ}
    (hv : IsOpen V) (hn : V.Nonempty) {A : Set ℝ} (ha : A.Finite) :
    ∃ c ∈ V, c ∉ A ∧ Regular B (height q) c := by
  have hverts : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion (fun s _ => s.finite_toSet)
  obtain ⟨x,hx⟩ := hn
  have hI := infinite_of_mem_nhds x (hv.mem_nhds hx)
  have hnot : ¬ V ⊆ A ∪ height q '' B.vertices := fun hh => hI ((ha.union (hverts.image _)).subset hh)
  obtain ⟨c,hc,ho⟩ := not_subset.mp hnot
  exact ⟨c,hc,fun h => ho (Or.inl h),fun v hh he => ho (Or.inr ⟨v,hh,he⟩)⟩

/-- Choose a regular cut in a prescribed open set, also avoiding any additional
finite list of heights supplied by the cutting history. -/
theorem Marked.probe {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3} (hm : Marked b S)
    (q : Frame) {V : Set ℝ} (hv : IsOpen V) (hn : V.Nonempty) {A : Set ℝ} (ha : A.Finite) :
    ∃ c ∈ V, c ∉ A ∧ ∃ n, (∀ᶠ t in 𝓝 c, HasSectionCount q t S n) ∧
      (((level q c) ⁻¹' S).Nonempty → Nonempty (FlatCut q c S)) := by
  obtain ⟨e,ef⟩ := hm
  obtain ⟨B,hb,hs,hT,eg⟩ := marked_sphere_mesh b e ef
  subst S
  let _ : ChartedSpace SlicePlane (frontier (solid b)) := (charted_tetrahedron_boundary b).some
  let _ : ChartedSpace SlicePlane B.space := e.chartedSpace
  obtain ⟨c,hc,ho,hr⟩ := regular_probe hb q hv hn ha
  obtain ⟨n,hn⟩ := count_neighborhood B hb hT q c hr
  exact ⟨c,hc,ho,n,hn,regular_division hb hT e ef eg hr⟩

/-- Inside this band a nonempty open interval of probes all obey a common upper bound. -/
def BandBound (q : Frame) (S : Set R3) (N : Set ℝ) (n : ℕ) : Prop :=
  ∃ V : Set ℝ, IsOpen V ∧ V.Nonempty ∧ V ⊆ N ∧
    ∀ t ∈ V, ∃ m ≤ n, HasSectionCount q t S m

theorem Marked.band_bound {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3} (hm : Marked b S)
    (q : Frame) {N : Set ℝ} (ho : IsOpen N) (hn : N.Nonempty) : ∃ n, BandBound q S N n := by
  obtain ⟨c,hc,_,n,h,_⟩ := hm.probe q ho hn finite_empty
  obtain ⟨W,hw,hwo,hcw⟩ := mem_nhds_iff.mp h
  exact ⟨n,N ∩ W,ho.inter hwo,⟨c,hc,hcw⟩,inter_subset_left,fun t ht => ⟨n,le_rfl,hw ht.2⟩⟩

theorem BandBound.child {q : Frame} {S : Set R3} {N : Set ℝ} {n : ℕ} (h : BandBound q S N n)
    {c : ℝ} (hc : c ∉ N) (C : FlatCut q c S) (i : Bool) : BandBound q (C.child i) N n := by
  obtain ⟨V,ho,hn,hV,h⟩ := h
  refine ⟨V,ho,hn,hV,?_⟩
  intro t ht
  obtain ⟨m,hm,hs⟩ := h t ht
  obtain ⟨d,hd,hc'⟩ := C.subcount i (fun he => hc (he ▸ hV ht)) hs
  exact ⟨d,hd.trans hm,hc'⟩

/-- It suffices to fill descendants admitting an empty level in each band and
to reconstruct a filling after a flat cut. The invariant can record the original
mesh and its retained patches, and the cut can avoid all previous cap heights. -/
theorem flat_cut_induction {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    (q : Frame) (bands : ι → Set ℝ) (ho : ∀ i, IsOpen (bands i))
    (hn : ∀ i, (bands i).Nonempty) (hdis : Pairwise fun i j => Disjoint (bands i) (bands j))
    (H : Set R3 → Sort*) (Good : Set R3 → Prop)
    (avoid : ∀ S, H S → Set ℝ) (hfin : ∀ S h, (avoid S h).Finite)
    (terminal : ∀ S, Marked b S → H S → (∀ i, ∃ t ∈ bands i, (level q t) ⁻¹' S = ∅) → Good S)
    (cut : ∀ S, Marked b S → ∀ h : H S, ∀ c, (∃ i, c ∈ bands i) → c ∉ avoid S h → ∀ C : FlatCut q c S,
      (∀ i, Nonempty (H (C.child i))) ∧ ((∀ i, Good (C.child i)) → Good S)) :
    ∀ S, Marked b S → H S → Good S := by
  classical
  have work (k : ℕ) : ∀ (S : Set R3), Marked b S → H S → ∀ n : ι → ℕ,
      (∀ i, BandBound q S (bands i) (n i)) → (∑ i, n i) = k → Good S := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hm hH n hbound hsum
      by_cases done' : ∀ i, ∃ t ∈ bands i, (level q t) ⁻¹' S = ∅
      · exact terminal S hm hH done'
      obtain ⟨j,hj⟩ := not_forall.mp done'
      obtain ⟨V,hvo,hvn,hvs,hvb⟩ := hbound j
      obtain ⟨c,hc,ha,d,hstable,hcut⟩ := hm.probe q hvo hvn (hfin S hH)
      have hcj := hvs hc
      obtain ⟨C⟩ := hcut (nonempty_iff_ne_empty.mpr fun h => hj ⟨c,hcj,h⟩)
      obtain ⟨hchild,hrestore⟩ := cut S hm hH c ⟨j,hcj⟩ ha C
      obtain ⟨d',hd',he'⟩ := hvb c hc
      have hd : d ≤ n j := (hstable.self_of_nhds.unique he').symm ▸ hd'
      apply hrestore
      intro p
      obtain ⟨W,hwo,hwn,hws,hw⟩ := C.decreases p (hvo.mem_nhds hc) hstable
      obtain ⟨t,ht⟩ := hwn
      obtain ⟨r,hr,_⟩ := hw t ht
      let next (i : ι) := if i = j then n i - 1 else n i
      have hlt : (∑ i, next i) < k := by
        rw [← hsum]
        apply Finset.sum_lt_sum
        · intro i _
          by_cases he : i = j <;> simp [next,he]
        · refine ⟨j,Finset.mem_univ _,?_⟩
          simp only [next, ↓reduceIte]
          omega
      apply ih _ hlt (C.child p) (C.child_marked hm p) (hchild p).some next _ rfl
      intro i
      by_cases he : i = j
      · subst i
        refine ⟨W,hwo,⟨t,ht⟩,hws.trans hvs,?_⟩
        intro a hA
        obtain ⟨m,hmd,hm'⟩ := hw a hA
        refine ⟨m,?_,hm'⟩
        simp only [next, ↓reduceIte]
        omega
      · have hci : c ∉ bands i := fun hh => disjoint_left.mp (hdis he) hh hcj
        simpa [next,he] using (hbound i).child hci C p
  intro S hm hH
  choose n hh using fun i => hm.band_bound q (ho i) (hn i)
  exact work _ S hm hH n hh rfl

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
