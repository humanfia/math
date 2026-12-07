-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceEdges.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.TrianglePages
import LeanPool.ClassificationOfSurfaces.Moise.GeometricTriangulation

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

variable {V : Type} [Fintype V] [DecidableEq V] {C : Finset (Finset V)}

/-- If an open neighborhood of an edge midpoint lay in a single triangle,
its two independent barycentric coordinates would embed a plane patch in a
closed half-plane with the midpoint on the bounding line. -/
theorem other_page [PlaneFacts] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (body C)] {a b c : V} (ab : a ≠ b)
    (ca : c ≠ a) (cb : c ≠ b) (tri : {a,b,c} ∈ C) :
    ∃ s ∈ C, a ∈ s ∧ b ∈ s ∧ ¬ s ⊆ {a,b,c} := by
  classical
  let := pair_plane_chart
  let U := {z : body C | 0 < z.val a ∧ 0 < z.val b}
  have op : IsOpen U := by
    change IsOpen ({z : body C | 0 < z.val a} ∩ {z : body C | 0 < z.val b})
    exact (isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply b).comp continuous_subtype_val))
  by_contra! unique
  have inFace (z : U) : z.val.val ∈ face {a,b,c} := by
    obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp z.val.property
    exact face_mono (unique s hs (by_contra fun hn => z.property.1.ne' (ws.2 a hn))
      (by_contra fun hn => z.property.2.ne' (ws.2 b hn))) ws
  let f (z : U) := (z.val.val b,z.val.val c)
  have coords := continuous_subtype_val.comp (continuous_subtype_val (p := (· ∈ U)))
  have cont : Continuous f := ((continuous_apply b).comp coords).prodMk ((continuous_apply c).comp coords)
  have inj : Injective f := by
    intro z w h
    have hb : z.val.val b = w.val.val b := congrArg Prod.fst h
    have hc : z.val.val c = w.val.val c := congrArg Prod.snd h
    apply Subtype.ext
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ ({a,b,c} : Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with ha | hj | hk
      · rw [ha]
        have sz := mass_of_face (inFace z)
        have sw := mass_of_face (inFace w)
        simp only [mass,Finset.sum_insert (show a ∉ ({b,c} : Finset V) by simp [ab,Ne.symm ca]),
          Finset.sum_insert (show b ∉ ({c} : Finset V) by simp [Ne.symm cb]),Finset.sum_singleton] at sz sw
        linarith
      · exact hj.symm ▸ hb
      · exact hk.symm ▸ hc
    · rw [(inFace z).2 i hi,(inFace w).2 i hi]
  have openRange := open_range_surface op f cont inj
  have sub : range f ⊆ (univ : Set ℝ) ×ˢ Ici 0 := by
    rintro _ ⟨z,rfl⟩
    exact ⟨trivial,(inFace z).1.1 c⟩
  let m : body C := ⟨edgeMid a b,mem_iUnion₂.mpr ⟨_,tri,edgeMid_mem (by simp) (by simp)⟩⟩
  have mu : m ∈ U := by
    change 0 < edgeMid a b a ∧ 0 < edgeMid a b b
    norm_num [edgeMid,point,ab,Ne.symm ab]
  have mem := openRange.subset_interior_iff.mpr sub (mem_range_self (⟨m,mu⟩ : U))
  rw [interior_prod_eq,interior_Ici] at mem
  have bad : 0 < edgeMid a b c := mem.2
  simp [edgeMid,point,ca,cb] at bad

omit [Fintype V] in
theorem third_vertex {s : Finset V} (card : s.card = 3) {a b : V} (ab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) : ∃ c, c ≠ a ∧ c ≠ b ∧ s = {a,b,c} := by
  classical
  obtain ⟨c,hc,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < s.card by simp [ab,card])
  have ca : c ≠ a := fun e => h (e ▸ Finset.mem_insert_self a {b})
  have cb : c ≠ b := fun e => h (by simp [e])
  refine ⟨c,ca,cb,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  · simp [card,ab,Ne.symm ca,Ne.symm cb]

/-- Each edge of a triangular realization of a surface without boundary lies
in exactly two triangles. The statement applies to any supplied triangulation. -/
theorem edge_two_triangles [PlaneFacts] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (body C)]
    (cards : ∀ t ∈ C, t.card = 3) {a b : V} (ab : a ≠ b) {s : Finset V} (hs : s ∈ C)
    (ha : a ∈ s) (hb : b ∈ s) :
    (C.filter (fun t => a ∈ t ∧ b ∈ t)).card = 2 := by
  classical
  obtain ⟨c,ca,cb,rfl⟩ := third_vertex (cards s hs) ab ha hb
  obtain ⟨s,hs',ha',hb',outside⟩ := other_page ab ca cb hs
  obtain ⟨d,da,db,rfl⟩ := third_vertex (cards s hs') ab ha' hb'
  have cd : c ≠ d := fun he => outside (he ▸ Finset.Subset.refl _)
  have neq : ({a,b,c} : Finset V) ≠ {a,b,d} := fun he => outside he.symm.subset
  have law : C.filter (fun t => a ∈ t ∧ b ∈ t) = {{a,b,c},{a,b,d}} := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,at',bt⟩ := Finset.mem_filter.mp h
      obtain ⟨k,ka,kb,rfl⟩ := third_vertex (cards t ht) ab at' bt
      have inc := two_pages_exhaust ab ca cb da db cd hs hs' ht at' bt (show k ∈ ({a,b,k} : Finset V) by simp)
      simp only [Finset.mem_insert,Finset.mem_singleton] at inc
      rcases inc with h | h | rfl | rfl
      · exact (ka h).elim
      · exact (kb h).elim
      · simp
      · simp
    · intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hs,by simp⟩
      · exact Finset.mem_filter.mpr ⟨hs',by simp⟩
  simp [law,neq]

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
