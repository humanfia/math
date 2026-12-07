import Submission.FlagExistence

noncomputable section

namespace Submission.VertexFlags

open LeanEval.Geometry.SchlafliClassification
open Submission.FaceFiniteness
open Submission.FaceLattice
open Submission.FlagExistence
open Submission.FlagInvariants
open Submission.PolytopeFaces
open Submission.SymmetryInvariants

/-- A listed vertex, regarded as its singleton exposed face. -/
def vertexFace {d : ℕ} (P : ConvexPolytope d)
    (v : E d) (hv : v ∈ P.vertices) :
    Face P :=
  ⟨{v}, vertex_isFace P hv⟩

@[simp]
theorem vertexFace_rank {d : ℕ} (P : ConvexPolytope d)
    (v : E d) (hv : v ∈ P.vertices) :
    faceRank (vertexFace P v hv) = 0 := by
  apply
    (faceDim_eq_zero_iff_subsingleton
      (vertexFace P v hv).1).2
  exact Set.subsingleton_singleton

/-- Fix a maximal face-poset chain which contains a prescribed vertex
face. -/
noncomputable def vertexMaximalFaceChain
    {d : ℕ} (P : ConvexPolytope d)
    (v : E d) (hv : v ∈ P.vertices) :
    _root_.Flag (Face P) :=
  Classical.choose (_root_.Flag.exists_mem (vertexFace P v hv))

theorem vertexFace_mem_vertexMaximalFaceChain
    {d : ℕ} (P : ConvexPolytope d)
    (v : E d) (hv : v ∈ P.vertices) :
    vertexFace P v hv ∈ vertexMaximalFaceChain P v hv :=
  Classical.choose_spec
    (_root_.Flag.exists_mem (vertexFace P v hv))

/-- In any maximal face chain, a rank-`k` member below the top has a
rank-`k+1` successor. -/
theorem exists_successor_rank_in_faceChain
    {d k : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (s : _root_.Flag (Face P))
    (X : Face P) (hXmem : X ∈ s)
    (hXrank : faceRank X = k) (hk : k < d) :
    ∃ Y : Face P, Y ∈ s ∧ faceRank Y = k + 1 := by
  classical
  have hXtop : X < (⊤ : Face P) := by
    refine lt_of_le_of_ne (le_top : X ≤ (⊤ : Face P)) ?_
    intro h
    have hrank := congrArg faceRank h
    rw [hXrank, faceRank_top P hfull] at hrank
    omega
  let above : Set (Face P) :=
    {Y | Y ∈ s ∧ X < Y}
  have haboveFinite : above.Finite :=
    Set.toFinite _
  have haboveNonempty : above.Nonempty :=
    ⟨⊤, _root_.Flag.top_mem s, hXtop⟩
  obtain ⟨Y, hYmin⟩ :=
    haboveFinite.exists_minimal haboveNonempty
  have hYmem : Y ∈ s :=
    hYmin.1.1
  have hXY : X < Y :=
    hYmin.1.2
  have hYrank : faceRank Y = k + 1 := by
    by_contra hne
    have hgap : faceRank X + 1 < faceRank Y := by
      rw [hXrank]
      have hrank := faceRank_lt_of_lt P hXY
      omega
    obtain ⟨B, hBface, hXB, hBY⟩ :=
      exists_intermediate_face P X.2 Y.2 hXY hgap
    let BF : Face P := ⟨B, hBface⟩
    have hXBF : X < BF := hXB
    have hBFY : BF < Y := hBY
    have hBFmem : BF ∈ s := by
      apply (_root_.Flag.mem_iff_forall_le_or_ge).2
      intro Z hZ
      rcases s.le_or_le hXmem hZ with hXZ | hZX
      · by_cases hXZeq : X = Z
        · subst Z
          exact Or.inr hXBF.le
        · have hXZlt : X < Z :=
            lt_of_le_of_ne hXZ hXZeq
          have hZabove : Z ∈ above :=
            ⟨hZ, hXZlt⟩
          rcases s.le_or_le hYmem hZ with hYZ | hZY
          · exact Or.inl (hBFY.le.trans hYZ)
          · have hYZ' : Y ≤ Z :=
              hYmin.2 hZabove hZY
            exact Or.inl (hBFY.le.trans hYZ')
      · exact Or.inr (hZX.trans hXBF.le)
    have hBFabove : BF ∈ above :=
      ⟨hBFmem, hXBF⟩
    exact (hYmin.not_lt hBFabove) hBFY
  exact ⟨Y, hYmem, hYrank⟩

/-- Every rank occurs in the maximal chain selected through a prescribed
vertex. -/
theorem exists_rank_in_vertexMaximalFaceChain
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices)
    (k : ℕ) (hk : k ≤ d) :
    ∃ F : Face P,
      F ∈ vertexMaximalFaceChain P v hv ∧
        faceRank F = k := by
  induction k with
  | zero =>
      exact
        ⟨vertexFace P v hv,
          vertexFace_mem_vertexMaximalFaceChain P v hv,
          vertexFace_rank P v hv⟩
  | succ k ih =>
      obtain ⟨X, hXmem, hXrank⟩ :=
        ih (by omega)
      exact
        exists_successor_rank_in_faceChain
          P hfull (vertexMaximalFaceChain P v hv)
          X hXmem hXrank (by omega)

/-- The rank-`k` face in the selected maximal chain through a vertex. -/
noncomputable def vertexChainFace
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices)
    (k : Fin (d + 1)) :
    Face P :=
  Classical.choose
    (exists_rank_in_vertexMaximalFaceChain
      P hfull v hv k.val (by omega))

theorem vertexChainFace_mem
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices)
    (k : Fin (d + 1)) :
    vertexChainFace P hfull v hv k ∈
      vertexMaximalFaceChain P v hv :=
  (Classical.choose_spec
    (exists_rank_in_vertexMaximalFaceChain
      P hfull v hv k.val (by omega))).1

@[simp]
theorem vertexChainFace_rank
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices)
    (k : Fin (d + 1)) :
    faceRank (vertexChainFace P hfull v hv k) = k.val :=
  (Classical.choose_spec
    (exists_rank_in_vertexMaximalFaceChain
      P hfull v hv k.val (by omega))).2

theorem vertexChainFace_strictMono
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices)
    {i j : Fin (d + 1)} (hij : i < j) :
    vertexChainFace P hfull v hv i <
      vertexChainFace P hfull v hv j := by
  let s := vertexMaximalFaceChain P v hv
  have hi := vertexChainFace_mem P hfull v hv i
  have hj := vertexChainFace_mem P hfull v hv j
  have hle :
      vertexChainFace P hfull v hv i ≤
        vertexChainFace P hfull v hv j := by
    rcases s.le_or_le hi hj with hij' | hji'
    · exact hij'
    · exfalso
      have hrank :=
        Submission.FaceFiniteness.faceDim_mono hji'
      change
        faceRank (vertexChainFace P hfull v hv j) ≤
          faceRank (vertexChainFace P hfull v hv i) at hrank
      rw [vertexChainFace_rank,
        vertexChainFace_rank] at hrank
      omega
  refine lt_of_le_of_ne hle ?_
  intro h
  have hrank := congrArg faceRank h
  simp only [vertexChainFace_rank] at hrank
  omega

/-- A complete flag whose rank-zero face is the prescribed vertex. -/
noncomputable def flagThroughVertex
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices) :
    P.Flag where
  face k := (vertexChainFace P hfull v hv k.castSucc).1
  isFace k := (vertexChainFace P hfull v hv k.castSucc).2
  dim_eq k := vertexChainFace_rank P hfull v hv k.castSucc
  strict_mono _i _j hij :=
    vertexChainFace_strictMono P hfull v hv hij

theorem flagThroughVertex_zero_face
    {d : ℕ} (P : ConvexPolytope d)
    (hfull : P.IsFullDim)
    (v : E d) (hv : v ∈ P.vertices)
    (i : Fin d) (hi : i.val = 0) :
    (flagThroughVertex P hfull v hv).face i = {v} := by
  let X :=
    vertexChainFace P hfull v hv i.castSucc
  let V := vertexFace P v hv
  have hXmem : X ∈ vertexMaximalFaceChain P v hv :=
    vertexChainFace_mem P hfull v hv i.castSucc
  have hVmem : V ∈ vertexMaximalFaceChain P v hv :=
    vertexFace_mem_vertexMaximalFaceChain P v hv
  have hrank : faceRank X = faceRank V := by
    simp only [X, V, vertexChainFace_rank,
      vertexFace_rank, Fin.val_castSucc, hi]
  have hXV :
      X.1 ⊆ V.1 ∨ V.1 ⊆ X.1 := by
    exact
      (vertexMaximalFaceChain P v hv).le_or_le
        hXmem hVmem
  have hEq : X.1 = V.1 := by
    rcases hXV with hXV | hVX
    · exact face_eq_of_subset_of_faceDim_eq
        P X.2 V.2 hXV hrank
    · exact
        (face_eq_of_subset_of_faceDim_eq
          P V.2 X.2 hVX hrank.symm).symm
  change X.1 = {v}
  simpa only [V, vertexFace] using hEq

/-- Every listed vertex is the image of the rank-zero centroid of any
fixed base flag under a symmetry. -/
theorem exists_symmetry_apply_flagCentroid_zero_eq_vertex
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 0 < d) (F : P.Flag)
    (v : E d) (hv : v ∈ P.vertices) :
    ∃ g : Symmetry P,
      g.1 (flagCentroid P F ⟨0, hd⟩) = v := by
  let G := flagThroughVertex P hP.1 v hv
  obtain ⟨g, hg⟩ :=
    symmetryToFlag_surjective P hP F G
  have hfaces :
      (g.1 : E d → E d) '' F.face ⟨0, hd⟩ =
        G.face ⟨0, hd⟩ := by
    calc
      (g.1 : E d → E d) '' F.face ⟨0, hd⟩ =
          (symmetryToFlag P F g).face ⟨0, hd⟩ := rfl
      _ = G.face ⟨0, hd⟩ := by rw [hg]
  have hmap :
      g.1 (flagCentroid P F ⟨0, hd⟩) =
        flagCentroid P G ⟨0, hd⟩ := by
    simpa only [flagCentroid] using
      symmetry_faceCentroid P g.1 g.2
        (F.isFace ⟨0, hd⟩) hfaces
  have hface :
      G.face (⟨0, hd⟩ : Fin d) = {v} :=
    flagThroughVertex_zero_face
      P hP.1 v hv ⟨0, hd⟩ rfl
  have hcentroid :
      flagCentroid P G ⟨0, hd⟩ = v := by
    rw [← Set.mem_singleton_iff]
    rw [← hface]
    exact flagCentroid_mem P G ⟨0, hd⟩
  exact ⟨g, hmap.trans hcentroid⟩

/-- The rank-zero centroid of a flag is itself a listed vertex. -/
theorem flagCentroid_zero_mem_vertices
    {d : ℕ} (P : ConvexPolytope d)
    (F : P.Flag) (i : Fin d) (hi : i.val = 0) :
    flagCentroid P F i ∈ P.vertices := by
  rcases flag_zero_face_eq_singleton_vertex P F i hi with
    ⟨v, hv, hface⟩
  have hmem := flagCentroid_mem P F i
  rw [hface, Set.mem_singleton_iff] at hmem
  rwa [hmem]

end Submission.VertexFlags
