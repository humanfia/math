import Submission.SphereEuler

namespace Submission.Helpers.DehnSommerville

open LeanEval.Combinatorics.UpperBoundSimplicialSpheresProblem
open CarrierProto

noncomputable section

namespace FinitePolyhedron

variable {V W : Type*} [Fintype V] [LinearOrder V]
  [Fintype W] [LinearOrder W]

/-- Augmented chain-homotopy equivalent finite complexes have augmented
homology groups of the same dimension. -/
lemma augHomology_finrank_eq_of_chainHomotopyEquiv
    {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W}
    (e : AugChainHomotopyEquiv K L) (n : ℕ) :
    Module.finrank ℚ (AugHomology K n) =
      Module.finrank ℚ (AugHomology L n) := by
  have hKL := augHomology_finrank_le_of_domination
    e.hom e.inv e.inv_hom n
  have hLK := augHomology_finrank_le_of_domination
    e.inv e.hom e.hom_inv n
  omega

/-! ### Homology below the top degree of a simplex boundary -/

/-- In degree below `d`, adjoining any fixed vertex to a face of the
boundary of the `d`-simplex still gives a proper face. -/
def simplexBoundaryConeFace (d n : ℕ) (hn : n < d) (v : Fin (d + 1))
    (s : AugFace (simplexBoundaryAbstract d) n) :
    ComplexFace (simplexBoundaryAbstract d) := by
  let F : Finset (Fin (d + 1)) := insert v s.1.1
  refine ⟨F, ?_⟩
  rw [mem_simplexBoundaryAbstract_faces]
  refine ⟨Finset.insert_nonempty v s.1.1, ?_⟩
  intro hF
  have hcard : F.card ≤ n + 1 := by
    calc
      F.card ≤ s.1.1.card + 1 := Finset.card_insert_le v s.1.1
      _ = n + 1 := by rw [s.1.2]
  have huniv : F.card = d + 1 := by
    rw [hF]
    simp
  omega

/-- Basiswise coning inside the simplex boundary in every degree below
the top degree. -/
noncomputable def simplexBoundaryConeBasis (d n : ℕ) (hn : n < d)
    (v : Fin (d + 1)) (s : AugFace (simplexBoundaryAbstract d) n) :
    Chain (simplexBoundaryAbstract d) (n + 1) :=
  coneBasis (simplexBoundaryConeFace d n hn v s).1
    (simplexBoundaryConeFace d n hn v s).2 v
    (Finset.mem_insert_self v s.1.1) s

/-- Linear extension of basiswise coning in the simplex boundary. -/
noncomputable def simplexBoundaryConeChain (d n : ℕ) (hn : n < d)
    (v : Fin (d + 1)) :
    Chain (simplexBoundaryAbstract d) n →ₗ[ℚ]
      Chain (simplexBoundaryAbstract d) (n + 1) :=
  Finsupp.linearCombination ℚ
    (simplexBoundaryConeBasis d n hn v)

lemma chainToPower_simplexBoundaryConeBasis (d n : ℕ) (hn : n < d)
    (v : Fin (d + 1)) (s : AugFace (simplexBoundaryAbstract d) n) :
    chainToPower (simplexBoundaryAbstract d) (n + 1)
        (simplexBoundaryConeBasis d n hn v s) =
      conePower (V := Fin (d + 1)) v n
        (chainToPower (simplexBoundaryAbstract d) n
          (Finsupp.single s 1)) := by
  exact chainToPower_coneBasis
    (simplexBoundaryConeFace d n hn v s).1
    (simplexBoundaryConeFace d n hn v s).2 v
    (Finset.mem_insert_self v s.1.1) s
    (Finset.subset_insert v s.1.1)

lemma chainToPower_simplexBoundaryConeChain (d n : ℕ) (hn : n < d)
    (v : Fin (d + 1)) (x : Chain (simplexBoundaryAbstract d) n) :
    chainToPower (simplexBoundaryAbstract d) (n + 1)
        (simplexBoundaryConeChain d n hn v x) =
      conePower (V := Fin (d + 1)) v n
        (chainToPower (simplexBoundaryAbstract d) n x) := by
  induction x using Finsupp.induction with
  | zero =>
      simp [simplexBoundaryConeChain]
  | single_add s a x hs ha ih =>
      simp only [map_add, ih]
      congr 1
      rw [show Finsupp.single s a = a • Finsupp.single s 1 by simp]
      simp only [map_smul]
      congr 1
      rw [simplexBoundaryConeChain,
        Finsupp.linearCombination_single, one_smul]
      exact chainToPower_simplexBoundaryConeBasis d n hn v s

lemma boundary_simplexBoundaryConeChain_zero (d : ℕ) (hd : 0 < d)
    (v : Fin (d + 1)) (x : Chain (simplexBoundaryAbstract d) 0) :
    boundary (simplexBoundaryAbstract d) 0
        (simplexBoundaryConeChain d 0 hd v x) = x := by
  apply chainToPower_injective (simplexBoundaryAbstract d) 0
  rw [chainToPower_boundary,
    chainToPower_simplexBoundaryConeChain]
  exact boundaryPower_conePower_zero v
    (chainToPower (simplexBoundaryAbstract d) 0 x)

lemma boundary_simplexBoundaryConeChain_succ_of_cycle
    (d n : ℕ) (hn : n + 1 < d) (v : Fin (d + 1))
    (x : Chain (simplexBoundaryAbstract d) (n + 1))
    (hcycle : boundary (simplexBoundaryAbstract d) n x = 0) :
    boundary (simplexBoundaryAbstract d) (n + 1)
        (simplexBoundaryConeChain d (n + 1) hn v x) = x := by
  apply chainToPower_injective (simplexBoundaryAbstract d) (n + 1)
  rw [chainToPower_boundary,
    chainToPower_simplexBoundaryConeChain]
  have hboundary :
      boundaryPower (V := Fin (d + 1)) n
          (chainToPower (simplexBoundaryAbstract d) (n + 1) x) = 0 := by
    rw [← chainToPower_boundary, hcycle, map_zero]
  have hcone := boundaryPower_conePower_succ
    (V := Fin (d + 1)) v n
    (chainToPower (simplexBoundaryAbstract d) (n + 1) x)
  rw [hboundary, map_zero, add_zero] at hcone
  exact hcone

/-- Every augmented homology group of the boundary of a simplex below
its top degree is trivial. -/
lemma augHomology_simplexBoundary_subsingleton
    (d n : ℕ) (hn : n < d) :
    Subsingleton (AugHomology (simplexBoundaryAbstract d) n) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro x _
  change x.1 ∈ augBoundaries (simplexBoundaryAbstract d) n
  refine ⟨simplexBoundaryConeChain d n hn 0 x.1, ?_⟩
  cases n with
  | zero =>
      exact boundary_simplexBoundaryConeChain_zero d hn 0 x.1
  | succ n =>
      exact boundary_simplexBoundaryConeChain_succ_of_cycle
        d n hn 0 x.1 x.2

lemma augHomology_finrank_simplexBoundary_eq_zero
    (d n : ℕ) (hn : n < d) :
    Module.finrank ℚ
      (AugHomology (simplexBoundaryAbstract d) n) = 0 := by
  letI := augHomology_simplexBoundary_subsingleton d n hn
  exact Module.finrank_zero_of_subsingleton

/-! ### Relabeling the abstract boundary by its affine realization -/

def simplexBoundaryGeometricVertex (d : ℕ) (hd : 0 < d)
    (i : Fin (d + 1)) :
    GeometricVertex (simplexBoundaryFiniteComplex d) := by
  refine ⟨sphereAffineBasis d i, ?_⟩
  change ({sphereAffineBasis d i} : Finset _) ∈
    (simplexBoundaryComplex d).faces
  apply mem_simplexBoundaryComplex_faces.mpr
  refine ⟨{i}, Finset.singleton_nonempty i, ?_, by simp⟩
  intro h
  have hcard := congrArg Finset.card h
  simp at hcard
  omega

lemma simplexBoundaryGeometricVertex_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (simplexBoundaryGeometricVertex d hd) := by
  intro i j hij
  apply (sphereAffineBasis d).ind.injective
  exact congrArg Subtype.val hij

lemma simplexBoundaryGeometricVertex_surjective (d : ℕ) (hd : 0 < d) :
    Function.Surjective (simplexBoundaryGeometricVertex d hd) := by
  intro w
  have hw : ({w.1} : Finset _) ∈ (simplexBoundaryComplex d).faces := w.2
  obtain ⟨t, _htne, _htproper, ht⟩ :=
    mem_simplexBoundaryComplex_faces.mp hw
  have hwmem : w.1 ∈ t.image (sphereAffineBasis d) := by
    rw [← ht]
    simp
  obtain ⟨i, _hi, hiw⟩ := Finset.mem_image.mp hwmem
  refine ⟨i, ?_⟩
  apply Subtype.ext
  exact hiw

noncomputable def simplexBoundaryVertexEquiv (d : ℕ) (hd : 0 < d) :
    Fin (d + 1) ≃ GeometricVertex (simplexBoundaryFiniteComplex d) :=
  Equiv.ofBijective (simplexBoundaryGeometricVertex d hd)
    ⟨simplexBoundaryGeometricVertex_injective d hd,
      simplexBoundaryGeometricVertex_surjective d hd⟩

lemma image_simplexBoundaryVertexEquiv_mem_faces_iff
    (d : ℕ) (hd : 0 < d) (s : Finset (Fin (d + 1))) :
    s.map (simplexBoundaryVertexEquiv d hd).toEmbedding ∈
        (abstractComplex (simplexBoundaryFiniteComplex d)).faces ↔
      s ∈ (simplexBoundaryAbstract d).faces := by
  rw [mem_abstractComplex_faces]
  have hmap :
      (s.map (simplexBoundaryVertexEquiv d hd).toEmbedding).map
          (geometricVertexEmbedding (simplexBoundaryFiniteComplex d)) =
        s.image (sphereAffineBasis d) := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hwx⟩ := Finset.mem_map.mp hx
      obtain ⟨i, hi, hiw⟩ := Finset.mem_map.mp hw
      apply Finset.mem_image.mpr
      refine ⟨i, hi, ?_⟩
      rw [← hwx, ← hiw]
      rfl
    · intro hx
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
      apply Finset.mem_map.mpr
      refine ⟨simplexBoundaryVertexEquiv d hd i,
        Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [← hix]
      rfl
  rw [hmap]
  change s.image (sphereAffineBasis d) ∈
      (simplexBoundaryComplex d).faces ↔
    s ∈ (simplexBoundaryAbstract d).faces
  rw [mem_simplexBoundaryComplex_faces,
    mem_simplexBoundaryAbstract_faces]
  constructor
  · rintro ⟨t, htne, htproper, hst⟩
    have hts : t = s := by
      apply Finset.image_injective (sphereAffineBasis d).ind.injective
      exact hst.symm
    simpa [hts] using And.intro htne htproper
  · rintro ⟨hsne, hsproper⟩
    exact ⟨s, hsne, hsproper, rfl⟩

noncomputable def simplexBoundaryRelabelEquiv (d : ℕ) (hd : 0 < d) :
    AugChainHomotopyEquiv (simplexBoundaryAbstract d)
      (abstractComplex (simplexBoundaryFiniteComplex d)) :=
  relabelChainHomotopyEquiv
    (simplexBoundaryAbstract d) (simplexBoundaryFiniteComplex d)
    (simplexBoundaryVertexEquiv d hd)
    (image_simplexBoundaryVertexEquiv_mem_faces_iff d hd)

lemma augHomology_finrank_geometricSimplexBoundary_eq_zero
    (d n : ℕ) (hn : n < d) :
    Module.finrank ℚ
      (AugHomology
        (abstractComplex (simplexBoundaryFiniteComplex d)) n) = 0 := by
  have hd : 0 < d := Nat.zero_lt_of_lt hn
  rw [← augHomology_finrank_eq_of_chainHomotopyEquiv
    (simplexBoundaryRelabelEquiv d hd) n]
  exact augHomology_finrank_simplexBoundary_eq_zero d n hn

/-- The augmented homology of the abstract vertex complex of a finite
geometric simplicial sphere vanishes below its top degree. -/
lemma augHomology_finrank_vertexComplex_eq_zero
    {d n : ℕ} (X : FiniteSimplicialSphere d) (hn : n < d) :
    Module.finrank ℚ (AugHomology (vertexComplex X) n) = 0 := by
  have hcanonical :
      Module.finrank ℚ
          (AugHomology
            (abstractComplex (canonicalFiniteComplex X)) n) =
        Module.finrank ℚ
          (AugHomology
            (abstractComplex (simplexBoundaryFiniteComplex d)) n) :=
    augHomology_finrank_eq_of_homotopyEquiv
      (canonicalFiniteComplex X) (simplexBoundaryFiniteComplex d)
      (canonicalSimplexBoundaryHomeomorph X).toHomotopyEquiv n
  have hrelabel :
      Module.finrank ℚ (AugHomology (vertexComplex X) n) =
        Module.finrank ℚ
          (AugHomology
            (abstractComplex (canonicalFiniteComplex X)) n) :=
    augHomology_finrank_eq_of_chainHomotopyEquiv
      (canonicalRelabelEquiv X) n
  rw [hrelabel, hcanonical]
  exact augHomology_finrank_geometricSimplexBoundary_eq_zero d n hn

end FinitePolyhedron

end

end Submission.Helpers.DehnSommerville
