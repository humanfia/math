import Submission.ReisnerTopology

namespace Submission.Helpers.DehnSommerville

open CarrierProto

noncomputable section

namespace FinitePolyhedron

variable {V : Type*} [Fintype V] [LinearOrder V]

local instance reisnerDeletionDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

omit [Fintype V] in
/-- Joining with a singleton, with the ambient degree written in the
successor convention used by the boundary complex. -/
noncomputable def joinVertexChain
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ) :
    Chain (faceLinkAbstract K ({v} : Finset V)) r →ₗ[ℚ]
      Chain K (r + 1) :=
  (Nat.add_comm 1 r) ▸
    joinLinkChain (q := 1) (r := r) hv (by simp)

omit [Fintype V] in
/-- The deletion-supported part of the boundary after joining with one
vertex, again normalized to successor degree. -/
noncomputable def joinVertexFrontier
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ)
    (x : Chain (faceLinkAbstract K ({v} : Finset V)) (r + 1)) :
    Chain K (r + 1) :=
  (Nat.add_comm 1 r) ▸
    joinBoundaryFrontier (q := 1) hv (by simp) r x

omit [Fintype V] [LinearOrder V] in
lemma chain_transport_symm_transport
    {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (h : n = m) (x : Chain K m) :
    h ▸ (h.symm ▸ x) = x := by
  subst m
  rfl

omit [Fintype V] [LinearOrder V] in
lemma chain_transport_add
    {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (h : n = m) (x y : Chain K n) :
    h ▸ (x + y) = (h ▸ x) + (h ▸ y) := by
  subst m
  rfl

omit [Fintype V] [LinearOrder V] in
lemma chain_transport_smul
    {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (h : n = m) (a : ℚ) (x : Chain K n) :
    h ▸ (a • x) = a • (h ▸ x) := by
  subst m
  rfl

omit [Fintype V] [LinearOrder V] in
lemma chain_transport_linearMap_apply
    {K : PreAbstractSimplicialComplex V} {A : Type*}
    [AddCommMonoid A] [Module ℚ A] {n m : ℕ}
    (h : n = m) (f : A →ₗ[ℚ] Chain K n) (x : A) :
    (h ▸ f) x = h ▸ f x := by
  subst m
  rfl

omit [Fintype V] in
lemma boundary_transport
    {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (h : n = m) (x : Chain K (n + 1)) :
    boundary K m ((congrArg (· + 1) h) ▸ x) =
      h ▸ boundary K n x := by
  subst m
  rfl

omit [Fintype V] in
lemma joinVertexChain_eq_transport
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ)
    (x : Chain (faceLinkAbstract K ({v} : Finset V)) r) :
    joinVertexChain hv r x =
      (Nat.add_comm 1 r) ▸
        joinLinkChain (q := 1) hv (by simp) x := by
  exact chain_transport_linearMap_apply
    (Nat.add_comm 1 r)
      (joinLinkChain (q := 1) hv (by simp)) x

omit [Fintype V] [LinearOrder V] in
lemma goodSupported_avoids_of_transport
    {K : PreAbstractSimplicialComplex V} {σ : Finset V}
    {n m : ℕ} (h : n = m) (x : Chain K n)
    (hx : GoodSupported (AvoidsFace σ) (h ▸ x)) :
    GoodSupported (AvoidsFace σ) x := by
  subst m
  exact hx

omit [Fintype V] in
lemma exists_joinVertexChain_add_avoiding
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ)
    (b : Chain K (r + 1)) :
    ∃ c : Chain (faceLinkAbstract K ({v} : Finset V)) r,
      ∃ a : Chain K (r + 1),
        b = joinVertexChain hv r c + a ∧
          GoodSupported (AvoidsFace ({v} : Finset V)) a := by
  let b' : Chain K (1 + r) := by
    exact (Nat.add_comm 1 r).symm ▸ b
  obtain ⟨c, a, hdecomp, ha⟩ :=
    exists_joinLinkChain_add_avoiding
      (q := 1) (r := r) hv (by simp) b'
  let a' : Chain K (r + 1) := by
    exact (Nat.add_comm 1 r) ▸ a
  refine ⟨c, a', ?_, ?_⟩
  · let hdeg : 1 + r = r + 1 := Nat.add_comm 1 r
    have hcast :=
      congrArg (fun z : Chain K (1 + r) => hdeg ▸ z) hdecomp
    calc
      b = hdeg ▸ b' :=
        (chain_transport_symm_transport hdeg b).symm
      _ = hdeg ▸
          (joinLinkChain (q := 1) hv (by simp) c + a) := hcast
      _ = (hdeg ▸ joinLinkChain (q := 1) hv (by simp) c) +
          (hdeg ▸ a) :=
        chain_transport_add hdeg _ _
      _ = joinVertexChain hv r c + a' := by
        rw [joinVertexChain_eq_transport]
  · exact goodSupported_avoids_transport
      (Nat.add_comm 1 r) a ha

omit [Fintype V] in
lemma boundary_joinVertexChain
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ)
    (x : Chain (faceLinkAbstract K ({v} : Finset V)) (r + 1)) :
    boundary K (r + 1) (joinVertexChain hv (r + 1) x) =
      joinVertexFrontier hv r x +
        (-1 : ℚ) • joinVertexChain hv r
          (boundary (faceLinkAbstract K ({v} : Finset V)) r x) := by
  have h :
      boundary K (1 + r)
          (joinLinkChain (q := 1) hv (by simp) x) =
        joinBoundaryFrontier (q := 1) hv (by simp) r x +
          (-1 : ℚ) • joinLinkChain (q := 1) hv (by simp)
            (boundary (faceLinkAbstract K ({v} : Finset V)) r x) := by
    rw [joinBoundaryFrontier]
    simp only [pow_one]
    module
  let hdeg : 1 + r = r + 1 := Nat.add_comm 1 r
  have hsource :
      joinVertexChain hv (r + 1) x =
        (congrArg (· + 1) hdeg) ▸
          joinLinkChain (q := 1) hv (by simp) x := by
    rw [joinVertexChain_eq_transport]
  rw [hsource, boundary_transport hdeg, h,
    chain_transport_add, chain_transport_smul]
  congr 1
  rw [joinVertexChain_eq_transport]

omit [Fintype V] in
lemma joinVertexFrontier_goodSupported
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ)
    (x : Chain (faceLinkAbstract K ({v} : Finset V)) (r + 1)) :
    GoodSupported (AvoidsFace ({v} : Finset V))
      (joinVertexFrontier hv r x) := by
  exact goodSupported_avoids_transport
    (Nat.add_comm 1 r)
    (joinBoundaryFrontier (q := 1) hv (by simp) r x)
    (joinBoundaryFrontier_goodSupported
      (p := 0) hv (by simp) x)

omit [Fintype V] in
lemma joinVertexChain_eq_zero_of_goodSupported_avoids
    {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : ({v} : Finset V) ∈ K.faces) (r : ℕ)
    (x : Chain (faceLinkAbstract K ({v} : Finset V)) r)
    (havoid : GoodSupported (AvoidsFace ({v} : Finset V))
      (joinVertexChain hv r x)) :
    x = 0 := by
  apply joinLinkChain_eq_zero_of_goodSupported_avoids
    (q := 1) hv (by simp) x
  apply goodSupported_avoids_of_transport
    (Nat.add_comm 1 r)
    (joinLinkChain (q := 1) hv (by simp) x)
  rw [← joinVertexChain_eq_transport]
  exact havoid

omit [Fintype V] in
/-- The chain-level deletion step used in the inductive form of Reisner's
criterion.  If augmented homology vanishes for a complex and for the link of
an active vertex, then it also vanishes after deleting that vertex. -/
lemma augHomology_faceDeletion_singleton_subsingleton
    (K : PreAbstractSimplicialComplex V) (v : V)
    (hv : ({v} : Finset V) ∈ K.faces) (n : ℕ)
    (hK : Subsingleton (AugHomology K n))
    (hlink :
      Subsingleton
        (AugHomology (faceLinkAbstract K ({v} : Finset V)) n)) :
    Subsingleton
      (AugHomology
        (faceDeletionAbstract K ({v} : Finset V)) n) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro z _
  let D := faceDeletionAbstract K ({v} : Finset V)
  let x : Chain K n :=
    deletionChainInclusion ({v} : Finset V) n z.1
  have hxcycle : x ∈ augCycles K n := by
    cases n with
    | zero =>
        exact Submodule.mem_top
    | succ r =>
        change boundary K r x = 0
        dsimp only [x]
        rw [← deletionChainInclusion_boundary]
        have hz := congrArg
          (deletionChainInclusion ({v} : Finset V) r) z.2
        rw [map_zero] at hz
        exact hz
  obtain ⟨y, hy⟩ :
      ∃ y : Chain K (n + 1), boundary K n y = x :=
    exists_boundary_of_augHomology_eq_zero n x hxcycle
      (fun u => hK.elim u 0)
  obtain ⟨c, a, hydecomp, haavoid⟩ :
      ∃ c : Chain (faceLinkAbstract K ({v} : Finset V)) n,
        ∃ a : Chain K (n + 1),
          y = joinVertexChain hv n c + a ∧
            GoodSupported (AvoidsFace ({v} : Finset V)) a := by
    exact exists_joinVertexChain_add_avoiding hv n y
  have hxavoid :
      GoodSupported (AvoidsFace ({v} : Finset V)) x := by
    exact deletionChainInclusion_goodSupported
      ({v} : Finset V) (by simp) n z.1
  have hccycle :
      c ∈ augCycles (faceLinkAbstract K ({v} : Finset V)) n := by
    cases n with
    | zero =>
        exact Submodule.mem_top
    | succ r =>
        change
          boundary (faceLinkAbstract K ({v} : Finset V)) r c = 0
        let u :=
          boundary (faceLinkAbstract K ({v} : Finset V)) r c
        have hboundaryJoin :
            boundary K (r + 1) (joinVertexChain hv (r + 1) c) =
              joinVertexFrontier hv r c +
                (-1 : ℚ) • joinVertexChain hv r u := by
          simpa only [u] using boundary_joinVertexChain hv r c
        have hjoinAvoid :
            GoodSupported (AvoidsFace ({v} : Finset V))
              (joinVertexChain hv r u) := by
          have hright :
              joinVertexChain hv r u =
                -(x - joinVertexFrontier hv r c -
                    boundary K (r + 1) a) := by
            rw [hydecomp, map_add, hboundaryJoin] at hy
            rw [neg_one_smul] at hy
            have hneg :
                -(joinVertexChain hv r u) =
                  x - joinVertexFrontier hv r c -
                    boundary K (r + 1) a := by
              rw [← hy]
              abel
            calc
              joinVertexChain hv r u =
                  -(-(joinVertexChain hv r u)) := by simp
              _ = -(x - joinVertexFrontier hv r c -
                    boundary K (r + 1) a) :=
                congrArg Neg.neg hneg
          rw [hright, ← neg_one_smul ℚ]
          apply goodSupported_smul
          apply goodSupported_sub
          · apply goodSupported_sub
            · exact hxavoid
            · exact joinVertexFrontier_goodSupported hv r c
          · exact goodSupported_boundary_avoids haavoid
        exact joinVertexChain_eq_zero_of_goodSupported_avoids
          hv r u hjoinAvoid
  obtain ⟨w, hw⟩ :
      ∃ w : Chain (faceLinkAbstract K ({v} : Finset V)) (n + 1),
        boundary (faceLinkAbstract K ({v} : Finset V)) n w = c :=
    exists_boundary_of_augHomology_eq_zero n c hccycle
      (fun u => hlink.elim u 0)
  let b : Chain K (n + 1) :=
    joinVertexFrontier hv n w + a
  have hbavoid :
      GoodSupported (AvoidsFace ({v} : Finset V)) b := by
    apply goodSupported_add
    · exact joinVertexFrontier_goodSupported hv n w
    · exact haavoid
  have hboundaryJoinW :
      boundary K (n + 1) (joinVertexChain hv (n + 1) w) =
        joinVertexFrontier hv n w +
          (-1 : ℚ) • joinVertexChain hv n c := by
    simpa only [hw] using boundary_joinVertexChain hv n w
  have hbspec : boundary K n b = x := by
    have hsquare :
        boundary K n
            (boundary K (n + 1) (joinVertexChain hv (n + 1) w)) =
          0 :=
      boundary_sq K n (joinVertexChain hv (n + 1) w)
    have hfrontier :
        boundary K n (joinVertexFrontier hv n w) =
          boundary K n (joinVertexChain hv n c) := by
      rw [hboundaryJoinW] at hsquare
      simp only [map_add, neg_one_smul, map_neg] at hsquare
      apply sub_eq_zero.mp
      simpa only [sub_eq_add_neg] using hsquare
    dsimp only [b]
    rw [map_add, hfrontier]
    rw [hydecomp, map_add] at hy
    exact hy
  obtain ⟨bD, hbD⟩ :=
    exists_deletionChain_preimage hbavoid
  change z.1 ∈ augBoundaries D n
  refine ⟨bD, ?_⟩
  apply deletionChainInclusion_injective (K := K)
    ({v} : Finset V) n
  rw [deletionChainInclusion_boundary, hbD, hbspec]

/-! ### Iterated vertex deletions -/

/-- The induced subcomplex on the vertices outside `T`, kept on the original
ambient vertex type so that all oriented chain bases use the same order. -/
def deleteVerticesAbstract (K : PreAbstractSimplicialComplex V)
    (T : Finset V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ K.faces ∧ Disjoint s T}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(K.isRelLowerSet_faces hs.1).1, ?_⟩
    intro t hts ht
    exact
      ⟨(K.isRelLowerSet_faces hs.1).2 hts ht,
        hs.2.mono_left hts⟩

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma mem_deleteVerticesAbstract_faces
    (K : PreAbstractSimplicialComplex V) (T s : Finset V) :
    s ∈ (deleteVerticesAbstract K T).faces ↔
      s ∈ K.faces ∧ Disjoint s T :=
  Iff.rfl

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma deleteVerticesAbstract_empty
    (K : PreAbstractSimplicialComplex V) :
    deleteVerticesAbstract K ∅ = K := by
  ext s
  simp

omit [Fintype V] [LinearOrder V] in
lemma deleteVerticesAbstract_insert
    (K : PreAbstractSimplicialComplex V) (T : Finset V) (v : V) :
    deleteVerticesAbstract K (insert v T) =
      faceDeletionAbstract (deleteVerticesAbstract K T) {v} := by
  ext s
  simp only [mem_deleteVerticesAbstract_faces,
    mem_faceDeletionAbstract_faces]
  constructor
  · rintro ⟨hsK, hs⟩
    refine ⟨⟨hsK, hs.mono_right (Finset.subset_insert v T)⟩, ?_⟩
    intro hvs
    exact Finset.disjoint_left.mp hs
      (hvs (Finset.mem_singleton_self v)) (Finset.mem_insert_self v T)
  · rintro ⟨⟨hsK, hsT⟩, hvs⟩
    refine ⟨hsK, Finset.disjoint_left.mpr ?_⟩
    intro w hws hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwT
    · exact hvs (Finset.singleton_subset_iff.mpr hws)
    · exact Finset.disjoint_left.mp hsT hws hwT

omit [Fintype V] [LinearOrder V] in
lemma faceLink_deleteVerticesAbstract
    (K : PreAbstractSimplicialComplex V) (T σ : Finset V)
    (hσT : Disjoint σ T) :
    faceLinkAbstract (deleteVerticesAbstract K T) σ =
      deleteVerticesAbstract (faceLinkAbstract K σ) T := by
  ext s
  simp only [mem_faceLinkAbstract_faces,
    mem_deleteVerticesAbstract_faces]
  constructor
  · rintro ⟨hsne, hσs, hface, hunionT⟩
    exact
      ⟨⟨hsne, hσs, hface⟩,
        hunionT.mono_left Finset.subset_union_right⟩
  · rintro ⟨⟨hsne, hσs, hface⟩, hsT⟩
    refine ⟨hsne, hσs, hface, ?_⟩
    exact Finset.disjoint_union_left.mpr ⟨hσT, hsT⟩

omit [Fintype V] [LinearOrder V] in
lemma faceLink_faceLink_singleton
    (K : PreAbstractSimplicialComplex V) (σ : Finset V) (v : V)
    (hvσ : v ∉ σ) :
    faceLinkAbstract (faceLinkAbstract K σ) {v} =
      faceLinkAbstract K (insert v σ) := by
  ext s
  simp only [mem_faceLinkAbstract_faces]
  constructor
  · rintro ⟨hsne, hvs, _hvsne, hσvs, hface⟩
    refine ⟨hsne, ?_, ?_⟩
    · rw [Finset.disjoint_insert_left]
      exact
        ⟨Finset.disjoint_singleton_left.mp hvs,
          hσvs.mono_right Finset.subset_union_right⟩
    · have hunion :
          insert v σ ∪ s = σ ∪ (({v} : Finset V) ∪ s) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [hunion]
      exact hface
  · rintro ⟨hsne, hins, hface⟩
    have hvs : Disjoint ({v} : Finset V) s := by
      exact Finset.disjoint_singleton_left.mpr
        (Finset.disjoint_insert_left.mp hins).1
    have hσs : Disjoint σ s :=
      (Finset.disjoint_insert_left.mp hins).2
    refine ⟨hsne, hvs, by simp, ?_, ?_⟩
    · rw [Finset.disjoint_union_right]
      exact
        ⟨Finset.disjoint_singleton_right.mpr hvσ, hσs⟩
    · have hunion :
          insert v σ ∪ s = σ ∪ (({v} : Finset V) ∪ s) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [← hunion]
      exact hface

omit [Fintype V] [LinearOrder V] in
lemma faceLink_faceDeletion_singleton
    (K : PreAbstractSimplicialComplex V) (σ : Finset V) (v : V)
    (hvσ : v ∉ σ) :
    faceLinkAbstract (faceDeletionAbstract K {v}) σ =
      faceDeletionAbstract (faceLinkAbstract K σ) {v} := by
  ext s
  simp only [mem_faceLinkAbstract_faces,
    mem_faceDeletionAbstract_faces]
  constructor
  · rintro ⟨hsne, hσs, hface, hvunion⟩
    refine ⟨⟨hsne, hσs, hface⟩, ?_⟩
    intro hvs
    exact hvunion
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_union_right σ
          (hvs (Finset.mem_singleton_self v))))
  · rintro ⟨⟨hsne, hσs, hface⟩, hvs⟩
    refine ⟨hsne, hσs, hface, ?_⟩
    intro hvunion
    apply hvs
    rw [Finset.singleton_subset_iff]
    have hv : v ∈ σ ∪ s :=
      hvunion (Finset.mem_singleton_self v)
    exact (Finset.mem_union.mp hv).resolve_left hvσ

omit [Fintype V] in
/-- Deleting one active vertex lowers Reisner depth by at most one. -/
lemma hasReisnerVanishing_faceDeletion_singleton
    (K : PreAbstractSimplicialComplex V) (d : ℕ) (v : V)
    (hv : ({v} : Finset V) ∈ K.faces)
    (hK : HasReisnerVanishing K d) :
    HasReisnerVanishing
      (faceDeletionAbstract K ({v} : Finset V)) (d - 1) := by
  constructor
  · intro n hn
    apply augHomology_faceDeletion_singleton_subsingleton K v hv n
    · exact hK.1 n (by omega)
    · exact hK.2 0 ({v} : Finset V) hv (by simp) n (by omega)
  · intro p σ hσD hσcard n hdim
    have hσK : σ ∈ K.faces :=
      (mem_faceDeletionAbstract_faces K ({v} : Finset V) σ).mp hσD |>.1
    have hvσ : v ∉ σ := by
      intro hvσ
      exact
        ((mem_faceDeletionAbstract_faces K ({v} : Finset V) σ).mp
          hσD).2 (Finset.singleton_subset_iff.mpr hvσ)
    let L := faceLinkAbstract K σ
    have hL : Subsingleton (AugHomology L n) := by
      exact hK.2 p σ hσK hσcard n (by omega)
    by_cases hvface : insert v σ ∈ K.faces
    · have hvL : ({v} : Finset V) ∈ L.faces := by
        change
          ({v} : Finset V).Nonempty ∧
            Disjoint σ ({v} : Finset V) ∧
              σ ∪ ({v} : Finset V) ∈ K.faces
        refine ⟨by simp, Finset.disjoint_singleton_right.mpr hvσ, ?_⟩
        have hunion : σ ∪ ({v} : Finset V) = insert v σ := by
          ext w
          simp only [Finset.mem_union, Finset.mem_singleton,
            Finset.mem_insert]
          tauto
        rw [hunion]
        exact hvface
      have hcardInsert : (insert v σ).card = (p + 1) + 1 := by
        rw [Finset.card_insert_of_notMem hvσ, hσcard]
      have hlinkL :
          Subsingleton
            (AugHomology
              (faceLinkAbstract L ({v} : Finset V)) n) := by
        dsimp only [L]
        rw [faceLink_faceLink_singleton K σ v hvσ]
        exact hK.2 (p + 1) (insert v σ) hvface
          hcardInsert n (by omega)
      have hdel :=
        augHomology_faceDeletion_singleton_subsingleton
          L v hvL n hL hlinkL
      rw [faceLink_faceDeletion_singleton K σ v hvσ]
      exact hdel
    · have hvNotActive :
          ∀ s ∈ L.faces, v ∉ s := by
        intro s hs hvs
        apply hvface
        have hsUnion : σ ∪ s ∈ K.faces :=
          (mem_faceLinkAbstract_faces K σ s).mp hs |>.2.2
        apply (K.isRelLowerSet_faces hsUnion).2
        · intro w hw
          rw [Finset.mem_insert] at hw
          rcases hw with rfl | hw
          · exact Finset.mem_union_right σ hvs
          · exact Finset.mem_union_left s hw
        · exact Finset.insert_nonempty v σ
      have hdeleteInactive :
          faceDeletionAbstract L ({v} : Finset V) = L := by
        ext s
        simp only [mem_faceDeletionAbstract_faces]
        constructor
        · exact And.left
        · intro hs
          exact
            ⟨hs, fun hvs =>
              hvNotActive s hs
                (hvs (Finset.mem_singleton_self v))⟩
      rw [faceLink_faceDeletion_singleton K σ v hvσ,
        hdeleteInactive]
      exact hL

omit [Fintype V] in
lemma HasReisnerVanishing.mono
    {K : PreAbstractSimplicialComplex V} {d e : ℕ}
    (hK : HasReisnerVanishing K d) (hed : e ≤ d) :
    HasReisnerVanishing K e := by
  constructor
  · intro n hn
    exact hK.1 n (by omega)
  · intro p σ hσ hσcard n hn
    exact hK.2 p σ hσ hσcard n (by omega)

omit [Fintype V] [LinearOrder V] in
lemma faceDeletion_singleton_eq_self_of_not_active
    (K : PreAbstractSimplicialComplex V) (v : V)
    (hv : ({v} : Finset V) ∉ K.faces) :
    faceDeletionAbstract K ({v} : Finset V) = K := by
  ext s
  simp only [mem_faceDeletionAbstract_faces]
  constructor
  · exact And.left
  · intro hs
    refine ⟨hs, ?_⟩
    intro hvs
    apply hv
    apply (K.isRelLowerSet_faces hs).2 hvs
    exact Finset.singleton_nonempty v

omit [Fintype V] in
/-- Iterating the one-vertex deletion step loses at most one unit of Reisner
depth for each removed ambient vertex. -/
lemma deleteVerticesAbstract_hasReisnerVanishing
    (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hK : HasReisnerVanishing K d) :
    ∀ T : Finset V,
      HasReisnerVanishing
        (deleteVerticesAbstract K T) (d - T.card) := by
  intro T
  induction T using Finset.induction with
  | empty =>
      simpa using hK
  | @insert v T hvT ih =>
      rw [deleteVerticesAbstract_insert,
        Finset.card_insert_of_notMem hvT]
      by_cases hv :
          ({v} : Finset V) ∈
            (deleteVerticesAbstract K T).faces
      · have hstep :=
          hasReisnerVanishing_faceDeletion_singleton
            (deleteVerticesAbstract K T) (d - T.card) v hv ih
        simpa only [Nat.sub_sub] using hstep
      · rw [faceDeletion_singleton_eq_self_of_not_active
          (deleteVerticesAbstract K T) v hv]
        exact ih.mono (by omega)

omit [Fintype V] in
/-- The induced subcomplex outside `T` has no augmented homology below the
depth left after deleting the vertices of `T`. -/
lemma augHomology_deleteVerticesAbstract_subsingleton
    (K : PreAbstractSimplicialComplex V) (d : ℕ)
    (hK : HasReisnerVanishing K d)
    (T : Finset V) (n : ℕ) (hn : T.card + n < d) :
    Subsingleton
      (AugHomology (deleteVerticesAbstract K T) n) := by
  exact
    (deleteVerticesAbstract_hasReisnerVanishing K d hK T).1
      n (by omega)

end FinitePolyhedron

end

end Submission.Helpers.DehnSommerville
