module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2

/-!
# Faces of a geometric simplicial complex as singular simplices

We order the vertices of a geometric simplicial complex `K` in `Fin N → ℝ` lexicographically.
This turns every `k`-dimensional face into an affine singular simplex
`FirstHurewicz.Simplex k → K.space` (the set-based simplex of `LeanPool.HopfProblem`),
and deleting the `i`-th vertex corresponds to the `i`-th face map. Families of maps on the faces
which are compatible with the face maps glue to maps on the polyhedron (when `K` is finite).
-/

open Mathoverflow1973

noncomputable section

namespace Submission.Obl.hs304_polyhedral_higher_extension

variable {N : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))

/-- A `k`-dimensional face of `K`. -/
@[ext]
structure KFace (k : ℕ) where
  /-- the vertices of the face -/
  s : Finset (Fin N → ℝ)
  mem : s ∈ K.faces
  card : s.card = k + 1

namespace KFace

variable {K} {k : ℕ}

/-- The lexicographic embedding of the ambient space into a linear order. -/
def lexEmb : (Fin N → ℝ) ↪ Lex (Fin N → ℝ) := toLex.toEmbedding

/-- The vertices of a face, in the lexicographic order. -/
def lexS (f : KFace K k) : Finset (Lex (Fin N → ℝ)) := f.s.map lexEmb

theorem card_lexS (f : KFace K k) : f.lexS.card = k + 1 := by
  simp [lexS, f.card]

/-- The `i`-th vertex of a face in the lexicographic order. -/
def vtx (f : KFace K k) (i : Fin (k + 1)) : Fin N → ℝ :=
  ofLex (f.lexS.orderEmbOfFin f.card_lexS i)

theorem vtx_mem (f : KFace K k) (i : Fin (k + 1)) : f.vtx i ∈ f.s := by
  have h := f.lexS.orderEmbOfFin_mem f.card_lexS i
  simp only [lexS, Finset.mem_map] at h
  obtain ⟨v, hv, hv'⟩ := h
  have : f.vtx i = v := by
    change ofLex ((Finset.map lexEmb f.s).orderEmbOfFin _ i) = v
    rw [← hv']
    rfl
  rw [this]
  exact hv

theorem toLex_vtx (f : KFace K k) (i : Fin (k + 1)) :
    toLex (f.vtx i) = f.lexS.orderEmbOfFin f.card_lexS i := by
  simp [vtx]

theorem vtx_strictMono (f : KFace K k) : StrictMono (fun i => toLex (f.vtx i)) := by
  intro i j hij
  simp only [toLex_vtx]
  exact (f.lexS.orderEmbOfFin f.card_lexS).strictMono hij

theorem vtx_injective (f : KFace K k) : Function.Injective f.vtx := by
  intro i j hij
  apply f.vtx_strictMono.injective
  simp only [hij]

theorem image_vtx (f : KFace K k) : Finset.univ.image f.vtx = f.s := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact f.vtx_mem i
  · rw [Finset.card_image_of_injective _ f.vtx_injective, f.card, Finset.card_univ,
      Fintype.card_fin]

theorem exists_vtx_eq (f : KFace K k) {v : Fin N → ℝ} (hv : v ∈ f.s) : ∃ i, f.vtx i = v := by
  rw [← f.image_vtx] at hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨i, rfl⟩

/-- The `i`-th face of a face: delete its `i`-th vertex. -/
def face (f : KFace K (k + 1)) (i : Fin (k + 2)) : KFace K k where
  s := f.s.erase (f.vtx i)
  mem := by
    refine K.down_closed f.mem (Finset.erase_subset _ _) ?_
    rw [← Finset.card_pos, Finset.card_erase_of_mem (f.vtx_mem i), f.card]
    omega
  card := by
    rw [Finset.card_erase_of_mem (f.vtx_mem i), f.card]
    rfl

theorem face_s (f : KFace K (k + 1)) (i : Fin (k + 2)) : (f.face i).s = f.s.erase (f.vtx i) :=
  rfl

theorem vtx_face (f : KFace K (k + 1)) (i : Fin (k + 2)) (j : Fin (k + 1)) :
    (f.face i).vtx j = f.vtx (i.succAbove j) := by
  have hmem : ∀ x, toLex (f.vtx (i.succAbove x)) ∈ (f.face i).lexS := by
    intro x
    simp only [lexS, Finset.mem_map, face_s]
    refine ⟨f.vtx (i.succAbove x), ?_, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun h => ?_, f.vtx_mem _⟩
    exact Fin.succAbove_ne i x (f.vtx_injective h)
  have hmono : StrictMono (fun x => toLex (f.vtx (i.succAbove x))) :=
    f.vtx_strictMono.comp (Fin.strictMono_succAbove i)
  have h := Finset.orderEmbOfFin_unique (f.face i).card_lexS hmem hmono
  have hj := congrFun h j
  rw [← toLex_vtx] at hj
  exact (toLex.injective hj).symm

/-- The point of a face with barycentric coordinates `x`. -/
def pt (f : KFace K k) (x : FirstHurewicz.Simplex k) : Fin N → ℝ :=
  ∑ i, x i • f.vtx i

theorem pt_mem_convexHull (f : KFace K k) (x : FirstHurewicz.Simplex k) :
    f.pt x ∈ convexHull ℝ (f.s : Set (Fin N → ℝ)) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => SimplexSet.zero_le x i)
    (SimplexSet.sum_eq_one x) (fun i _ => subset_convexHull ℝ _ (f.vtx_mem i))

theorem continuous_pt (f : KFace K k) : Continuous f.pt := by
  unfold pt
  refine continuous_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).comp continuous_subtype_val)).smul continuous_const

/-- The affine singular simplex of a face. -/
def σ (f : KFace K k) : C(FirstHurewicz.Simplex k, K.space) where
  toFun x := ⟨f.pt x, K.convexHull_subset_space f.mem (f.pt_mem_convexHull x)⟩
  continuous_toFun := f.continuous_pt.subtype_mk _

theorem σ_coe (f : KFace K k) (x : FirstHurewicz.Simplex k) : (f.σ x : Fin N → ℝ) = f.pt x :=
  rfl

theorem pt_face (f : KFace K (k + 1)) (i : Fin (k + 2)) (x : FirstHurewicz.Simplex k) :
    f.pt (FirstHurewicz.simplexFace k i x) = (f.face i).pt x := by
  simp only [pt, vtx_face]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [FirstHurewicz.simplexFace_apply_self, zero_smul, zero_add,
    FirstHurewicz.simplexFace_apply_succAbove]

theorem σ_face (f : KFace K (k + 1)) (i : Fin (k + 2)) (x : FirstHurewicz.Simplex k) :
    f.σ (FirstHurewicz.simplexFace k i x) = (f.face i).σ x :=
  Subtype.ext (f.pt_face i x)

theorem affineIndependent_vtx (f : KFace K k) : AffineIndependent ℝ f.vtx := by
  have h := K.indep f.mem
  let e : Fin (k + 1) ↪ f.s := ⟨fun i => ⟨f.vtx i, f.vtx_mem i⟩, by
    intro i j hij
    apply f.vtx_injective
    have := congrArg Subtype.val hij
    exact this⟩
  exact h.comp_embedding e

theorem pt_injective (f : KFace K k) : Function.Injective f.pt := by
  intro x y hxy
  have h := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ f.vtx).mp
    f.affineIndependent_vtx (fun i => x i) (fun i => y i) (SimplexSet.sum_eq_one x)
    (SimplexSet.sum_eq_one y) (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (SimplexSet.sum_eq_one x),
        Finset.affineCombination_eq_linear_combination _ _ _ (SimplexSet.sum_eq_one y)]
      exact hxy)
  exact Subtype.ext h

theorem σ_injective (f : KFace K k) : Function.Injective f.σ := fun _ _ h =>
  f.pt_injective (congrArg Subtype.val h)

theorem mem_range_pt (f : KFace K k) {v : Fin N → ℝ}
    (hv : v ∈ convexHull ℝ (f.s : Set (Fin N → ℝ))) : ∃ x, f.pt x = v := by
  obtain ⟨w, hw0, hw1, hwv⟩ := Finset.mem_convexHull'.mp hv
  have hsum : ∀ g : (Fin N → ℝ) → (Fin N → ℝ),
      ∑ y ∈ f.s, g y = ∑ i, g (f.vtx i) := by
    intro g
    rw [← f.image_vtx, Finset.sum_image (fun i _ j _ h => f.vtx_injective h)]
  have hsumR : ∑ y ∈ f.s, w y = ∑ i, w (f.vtx i) := by
    rw [← f.image_vtx, Finset.sum_image (fun i _ j _ h => f.vtx_injective h)]
  refine ⟨⟨fun i => w (f.vtx i), fun i => hw0 _ (f.vtx_mem i), by rw [← hsumR, hw1]⟩, ?_⟩
  rw [← hwv, hsum (fun y => w y • y)]
  rfl

end KFace

/-! ### Gluing compatible families over the faces -/

/-- Faces of all dimensions. -/
abbrev AnyFace := Σ k, KFace K k

variable {K}

theorem finite_kFace (hK : K.faces.Finite) (k : ℕ) : Finite (KFace K k) := by
  have := hK.to_subtype
  refine Finite.of_injective (fun f : KFace K k => (⟨f.s, f.mem⟩ : K.faces)) ?_
  intro f g h
  exact KFace.ext (congrArg Subtype.val h)

theorem finite_anyFace (hK : K.faces.Finite) : Finite (AnyFace K) := by
  have := hK.to_subtype
  refine Finite.of_injective (fun f : AnyFace K => (⟨f.2.s, f.2.mem⟩ : K.faces)) ?_
  rintro ⟨k, f⟩ ⟨m, g⟩ h
  have hs : f.s = g.s := congrArg Subtype.val h
  have hkm : k = m := by
    have := f.card
    rw [hs, g.card] at this
    omega
  subst hkm
  have : f = g := KFace.ext hs
  subst this
  rfl

/-- The disjoint union of the cylinders over all faces. -/
abbrev CoverDom (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (Z : Type*) [TopologicalSpace Z] :=
  Σ p : AnyFace K, Z × FirstHurewicz.Simplex p.1

/-- The map from the disjoint union of the cylinders over the faces to the cylinder over `K`. -/
def coverMap (Z : Type*) [TopologicalSpace Z] : C(CoverDom K Z, Z × K.space) where
  toFun a := (a.2.1, a.1.2.σ a.2.2)
  continuous_toFun := continuous_sigma fun p =>
    continuous_fst.prodMk (p.2.σ.continuous.comp continuous_snd)

theorem coverMap_surjective (Z : Type*) [TopologicalSpace Z] :
    Function.Surjective (coverMap (K := K) Z) := by
  rintro ⟨z, ⟨v, hv⟩⟩
  obtain ⟨s, hs, hvs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hv
  have hne : s.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hs
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by
    have := hne.card_pos
    omega⟩
  let f : KFace K k := ⟨s, hs, hk⟩
  obtain ⟨x, hx⟩ := f.mem_range_pt hvs
  exact ⟨⟨⟨k, f⟩, (z, x)⟩, Prod.ext rfl (Subtype.ext hx)⟩

theorem isQuotientMap_coverMap (hK : K.faces.Finite) (Z : Type*) [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] : Topology.IsQuotientMap (coverMap (K := K) Z) := by
  have := finite_anyFace hK
  exact Topology.IsQuotientMap.of_surjective_continuous (coverMap_surjective Z)
    (coverMap Z).continuous

section Glue

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

/-- Compatibility of a family of maps on the cylinders over the faces with the face maps. -/
def FaceCompat (F : ∀ k, KFace K k → C(Z × FirstHurewicz.Simplex k, Y)) : Prop :=
  ∀ (k : ℕ) (f : KFace K (k + 1)) (i : Fin (k + 2)) (z : Z) (x : FirstHurewicz.Simplex k),
    F (k + 1) f (z, FirstHurewicz.simplexFace k i x) = F k (f.face i) (z, x)

theorem descent {F : ∀ k, KFace K k → C(Z × FirstHurewicz.Simplex k, Y)} (hF : FaceCompat F)
    (z : Z) {m : ℕ} (r : KFace K m) (c : FirstHurewicz.Simplex m) :
    ∀ (k : ℕ) (f : KFace K k) (a : FirstHurewicz.Simplex k), r.s ⊆ f.s →
      f.pt a = r.pt c → F k f (z, a) = F m r (z, c) := by
  intro k
  induction k with
  | zero =>
    intro f a hrf hac
    have hcard : r.s.card ≤ f.s.card := Finset.card_le_card hrf
    rw [r.card, f.card] at hcard
    have hm : m = 0 := by omega
    subst hm
    have hfr : f = r := KFace.ext (Finset.eq_of_subset_of_card_le hrf (by rw [r.card, f.card])).symm
    subst hfr
    rw [f.pt_injective hac]
  | succ k ih =>
    intro f a hrf hac
    by_cases hsub : f.s ⊆ r.s
    · have hcard := Finset.card_le_card hsub
      rw [r.card, f.card] at hcard
      have hcard' := Finset.card_le_card hrf
      rw [r.card, f.card] at hcard'
      have hm : m = k + 1 := by omega
      subst hm
      have hfr : f = r := KFace.ext (Finset.Subset.antisymm hsub hrf)
      subst hfr
      rw [f.pt_injective hac]
    · obtain ⟨v, hvf, hvr⟩ := Finset.not_subset.mp hsub
      obtain ⟨i, rfl⟩ := f.exists_vtx_eq hvf
      have hrf' : r.s ⊆ (f.face i).s := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨fun h => hvr (h ▸ hw), hrf hw⟩
      have hc : r.pt c ∈ convexHull ℝ ((f.face i).s : Set (Fin N → ℝ)) :=
        convexHull_mono (Finset.coe_subset.mpr hrf') (r.pt_mem_convexHull c)
      obtain ⟨a', ha'⟩ := (f.face i).mem_range_pt hc
      have ha : FirstHurewicz.simplexFace k i a' = a := by
        apply f.pt_injective
        rw [f.pt_face, ha', hac]
      rw [← ha, hF]
      exact ih (f.face i) a' hrf' ha'

theorem factorsThrough {F : ∀ k, KFace K k → C(Z × FirstHurewicz.Simplex k, Y)}
    (hF : FaceCompat F) :
    Function.FactorsThrough
      (fun a : CoverDom K Z => F a.1.1 a.1.2 a.2) (coverMap (K := K) Z) := by
  rintro ⟨⟨k, f⟩, ⟨z, a⟩⟩ ⟨⟨m, g⟩, ⟨z', b⟩⟩ h
  simp only [coverMap, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, hfg⟩ := h
  have hpt : f.pt a = g.pt b := congrArg Subtype.val hfg
  -- the common face
  have hmem : f.pt a ∈ convexHull ℝ ((f.s ∩ g.s : Finset (Fin N → ℝ)) : Set (Fin N → ℝ)) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull f.mem g.mem
      ⟨f.pt_mem_convexHull a, hpt ▸ g.pt_mem_convexHull b⟩
  have hne : (f.s ∩ g.s).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, Finset.coe_empty, convexHull_empty] at hmem
    exact hmem
  obtain ⟨l, hl⟩ : ∃ l, (f.s ∩ g.s).card = l + 1 := ⟨(f.s ∩ g.s).card - 1, by
    have := hne.card_pos
    omega⟩
  let r : KFace K l := ⟨f.s ∩ g.s, K.down_closed f.mem Finset.inter_subset_left hne, hl⟩
  obtain ⟨c, hc⟩ := r.mem_range_pt hmem
  change F k f (z, a) = F m g (z, b)
  rw [descent hF z r c k f a Finset.inter_subset_left hc.symm,
    descent hF z r c m g b Finset.inter_subset_right (hc.trans hpt).symm]

/-- Glue a face-compatible family of maps on the cylinders over the faces of a finite complex. -/
def glue (hK : K.faces.Finite) [CompactSpace Z] [T2Space Z]
    (F : ∀ k, KFace K k → C(Z × FirstHurewicz.Simplex k, Y)) (hF : FaceCompat F) :
    C(Z × K.space, Y) :=
  (isQuotientMap_coverMap hK Z).lift
    ⟨fun a : CoverDom K Z => F a.1.1 a.1.2 a.2,
      continuous_sigma fun p => (F p.1 p.2).continuous⟩ (factorsThrough hF)

theorem glue_σ (hK : K.faces.Finite) [CompactSpace Z] [T2Space Z]
    (F : ∀ k, KFace K k → C(Z × FirstHurewicz.Simplex k, Y)) (hF : FaceCompat F)
    {k : ℕ} (f : KFace K k) (z : Z) (x : FirstHurewicz.Simplex k) :
    glue hK F hF (z, f.σ x) = F k f (z, x) := by
  have h := (isQuotientMap_coverMap hK Z).lift_comp
    ⟨fun a : CoverDom K Z => F a.1.1 a.1.2 a.2,
      continuous_sigma fun p => (F p.1 p.2).continuous⟩ (factorsThrough hF)
  exact DFunLike.congr_fun h ⟨⟨k, f⟩, (z, x)⟩

end Glue

end Submission.Obl.hs304_polyhedral_higher_extension
